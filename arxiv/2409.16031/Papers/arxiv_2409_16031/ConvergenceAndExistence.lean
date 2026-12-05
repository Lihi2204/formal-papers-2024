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

public import Papers.arxiv_2409_16031.Defs

import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Existence and Convergence Criterion (`arxiv-2409.16031`, Section 2)

Formalization of Section 2 of Bartman-Szwarc–Ochal–Sofonea–Tarzia (*A new penalty method for
elliptic quasivariational inequalities*, `arXiv:2409.16031`):

1. `stronglyMonotone_and_lipschitz_isPseudomonotone`: `(A)(b) + (A1) ⟹ (A)(a)`.
2. `theorem_1_existsUnique_solP`: unique solvability of Problem `\mathcal{P}` (Theorem 1).
3. `theorem_2_exists_solQ`: existence for Problem `\mathcal{Q}` (Theorem 2) via Minty's lemma,
   compact KKM intersection, Clarke joint upper semicontinuity, and a priori norm bounds.
4. `lemma_4_bounded_of_approxVI`: boundedness of approximate VI sequences (Lemma 4).
5. `theorem_3_convergence_criterion`: necessary and sufficient criterion for convergence to the
   solution of `\mathcal{P}` (Theorem 3).
6. `exists_section_2_nonvacuity_witness`: nontrivial Hilbert-space witness jointly inhabiting all
   hypotheses and conclusions of Section 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16031

open Bornology Filter Function Metric Set Topology
open scoped NNReal Topology

section PseudomonotoneFromLipschitz

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Observation at `main.tex:529`: if `A : X → StrongDual ℝ X` is `m_A`-strongly monotone with
`0 < m_A` (`(A)(b)`) and `M_A`-Lipschitz continuous (`(A1)`), then `A` is pseudomonotone
(`(A)(a)`). -/
theorem stronglyMonotone_and_lipschitz_isPseudomonotone
    {mA MA : ℝ} {A : X → StrongDual ℝ X}
    (hmA : 0 < mA) (hsm : Variational.IsStronglyMonotoneDualOp mA A)
    (hlip : IsLipschitzDualOp MA A) : Variational.IsPseudomonotoneDualOp A := by
  rw [isLipschitzDualOp_iff] at hlip
  have hmono : Variational.IsMonotoneDualOp A := hsm.isMonotoneDualOp hmA.le
  have hLipWith : LipschitzWith MA.toNNReal A := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal MA hlip.1.le]
    exact hlip.2 u v
  have hbdd : Variational.IsBoundedDualOp A :=
    Variational.isBoundedDualOp_iff.2 fun _ hS ↦ hLipWith.isBounded_image hS
  have hhemi : Variational.IsHemicontinuousDualOp A :=
    Variational.isHemicontinuousDualOp_iff.2 fun u v w ↦ by
      have hcontA : Continuous (fun t : ℝ ↦ A (u + t • v)) :=
        hLipWith.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp hcontA
  exact hmono.isPseudomonotoneDualOp hhemi hbdd

end PseudomonotoneFromLipschitz

section Theorem1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Theorem 1** (`\label{t1}`, `main.tex:329-331`): under `(K)`–`(f)` on a reflexive real Banach
space `X`, Problem `\mathcal{P}` has a unique solution `u ∈ K`. -/
theorem theorem_1_existsUnique_solP
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : IsAdmissibleConstraint K)
    {mA : ℝ} {A : X → StrongDual ℝ X} (hA : IsAdmissibleOperator mA A)
    {φ : X → ℝ} (hφ : IsConvexLsc φ)
    (f : StrongDual ℝ X) :
    ∃! u : X, IsSolP K A φ f u := by
  rw [isAdmissibleConstraint_iff] at hK
  rw [isAdmissibleOperator_iff] at hA
  rw [isConvexLsc_iff] at hφ
  simp_rw [isSolP_iff_isFirstKindVISol]
  exact Variational.existsUnique_isFirstKindVISol hX hK.1 hK.2.1 hK.2.2 hA.1 hA.2.2 hA.2.1
    hφ.1 hφ.2 f

end Theorem1

section Theorem2

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma norm_le_of_isSolQ_closedBall
    {mA : ℝ} {A : X → StrongDual ℝ X} (hmA : 0 < mA)
    (hsm : Variational.IsStronglyMonotoneDualOp mA A)
    {φ : X → ℝ} {a₁ a₂ : ℝ} (hminor : ∀ y : X, -a₁ * ‖y‖ - a₂ ≤ φ y)
    {d₁ : ℝ} (hd₁ : 0 ≤ d₁) {j : Y → ℝ}
    (hj_dir : ∀ v : Y, TauCeti.clarkeDirDeriv j v (-v) ≤ d₁ * (1 + ‖v‖))
    {γ : X →L[ℝ] Y} {lam : ℝ} (hlam : 0 < lam) (f : StrongDual ℝ X)
    {R : ℝ} (hR : 0 ≤ R) {u : X}
    (hball : ∀ z ∈ closedBall (0 : X) R,
      f (z - u) ≤
        (A u) (z - u) + φ z - φ u + lam⁻¹ * TauCeti.clarkeDirDeriv j (γ u) (γ z - γ u)) :
    ‖u‖ ≤
      max 1 (((‖f - A 0‖ + a₁ + lam⁻¹ * d₁ * ‖γ‖) / mA) +
        max 0 ((φ 0 + a₂ + lam⁻¹ * d₁) / mA)) := by
  have h0 := hball 0 (mem_closedBall_self hR)
  rw [zero_sub, map_neg, map_neg, map_zero, zero_sub] at h0
  rw [Variational.isStronglyMonotoneDualOp_iff] at hsm
  have hsm0 := hsm u 0
  simp only [sub_zero, sub_apply] at hsm0
  have hdual : (f - A 0) u ≤ ‖f - A 0‖ * ‖u‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (f - A 0).le_opNorm u)
  have hj0 : TauCeti.clarkeDirDeriv j (γ u) (-γ u) ≤ d₁ * (1 + ‖γ‖ * ‖u‖) :=
    (hj_dir (γ u)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (γ.le_opNorm u)) hd₁)
  have hj_scaled : lam⁻¹ * TauCeti.clarkeDirDeriv j (γ u) (-γ u) ≤
      lam⁻¹ * (d₁ * (1 + ‖γ‖ * ‖u‖)) :=
    mul_le_mul_of_nonneg_left hj0 (inv_nonneg.2 hlam.le)
  have hquad : mA * ‖u‖ ^ 2 ≤
      (‖f - A 0‖ + a₁ + lam⁻¹ * d₁ * ‖γ‖) * ‖u‖ + (φ 0 + a₂ + lam⁻¹ * d₁) := by
    have hsub_apply : (f - A 0) u = f u - (A 0) u := rfl
    linarith [hminor u]
  set δ₁ : ℝ := (‖f - A 0‖ + a₁ + lam⁻¹ * d₁ * ‖γ‖) / mA
  set δ₂ : ℝ := max 0 ((φ 0 + a₂ + lam⁻¹ * d₁) / mA)
  have hdiv : ‖u‖ ^ 2 ≤ δ₁ * ‖u‖ + δ₂ := by
    have h1 : ‖u‖ ^ 2 ≤
        ((‖f - A 0‖ + a₁ + lam⁻¹ * d₁ * ‖γ‖) * ‖u‖ + (φ 0 + a₂ + lam⁻¹ * d₁)) / mA :=
      (le_div_iff₀ hmA).2 (by linarith)
    rw [add_div, mul_div_right_comm] at h1
    exact h1.trans (add_le_add le_rfl (le_max_right _ _))
  rcases le_or_gt ‖u‖ 1 with hu1 | hu1
  · exact hu1.trans (le_max_left _ _)
  · have hδ₂ : 0 ≤ δ₂ := le_max_left _ _
    have hsq : ‖u‖ * ‖u‖ ≤ (δ₁ + δ₂) * ‖u‖ := by nlinarith
    exact (le_of_mul_le_mul_right hsq (by linarith)).trans (le_max_right _ _)

/-- **Theorem 2** (`\label{t2}`, `main.tex:391-506`): under `(A)`–`(f)`, `(j)`, and `(γ)` on a
reflexive real Banach space `X` (and arbitrary real normed space `Y`), for every `0 < lam`,
Problem `\mathcal{Q}` has at least one solution `u ∈ X`.

Note: via Minty's lemma, compact KKM intersection, and Clarke's joint upper semicontinuity,
existence holds without requiring reflexivity of `Y`. -/
theorem theorem_2_exists_solQ
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {mA : ℝ} {A : X → StrongDual ℝ X} (hA : IsAdmissibleOperator mA A)
    {φ : X → ℝ} (hφ : IsConvexLsc φ)
    {c₀ c₁ d₁ : ℝ} {j : Y → ℝ} (hj : IsAdmissiblePenaltyPotential c₀ c₁ d₁ j)
    {γ : X →L[ℝ] Y} (hγ : IsCompactOperator γ)
    {lam : ℝ} (hlam : 0 < lam) (f : StrongDual ℝ X) :
    ∃ u : X, IsSolQ A φ j γ lam f u := by
  rw [isAdmissibleOperator_iff] at hA
  rw [isConvexLsc_iff] at hφ
  rw [isAdmissiblePenaltyPotential_iff] at hj
  rcases hA with ⟨hA_pseudo, hmA, hsm⟩
  rcases hφ with ⟨hφ_conv, hφ_lsc⟩
  rcases hj with ⟨-, -, hd₁, hj_loc, -, hj_dir⟩
  obtain ⟨a₁, a₂, -, hminor⟩ :=
    Variational.exists_linear_lower_bound_of_convexOn_univ hφ_conv hφ_lsc
  set B : ℝ :=
    max 1 (((‖f - A 0‖ + a₁ + lam⁻¹ * d₁ * ‖γ‖) / mA) +
      max 0 ((φ 0 + a₂ + lam⁻¹ * d₁) / mA))
  let R : ℝ := B + 1
  have hB_ge : 1 ≤ B := le_max_left _ _
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let BR : Set X := closedBall (0 : X) R
  have h0_BR : (0 : X) ∈ BR := mem_closedBall_self hR_pos.le
  have hBR_conv : Convex ℝ BR := convex_closedBall 0 R
  let K₀ : Set (WeakSpace ℝ X) := toWeakSpace ℝ X '' BR
  have hK₀_cpt : IsCompact K₀ :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hX
      isClosed_closedBall hBR_conv isBounded_closedBall
  have hK₀_conv : Convex ℝ K₀ := hBR_conv.linear_image (toWeakSpace ℝ X).toLinearMap
  have hK₀_ne : K₀.Nonempty := ⟨_, mem_image_of_mem _ h0_BR⟩
  let F : WeakSpace ℝ X → Set (WeakSpace ℝ X) := fun wz ↦
    {wu | let z := (toWeakSpace ℝ X).symm wz; let u := (toWeakSpace ℝ X).symm wu
      f (z - u) ≤
        (A z) (z - u) + φ z - φ u + lam⁻¹ * TauCeti.clarkeDirDeriv j (γ u) (γ z - γ u)}
  have hmono : Variational.IsMonotoneDualOp A := hsm.isMonotoneDualOp hmA.le
  have hj_on : LocallyLipschitzOn Set.univ j := hj_loc.locallyLipschitzOn
  have hF_kkm : IsKKMMapOn K₀ F := by
    rw [isKKMMapOn_iff_finset]
    intro S _ hSne wu hwu_hull
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    rw [Finset.convexHull_eq] at hwu_hull
    obtain ⟨w, hw0, hw1, hcenter⟩ := hwu_hull
    let u : X := (toWeakSpace ℝ X).symm wu
    have hu_sum : ∑ wz ∈ S, w wz • (toWeakSpace ℝ X).symm wz = u := by
      simpa only [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum, map_smul, id_eq, u] using
        congrArg (toWeakSpace ℝ X).symm hcenter
    let val : WeakSpace ℝ X → ℝ := fun wz ↦
      let z := (toWeakSpace ℝ X).symm wz
      (A u - f) (z - u) + φ z - φ u + lam⁻¹ * TauCeti.clarkeDirDeriv j (γ u) (γ z - γ u)
    have hterm_lt : ∀ wz ∈ S, val wz < 0 := fun wz hwz ↦ by
      have hn : wu ∉ F wz := hnot wz hwz
      simp only [F, mem_ofPred_eq, not_le] at hn
      have hm0 := (Variational.isMonotoneDualOp_iff.1 hmono) ((toWeakSpace ℝ X).symm wz) u
      simp only [val, sub_apply, sub_nonneg] at hm0 ⊢
      linarith
    have hsup_lt : S.sup' hSne val < 0 := (Finset.sup'_lt_iff hSne).2 hterm_lt
    have hsum_le : ∑ wz ∈ S, w wz * val wz ≤ S.sup' hSne val :=
      calc ∑ wz ∈ S, w wz * val wz
          ≤ ∑ wz ∈ S, w wz * S.sup' hSne val :=
            Finset.sum_le_sum fun wz hwz ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' val hwz) (hw0 wz hwz)
        _ = (∑ wz ∈ S, w wz) * S.sup' hSne val := (Finset.sum_mul _ _ _).symm
        _ = S.sup' hSne val := by rw [hw1, one_mul]
    have hlin_zero : ∑ wz ∈ S, w wz * ((A u - f) ((toWeakSpace ℝ X).symm wz - u)) = 0 := by
      have h1 : ∑ wz ∈ S, w wz • ((toWeakSpace ℝ X).symm wz - u) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hu_sum, ← Finset.sum_smul, hw1, one_smul,
          sub_self]
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (A u - f) h1
    have hφ_jensen : φ u ≤ ∑ wz ∈ S, w wz * φ ((toWeakSpace ℝ X).symm wz) := by
      rw [← hu_sum]
      exact ConvexOn.map_sum_le hφ_conv hw0 hw1 fun _ _ ↦ mem_univ _
    have hj_conv : ConvexOn ℝ Set.univ (TauCeti.clarkeDirDeriv j (γ u)) :=
      TauCeti.convexOn_clarkeDirDeriv isOpen_univ hj_on (mem_univ (γ u))
    have hγ_sum_zero : ∑ wz ∈ S, w wz • (γ ((toWeakSpace ℝ X).symm wz) - γ u) = 0 := by
      have h1 : ∑ wz ∈ S, w wz • ((toWeakSpace ℝ X).symm wz - u) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hu_sum, ← Finset.sum_smul, hw1, one_smul,
          sub_self]
      simpa only [map_sum, map_smul, map_sub, map_zero] using congrArg γ h1
    have hj_jensen : 0 ≤ ∑ wz ∈ S, w wz * TauCeti.clarkeDirDeriv j (γ u)
        (γ ((toWeakSpace ℝ X).symm wz) - γ u) := by
      have hcv := hj_conv.map_sum_le (p := fun wz ↦ γ ((toWeakSpace ℝ X).symm wz) - γ u)
        hw0 hw1 fun _ _ ↦ mem_univ _
      rw [hγ_sum_zero, TauCeti.clarkeDirDeriv_zero_right] at hcv
      simpa only [smul_eq_mul] using hcv
    have hlam_sum : ∑ wz ∈ S, w wz * (lam⁻¹ * TauCeti.clarkeDirDeriv j (γ u)
        (γ ((toWeakSpace ℝ X).symm wz) - γ u)) =
        lam⁻¹ * ∑ wz ∈ S, w wz * TauCeti.clarkeDirDeriv j (γ u)
          (γ ((toWeakSpace ℝ X).symm wz) - γ u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun wz _ ↦ ?_
      ring
    have hexp : ∑ wz ∈ S, w wz * val wz =
        (∑ wz ∈ S, w wz * ((A u - f) ((toWeakSpace ℝ X).symm wz - u))) +
          ((∑ wz ∈ S, w wz * φ ((toWeakSpace ℝ X).symm wz)) - (∑ wz ∈ S, w wz) * φ u) +
          lam⁻¹ * (∑ wz ∈ S, w wz * TauCeti.clarkeDirDeriv j (γ u)
            (γ ((toWeakSpace ℝ X).symm wz) - γ u)) := by
      simp only [val, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hlam_sum]
      ring
    rw [hexp, hlin_zero, hw1, one_mul, zero_add] at hsum_le
    have hj_nonneg : 0 ≤ lam⁻¹ * ∑ wz ∈ S, w wz * TauCeti.clarkeDirDeriv j (γ u)
        (γ ((toWeakSpace ℝ X).symm wz) - γ u) :=
      mul_nonneg (inv_nonneg.2 hlam.le) hj_jensen
    linarith
  have hF_closed : ∀ wz ∈ K₀, IsClosed (((↑) : K₀ → WeakSpace ℝ X) ⁻¹' F wz) := fun wz _ ↦ by
    let z : X := (toWeakSpace ℝ X).symm wz
    let ℓ : StrongDual ℝ X := A z - f
    let g₁ : WeakSpace ℝ X → ℝ := fun wu ↦
      φ ((toWeakSpace ℝ X).symm wu) + ℓ ((toWeakSpace ℝ X).symm wu)
    let g₂ : WeakSpace ℝ X → ℝ := fun wu ↦
      -(lam⁻¹ * TauCeti.clarkeDirDeriv j (γ ((toWeakSpace ℝ X).symm wu))
        (γ z - γ ((toWeakSpace ℝ X).symm wu)))
    let ψ : X → EReal := fun y ↦ ((φ y + ℓ y : ℝ) : EReal)
    have hψ_conv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2} := by
      rintro ⟨x₁, r₁⟩ hp₁ ⟨x₂, r₂⟩ hp₂ a b ha hb hab
      simp only [ψ, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add, map_smul,
        EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
      have hcv := hφ_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      simp only [smul_eq_mul] at hcv
      nlinarith
    have hψ_lsc : LowerSemicontinuous ψ :=
      continuous_coe_real_ereal.comp_lowerSemicontinuous
        (hφ_lsc.add ℓ.continuous.lowerSemicontinuous) EReal.coe_strictMono.monotone
    have hψ_wlsc :=
      (TauCeti.lowerSemicontinuous_iff_weakSpace_of_convex_epigraph hψ_conv).1 hψ_lsc
    have hg₁_lsc : LowerSemicontinuous g₁ := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro r
      have hpre : g₁ ⁻¹' Ioi r =
          (fun wu : WeakSpace ℝ X ↦ ψ ((toWeakSpace ℝ X).symm wu)) ⁻¹' Ioi (r : EReal) := by
        ext wu
        simp only [mem_preimage, mem_Ioi, ψ, g₁, EReal.coe_lt_coe_iff]
      rw [hpre]
      exact hψ_wlsc.isOpen_preimage (r : EReal)
    have hγ_cont : ContinuousOn (fun w : WeakSpace ℝ X ↦ γ ((toWeakSpace ℝ X).symm w)) K₀ :=
      continuousOn_weakSpace_closedBall_of_isCompactOperator hγ R
    have hpair_cont : ContinuousOn (fun w : WeakSpace ℝ X ↦
        (γ ((toWeakSpace ℝ X).symm w), γ z - γ ((toWeakSpace ℝ X).symm w))) K₀ :=
      hγ_cont.prodMk (continuousOn_const.sub hγ_cont)
    have hg₂_lsc : LowerSemicontinuousOn g₂ K₀ := by
      intro wu hwu a ha
      have hlt : TauCeti.clarkeDirDeriv j (γ ((toWeakSpace ℝ X).symm wu))
          (γ z - γ ((toWeakSpace ℝ X).symm wu)) < -(lam * a) := by
        have ha' : a < -(lam⁻¹ * TauCeti.clarkeDirDeriv j (γ ((toWeakSpace ℝ X).symm wu))
            (γ z - γ ((toWeakSpace ℝ X).symm wu))) := ha
        have h1 : lam⁻¹ * TauCeti.clarkeDirDeriv j (γ ((toWeakSpace ℝ X).symm wu))
            (γ z - γ ((toWeakSpace ℝ X).symm wu)) < -a := by linarith
        simpa only [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_neg] using
          mul_lt_mul_of_pos_left h1 hlam
      have hev := TauCeti.eventually_clarkeDirDeriv_lt isOpen_univ hj_on (mem_univ _) hlt
      refine ((hpair_cont wu hwu).eventually hev).mono fun wu' hwu' ↦ ?_
      change TauCeti.clarkeDirDeriv j (γ ((toWeakSpace ℝ X).symm wu'))
          (γ z - γ ((toWeakSpace ℝ X).symm wu')) < -(lam * a) at hwu'
      have h2 := mul_lt_mul_of_pos_left hwu' (inv_pos.2 hlam)
      rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at h2
      change a < -(lam⁻¹ * TauCeti.clarkeDirDeriv j (γ ((toWeakSpace ℝ X).symm wu'))
        (γ z - γ ((toWeakSpace ℝ X).symm wu')))
      linarith
    have hg_lsc : LowerSemicontinuous (K₀.domRestrict (g₁ + g₂)) :=
      lowerSemicontinuous_restrict_iff.2 ((hg₁_lsc.lowerSemicontinuousOn K₀).add hg₂_lsc)
    have hpre_eq : ((↑) : K₀ → WeakSpace ℝ X) ⁻¹' F wz =
        (K₀.domRestrict (g₁ + g₂)) ⁻¹' Iic (φ z + ℓ z) := by
      ext ⟨wu, _⟩
      simp only [mem_preimage, Set.domRestrict_apply, Pi.add_apply, mem_Iic, F, g₁, g₂, ℓ, z,
        mem_ofPred_eq, sub_apply, map_sub]
      constructor <;> intro h <;> linarith
    rw [hpre_eq]
    exact hg_lsc.isClosed_preimage (φ z + ℓ z)
  obtain ⟨wuR, ⟨uR, huR_BR, rfl⟩, hwuR_all⟩ :=
    hF_kkm.exists_mem_forall_mem_of_isCompact Subset.rfl hK₀_ne hK₀_cpt hK₀_conv hF_closed
  have hminty_BR : ∀ z ∈ BR,
      f (z - uR) ≤
        (A z) (z - uR) + φ z - φ uR + lam⁻¹ * TauCeti.clarkeDirDeriv j (γ uR) (γ z - γ uR) := by
    intro z hz
    simpa only [F, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using
      hwuR_all (toWeakSpace ℝ X z) (mem_image_of_mem _ hz)
  have hhemi := hA_pseudo.isHemicontinuousDualOp
  have hsol_BR : ∀ z ∈ BR,
      f (z - uR) ≤
        (A uR) (z - uR) + φ z - φ uR + lam⁻¹ * TauCeti.clarkeDirDeriv j (γ uR) (γ z - γ uR) := by
    intro z hz
    have hstep : ∀ t : ℝ, 0 < t → t < 1 →
        f (z - uR) ≤ (A (uR + t • (z - uR))) (z - uR) + φ z - φ uR +
          lam⁻¹ * TauCeti.clarkeDirDeriv j (γ uR) (γ z - γ uR) := fun t ht0 ht1 ↦ by
      let wt : X := (1 - t) • uR + t • z
      have hwt_eq : wt = uR + t • (z - uR) := by dsimp [wt]; module
      have hwt_mem : wt ∈ BR :=
        hBR_conv huR_BR hz (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
      have hm := hminty_BR wt hwt_mem
      rw [show wt - uR = t • (z - uR) by rw [hwt_eq, add_sub_cancel_left], map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, hwt_eq] at hm
      have hγ_wt : γ (uR + t • (z - uR)) - γ uR = t • (γ z - γ uR) := by
        rw [← γ.map_sub, add_sub_cancel_left, γ.map_smul, γ.map_sub]
      rw [hγ_wt, TauCeti.clarkeDirDeriv_smul_nonneg isOpen_univ hj_on (mem_univ _) _ ht0.le] at hm
      have hcv := hφ_conv.2 (mem_univ uR) (mem_univ z) (sub_nonneg.2 ht1.le) ht0.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hcv
      rw [show (1 - t) • uR + t • z = uR + t • (z - uR) from hwt_eq] at hcv
      have hmul : t * f (z - uR) ≤ t * ((A (uR + t • (z - uR))) (z - uR) + φ z - φ uR +
          lam⁻¹ * TauCeti.clarkeDirDeriv j (γ uR) (γ z - γ uR)) := by linarith
      exact le_of_mul_le_mul_left hmul ht0
    have ht_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have hshift : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds
      refine (tendsto_inv_atTop_zero.comp hshift).congr fun k ↦ ?_
      simp only [Function.comp_def]; push_cast; ring
    have hcont : Tendsto
        (fun k : ℕ ↦ (A (uR + ((k : ℝ) + 2)⁻¹ • (z - uR))) (z - uR) + φ z - φ uR +
          lam⁻¹ * TauCeti.clarkeDirDeriv j (γ uR) (γ z - γ uR))
        atTop (𝓝 ((A uR) (z - uR) + φ z - φ uR +
          lam⁻¹ * TauCeti.clarkeDirDeriv j (γ uR) (γ z - γ uR))) := by
      have hA_lim : Tendsto (fun k : ℕ ↦ (A (uR + ((k : ℝ) + 2)⁻¹ • (z - uR))) (z - uR))
          atTop (𝓝 ((A uR) (z - uR))) := by
        have hhemi_ev := Variational.isHemicontinuousDualOp_iff.1 hhemi uR (z - uR) (z - uR)
        simpa only [Function.comp_def, zero_smul, add_zero] using
          (hhemi_ev.tendsto 0).comp ht_inv
      exact ((hA_lim.add_const (φ z)).sub_const (φ uR)).add_const _
    exact isClosed_Ici.mem_of_tendsto hcont (Eventually.of_forall fun k ↦
      hstep _ (inv_pos.2 (by positivity))
        (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  have huR_lt_R : ‖uR‖ < R := by
    have hle := norm_le_of_isSolQ_closedBall hmA hsm hminor hd₁ hj_dir hlam f hR_pos.le hsol_BR
    dsimp [R]; linarith
  refine ⟨uR, isSolQ_iff.2 fun v ↦ ?_⟩
  have hgap : 0 < R - ‖uR‖ := sub_pos.2 huR_lt_R
  have hden : 0 < R - ‖uR‖ + ‖v - uR‖ + 1 := by linarith [norm_nonneg (v - uR)]
  let t : ℝ := (R - ‖uR‖) / (R - ‖uR‖ + ‖v - uR‖ + 1)
  have ht0 : 0 < t := div_pos hgap hden
  have ht1 : t < 1 := (div_lt_one hden).2 (by linarith [norm_nonneg (v - uR)])
  let w : X := (1 - t) • uR + t • v
  have hw_eq : w = uR + t • (v - uR) := by dsimp [w]; module
  have hw_BR : w ∈ BR := by
    rw [mem_closedBall_zero_iff]
    have htri : ‖w‖ ≤ ‖uR‖ + t * ‖v - uR‖ := by
      rw [hw_eq]
      exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht0.le])
    have htle : t * ‖v - uR‖ ≤ R - ‖uR‖ := by
      dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith [norm_nonneg (v - uR)]
    linarith
  have hvi := hsol_BR w hw_BR
  rw [show w - uR = t • (v - uR) by rw [hw_eq, add_sub_cancel_left], map_smul, map_smul,
    smul_eq_mul, smul_eq_mul] at hvi
  have hγ_w : γ w - γ uR = t • (γ v - γ uR) := by
    rw [← γ.map_sub, show w - uR = t • (v - uR) by rw [hw_eq, add_sub_cancel_left],
      γ.map_smul, γ.map_sub]
  rw [hγ_w, TauCeti.clarkeDirDeriv_smul_nonneg isOpen_univ hj_on (mem_univ _) _ ht0.le] at hvi
  have hcv := hφ_conv.2 (mem_univ uR) (mem_univ v) (sub_nonneg.2 ht1.le) ht0.le
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hcv
  have hmul : t * f (v - uR) ≤ t * ((A uR) (v - uR) + φ v - φ uR +
      lam⁻¹ * TauCeti.clarkeDirDeriv j (γ uR) (γ v - γ uR)) := by linarith
  exact le_of_mul_le_mul_left hmul ht0

end Theorem2

section Lemma4AndTheorem3

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Lemma 4** (`\label{lm}`, `main.tex:556-558`): under `(K)`–`(f)`, any sequence `{u_n} ⊂ X`
satisfying condition `(c2)(b)` (`ApproxVICondition`) is bounded in `X`. -/
theorem lemma_4_bounded_of_approxVI
    {K : Set X} (hK : IsAdmissibleConstraint K)
    {mA : ℝ} {A : X → StrongDual ℝ X} (hA : IsAdmissibleOperator mA A)
    {φ : X → ℝ} (hφ : IsConvexLsc φ)
    {f : StrongDual ℝ X} {u : ℕ → X} {ε : ℕ → ℝ}
    (happrox : ApproxVICondition K A φ f u ε) :
    IsBounded (Set.range u) := by
  rw [isAdmissibleConstraint_iff] at hK
  rw [isAdmissibleOperator_iff] at hA
  rw [isConvexLsc_iff] at hφ
  rw [approxVICondition_iff] at happrox
  obtain ⟨v₀, hv₀⟩ := hK.1
  rcases hA with ⟨-, hmA, hsm⟩
  rw [Variational.isStronglyMonotoneDualOp_iff] at hsm
  obtain ⟨a₁, a₂, ha₁, hminor⟩ :=
    Variational.exists_linear_lower_bound_of_convexOn_univ hφ.1 hφ.2
  rcases happrox with ⟨hε_nonneg, hε_lim, hvi⟩
  obtain ⟨Mε0, hMε0⟩ := isBounded_iff_forall_norm_le.1 hε_lim.cauchySeq.isBounded_range
  set Mε : ℝ := max Mε0 0
  have hε_le : ∀ n, ε n ≤ Mε := fun n ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMε0 (ε n) (mem_range_self n)).trans
      (le_max_left _ _))
  set δ₁ : ℝ := (‖f - A v₀‖ + a₁ + Mε) / mA
  set δ₂ : ℝ := max 0 ((φ v₀ + a₁ * ‖v₀‖ + a₂ + Mε) / mA)
  have hδ₂ : 0 ≤ δ₂ := le_max_left _ _
  refine isBounded_iff_forall_norm_le.2 ⟨‖v₀‖ + max 1 (δ₁ + δ₂), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hvin := hvi n v₀ hv₀
  rw [show v₀ - u n = -(u n - v₀) from (neg_sub (u n) v₀).symm, map_neg, map_neg,
    norm_neg] at hvin
  have hsm0 := hsm (u n) v₀
  simp only [sub_apply] at hsm0
  have hdual : (f - A v₀) (u n - v₀) ≤ ‖f - A v₀‖ * ‖u n - v₀‖ :=
    (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using (f - A v₀).le_opNorm (u n - v₀))
  have hnorm_u : ‖u n‖ ≤ ‖u n - v₀‖ + ‖v₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (u n - v₀) v₀
  have hε_mul : ε n * (1 + ‖u n - v₀‖) ≤ Mε * (1 + ‖u n - v₀‖) :=
    mul_le_mul_of_nonneg_right (hε_le n) (by positivity)
  have hquad : mA * ‖u n - v₀‖ ^ 2 ≤
      (‖f - A v₀‖ + a₁ + Mε) * ‖u n - v₀‖ + (φ v₀ + a₁ * ‖v₀‖ + a₂ + Mε) := by
    have hsub_apply : (f - A v₀) (u n - v₀) = f (u n - v₀) - (A v₀) (u n - v₀) := rfl
    linarith [hminor (u n), mul_le_mul_of_nonneg_left hnorm_u ha₁]
  have hdiv : ‖u n - v₀‖ ^ 2 ≤ δ₁ * ‖u n - v₀‖ + δ₂ := by
    have h1 : ‖u n - v₀‖ ^ 2 ≤
        ((‖f - A v₀‖ + a₁ + Mε) * ‖u n - v₀‖ + (φ v₀ + a₁ * ‖v₀‖ + a₂ + Mε)) / mA :=
      (le_div_iff₀ hmA).2 (by linarith)
    rw [add_div, mul_div_right_comm] at h1
    exact h1.trans (add_le_add le_rfl (le_max_right _ _))
  have hx_le : ‖u n - v₀‖ ≤ max 1 (δ₁ + δ₂) := by
    rcases le_or_gt ‖u n - v₀‖ 1 with hx1 | hx1
    · exact hx1.trans (le_max_left _ _)
    · exact (le_of_mul_le_mul_right (by nlinarith : ‖u n - v₀‖ * ‖u n - v₀‖ ≤
        (δ₁ + δ₂) * ‖u n - v₀‖) (by linarith)).trans (le_max_right _ _)
  have htri : ‖u n‖ ≤ ‖v₀‖ + ‖u n - v₀‖ := by
    rw [add_comm]; simpa [sub_add_cancel] using norm_add_le (u n - v₀) v₀
  exact htri.trans (add_le_add le_rfl hx_le)

/-- **Theorem 3** (`\label{tm}`, `main.tex:537-551`): under `(K)`–`(f)`, `(A1)`, and `(φ1)`, if
`u` is the solution of Problem `\mathcal{P}` and `{u_n} ⊂ X`, then `u_n → u` in `X` if and only
if `d(u_n, K) → 0` and `{u_n}` satisfies condition `(c2)(b)`
(`∃ ε, ApproxVICondition K A φ f uₙ ε`). -/
theorem theorem_3_convergence_criterion
    {K : Set X} (hK : IsAdmissibleConstraint K)
    {mA : ℝ} {A : X → StrongDual ℝ X} (hA : IsAdmissibleOperator mA A)
    {φ : X → ℝ} (hφ : IsConvexLsc φ)
    {MA : ℝ} (hAlip : IsLipschitzDualOp MA A)
    (hφlip : IsBoundedBallLipschitz φ)
    {f : StrongDual ℝ X} {u : X} (hu : IsSolP K A φ f u)
    (uₙ : ℕ → X) :
    Tendsto uₙ atTop (𝓝 u) ↔
      Tendsto (fun n ↦ Metric.infDist (uₙ n) K) atTop (𝓝 0) ∧
        ∃ ε : ℕ → ℝ, ApproxVICondition K A φ f uₙ ε := by
  rw [isSolP_iff] at hu
  rw [isLipschitzDualOp_iff] at hAlip
  rw [isBoundedBallLipschitz_iff] at hφlip
  constructor
  · intro hu_lim
    refine ⟨?_, ?_⟩
    · refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
        (fun n ↦ Metric.infDist_le_dist_of_mem hu.1) ?_
      exact tendsto_iff_dist_tendsto_zero.1 hu_lim
    · obtain ⟨Ru, hRu⟩ := isBounded_iff_forall_norm_le.1 hu_lim.cauchySeq.isBounded_range
      set D : ℝ := max (max Ru ‖u‖) 0 + 1
      have hD_pos : 0 < D := by positivity
      obtain ⟨LD, hLD_pos, hLD⟩ := hφlip D hD_pos
      have hu_le_D : ‖u‖ ≤ D := ((le_max_right _ _).trans (le_max_left _ _)).trans (by linarith)
      have huₙ_le_D : ∀ n, ‖uₙ n‖ ≤ D := fun n ↦
        ((hRu (uₙ n) (mem_range_self n)).trans (le_max_left _ _)).trans
          ((le_max_left _ _).trans (by linarith))
      let C : ℝ := MA + ‖A u‖ + LD + ‖f‖
      let ε : ℕ → ℝ := fun n ↦ C * ‖uₙ n - u‖
      have hC_nonneg : 0 ≤ C := by linarith [hAlip.1, norm_nonneg (A u), hLD_pos, norm_nonneg f]
      refine ⟨ε, approxVICondition_iff.2 ⟨fun n ↦ mul_nonneg hC_nonneg (norm_nonneg _), ?_,
        fun n v hv ↦ ?_⟩⟩
      · simpa only [ε, mul_zero] using
          tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hu_lim)
      · have hsol := hu.2 v hv
        have hsplit_vu : v - u = (v - uₙ n) + (uₙ n - u) := by abel
        have hf_split : f (v - uₙ n) = f (v - u) - f (uₙ n - u) := by
          rw [hsplit_vu, map_add]; ring
        have hAu_split : (A u) (v - u) = (A u) (v - uₙ n) + (A u) (uₙ n - u) := by
          rw [hsplit_vu, map_add]
        have hA_diff : (A u - A (uₙ n)) (v - uₙ n) ≤ MA * ‖uₙ n - u‖ * ‖v - uₙ n‖ := by
          have h1 := (le_abs_self _).trans (by
            simpa only [Real.norm_eq_abs] using (A u - A (uₙ n)).le_opNorm (v - uₙ n))
          have h2 : ‖A u - A (uₙ n)‖ ≤ MA * ‖uₙ n - u‖ := by
            rw [norm_sub_rev (uₙ n) u]
            exact hAlip.2 u (uₙ n)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        have hAu_err : (A u) (uₙ n - u) ≤ ‖A u‖ * ‖uₙ n - u‖ :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (A u).le_opNorm _)
        have hf_err : -f (uₙ n - u) ≤ ‖f‖ * ‖uₙ n - u‖ := by
          rw [← map_neg]
          exact (le_abs_self _).trans (by
            simpa only [Real.norm_eq_abs, norm_neg] using f.le_opNorm (-(uₙ n - u)))
        have hφ_err : φ (uₙ n) - φ u ≤ LD * ‖uₙ n - u‖ :=
          (le_abs_self _).trans (hLD (uₙ n) u (huₙ_le_D n) hu_le_D)
        have hA_sub :
            (A u - A (uₙ n)) (v - uₙ n) = (A u) (v - uₙ n) - (A (uₙ n)) (v - uₙ n) := rfl
        have hmul_bound : MA * ‖uₙ n - u‖ * ‖v - uₙ n‖ +
            (‖A u‖ + LD + ‖f‖) * ‖uₙ n - u‖ ≤ ε n * (1 + ‖v - uₙ n‖) := by
          have hC_ge₁ : MA ≤ C := by
            dsimp [C]; linarith [norm_nonneg (A u), hLD_pos, norm_nonneg f]
          have hC_ge₂ : ‖A u‖ + LD + ‖f‖ ≤ C := by dsimp [C]; linarith [hAlip.1]
          have hm1 : MA * ‖uₙ n - u‖ * ‖v - uₙ n‖ ≤ ε n * ‖v - uₙ n‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge₁ (norm_nonneg _)) (norm_nonneg _)
          have hm2 : (‖A u‖ + LD + ‖f‖) * ‖uₙ n - u‖ ≤ ε n * 1 := by
            simpa only [ε, mul_one] using mul_le_mul_of_nonneg_right hC_ge₂ (norm_nonneg _)
          linarith
        linarith
  · rintro ⟨hd_lim, ε, happrox⟩
    have huₙ_bdd := lemma_4_bounded_of_approxVI hK hA hφ happrox
    have hK' := isAdmissibleConstraint_iff.1 hK
    have hA' := isAdmissibleOperator_iff.1 hA
    rcases hA' with ⟨-, hmA, hsm⟩
    rw [Variational.isStronglyMonotoneDualOp_iff] at hsm
    rw [approxVICondition_iff] at happrox
    rcases happrox with ⟨hε_nonneg, hε_lim, hvi⟩
    have hK_ne : K.Nonempty := hK'.1
    have hdist_lt : ∀ n : ℕ, ∃ v ∈ K, dist (uₙ n) v <
        Metric.infDist (uₙ n) K + ((n : ℝ) + 1)⁻¹ := fun n ↦
      (Metric.infDist_lt_iff hK_ne).1 (lt_add_of_le_of_pos le_rfl (by positivity))
    choose vₙ hvₙ_K hvₙ_dist using hdist_lt
    have hvₙ_diff_lim : Tendsto (fun n ↦ ‖vₙ n - uₙ n‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ Metric.infDist (uₙ n) K + ((n : ℝ) + 1)⁻¹)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · rw [norm_sub_rev, ← dist_eq_norm]
        exact (hvₙ_dist n).le
      · simpa only [add_zero, one_div] using
          hd_lim.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨Ru, hRu⟩ := isBounded_iff_forall_norm_le.1 huₙ_bdd
    obtain ⟨Rd, hRd⟩ := isBounded_iff_forall_norm_le.1
      (hvₙ_diff_lim.cauchySeq.isBounded_range)
    set D : ℝ := max (max Ru 0 + max Rd 0) 0 + 1
    have hD_pos : 0 < D := by positivity
    obtain ⟨LD, hLD_pos, hLD⟩ := hφlip D hD_pos
    have huₙ_le_D : ∀ n, ‖uₙ n‖ ≤ D := fun n ↦ by
      have h1 : ‖uₙ n‖ ≤ max Ru 0 := (hRu (uₙ n) (mem_range_self n)).trans (le_max_left _ _)
      linarith [le_max_left (max Ru 0 + max Rd 0) 0, le_max_right Rd 0]
    have hvₙ_le_D : ∀ n, ‖vₙ n‖ ≤ D := fun n ↦ by
      have h1 : ‖uₙ n‖ ≤ max Ru 0 := (hRu (uₙ n) (mem_range_self n)).trans (le_max_left _ _)
      have h2 : ‖vₙ n - uₙ n‖ ≤ max Rd 0 := by
        have h := hRd (‖vₙ n - uₙ n‖) (mem_range_self n)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
        exact h.trans (le_max_left _ _)
      have htri : ‖vₙ n‖ ≤ ‖uₙ n‖ + ‖vₙ n - uₙ n‖ := by
        simpa [add_sub_cancel] using norm_add_le (uₙ n) (vₙ n - uₙ n)
      linarith [le_max_left (max Ru 0 + max Rd 0) 0]
    have hquad (n : ℕ) : mA * ‖u - uₙ n‖ ^ 2 ≤
        (‖f‖ + ‖A u‖ + LD) * ‖vₙ n - uₙ n‖ + ε n * (1 + ‖u‖ + max Ru 0) := by
      have h1 := hu.2 (vₙ n) (hvₙ_K n)
      have h2 := hvi n u hu.1
      have hsm_n := hsm u (uₙ n)
      simp only [sub_apply] at hsm_n
      have hAu_split : (A u) (u - uₙ n) = (A u) (u - vₙ n) + (A u) (vₙ n - uₙ n) := by
        rw [← map_add]; congr 1; abel
      have hAu_flip : (A u) (u - vₙ n) = -(A u) (vₙ n - u) := by
        rw [← map_neg]; congr 1; abel
      have hf_split : -f (vₙ n - u) - f (u - uₙ n) = f (uₙ n - vₙ n) := by
        rw [sub_eq_add_neg, ← map_neg, ← map_neg, ← map_add]; congr 1; abel
      have hf_bd : f (uₙ n - vₙ n) ≤ ‖f‖ * ‖vₙ n - uₙ n‖ := by
        simpa only [Real.norm_eq_abs, norm_sub_rev (uₙ n) (vₙ n)] using
          (le_abs_self _).trans (f.le_opNorm (uₙ n - vₙ n))
      have hAu_bd : (A u) (vₙ n - uₙ n) ≤ ‖A u‖ * ‖vₙ n - uₙ n‖ :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (A u).le_opNorm _)
      have hφ_bd : φ (vₙ n) - φ (uₙ n) ≤ LD * ‖vₙ n - uₙ n‖ :=
        (le_abs_self _).trans (hLD (vₙ n) (uₙ n) (hvₙ_le_D n) (huₙ_le_D n))
      have hu_norm_bd : 1 + ‖u - uₙ n‖ ≤ 1 + ‖u‖ + max Ru 0 := by
        have h1' : ‖uₙ n‖ ≤ max Ru 0 := (hRu (uₙ n) (mem_range_self n)).trans (le_max_left _ _)
        linarith [norm_sub_le u (uₙ n)]
      have hε_bd : ε n * (1 + ‖u - uₙ n‖) ≤ ε n * (1 + ‖u‖ + max Ru 0) :=
        mul_le_mul_of_nonneg_left hu_norm_bd (hε_nonneg n)
      linarith
    have hrhs_lim : Tendsto
        (fun n ↦ (‖f‖ + ‖A u‖ + LD) * ‖vₙ n - uₙ n‖ + ε n * (1 + ‖u‖ + max Ru 0))
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, add_zero] using
        (tendsto_const_nhds.mul hvₙ_diff_lim).add (hε_lim.mul tendsto_const_nhds)
    have hsq_lim : Tendsto (fun n ↦ mA * ‖u - uₙ n‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity) hquad hrhs_lim
    have hnorm_sq_lim : Tendsto (fun n ↦ ‖u - uₙ n‖ ^ 2) atTop (𝓝 0) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hmA.ne', one_mul, mul_zero] using
        hsq_lim.const_mul mA⁻¹
    have hnorm_lim : Tendsto (fun n ↦ ‖uₙ n - u‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖u - uₙ n‖) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
          (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
      simpa only [norm_sub_rev] using h1
    exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm_lim

end Lemma4AndTheorem3

section NonVacuityWitness

/-- Joint non-vacuity witness on the nontrivial real Hilbert space `ℝ` inhabiting all hypotheses
and conclusions of Theorems 1, 2, 3, Lemma 4, and the `main.tex:529` observation
simultaneously. -/
theorem exists_section_2_nonvacuity_witness :
    ∃ (K : Set ℝ) (mA MA : ℝ) (A : ℝ → StrongDual ℝ ℝ) (φ : ℝ → ℝ)
      (f : StrongDual ℝ ℝ) (c₀ c₁ d₁ : ℝ) (j : ℝ → ℝ) (γ : ℝ →L[ℝ] ℝ)
      (lam u : ℝ) (uₙ ε : ℕ → ℝ),
      Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      IsAdmissibleConstraint K ∧
      Variational.IsStronglyMonotoneDualOp mA A ∧ 0 < mA ∧
      IsLipschitzDualOp MA A ∧ IsAdmissibleOperator mA A ∧
      IsConvexLsc φ ∧ IsBoundedBallLipschitz φ ∧
      IsAdmissiblePenaltyPotential c₀ c₁ d₁ j ∧
      IsCompactOperator γ ∧ 0 < lam ∧
      u ≠ 0 ∧ IsSolP K A φ f u ∧
      (∃ uQ : ℝ, IsSolQ A φ j γ lam f uQ) ∧
      Tendsto uₙ atTop (𝓝 u) ∧
      Tendsto (fun n ↦ Metric.infDist (uₙ n) K) atTop (𝓝 0) ∧
      ApproxVICondition K A φ f uₙ ε ∧
      IsBounded (Set.range uₙ) := by
  let K : Set ℝ := Set.Ici (0 : ℝ)
  let A : ℝ → StrongDual ℝ ℝ := fun x ↦ x • ContinuousLinearMap.id ℝ ℝ
  let φ : ℝ → ℝ := abs
  let f : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let γ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let uₙ : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 1)⁻¹
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hK : IsAdmissibleConstraint K :=
    isAdmissibleConstraint_iff.2 ⟨⟨0, mem_Ici.2 le_rfl⟩, isClosed_Ici, convex_Ici 0⟩
  have hsm : Variational.IsStronglyMonotoneDualOp (1 : ℝ) A :=
    Variational.isStronglyMonotoneDualOp_iff.2 fun x y ↦ by
      simp only [A, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, Real.norm_eq_abs, sq_abs, one_mul]
      nlinarith
  have hAlip : IsLipschitzDualOp (1 : ℝ) A :=
    isLipschitzDualOp_iff.2 ⟨zero_lt_one, fun x y ↦ by
      rw [← sub_smul, norm_smul, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le⟩
  have hApseudo : Variational.IsPseudomonotoneDualOp A :=
    stronglyMonotone_and_lipschitz_isPseudomonotone zero_lt_one hsm hAlip
  have hA : IsAdmissibleOperator (1 : ℝ) A :=
    isAdmissibleOperator_iff.2 ⟨hApseudo, zero_lt_one, hsm⟩
  have hφ : IsConvexLsc φ :=
    isConvexLsc_iff.2 ⟨convexOn_univ_norm, continuous_abs.lowerSemicontinuous⟩
  have hφlip : IsBoundedBallLipschitz φ :=
    isBoundedBallLipschitz_iff.2 fun D _ ↦ ⟨1, zero_lt_one, fun x y _ _ ↦ by
      simpa only [φ, one_mul, Real.norm_eq_abs] using abs_abs_sub_abs_le_abs_sub x y⟩
  have hlip1_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub a b
  have hj : IsAdmissiblePenaltyPotential 1 0 1 abs := by
    refine isAdmissiblePenaltyPotential_iff.2
      ⟨zero_le_one, le_rfl, zero_le_one, hlip1_abs.locallyLipschitz, fun v ξ hξ ↦ ?_,
        fun v ↦ ?_⟩
    · simpa only [zero_mul, add_zero, NNReal.coe_one] using
        TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith (x := v) (U := Set.univ)
          univ_mem hlip1_abs.lipschitzOnWith hξ
    · have h1 := (le_abs_self _).trans (TauCeti.abs_clarkeDirDeriv_le_of_lipschitzOnWith
        (x := v) (U := Set.univ) univ_mem hlip1_abs.lipschitzOnWith (-v))
      simp only [NNReal.coe_one, one_mul, norm_neg] at h1
      linarith
  have hγ : IsCompactOperator γ := isCompactOperator_id
  have hu : IsSolP K A φ f 1 := by
    refine isSolP_iff.2 ⟨show (0 : ℝ) ≤ 1 from zero_le_one, fun v (hv : (0 : ℝ) ≤ v) ↦ ?_⟩
    simp only [f, A, φ, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      one_mul, abs_of_nonneg hv, abs_one]
    linarith
  have hu_ex : ∃ uQ : ℝ, IsSolQ A φ abs γ 1 f uQ :=
    theorem_2_exists_solQ hrefl hA hφ hj hγ zero_lt_one f
  have huₙ_lim : Tendsto uₙ atTop (𝓝 1) := by
    simpa only [uₙ, add_zero, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨hd_lim, ε, happrox⟩ :=
    (theorem_3_convergence_criterion hK hA hφ hAlip hφlip hu uₙ).1 huₙ_lim
  exact ⟨K, 1, 1, A, φ, f, 1, 0, 1, abs, γ, 1, 1, uₙ, ε,
    hrefl, hK, hsm, zero_lt_one, hAlip, hA, hφ, hφlip, hj, hγ, zero_lt_one,
    one_ne_zero, hu, hu_ex, huₙ_lim, hd_lim, happrox,
    lemma_4_bounded_of_approxVI hK hA hφ happrox⟩

end NonVacuityWitness

end Papers.arxiv_2409_16031
