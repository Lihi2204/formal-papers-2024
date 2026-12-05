module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.OneSidedLimits
public import Papers.arxiv_2405_18341.StepFunctions

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Interior Darboux-Stieltjes Integral for Step Functions

This module formalizes the interior Darboux-Stieltjes step-function integral on `[a, b]`,
including partition invariance, adjacent-interval additivity, Heaviside evaluation, linearity in
integrand and integrator, monotonicity, and variation bounds, following Section 2 of David
Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.dsStepIntegralWith`,
  `Papers.arxiv_2405_18341.dsStepIntegral`: interior Darboux-Stieltjes step-function integral.
* `Papers.arxiv_2405_18341.dsStepIntegralWith_eq_of_isStepOnPartition`,
  `Papers.arxiv_2405_18341.dsStepIntegral_heavisideFun`,
  `Papers.arxiv_2405_18341.dsStepIntegral_add_adjacent`,
  `Papers.arxiv_2405_18341.abs_dsStepIntegral_le_variation`: interior DS step API.

## Source correspondence

* Section 2, `\label{def:DSstepint}` and Section 3, `\label{lem:H_c}`: `dsStepIntegralWith`,
  `dsStepIntegral`, `dsStepIntegralWith_eq_of_isStepOnPartition`, `dsStepIntegral_heavisideFun`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

private lemma sum_fin_sub_castSucc : ∀ (m : ℕ) (u : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (u i.succ - u i.castSucc) = u (Fin.last m) - u 0
  | 0, _ => by simp
  | m + 1, u => by
    rw [Fin.sum_univ_castSucc]; have ih := sum_fin_sub_castSucc m (fun j ↦ u j.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero, Fin.succ_last] at ih ⊢; linarith
private lemma sum_pts_sub {a b : ℝ} (P : IntervalPartition a b) (g : ℝ → ℝ) :
    ∑ i : Fin P.n, (g (P.pts i.succ) - g (P.pts i.castSucc)) = g b - g a := by
  simpa using sum_fin_sub_castSucc P.n (g ∘ P.pts)
private lemma mem_pointSet_insertPt_self {a b : ℝ} (P : IntervalPartition a b) (y : ℝ)
    (hy : y ∈ Set.Icc a b) : y ∈ (P.insertPt y hy).pointSet := by
  rw [P.pointSet_insertPt y hy]; exact Finset.mem_insert_self y P.pointSet

/-! ### Interior Darboux-Stieltjes integral of step functions -/

section DSStepIntegral

variable {a b : ℝ}

/-- Partition-indexed interior Darboux-Stieltjes step integral on `P`. -/
def dsStepIntegralWith (P : IntervalPartition a b) (f α : ℝ → ℝ) : ℝ :=
  ∑ i : Fin P.n, P.cellVal f i * classicalAlphaLength α (P.pts i.castSucc) (P.pts i.succ)
theorem dsStepIntegralWith_def (P : IntervalPartition a b) (f α : ℝ → ℝ) :
    dsStepIntegralWith P f α = ∑ i : Fin P.n,
      P.cellVal f i * classicalAlphaLength α (P.pts i.castSucc) (P.pts i.succ) := rfl
private lemma dsStepIntegralWith_eq_of_isRefinement {P Q : IntervalPartition a b} {f : ℝ → ℝ}
    (hQP : Q.IsRefinement P) (hf : IsStepOnPartition P f) (α : ℝ → ℝ) :
    dsStepIntegralWith Q f α = dsStepIntegralWith P f α := by
  refine hQP.induction_insert
    (motive := fun S ↦ dsStepIntegralWith S f α = dsStepIntegralWith P f α) rfl
    fun R y hy hRP _ _ hyR ih ↦ ?_
  have hRf : IsStepOnPartition R f := hf.mono_refinement hRP
  obtain ⟨ℓ, hyℓ, -⟩ :=
    R.existsUnique_mem_openCell_of_notMem_pointSet (Set.Ioo_subset_Icc_self hy) hyR
  have hsplit := R.sum_insertPt_openCell hyℓ
    (fun c d ↦ f ((c + d) / 2) * classicalAlphaLength α c d)
  have hsumEq : ∀ (S : IntervalPartition a b),
      (∑ i : Fin S.n, f ((S.pts i.castSucc + S.pts i.succ) / 2) *
        classicalAlphaLength α (S.pts i.castSucc) (S.pts i.succ)) = dsStepIntegralWith S f α :=
    fun S ↦ by simp only [dsStepIntegralWith_def, IntervalPartition.cellVal_apply,
      IntervalPartition.cellMid_def]
  have hsplit' : dsStepIntegralWith (R.insertPt y (Set.Ioo_subset_Icc_self hy)) f α +
      f ((R.pts ℓ.castSucc + R.pts ℓ.succ) / 2) *
        classicalAlphaLength α (R.pts ℓ.castSucc) (R.pts ℓ.succ) =
      f ((R.pts ℓ.castSucc + y) / 2) * classicalAlphaLength α (R.pts ℓ.castSucc) y +
      f ((y + R.pts ℓ.succ) / 2) * classicalAlphaLength α y (R.pts ℓ.succ) +
      dsStepIntegralWith R f α := by simpa only [← hsumEq] using hsplit
  have hv0 : f ((R.pts ℓ.castSucc + R.pts ℓ.succ) / 2) = R.cellVal f ℓ := rfl
  have hv1 : f ((R.pts ℓ.castSucc + y) / 2) = R.cellVal f ℓ :=
    hRf ℓ _ ⟨by linarith [hyℓ.1], by linarith [hyℓ.1, hyℓ.2]⟩
  have hv2 : f ((y + R.pts ℓ.succ) / 2) = R.cellVal f ℓ :=
    hRf ℓ _ ⟨by linarith [hyℓ.1, hyℓ.2], by linarith [hyℓ.2]⟩
  rw [hv0, hv1, hv2, classicalAlphaLength_def, classicalAlphaLength_def, classicalAlphaLength_def]
    at hsplit'
  linarith
/-- Partition invariance of `dsStepIntegralWith` for step functions on `[a, b]`. -/
theorem dsStepIntegralWith_eq_of_isStepOnPartition {P Q : IntervalPartition a b} {f : ℝ → ℝ}
    (hP : IsStepOnPartition P f) (hQ : IsStepOnPartition Q f) (α : ℝ → ℝ) :
    dsStepIntegralWith P f α = dsStepIntegralWith Q f α :=
  let hc := P.isCommonRefinement_commonRefinement Q
  (dsStepIntegralWith_eq_of_isRefinement hc.1 hP α).symm.trans
    (dsStepIntegralWith_eq_of_isRefinement hc.2 hQ α)
/-- Interior Darboux-Stieltjes integral `(DS) ∫_a^b f dα` of a step function `f ∈ S[a, b]`. -/
def dsStepIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  dite (h := Classical.propDecidable _) (IsStepFun a b f)
    (fun h ↦ dsStepIntegralWith h.2.choose f α) (fun _ ↦ 0)
theorem dsStepIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    dsStepIntegral a b f α = dite (h := Classical.propDecidable _) (IsStepFun a b f)
      (fun h ↦ dsStepIntegralWith h.2.choose f α) (fun _ ↦ 0) := rfl
theorem dsStepIntegral_eq_with {P : IntervalPartition a b} {f : ℝ → ℝ}
    (hf : IsStepOnPartition P f) (α : ℝ → ℝ) :
    dsStepIntegral a b f α = dsStepIntegralWith P f α := by
  classical
  have hstep : IsStepFun a b f := isStepFun_iff_exists_partition.mpr ⟨P, hf⟩
  simp only [dsStepIntegral_def, hstep, ↓reduceDIte]
  exact dsStepIntegralWith_eq_of_isStepOnPartition hstep.2.choose_spec hf α
theorem dsStepIntegral_of_not_isStepFun {f : ℝ → ℝ} (hf : ¬ IsStepFun a b f) (α : ℝ → ℝ) :
    dsStepIntegral a b f α = 0 := by classical simp [dsStepIntegral_def, hf]
theorem dsStepIntegral_congr_Ioo {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ioo a b)) (α : ℝ → ℝ) :
    dsStepIntegral a b f α = dsStepIntegral a b g α := by
  have hpart : ∀ (P : IntervalPartition a b) {u v : ℝ → ℝ}, Set.EqOn u v (Set.Ioo a b) →
      IsStepOnPartition P u → IsStepOnPartition P v := fun P {u v} huv hu i x hx ↦ by
    rw [IntervalPartition.cellVal_apply, ← huv (P.openCell_subset_Ioo i hx),
      ← huv (P.openCell_subset_Ioo i (P.cellMid_mem_openCell i))]; exact hu i x hx
  by_cases hf : IsStepFun a b f
  · obtain ⟨_, P, hPf⟩ := hf
    rw [dsStepIntegral_eq_with hPf α, dsStepIntegral_eq_with (hpart P hfg hPf) α,
      dsStepIntegralWith_def, dsStepIntegralWith_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [IntervalPartition.cellVal_apply, IntervalPartition.cellVal_apply,
        hfg (P.openCell_subset_Ioo i (P.cellMid_mem_openCell i))]
  · rw [dsStepIntegral_of_not_isStepFun hf α, dsStepIntegral_of_not_isStepFun
      (fun ⟨_, P, hPg⟩ ↦ hf (isStepFun_iff_exists_partition.mpr ⟨P, hpart P hfg.symm hPg⟩)) α]
theorem dsStepIntegral_congr_integrator (f : ℝ → ℝ) {α β : ℝ → ℝ}
    (hαβ : Set.EqOn α β (Set.Icc a b)) : dsStepIntegral a b f α = dsStepIntegral a b f β := by
  by_cases hf : IsStepFun a b f
  · obtain ⟨_, P, hPf⟩ := hf
    rw [dsStepIntegral_eq_with hPf α, dsStepIntegral_eq_with hPf β,
      dsStepIntegralWith_def, dsStepIntegralWith_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [classicalAlphaLength_def, classicalAlphaLength_def,
        hαβ (P.pts_mem_Icc i.succ), hαβ (P.pts_mem_Icc i.castSucc)]
  · rw [dsStepIntegral_of_not_isStepFun hf α, dsStepIntegral_of_not_isStepFun hf β]
theorem dsStepIntegral_add_adjacent {m : ℝ} (hm : m ∈ Set.Ioo a b) {f : ℝ → ℝ}
    (hf : IsStepFun a b f) (α : ℝ → ℝ) :
    dsStepIntegral a m f α + dsStepIntegral m b f α = dsStepIntegral a b f α := by
  obtain ⟨_, P, hPf⟩ := hf; let Q := P.insertPt m (Set.Ioo_subset_Icc_self hm)
  have hmQ : m ∈ Q.pointSet := mem_pointSet_insertPt_self P m _
  have hQf : IsStepOnPartition Q f := hPf.mono_refinement (P.isRefinement_insertPt m _)
  have happ : (Q.restrictLeft hm hmQ).append (Q.restrictRight hm hmQ) = Q :=
    Q.append_restrictLeft_restrictRight hm hmQ
  rw [dsStepIntegral_eq_with (hQf.restrictLeft hm hmQ) α,
    dsStepIntegral_eq_with (hQf.restrictRight hm hmQ) α, dsStepIntegral_eq_with (happ ▸ hQf) α]
  have hsplit := IntervalPartition.sum_append_openCell (Q.restrictLeft hm hmQ)
    (Q.restrictRight hm hmQ) (fun c d ↦ f ((c + d) / 2) * classicalAlphaLength α c d)
  simpa only [dsStepIntegralWith_def, IntervalPartition.cellVal_apply,
    IntervalPartition.cellMid_def] using hsplit.symm
theorem dsStepIntegral_const (hab : a < b) (c : ℝ) (α : ℝ → ℝ) :
    dsStepIntegral a b (fun _ ↦ c) α = c * (α b - α a) := by
  let P := IntervalPartition.trivial hab
  rw [dsStepIntegral_eq_with (isStepOnPartition_const P c) α, dsStepIntegralWith_def]
  simp only [IntervalPartition.cellVal_apply, classicalAlphaLength_def]
  rw [← Finset.mul_sum, sum_pts_sub P α]
/-- Darboux-Stieltjes evaluation `(DS) ∫_{-1}^1 H_{c₁} dH_{c₂} = 1 - c₂`. -/
theorem dsStepIntegral_heavisideFun (c₁ c₂ : ℝ) :
    dsStepIntegral (-1) 1 (heavisideFun c₁) (heavisideFun c₂) = 1 - c₂ := by
  have hm : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
  have hglue : heavisideFun c₁ = glueStepFun 0 (fun _ ↦ 0) (fun _ ↦ 1) c₁ := by
    ext x; rw [heavisideFun_def, glueStepFun_def]
  have hstep : IsStepFun (-1) 1 (heavisideFun c₁) :=
    hglue ▸ (isStepFun_const hm.1 0).glueStepFun (isStepFun_const hm.2 1) c₁
  rw [← dsStepIntegral_add_adjacent hm hstep (heavisideFun c₂),
    dsStepIntegral_congr_Ioo (g := fun _ ↦ 0) (fun _ hx ↦ heavisideFun_of_neg hx.2),
    dsStepIntegral_congr_Ioo (g := fun _ ↦ 1) (fun _ hx ↦ heavisideFun_of_pos hx.1),
    dsStepIntegral_const hm.1, dsStepIntegral_const hm.2,
    heavisideFun_of_pos zero_lt_one, heavisideFun_zero]; ring
theorem dsStepIntegral_add {f g : ℝ → ℝ} (hf : IsStepFun a b f) (hg : IsStepFun a b g)
    (α : ℝ → ℝ) :
    dsStepIntegral a b (f + g) α = dsStepIntegral a b f α + dsStepIntegral a b g α := by
  obtain ⟨P, hPf, hPg⟩ := hf.exists_common_partition hg
  rw [dsStepIntegral_eq_with (hPf.add hPg) α, dsStepIntegral_eq_with hPf α,
    dsStepIntegral_eq_with hPg α, dsStepIntegralWith_def, dsStepIntegralWith_def,
    dsStepIntegralWith_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]
theorem dsStepIntegral_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : IsStepFun a b f) (α : ℝ → ℝ) :
    dsStepIntegral a b (fun x ↦ c * f x) α = c * dsStepIntegral a b f α := by
  obtain ⟨_, P, hPf⟩ := hf
  rw [dsStepIntegral_eq_with (hPf.const_mul c) α, dsStepIntegral_eq_with hPf α,
    dsStepIntegralWith_def, dsStepIntegralWith_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
theorem dsStepIntegral_sub {f g : ℝ → ℝ} (hf : IsStepFun a b f) (hg : IsStepFun a b g)
    (α : ℝ → ℝ) :
    dsStepIntegral a b (f - g) α = dsStepIntegral a b f α - dsStepIntegral a b g α := by
  have heq : f - g = f + fun x ↦ (-1 : ℝ) * g x := by ext; simp [sub_eq_add_neg]
  rw [heq, dsStepIntegral_add hf (hg.const_mul (-1)) α, dsStepIntegral_const_mul (-1) hg α]; ring
theorem dsStepIntegral_integrator_add (a b : ℝ) (f α β : ℝ → ℝ) :
    dsStepIntegral a b f (α + β) = dsStepIntegral a b f α + dsStepIntegral a b f β := by
  by_cases hf : IsStepFun a b f
  · obtain ⟨_, P, hPf⟩ := hf
    rw [dsStepIntegral_eq_with hPf (α + β), dsStepIntegral_eq_with hPf α,
      dsStepIntegral_eq_with hPf β, dsStepIntegralWith_def, dsStepIntegralWith_def,
      dsStepIntegralWith_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [classicalAlphaLength_def, Pi.add_apply]; ring
  · simp [dsStepIntegral_of_not_isStepFun hf]
theorem dsStepIntegral_integrator_const_mul (a b r : ℝ) (f α : ℝ → ℝ) :
    dsStepIntegral a b f (fun x ↦ r * α x) = r * dsStepIntegral a b f α := by
  by_cases hf : IsStepFun a b f
  · obtain ⟨_, P, hPf⟩ := hf
    rw [dsStepIntegral_eq_with hPf _, dsStepIntegral_eq_with hPf α,
      dsStepIntegralWith_def, dsStepIntegralWith_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [classicalAlphaLength_def]; ring
  · simp [dsStepIntegral_of_not_isStepFun hf]
theorem dsStepIntegral_integrator_sub (a b : ℝ) (f α β : ℝ → ℝ) :
    dsStepIntegral a b f (α - β) = dsStepIntegral a b f α - dsStepIntegral a b f β := by
  have heq : α - β = α + fun x ↦ (-1 : ℝ) * β x := by ext; simp [sub_eq_add_neg]
  rw [heq, dsStepIntegral_integrator_add, dsStepIntegral_integrator_const_mul]; ring
@[simp]
theorem dsStepIntegral_integrator_const (a b c : ℝ) (f : ℝ → ℝ) :
    dsStepIntegral a b f (fun _ ↦ c) = 0 := by
  by_cases hf : IsStepFun a b f
  · obtain ⟨_, P, hPf⟩ := hf
    rw [dsStepIntegral_eq_with hPf _, dsStepIntegralWith_def]; simp [classicalAlphaLength_def]
  · exact dsStepIntegral_of_not_isStepFun hf _
theorem dsStepIntegral_mono {f g α : ℝ → ℝ} (hf : IsStepFun a b f) (hg : IsStepFun a b g)
    (hα : MonotoneOn α (Set.Icc a b)) (hfg : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    dsStepIntegral a b f α ≤ dsStepIntegral a b g α := by
  obtain ⟨P, hPf, hPg⟩ := hf.exists_common_partition hg
  rw [dsStepIntegral_eq_with hPf α, dsStepIntegral_eq_with hPg α,
    dsStepIntegralWith_def, dsStepIntegralWith_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (hfg _ (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo i (P.cellMid_mem_openCell i)))) ?_
  rw [classicalAlphaLength_def]; exact sub_nonneg.mpr
    (hα (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ) (P.pts_castSucc_lt_succ i).le)
theorem abs_dsStepIntegral_le_variation {M : ℝ} {f α : ℝ → ℝ}
    (hfM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) (hα : BoundedVariationOn α (Set.Icc a b)) :
    |dsStepIntegral a b f α| ≤ M * (eVariationOn α (Set.Icc a b)).toReal := by
  by_cases hf : IsStepFun a b f
  · obtain ⟨_, P, hPf⟩ := hf
    have hM : 0 ≤ M := (abs_nonneg (f a)).trans (hfM a ⟨le_rfl, P.lt_endpoints.le⟩)
    rw [dsStepIntegral_eq_with hPf α, dsStepIntegralWith_def]
    let u : ℕ → ℝ := fun k ↦ if hk : k ≤ P.n then P.pts ⟨k, Nat.lt_succ_of_le hk⟩ else b
    have hsum_eq : ∑ i : Fin P.n, |α (P.pts i.succ) - α (P.pts i.castSucc)| =
        (∑ k ∈ Finset.range P.n, edist (α (u (k + 1))) (α (u k))).toReal := by
      rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : i.val ≤ P.n := i.isLt.le; have h2 : i.val + 1 ≤ P.n := i.isLt
      simp only [u, h1, h2, ↓reduceDIte, edist_dist, Real.dist_eq,
        ENNReal.toReal_ofReal (abs_nonneg _)]; rfl
    have hvar_le := hsum_eq.trans_le (ENNReal.toReal_mono hα
      (eVariationOn.sum_le_of_monotoneOn_Iic (u := u)
        (fun i hi j hj hij ↦ by
          simp only [u, Set.mem_Iic.mp hi, Set.mem_Iic.mp hj, ↓reduceDIte]
          exact P.strictMono.monotone (Fin.le_def.mpr hij))
        (fun k hk ↦ by simp only [u, hk, ↓reduceDIte]; exact P.pts_mem_Icc _)))
    calc |∑ i : Fin P.n, P.cellVal f i * classicalAlphaLength α (P.pts i.castSucc) (P.pts i.succ)|
        ≤ ∑ i : Fin P.n,
            |P.cellVal f i * classicalAlphaLength α (P.pts i.castSucc) (P.pts i.succ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin P.n, M * |α (P.pts i.succ) - α (P.pts i.castSucc)| :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, classicalAlphaLength_def]; exact mul_le_mul_of_nonneg_right
              (hfM _ (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo i (P.cellMid_mem_openCell i))))
              (abs_nonneg _)
      _ = M * ∑ i : Fin P.n, |α (P.pts i.succ) - α (P.pts i.castSucc)| := (Finset.mul_sum ..).symm
      _ ≤ M * (eVariationOn α (Set.Icc a b)).toReal := mul_le_mul_of_nonneg_left hvar_le hM
  · rw [dsStepIntegral_of_not_isStepFun hf α, abs_zero]
    rcases le_or_gt a b with hab | hba
    · exact mul_nonneg ((abs_nonneg (f a)).trans (hfM a ⟨le_rfl, hab⟩)) ENNReal.toReal_nonneg
    · simp [Set.Icc_eq_empty hba.not_ge]

end DSStepIntegral

end Papers.arxiv_2405_18341
