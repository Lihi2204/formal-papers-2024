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
# The Ross-Darboux-Stieltjes Integral for Step Functions

This module formalizes the Ross-Darboux-Stieltjes (RDS) integral on step functions on
`[a, b] ⊆ ℝ` with respect to integrators of bounded variation, including partition invariance,
Heaviside and constant evaluations, integrand and integrator linearity, adjacent-interval
additivity, and monotonicity, following Section 3 of David Cruz-Uribe, OFS and Jacob Glidewell,
*The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.rdsStepIntegralWith`,
  `Papers.arxiv_2405_18341.rdsStepIntegral`: partition-dependent and partition-independent RDS
  step-function integrals.
* `Papers.arxiv_2405_18341.rdsStepIntegralWith_eq_of_isStepOnPartition`,
  `Papers.arxiv_2405_18341.rdsStepIntegral_heavisideFun`,
  `Papers.arxiv_2405_18341.rdsStepIntegral_const_eq_mul_sub`,
  `Papers.arxiv_2405_18341.rdsStepIntegral_linear`,
  `Papers.arxiv_2405_18341.rdsStepIntegral_add_adjacent`,
  `Papers.arxiv_2405_18341.rdsStepIntegral_mono`,
  `Papers.arxiv_2405_18341.rdsStepIntegral_linear_integrator`: Section 3 step-integral API.

## Source correspondence

* Section 3, `\label{prop:partinvariant}`: `rdsStepIntegralWith`,
  `rdsStepIntegral`, `rdsStepIntegralWith_eq_of_isStepOnPartition`, `rdsStepIntegral_eq_with`.
* Section 3, `\label{lem:const}`: `isStepFun_heavisideFun_sub`,
  `rdsStepIntegral_heavisideFun`, `rdsStepIntegral_const`, `rdsStepIntegral_const_eq_mul_sub`.
* Section 3,
  `\label{thm:steplinint}`: `rdsStepIntegral_linear`, `rdsStepIntegral_add_adjacent`,
  `rdsStepIntegral_mono`, `rdsStepIntegral_linear_integrator`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

private lemma boundedVariationOn_of_monotoneOn_Icc {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩
    · exact ((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
        (hα (Set.left_mem_Icc.mpr hab) hx hx.1)
    · exact (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans
        ((le_abs_self (α b)).trans (le_max_right _ _))
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)
private lemma boundedVariationOn_const_Icc (a b c : ℝ) :
    BoundedVariationOn (fun _ : ℝ ↦ c) (Set.Icc a b) :=
  boundedVariationOn_of_monotoneOn_Icc monotoneOn_const
private lemma boundedVariationOn_const_mul_Icc {a b : ℝ} (r : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BoundedVariationOn (fun x ↦ r * α x) (Set.Icc a b) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |r|) fun x y ↦ by
    simp [Real.dist_eq, ← mul_sub, abs_mul]).comp_boundedVariationOn hα
private lemma monotoneOn_linear_nonneg {s : Set ℝ} {α β : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hα : MonotoneOn α s) (hβ : MonotoneOn β s) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    MonotoneOn (fun x ↦ r₁ * α x + r₂ * β x) s := fun _ hx _ hy hxy ↦
  add_le_add (mul_le_mul_of_nonneg_left (hα hx hy hxy) hr₁)
    (mul_le_mul_of_nonneg_left (hβ hx hy hxy) hr₂)
private lemma monotoneOn_add_const {s : Set ℝ} {α : ℝ → ℝ} (hα : MonotoneOn α s) (c : ℝ) :
    MonotoneOn (fun x ↦ α x + c) s := fun _ hx _ hy hxy ↦ add_le_add_left (hα hx hy hxy) c
/-- Every step function on `[a, b]` forces `a < b`. -/
theorem IsStepFun.lt_endpoints {a b : ℝ} {f : ℝ → ℝ} (hf : IsStepFun a b f) : a < b := by
  obtain ⟨_, P, _⟩ := hf; exact P.lt_endpoints

/-! ### Section 3: The RDS integral for step functions -/

/-- The Ross-Darboux-Stieltjes integral `(P) ∫_a^b f dα` on partition `P` of `[a, b]`. -/
def rdsStepIntegralWith {a b : ℝ} (P : IntervalPartition a b) (f α : ℝ → ℝ) : ℝ :=
  (∑ i : Fin (P.n + 1), f (P.pts i) * alphaLengthSingleton a b α (P.pts i)) +
    ∑ j : Fin P.n, P.cellVal f j * alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ)
theorem rdsStepIntegralWith_def {a b : ℝ} (P : IntervalPartition a b) (f α : ℝ → ℝ) :
    rdsStepIntegralWith P f α =
      (∑ i : Fin (P.n + 1), f (P.pts i) * alphaLengthSingleton a b α (P.pts i)) +
        ∑ j : Fin P.n, P.cellVal f j * alphaLengthIoo a b α (P.pts j.castSucc) (P.pts j.succ) := rfl
private lemma rdsStepIntegralWith_congr {a b : ℝ} (P : IntervalPartition a b) {f g α β : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc a b)) (hαβ : Set.EqOn α β (Set.Icc a b)) :
    rdsStepIntegralWith P f α = rdsStepIntegralWith P g β := by
  have hab := P.lt_endpoints.le; rw [rdsStepIntegralWith_def, rdsStepIntegralWith_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [hfg (P.pts_mem_Icc i), alphaLengthSingleton_congr hab hαβ]
  · have hm := Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j (P.cellMid_mem_openCell j))
    rw [P.cellVal_apply, P.cellVal_apply, hfg hm, alphaLengthIoo_congr hab hαβ]
@[simp] private lemma rdsStepIntegralWith_integrator_const {a b : ℝ} (P : IntervalPartition a b)
    (f : ℝ → ℝ) (r : ℝ) : rdsStepIntegralWith P f (fun _ ↦ r) = 0 := by
  simp [rdsStepIntegralWith_def]
private lemma rdsStepIntegralWith_linear_integrator {a b : ℝ} (P : IntervalPartition a b)
    (f : ℝ → ℝ) {α β : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    (hβ : BoundedVariationOn β (Set.Icc a b)) (r₁ r₂ : ℝ) :
    rdsStepIntegralWith P f (fun x ↦ r₁ * α x + r₂ * β x) =
      r₁ * rdsStepIntegralWith P f α + r₂ * rdsStepIntegralWith P f β := by
  have hab := P.lt_endpoints.le
  have hr₁α := boundedVariationOn_const_mul_Icc r₁ hα
  have hr₂β := boundedVariationOn_const_mul_Icc r₂ hβ
  have hfun : (fun x ↦ r₁ * α x + r₂ * β x) = (fun x ↦ r₁ * α x) + (fun x ↦ r₂ * β x) := rfl
  rw [hfun, rdsStepIntegralWith_def, rdsStepIntegralWith_def, rdsStepIntegralWith_def,
    mul_add, mul_add, add_add_add_comm]
  simp only [alphaLengthSingleton_add hab hr₁α hr₂β, alphaLengthSingleton_const_mul hab r₁ hα,
    alphaLengthSingleton_const_mul hab r₂ hβ, alphaLengthIoo_add hab hr₁α hr₂β,
    alphaLengthIoo_const_mul hab r₁ hα, alphaLengthIoo_const_mul hab r₂ hβ,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)
private lemma rdsStepIntegralWith_insertPt {a b : ℝ} {R : IntervalPartition a b} {y : ℝ}
    (hy : y ∈ Set.Ioo a b) (hyR : y ∉ R.pointSet) {f : ℝ → ℝ} (hR : IsStepOnPartition R f)
    (α : ℝ → ℝ) : rdsStepIntegralWith (R.insertPt y (Set.Ioo_subset_Icc_self hy)) f α =
      rdsStepIntegralWith R f α := by
  have hyIcc := Set.Ioo_subset_Icc_self hy
  obtain ⟨ℓ, hyℓ, -⟩ := R.existsUnique_mem_openCell_of_notMem_pointSet hyIcc hyR
  let Q := R.insertPt y hyIcc
  have hpts := R.sum_insertPt_pts hyIcc hyR (fun x ↦ f x * alphaLengthSingleton a b α x)
  let Φ : ℝ → ℝ → ℝ := fun c d ↦ f ((c + d) / 2) * alphaLengthIoo a b α c d
  have hcell_eq : ∀ (S : IntervalPartition a b) (j : Fin S.n),
      S.cellVal f j * alphaLengthIoo a b α (S.pts j.castSucc) (S.pts j.succ) =
        Φ (S.pts j.castSucc) (S.pts j.succ) := fun S j ↦ by rw [S.cellVal_apply, S.cellMid_def]
  have hcells := R.sum_insertPt_openCell hyℓ Φ
  have hmid₁ : (R.pts ℓ.castSucc + y) / 2 ∈ R.openCell ℓ := by
    rw [R.mem_openCell] at hyℓ ⊢; constructor <;> linarith
  have hmid₂ : (y + R.pts ℓ.succ) / 2 ∈ R.openCell ℓ := by
    rw [R.mem_openCell] at hyℓ ⊢; constructor <;> linarith
  have hΦ₁ : Φ (R.pts ℓ.castSucc) y = R.cellVal f ℓ * alphaLengthIoo a b α (R.pts ℓ.castSucc) y :=
    by dsimp only [Φ]; rw [hR ℓ _ hmid₁]
  have hΦ₂ : Φ y (R.pts ℓ.succ) = R.cellVal f ℓ * alphaLengthIoo a b α y (R.pts ℓ.succ) := by
    dsimp only [Φ]; rw [hR ℓ _ hmid₂]
  rw [← hcell_eq R ℓ, hΦ₁, hΦ₂] at hcells
  change rdsStepIntegralWith Q f α = rdsStepIntegralWith R f α
  rw [rdsStepIntegralWith_def, rdsStepIntegralWith_def, hpts, hR ℓ y hyℓ,
    Finset.sum_congr rfl fun j _ ↦ hcell_eq Q j, Finset.sum_congr rfl fun i _ ↦ hcell_eq R i]
  linarith [congrArg (R.cellVal f ℓ * ·)
    (alphaLengthIoo_split a b α (R.pts ℓ.castSucc) y (R.pts ℓ.succ))]
private lemma rdsStepIntegralWith_eq_aux {a b : ℝ} {P Q : IntervalPartition a b} {f : ℝ → ℝ}
    (α : ℝ → ℝ) (hP : IsStepOnPartition P f) (hQ : IsStepOnPartition Q f) :
    rdsStepIntegralWith P f α = rdsStepIntegralWith Q f α := by
  have href : ∀ {R S : IntervalPartition a b}, S.IsRefinement R → IsStepOnPartition R f →
      rdsStepIntegralWith S f α = rdsStepIntegralWith R f α := fun hSR hRf ↦
    hSR.induction_insert (motive := fun T ↦ rdsStepIntegralWith T f α = rdsStepIntegralWith _ f α)
      rfl fun T y hy hTR _ _ hyT ih ↦
        (rdsStepIntegralWith_insertPt hy hyT (hRf.mono_refinement hTR) α).trans ih
  have hcomm := P.isCommonRefinement_commonRefinement Q
  exact (href hcomm.1 hP).symm.trans (href hcomm.2 hQ)
/-- Partition invariance of the RDS step-function integral when `α ∈ BV[a, b]`. -/
theorem rdsStepIntegralWith_eq_of_isStepOnPartition {a b : ℝ} {P Q : IntervalPartition a b}
    {f α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    (hP : IsStepOnPartition P f) (hQ : IsStepOnPartition Q f) :
    rdsStepIntegralWith P f α = rdsStepIntegralWith Q f α := by
  have hj : Set.EqOn α (fun x ↦ 1 * (1 * posVariationFun a b α x + (-1) * negVariationFun a b α x) +
      1 * α a) (Set.Icc a b) := fun x _ ↦ by linarith [jordan_decomposition_eq a b α x]
  have hpos := boundedVariationOn_posVariationFun hα
  have hneg := boundedVariationOn_negVariationFun hα
  have hpn : BoundedVariationOn
      (fun x ↦ 1 * posVariationFun a b α x + (-1) * negVariationFun a b α x) (Set.Icc a b) :=
    (boundedVariationOn_const_mul_Icc 1 hpos).add (boundedVariationOn_const_mul_Icc (-1) hneg)
  have hc := boundedVariationOn_const_Icc a b (α a)
  rw [rdsStepIntegralWith_congr P (Set.eqOn_refl f _) hj,
    rdsStepIntegralWith_congr Q (Set.eqOn_refl f _) hj,
    rdsStepIntegralWith_linear_integrator P f hpn hc 1 1,
    rdsStepIntegralWith_linear_integrator Q f hpn hc 1 1,
    rdsStepIntegralWith_linear_integrator P f hpos hneg 1 (-1),
    rdsStepIntegralWith_linear_integrator Q f hpos hneg 1 (-1),
    rdsStepIntegralWith_integrator_const, rdsStepIntegralWith_integrator_const,
    rdsStepIntegralWith_eq_aux _ hP hQ, rdsStepIntegralWith_eq_aux _ hP hQ]

/-- The partition-independent RDS integral `(S) ∫_a^b f dα` of a step function `f` on `[a, b]`. -/
def rdsStepIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ P : IntervalPartition a b, IsStepOnPartition P f then
    rdsStepIntegralWith h.choose f α else 0
theorem rdsStepIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    rdsStepIntegral a b f α =
      dite (h := Classical.propDecidable _) (∃ P : IntervalPartition a b, IsStepOnPartition P f)
        (fun h ↦ rdsStepIntegralWith h.choose f α) (fun _ ↦ 0) := rfl
/-- Evaluation of `rdsStepIntegral` against any partition `P` for `f` when `α ∈ BV[a, b]`. -/
theorem rdsStepIntegral_eq_with {a b : ℝ} {P : IntervalPartition a b} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hf : IsStepOnPartition P f) :
    rdsStepIntegral a b f α = rdsStepIntegralWith P f α := by
  classical rw [rdsStepIntegral_def]; split_ifs with hex
  · exact rdsStepIntegralWith_eq_of_isStepOnPartition hα hex.choose_spec hf
  · exact (hex ⟨P, hf⟩).elim
/-- Congruence of `rdsStepIntegral` for integrands and integrators agreeing on `[a, b]`. -/
theorem rdsStepIntegral_congr {a b : ℝ} {f g α β : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc a b)) (hαβ : Set.EqOn α β (Set.Icc a b)) :
    rdsStepIntegral a b f α = rdsStepIntegral a b g β := by
  classical rw [rdsStepIntegral_def, rdsStepIntegral_def]; split_ifs with hf hg hg
  · exact (rdsStepIntegralWith_congr hf.choose hfg hαβ).trans
      (rdsStepIntegralWith_eq_aux β (hf.choose_spec.congr hfg) hg.choose_spec)
  · obtain ⟨P, hP⟩ := hf; exact (hg ⟨P, hP.congr hfg⟩).elim
  · obtain ⟨P, hP⟩ := hg; exact (hf ⟨P, hP.congr hfg.symm⟩).elim
  · rfl
@[simp] theorem rdsStepIntegral_integrator_const (a b : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    rdsStepIntegral a b f (fun _ ↦ r) = 0 := by
  classical rw [rdsStepIntegral_def]; split_ifs <;> simp
@[simp] theorem rdsStepIntegral_zero (a b : ℝ) (α : ℝ → ℝ) : rdsStepIntegral a b 0 α = 0 := by
  classical rw [rdsStepIntegral_def]; split_ifs with h
  · rw [rdsStepIntegralWith_eq_aux α h.choose_spec (isStepOnPartition_const h.choose 0),
      rdsStepIntegralWith_def]; simp
  · rfl
/-- The RDS step-function integral of `fun _ ↦ 0` is `0`. -/
theorem rdsStepIntegral_const_zero (a b : ℝ) (α : ℝ → ℝ) :
    rdsStepIntegral a b (fun _ ↦ 0) α = 0 := rdsStepIntegral_zero a b α

/-- Any shifted Heaviside function `x ↦ heavisideFun c (x - x₀)` is a step function on `[a, b]`. -/
theorem isStepFun_heavisideFun_sub {a b : ℝ} (hab : a < b) (c x₀ : ℝ) :
    IsStepFun a b (fun x ↦ heavisideFun c (x - x₀)) := by
  rw [isStepFun_iff_exists_partition]
  by_cases hx₀ : x₀ ∈ Set.Ioo a b
  · have hx₀_cell : x₀ ∈ (IntervalPartition.trivial hab).openCell ⟨0, Nat.one_pos⟩ := by
      rw [(IntervalPartition.trivial hab).mem_openCell]
      have h0 : (IntervalPartition.trivial hab).pts (Fin.castSucc ⟨0, Nat.one_pos⟩) = a :=
        (IntervalPartition.trivial hab).pts_zero
      have h1 : (IntervalPartition.trivial hab).pts (Fin.succ ⟨0, Nat.one_pos⟩) = b :=
        IntervalPartition.trivial_pts_one hab
      rwa [h0, h1]
    let Q := (IntervalPartition.trivial hab).insertPt x₀
      (Set.Ioo_subset_Icc_self ((IntervalPartition.trivial hab).openCell_subset_Ioo _ hx₀_cell))
    refine ⟨Q, isStepOnPartition_iff_exists_const.mpr fun j ↦ ?_⟩
    rcases (IntervalPartition.trivial hab).openCell_insertPt_cases hx₀_cell j with
      hl | hr | ⟨i, hi, _⟩
    · exact ⟨0, fun x hx ↦ heavisideFun_of_neg (sub_neg.mpr (hl ▸ hx).2)⟩
    · exact ⟨1, fun x hx ↦ heavisideFun_of_pos (sub_pos.mpr (hr ▸ hx).1)⟩
    · refine (hi (Fin.ext ?_)).elim
      have hlt := i.isLt; simp only [IntervalPartition.trivial_n] at hlt; dsimp only; omega
  · refine ⟨IntervalPartition.trivial hab, isStepOnPartition_iff_exists_const.mpr fun j ↦ ?_⟩
    rcases le_or_gt x₀ a with hle | hgt
    · exact ⟨1, fun x hx ↦ heavisideFun_of_pos (sub_pos.mpr
        (hle.trans_lt ((IntervalPartition.trivial hab).openCell_subset_Ioo j hx).1))⟩
    · have hbx₀ : b ≤ x₀ := not_lt.mp fun hlt ↦ hx₀ ⟨hgt, hlt⟩
      exact ⟨0, fun x hx ↦ heavisideFun_of_neg (sub_neg.mpr
        (((IntervalPartition.trivial hab).openCell_subset_Ioo j hx).2.trans_le hbx₀))⟩
/-- `heavisideFun c` is a step function on `[a, b]` whenever `a < b`. -/
theorem isStepFun_heavisideFun {a b : ℝ} (hab : a < b) (c : ℝ) :
    IsStepFun a b (heavisideFun c) := by simpa using isStepFun_heavisideFun_sub hab c 0
/-- Integrating a step function `f` on `[a, b]` against `x ↦ heavisideFun c (x - x₀)` with
`x₀ ∈ (a, b)` evaluates `f` at `x₀`. -/
theorem rdsStepIntegral_heavisideFun_sub_of_mem_Ioo {a b c x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IsStepFun a b f) (hx₀ : x₀ ∈ Set.Ioo a b) :
    rdsStepIntegral a b f (fun x ↦ heavisideFun c (x - x₀)) = f x₀ := by
  obtain ⟨_, P, hPf⟩ := hf; let Q := P.insertPt x₀ (Set.Ioo_subset_Icc_self hx₀)
  have hQf : IsStepOnPartition Q f := hPf.mono_refinement (P.isRefinement_insertPt x₀ _)
  have hx₀Q : x₀ ∈ Q.pointSet := by simp [Q]
  obtain ⟨k, hk⟩ := IntervalPartition.mem_pointSet.mp hx₀Q
  let η : ℝ → ℝ := fun x ↦ heavisideFun c (x - x₀)
  have hη : BoundedVariationOn η (Set.Icc a b) := boundedVariationOn_heavisideFun_sub c x₀ a b
  rw [rdsStepIntegral_eq_with hη hQf, rdsStepIntegralWith_def]
  have hcells : (∑ j : Fin Q.n,
      Q.cellVal f j * alphaLengthIoo a b η (Q.pts j.castSucc) (Q.pts j.succ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot := Q.notMem_openCell_of_mem_pointSet hx₀Q j
    have hc_mem := Q.pts_mem_Icc j.castSucc; have hd_mem := Q.pts_mem_Icc j.succ
    suffices alphaLengthIoo a b η (Q.pts j.castSucc) (Q.pts j.succ) = 0 by rw [this, mul_zero]
    rw [alphaLengthIoo_def]
    rcases lt_or_ge x₀ (Q.pts j.succ) with hxd | hdx
    · have hl : leftLimIcc a b η (Q.pts j.succ) = 1 :=
        (leftLimIcc_heavisideFun_sub_of_ne hd_mem hxd.ne').trans
          (heavisideFun_of_pos (sub_pos.mpr hxd))
      have hr : rightLimIcc a b η (Q.pts j.castSucc) = 1 := by
        rcases (not_lt.mp fun hcx ↦ hnot ⟨hcx, hxd⟩).lt_or_eq with hlt' | heq
        · exact (rightLimIcc_heavisideFun_sub_of_ne hc_mem hlt'.ne').trans
            (heavisideFun_of_pos (sub_pos.mpr hlt'))
        · exact heq ▸ rightLimIcc_heavisideFun_sub_self_of_mem_Ico ⟨hx₀.1.le, hx₀.2⟩
      rw [hl, hr, sub_self]
    · have hcx := (Q.pts_castSucc_lt_succ j).trans_le hdx
      have hr : rightLimIcc a b η (Q.pts j.castSucc) = 0 :=
        (rightLimIcc_heavisideFun_sub_of_ne hc_mem hcx.ne).trans
          (heavisideFun_of_neg (sub_neg.mpr hcx))
      have hl : leftLimIcc a b η (Q.pts j.succ) = 0 := by
        rcases hdx.lt_or_eq with hlt' | heq
        · exact (leftLimIcc_heavisideFun_sub_of_ne hd_mem hlt'.ne).trans
            (heavisideFun_of_neg (sub_neg.mpr hlt'))
        · exact heq.symm ▸ leftLimIcc_heavisideFun_sub_self_of_mem_Ioc ⟨hx₀.1, hx₀.2.le⟩
      rw [hl, hr, sub_self]
  have hrest : ∑ i ∈ Finset.univ.erase k, f (Q.pts i) * alphaLengthSingleton a b η (Q.pts i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hne : Q.pts i ≠ x₀ := hk ▸ Q.strictMono.injective.ne (Finset.mem_erase.mp hi).1
      rw [alphaLengthSingleton_eq_zero_of_continuousWithinAt hη (Q.pts_mem_Icc i)
        (continuousAt_heavisideFun_sub_of_ne hne).continuousWithinAt, mul_zero]
  rw [hcells, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hrest, add_zero, hk,
    alphaLengthSingleton_def, rightLimIcc_heavisideFun_sub_self_of_mem_Ioo hx₀,
    leftLimIcc_heavisideFun_sub_self_of_mem_Ioo hx₀, sub_zero, mul_one]
/-- On `[-1, 1]`, the RDS step-function integral of `H_{c₁}` with respect to `H_{c₂}` equals `c₁`.
-/
theorem rdsStepIntegral_heavisideFun (c₁ c₂ : ℝ) :
    rdsStepIntegral (-1) 1 (heavisideFun c₁) (heavisideFun c₂) = c₁ := by
  have hsub : (fun x ↦ heavisideFun c₂ (x - 0)) = heavisideFun c₂ := by ext x; simp
  rw [← hsub, rdsStepIntegral_heavisideFun_sub_of_mem_Ioo
    (isStepFun_heavisideFun (by norm_num) c₁) ⟨by norm_num, by norm_num⟩, heavisideFun_zero]

/-- The RDS step-function integral of constant `c` on `[a, b]` (`a < b`) equals `c * μ_α([a, b])`.
-/
theorem rdsStepIntegral_const {a b : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (c : ℝ) :
    rdsStepIntegral a b (fun _ ↦ c) α = c * alphaLengthIcc a b α a b := by
  let P := IntervalPartition.trivial hab
  rw [rdsStepIntegral_eq_with hα (isStepOnPartition_const P c), rdsStepIntegralWith_def]
  have himg : ∑ x ∈ P.pointSet, c * alphaLengthSingleton a b α x =
      ∑ i : Fin (P.n + 1), c * alphaLengthSingleton a b α (P.pts i) :=
    Finset.sum_image fun _ _ _ _ h ↦ P.strictMono.injective h
  let j₀ : Fin P.n := ⟨0, P.hn⟩
  have huniv : (Finset.univ : Finset (Fin P.n)) = {j₀} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by
      have hlt := j.isLt; simp only [P, IntervalPartition.trivial_n] at hlt; dsimp only [j₀]; omega)
  have h0 : P.pts j₀.castSucc = a := (congrArg P.pts (Fin.ext rfl)).trans P.pts_zero
  have h1 : P.pts j₀.succ = b := (congrArg P.pts (Fin.ext (by simp [j₀, P]))).trans P.pts_last
  rw [← himg, IntervalPartition.pointSet_trivial hab, Finset.sum_pair hab.ne,
    huniv, Finset.sum_singleton, P.cellVal_apply, h0, h1, ← alphaLengthIcc_decomp a b α a b]; ring
/-- On `[a, b]` (`a < b`) with `α ∈ BV[a, b]`, the RDS step integral of `c` is `c * (α b - α a)`. -/
theorem rdsStepIntegral_const_eq_mul_sub {a b : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (c : ℝ) :
    rdsStepIntegral a b (fun _ ↦ c) α = c * (α b - α a) := by
  rw [rdsStepIntegral_const hab hα c, alphaLengthIcc_endpoints hab.le α]
/-- Linearity of the RDS step-function integral in the integrand. -/
theorem rdsStepIntegral_linear {a b : ℝ} {f g α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hf : IsStepFun a b f) (hg : IsStepFun a b g)
    (r₁ r₂ : ℝ) : rdsStepIntegral a b (fun x ↦ r₁ * f x + r₂ * g x) α =
      r₁ * rdsStepIntegral a b f α + r₂ * rdsStepIntegral a b g α := by
  obtain ⟨P, hPf, hPg⟩ := hf.exists_common_partition hg
  have hlin : IsStepOnPartition P (fun x ↦ r₁ * f x + r₂ * g x) :=
    (hPf.const_mul r₁).add (hPg.const_mul r₂)
  rw [rdsStepIntegral_eq_with hα hlin, rdsStepIntegral_eq_with hα hPf,
    rdsStepIntegral_eq_with hα hPg, rdsStepIntegralWith_def, rdsStepIntegralWith_def,
    rdsStepIntegralWith_def, mul_add, mul_add, add_add_add_comm]
  simp only [P.cellVal_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Additivity of `rdsStepIntegral` in the integrand. -/
theorem rdsStepIntegral_add {a b : ℝ} {f g α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    (hf : IsStepFun a b f) (hg : IsStepFun a b g) :
    rdsStepIntegral a b (f + g) α = rdsStepIntegral a b f α + rdsStepIntegral a b g α := by
  have hfg : f + g = fun x ↦ 1 * f x + 1 * g x := by ext x; simp
  rw [hfg, rdsStepIntegral_linear hα hf hg 1 1]; ring
/-- Subtraction linearity of `rdsStepIntegral` in the integrand. -/
theorem rdsStepIntegral_sub {a b : ℝ} {f g α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    (hf : IsStepFun a b f) (hg : IsStepFun a b g) :
    rdsStepIntegral a b (f - g) α = rdsStepIntegral a b f α - rdsStepIntegral a b g α := by
  have hfg : f - g = fun x ↦ 1 * f x + (-1) * g x := by ext x; simp [sub_eq_add_neg]
  rw [hfg, rdsStepIntegral_linear hα hf hg 1 (-1)]; ring
/-- Scalar multiplication linearity of `rdsStepIntegral` in the integrand. -/
theorem rdsStepIntegral_const_mul {a b : ℝ} {f α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    (hf : IsStepFun a b f) (r : ℝ) :
    rdsStepIntegral a b (fun x ↦ r * f x) α = r * rdsStepIntegral a b f α := by
  simpa using rdsStepIntegral_linear hα hf hf r 0
/-- Negation linearity of `rdsStepIntegral` in the integrand. -/
theorem rdsStepIntegral_neg {a b : ℝ} {f α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    (hf : IsStepFun a b f) : rdsStepIntegral a b (-f) α = -rdsStepIntegral a b f α := by
  have hfneg : -f = fun x ↦ (-1) * f x := by ext x; simp
  rw [hfneg, rdsStepIntegral_const_mul hα hf (-1)]; ring

/-- Interval additivity of the RDS step-function integral across any interior point `m ∈ (a, b)`. -/
theorem rdsStepIntegral_add_adjacent {a b m : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hf : IsStepFun a b f) (hm : m ∈ Set.Ioo a b) :
    rdsStepIntegral a m f α + rdsStepIntegral m b f α = rdsStepIntegral a b f α := by
  have hmIcc := Set.Ioo_subset_Icc_self hm; obtain ⟨_, P₀, hP₀⟩ := hf
  let P := P₀.insertPt m hmIcc; have hmP : m ∈ P.pointSet := by simp [P]
  have hP : IsStepOnPartition P f := hP₀.mono_refinement (P₀.isRefinement_insertPt m hmIcc)
  let P₁ := P.restrictLeft hm hmP; let P₂ := P.restrictRight hm hmP
  have happ : P₁.append P₂ = P := P.append_restrictLeft_restrictRight hm hmP
  rw [rdsStepIntegral_eq_with (hα.mono (Set.Icc_subset_Icc_right hm.2.le)) (hP.restrictLeft hm hmP),
    rdsStepIntegral_eq_with (hα.mono (Set.Icc_subset_Icc_left hm.1.le)) (hP.restrictRight hm hmP),
    rdsStepIntegral_eq_with hα (happ ▸ hP),
    rdsStepIntegralWith_def, rdsStepIntegralWith_def, rdsStepIntegralWith_def]
  let Φ : ℝ → ℝ → ℝ := fun c d ↦ f ((c + d) / 2) * alphaLengthIoo a b α c d
  have hcell₁ : (∑ i : Fin P₁.n,
      P₁.cellVal f i * alphaLengthIoo a m α (P₁.pts i.castSucc) (P₁.pts i.succ)) =
      ∑ i : Fin P₁.n, Φ (P₁.pts i.castSucc) (P₁.pts i.succ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hc : P₁.pts i.castSucc ∈ Set.Ico a m := ⟨(P₁.pts_mem_Icc i.castSucc).1,
        (P₁.pts_castSucc_lt_succ i).trans_le (P₁.pts_mem_Icc i.succ).2⟩
      rw [P₁.cellVal_apply, P₁.cellMid_def, alphaLengthIoo_def,
        leftLimIcc_subinterval_left hmIcc (P₁.pts_mem_Icc i.succ) α,
        rightLimIcc_subinterval_left_of_lt hmIcc hc α, ← alphaLengthIoo_def]
  have hcell₂ : (∑ j : Fin P₂.n,
      P₂.cellVal f j * alphaLengthIoo m b α (P₂.pts j.castSucc) (P₂.pts j.succ)) =
      ∑ j : Fin P₂.n, Φ (P₂.pts j.castSucc) (P₂.pts j.succ) :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hd : P₂.pts j.succ ∈ Set.Ioc m b :=
        ⟨(P₂.pts_mem_Icc j.castSucc).1.trans_lt (P₂.pts_castSucc_lt_succ j),
          (P₂.pts_mem_Icc j.succ).2⟩
      rw [P₂.cellVal_apply, P₂.cellMid_def, alphaLengthIoo_def,
        leftLimIcc_subinterval_right_of_gt hmIcc hd α,
        rightLimIcc_subinterval_right hmIcc (P₂.pts_mem_Icc j.castSucc) α, ← alphaLengthIoo_def]
  have hcell₁₂ := (Finset.sum_congr rfl fun k : Fin (P₁.append P₂).n ↦ fun _ ↦ show
    (P₁.append P₂).cellVal f k * alphaLengthIoo a b α ((P₁.append P₂).pts k.castSucc)
      ((P₁.append P₂).pts k.succ) =
      Φ ((P₁.append P₂).pts k.castSucc) ((P₁.append P₂).pts k.succ) by
        rw [(P₁.append P₂).cellVal_apply, (P₁.append P₂).cellMid_def]).trans
    (IntervalPartition.sum_append_openCell P₁ P₂ Φ)
  let F : ℝ → ℝ := fun x ↦ f x * alphaLengthSingleton a b α x
  have hpts_app := IntervalPartition.sum_append_pts P₁ P₂ F
  have hpts₁ : (∑ i : Fin (P₁.n + 1), f (P₁.pts i) * alphaLengthSingleton a m α (P₁.pts i)) =
      (∑ i ∈ Finset.univ.erase (Fin.last P₁.n), F (P₁.pts i)) +
        f m * (α m - leftLimIcc a b α m) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last P₁.n)), add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) ?_
    · have hlt_m :=
        (P₁.strictMono ((Fin.le_last i).lt_of_ne (Finset.mem_erase.mp hi).1)).trans_eq P₁.pts_last
      rw [alphaLengthSingleton_def,
        rightLimIcc_subinterval_left_of_lt hmIcc ⟨(P₁.pts_mem_Icc i).1, hlt_m⟩ α,
        leftLimIcc_subinterval_left hmIcc (P₁.pts_mem_Icc i) α, ← alphaLengthSingleton_def]
    · rw [P₁.pts_last, alphaLengthSingleton_def, rightLimIcc_right hm.1.le α,
        leftLimIcc_subinterval_left hmIcc ⟨hm.1.le, le_rfl⟩ α]
  have hpts₂ : (∑ j : Fin (P₂.n + 1), f (P₂.pts j) * alphaLengthSingleton m b α (P₂.pts j)) =
      (∑ j ∈ Finset.univ.erase (0 : Fin (P₂.n + 1)), F (P₂.pts j)) +
        f m * (rightLimIcc a b α m - α m) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (P₂.n + 1))), add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) ?_
    · have hgt_m := P₂.pts_zero.symm.trans_lt
        (P₂.strictMono ((Fin.zero_le j).lt_of_ne (Finset.mem_erase.mp hj).1.symm))
      rw [alphaLengthSingleton_def, rightLimIcc_subinterval_right hmIcc (P₂.pts_mem_Icc j) α,
        leftLimIcc_subinterval_right_of_gt hmIcc ⟨hgt_m, (P₂.pts_mem_Icc j).2⟩ α,
        ← alphaLengthSingleton_def]
    · rw [P₂.pts_zero, alphaLengthSingleton_def, leftLimIcc_left hm.2.le α,
        rightLimIcc_subinterval_right hmIcc ⟨le_rfl, hm.2.le⟩ α]
  have herase₁ := Finset.add_sum_erase Finset.univ (fun i : Fin (P₁.n + 1) ↦ F (P₁.pts i))
    (Finset.mem_univ (Fin.last P₁.n))
  have herase₂ := Finset.add_sum_erase Finset.univ (fun j : Fin (P₂.n + 1) ↦ F (P₂.pts j))
    (Finset.mem_univ (0 : Fin (P₂.n + 1)))
  rw [P₁.pts_last] at herase₁; rw [P₂.pts_zero] at herase₂
  have hFm : F m = f m * (α m - leftLimIcc a b α m) + f m * (rightLimIcc a b α m - α m) := by
    dsimp only [F]; rw [alphaLengthSingleton_def]; ring
  rw [hcell₁, hcell₂, hcell₁₂, hpts₁, hpts₂]; linarith

/-- Monotonicity of the RDS step-function integral when `α` is monotone on `[a, b]`. -/
theorem rdsStepIntegral_mono {a b : ℝ} {f g α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : IsStepFun a b f) (hg : IsStepFun a b g) (hfg : ∀ x ∈ Set.Icc a b, g x ≤ f x) :
    rdsStepIntegral a b g α ≤ rdsStepIntegral a b f α := by
  obtain ⟨P, hPf, hPg⟩ := hf.exists_common_partition hg
  have hbv := boundedVariationOn_of_monotoneOn_Icc hα
  rw [rdsStepIntegral_eq_with hbv hPg, rdsStepIntegral_eq_with hbv hPf,
    rdsStepIntegralWith_def, rdsStepIntegralWith_def]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
  · exact mul_le_mul_of_nonneg_right (hfg _ (P.pts_mem_Icc i))
      (alphaLengthSingleton_nonneg P.lt_endpoints.le hα _)
  · exact mul_le_mul_of_nonneg_right
      (hfg _ (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo j (P.cellMid_mem_openCell j))))
      (alphaLengthIoo_nonneg hα (P.pts_mem_Icc _) (P.pts_mem_Icc _) (P.pts_castSucc_lt_succ j))
/-- Nonnegativity of `rdsStepIntegral` for nonnegative step functions and monotone integrators. -/
theorem rdsStepIntegral_nonneg {a b : ℝ} {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    (hf : IsStepFun a b f) (hf0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x) : 0 ≤ rdsStepIntegral a b f α := by
  have h0 : IsStepFun a b 0 := isStepFun_const hf.lt_endpoints 0
  simpa using rdsStepIntegral_mono hα hf h0 hf0
/-- Linearity of the RDS step-function integral in the integrator on `BV[a, b]`. -/
theorem rdsStepIntegral_linear_integrator {a b : ℝ} {f α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (hf : IsStepFun a b f) (r₁ r₂ : ℝ) : rdsStepIntegral a b f (fun x ↦ r₁ * α x + r₂ * β x) =
      r₁ * rdsStepIntegral a b f α + r₂ * rdsStepIntegral a b f β := by
  obtain ⟨_, P, hPf⟩ := hf
  have hγ : BoundedVariationOn (fun x ↦ r₁ * α x + r₂ * β x) (Set.Icc a b) :=
    (boundedVariationOn_const_mul_Icc r₁ hα).add (boundedVariationOn_const_mul_Icc r₂ hβ)
  rw [rdsStepIntegral_eq_with hγ hPf, rdsStepIntegral_eq_with hα hPf,
    rdsStepIntegral_eq_with hβ hPf]
  exact rdsStepIntegralWith_linear_integrator P f hα hβ r₁ r₂
/-- Additivity of `rdsStepIntegral` in the integrator. -/
theorem rdsStepIntegral_integrator_add {a b : ℝ} {f α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (hf : IsStepFun a b f) :
    rdsStepIntegral a b f (α + β) = rdsStepIntegral a b f α + rdsStepIntegral a b f β := by
  have hαβ : α + β = fun x ↦ 1 * α x + 1 * β x := by ext x; simp
  rw [hαβ, rdsStepIntegral_linear_integrator hα hβ hf 1 1]; ring
/-- Subtraction linearity of `rdsStepIntegral` in the integrator. -/
theorem rdsStepIntegral_integrator_sub {a b : ℝ} {f α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b))
    (hf : IsStepFun a b f) :
    rdsStepIntegral a b f (α - β) = rdsStepIntegral a b f α - rdsStepIntegral a b f β := by
  have hαβ : α - β = fun x ↦ 1 * α x + (-1) * β x := by ext x; simp [sub_eq_add_neg]
  rw [hαβ, rdsStepIntegral_linear_integrator hα hβ hf 1 (-1)]; ring
/-- Scalar multiplication linearity of `rdsStepIntegral` in the integrator. -/
theorem rdsStepIntegral_integrator_const_mul {a b : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hf : IsStepFun a b f) (r : ℝ) :
    rdsStepIntegral a b f (fun x ↦ r * α x) = r * rdsStepIntegral a b f α := by
  simpa using rdsStepIntegral_linear_integrator hα hα hf r 0
/-- Negation linearity of `rdsStepIntegral` in the integrator. -/
theorem rdsStepIntegral_integrator_neg {a b : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hf : IsStepFun a b f) :
    rdsStepIntegral a b f (-α) = -rdsStepIntegral a b f α := by
  have hneg : -α = fun x ↦ (-1) * α x := by ext x; simp
  rw [hneg, rdsStepIntegral_integrator_const_mul hα hf (-1)]; ring


end Papers.arxiv_2405_18341
