module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01733.Prerequisite

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Section 4.F (Part 2): Renorming Bridge and Example 4.14 (`ZOO-fin.tex:678, 721–750`)

This module completes Section 4.F:
1. `OneUncondRenorm` and `exists_prereqFamily_isComplementedSubspaceIso`: every Banach space `Z`
   with an $\mathbb{N}$-indexed unconditional Schauder basis embeds complementably into
   $X_{\mathcal{F}}$ for some $\mathcal{F} \in \mathrm{FHC}$ (`ZOO-fin.tex:678`).
2. **Example 4.14 (`\label{exa-l2}`, `ZOO-fin.tex:721–750`)**: $X_{\mathcal{F}(\ell_2)}$ contains
   a complemented copy of $\ell_2$ (hence is not $\ell_1$-saturated), fails $(U_S)$, and satisfies
   $(\neg c_0)$ (hence does not contain $c_0$).

## Main declarations

- `Papers.arxiv_2404_01733.OneUncondRenorm`,
  `Papers.arxiv_2404_01733.exists_prereqFamily_isComplementedSubspaceIso`
- `Papers.arxiv_2404_01733.l2PrereqFamily`,
  `Papers.arxiv_2404_01733.isComplementedSubspaceIso_lp_two_l2PrereqFamily`,
  `Papers.arxiv_2404_01733.not_isSaturatedBy_lp_one_l2PrereqFamily`,
  `Papers.arxiv_2404_01733.not_hasUniformSchur_l2PrereqFamily`,
  `Papers.arxiv_2404_01733.hasNoC0Property_l2PrereqFamily`,
  `Papers.arxiv_2404_01733.not_containsCopy_zeroAtInfty_l2PrereqFamily`

## Source correspondence

- `ZOO-fin.tex`, lines 678, 721–750 (`arXiv:2404.01733`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 4. $1$-Unconditional Renorming Bridge for Arbitrary Unconditional Bases -/

section RenormBridge

/-- Type synonym of a Banach space `Z` equipped with the $1$-unconditional multiplier norm
$\|z\|' = \sup_{\|a\|_\infty \le 1} \|M_a z\|_Z$ for `u : UnconditionalSchauderBasis ℕ ℝ Z`
(`ZOO-fin.tex:678`). -/
structure OneUncondRenorm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (u : UnconditionalSchauderBasis ℕ ℝ Z) where
  /-- Underlying vector in `Z`. -/
  val : Z

section OneUncondRenormInstances

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable (u : UnconditionalSchauderBasis ℕ ℝ Z)

@[ext]
theorem OneUncondRenorm.ext {x y : OneUncondRenorm u} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instZeroOneUncondRenorm : Zero (OneUncondRenorm u) := ⟨⟨0⟩⟩
instance instAddOneUncondRenorm : Add (OneUncondRenorm u) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNegOneUncondRenorm : Neg (OneUncondRenorm u) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSubOneUncondRenorm : Sub (OneUncondRenorm u) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNatOneUncondRenorm : SMul ℕ (OneUncondRenorm u) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulIntOneUncondRenorm : SMul ℤ (OneUncondRenorm u) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulRealOneUncondRenorm : SMul ℝ (OneUncondRenorm u) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

@[simp] theorem OneUncondRenorm.zero_val : (0 : OneUncondRenorm u).val = 0 := by rfl
@[simp] theorem OneUncondRenorm.add_val (x y : OneUncondRenorm u) :
    (x + y).val = x.val + y.val := by rfl
@[simp] theorem OneUncondRenorm.neg_val (x : OneUncondRenorm u) : (-x).val = -x.val := by rfl
@[simp] theorem OneUncondRenorm.sub_val (x y : OneUncondRenorm u) :
    (x - y).val = x.val - y.val := by rfl
@[simp] theorem OneUncondRenorm.smul_val (c : ℝ) (x : OneUncondRenorm u) :
    (c • x).val = c • x.val := by rfl

instance instAddCommGroupOneUncondRenorm : AddCommGroup (OneUncondRenorm u) where
  add_assoc x y z := OneUncondRenorm.ext u (add_assoc x.val y.val z.val)
  zero_add x := OneUncondRenorm.ext u (zero_add x.val)
  add_zero x := OneUncondRenorm.ext u (add_zero x.val)
  nsmul := (· • ·)
  nsmul_zero x := OneUncondRenorm.ext u (zero_smul ℕ x.val)
  nsmul_succ n x := OneUncondRenorm.ext u (succ_nsmul x.val n)
  zsmul := (· • ·)
  zsmul_zero' x := OneUncondRenorm.ext u (zero_smul ℤ x.val)
  zsmul_succ' n x := OneUncondRenorm.ext u (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := OneUncondRenorm.ext u (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := OneUncondRenorm.ext u (neg_add_cancel x.val)
  add_comm x y := OneUncondRenorm.ext u (add_comm x.val y.val)
  sub_eq_add_neg x y := OneUncondRenorm.ext u (sub_eq_add_neg x.val y.val)

instance instModuleOneUncondRenorm : Module ℝ (OneUncondRenorm u) where
  smul := (· • ·)
  one_smul x := OneUncondRenorm.ext u (one_smul ℝ x.val)
  mul_smul c d x := OneUncondRenorm.ext u (mul_smul c d x.val)
  smul_zero c := OneUncondRenorm.ext u (smul_zero c)
  smul_add c x y := OneUncondRenorm.ext u (smul_add c x.val y.val)
  add_smul c d x := OneUncondRenorm.ext u (add_smul c d x.val)
  zero_smul x := OneUncondRenorm.ext u (zero_smul ℝ x.val)

/-- Multiplier supremum norm $\sup_{\|a\|_\infty \le 1} \|M_a z\|_Z$. -/
def oneUncondNormVal (z : Z) : ℝ :=
  ⨆ a : {a : ℓ^∞(ℕ, ℝ) // ‖a‖ ≤ 1}, ‖u.multiplier a.1 z‖

theorem oneUncondNormVal_def (z : Z) :
    oneUncondNormVal u z = ⨆ a : {a : ℓ^∞(ℕ, ℝ) // ‖a‖ ≤ 1}, ‖u.multiplier a.1 z‖ := by rfl

theorem bddAbove_oneUncondNormVal (z : Z) :
    BddAbove (Set.range fun a : {a : ℓ^∞(ℕ, ℝ) // ‖a‖ ≤ 1} ↦ ‖u.multiplier a.1 z‖) := by
  refine ⟨(4 * (u.nnNormProjBound : ℝ)) * ‖z‖, ?_⟩
  rintro _ ⟨a, rfl⟩
  calc ‖u.multiplier a.1 z‖ ≤ ‖u.multiplier a.1‖ * ‖z‖ := (u.multiplier a.1).le_opNorm z
    _ ≤ (4 * (u.nnNormProjBound : ℝ) * ‖a.1‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (u.norm_multiplier_le a.1) (norm_nonneg z)
    _ ≤ (4 * (u.nnNormProjBound : ℝ) * 1) * ‖z‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left a.2 (by positivity)) (norm_nonneg z)
    _ = (4 * (u.nnNormProjBound : ℝ)) * ‖z‖ := by ring

theorem norm_le_oneUncondNormVal (z : Z) : ‖z‖ ≤ oneUncondNormVal u z := by
  let a₁ : {a : ℓ^∞(ℕ, ℝ) // ‖a‖ ≤ 1} :=
    ⟨1, lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp⟩
  have heq : ‖u.multiplier a₁.1 z‖ = ‖z‖ := by
    change ‖(u.multiplier 1) z‖ = ‖z‖
    rw [u.multiplier_one, ContinuousLinearMap.id_apply]
  rw [← heq, oneUncondNormVal_def]
  exact le_ciSup (bddAbove_oneUncondNormVal u z) a₁

theorem oneUncondNormVal_le (z : Z) :
    oneUncondNormVal u z ≤ max 1 (4 * (u.nnNormProjBound : ℝ)) * ‖z‖ := by
  have h0 : Nonempty {a : ℓ^∞(ℕ, ℝ) // ‖a‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  rw [oneUncondNormVal_def]
  refine ciSup_le fun a ↦ ?_
  calc ‖u.multiplier a.1 z‖ ≤ ‖u.multiplier a.1‖ * ‖z‖ := (u.multiplier a.1).le_opNorm z
    _ ≤ (4 * (u.nnNormProjBound : ℝ) * ‖a.1‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (u.norm_multiplier_le a.1) (norm_nonneg z)
    _ ≤ (4 * (u.nnNormProjBound : ℝ) * 1) * ‖z‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left a.2 (by positivity)) (norm_nonneg z)
    _ ≤ max 1 (4 * (u.nnNormProjBound : ℝ)) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_right (1 : ℝ) (4 * u.nnNormProjBound)])
          (norm_nonneg z)

instance instNormedAddCommGroupOneUncondRenorm : NormedAddCommGroup (OneUncondRenorm u) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ oneUncondNormVal u x.val
      map_zero' := by
        rw [OneUncondRenorm.zero_val, oneUncondNormVal_def]
        have : Nonempty {a : ℓ^∞(ℕ, ℝ) // ‖a‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
        simp
      add_le' := fun x y ↦ by
        rw [OneUncondRenorm.add_val, oneUncondNormVal_def]
        have : Nonempty {a : ℓ^∞(ℕ, ℝ) // ‖a‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
        refine ciSup_le fun a ↦ ?_
        calc ‖u.multiplier a.1 (x.val + y.val)‖
            = ‖u.multiplier a.1 x.val + u.multiplier a.1 y.val‖ := by rw [map_add]
          _ ≤ ‖u.multiplier a.1 x.val‖ + ‖u.multiplier a.1 y.val‖ := norm_add_le _ _
          _ ≤ oneUncondNormVal u x.val + oneUncondNormVal u y.val := by
              rw [oneUncondNormVal_def, oneUncondNormVal_def]
              exact add_le_add (le_ciSup (bddAbove_oneUncondNormVal u x.val) a)
                (le_ciSup (bddAbove_oneUncondNormVal u y.val) a)
      neg' := fun x ↦ by
        rw [OneUncondRenorm.neg_val, oneUncondNormVal_def, oneUncondNormVal_def]
        congr 1; ext a; rw [map_neg, norm_neg]
      eq_zero_of_map_eq_zero' := fun x hx ↦ OneUncondRenorm.ext u <|
        norm_le_zero_iff.mp ((norm_le_oneUncondNormVal u x.val).trans_eq hx) }

theorem OneUncondRenorm.norm_def (x : OneUncondRenorm u) :
    ‖x‖ = oneUncondNormVal u x.val := by rfl

instance instNormedSpaceOneUncondRenorm : NormedSpace ℝ (OneUncondRenorm u) where
  norm_smul_le c x := by
    rw [OneUncondRenorm.norm_def, OneUncondRenorm.norm_def, OneUncondRenorm.smul_val,
      oneUncondNormVal_def]
    have : Nonempty {a : ℓ^∞(ℕ, ℝ) // ‖a‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    refine ciSup_le fun a ↦ ?_
    rw [map_smul, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    rw [oneUncondNormVal_def]
    exact le_ciSup (bddAbove_oneUncondNormVal u x.val) a

/-- Canonical topological linear isomorphism $Z \simeqL[\mathbb{R}] \mathrm{OneUncondRenorm}(u)$. -/
def oneUncondRenormEquiv : Z ≃L[ℝ] OneUncondRenorm u :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := fun z ↦ ⟨z⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (max 1 (4 * (u.nnNormProjBound : ℝ)))
      fun z ↦ oneUncondNormVal_le u z)
    (LinearMap.mkContinuous
      { toFun := fun x ↦ x.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1
      fun x ↦ by rw [one_mul]; exact norm_le_oneUncondNormVal u x.val)
    (fun _ ↦ rfl)
    (fun x ↦ OneUncondRenorm.ext u rfl)

@[simp]
theorem oneUncondRenormEquiv_apply_val (z : Z) : (oneUncondRenormEquiv u z).val = z := by rfl

instance instCompleteSpaceOneUncondRenorm : CompleteSpace (OneUncondRenorm u) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hf_val : CauchySeq (fun n ↦ (f n).val) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hlt : ‖f m - f n‖ < ε := by simpa [dist_eq_norm] using hN m hm n hn
    exact (norm_le_oneUncondNormVal u ((f m).val - (f n).val)).trans_lt hlt
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hf_val
  refine ⟨oneUncondRenormEquiv u z, ?_⟩
  have hc := ((oneUncondRenormEquiv u).continuous.tendsto z).comp hz
  exact hc.congr fun n ↦ OneUncondRenorm.ext u rfl

/-- Normalized $1$-unconditional basis on `OneUncondRenorm (u.normalize)`. -/
def oneUncondBasis :
    UnconditionalSchauderBasis ℕ ℝ
      (OneUncondRenorm (u.normalize : UnconditionalSchauderBasis ℕ ℝ Z)) :=
  let u₀ : UnconditionalSchauderBasis ℕ ℝ Z := u.normalize
  GeneralSchauderBasis.map u₀ (oneUncondRenormEquiv u₀)

@[simp]
theorem oneUncondBasis_val (m : ℕ) : (oneUncondBasis u m).val = u.normalize m := by
  let u₀ : UnconditionalSchauderBasis ℕ ℝ Z := u.normalize
  change (GeneralSchauderBasis.map u₀ (oneUncondRenormEquiv u₀) m).val = u₀ m
  rw [GeneralSchauderBasis.map_apply, oneUncondRenormEquiv_apply_val]

theorem isNormalized_oneUncondBasis : (oneUncondBasis u).IsNormalized := by
  let u₀ : UnconditionalSchauderBasis ℕ ℝ Z := u.normalize
  rw [GeneralSchauderBasis.isNormalized_iff]
  intro m
  have hu0 : ‖u₀ m‖ = 1 :=
    GeneralSchauderBasis.isNormalized_iff.mp u.isNormalized_normalize m
  apply le_antisymm
  · rw [OneUncondRenorm.norm_def, oneUncondBasis_val, oneUncondNormVal_def]
    have : Nonempty {a : ℓ^∞(ℕ, ℝ) // ‖a‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    refine ciSup_le fun a ↦ ?_
    change ‖u₀.multiplier a.1 (u₀ m)‖ ≤ 1
    rw [u₀.multiplier_apply_basis, norm_smul, hu0, mul_one]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 m).trans a.2
  · calc (1 : ℝ) = ‖u₀ m‖ := hu0.symm
      _ ≤ oneUncondNormVal u₀ (oneUncondBasis u m).val := by
          rw [oneUncondBasis_val]; exact norm_le_oneUncondNormVal u₀ (u₀ m)
      _ = ‖oneUncondBasis u m‖ := (OneUncondRenorm.norm_def u₀ _).symm

theorem isOneUnconditional_oneUncondBasis : IsOneUnconditional (oneUncondBasis u) := by
  let u₀ : UnconditionalSchauderBasis ℕ ℝ Z := u.normalize
  rw [isOneUnconditional_def]
  intro s a c hac
  rw [OneUncondRenorm.norm_def, oneUncondNormVal_def]
  have : Nonempty {q : ℓ^∞(ℕ, ℝ) // ‖q‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  refine ciSup_le fun p ↦ ?_
  let q_fun (m : ℕ) : ℝ := if m ∈ s ∧ c m ≠ 0 then a m / c m else 0
  have hq_le1 (m : ℕ) : ‖q_fun m‖ ≤ 1 := by
    dsimp only [q_fun]
    split_ifs with hm
    · rw [Real.norm_eq_abs, abs_div]
      exact (div_le_one (abs_pos.mpr hm.2)).mpr (hac m hm.1)
    · simp
  have hq_mem : Memℓp q_fun ∞ := memℓp_infty ⟨1, by rintro _ ⟨m, rfl⟩; exact hq_le1 m⟩
  let q : ℓ^∞(ℕ, ℝ) := ⟨q_fun, hq_mem⟩
  have hq_norm : ‖q‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one hq_le1
  let pq : {r : ℓ^∞(ℕ, ℝ) // ‖r‖ ≤ 1} := ⟨p.1 * q, by
    refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
    change ‖p.1 m * q m‖ ≤ 1
    rw [norm_mul]
    have hp1 : ‖p.1 m‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero p.1 m).trans p.2
    have hq1 : ‖q m‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero q m).trans hq_norm
    nlinarith [norm_nonneg (p.1 m), norm_nonneg (q m)]⟩
  have hval_sum (d : ℕ → ℝ) : (∑ m ∈ s, d m • oneUncondBasis u m).val =
      ∑ m ∈ s, d m • u₀ m := by
    have hmap : ∀ t : Finset ℕ, (∑ m ∈ t, d m • oneUncondBasis u m).val =
        ∑ m ∈ t, d m • u₀ m := fun t ↦ by
      induction t using Finset.cons_induction with
      | empty => rfl
      | cons j t hjt ih =>
        rw [Finset.sum_cons, Finset.sum_cons, OneUncondRenorm.add_val, OneUncondRenorm.smul_val,
          oneUncondBasis_val, ih]
    exact hmap s
  have hq_sum : u₀.multiplier q (∑ m ∈ s, c m • u₀ m) =
      ∑ m ∈ s, a m • u₀ m := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_smul, u₀.multiplier_apply_basis, smul_smul]
    congr 1
    have hqm : (q : ℕ → ℝ) m = q_fun m := rfl
    rw [hqm]
    dsimp only [q_fun]
    by_cases hc0 : c m = 0
    · have ha0 : a m = 0 := abs_nonpos_iff.mp ((hac m hm).trans (by simp [hc0]))
      simp [hc0, ha0]
    · simp [hm, hc0, mul_div_cancel₀ _ hc0]
  have hpq : u₀.multiplier p.1 (∑ m ∈ s, a m • oneUncondBasis u m).val =
      u₀.multiplier pq.1 (∑ m ∈ s, c m • oneUncondBasis u m).val := by
    rw [hval_sum a, hval_sum c, ← hq_sum]
    change u₀.multiplier p.1 (u₀.multiplier q _) = u₀.multiplier (p.1 * q) _
    rw [u₀.multiplier_mul, ContinuousLinearMap.comp_apply]
  rw [hpq, OneUncondRenorm.norm_def, oneUncondNormVal_def]
  exact le_ciSup (bddAbove_oneUncondNormVal u₀ (∑ m ∈ s, c m • oneUncondBasis u m).val) pq

end OneUncondRenormInstances

/-- **General prerequisite embedding theorem (`ZOO-fin.tex:678`)**: every Banach space `Z` with an
$\mathbb{N}$-indexed unconditional Schauder basis `u` embeds complementably into $X_{\mathcal{F}}$
for a hereditary finite cover $\mathcal{F} \in \mathrm{FHC}$ on $\mathbb{N}$. -/
theorem exists_prereqFamily_isComplementedSubspaceIso {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (u : UnconditionalSchauderBasis ℕ ℝ Z) :
    ∃ (ℱ : Set (Set ℕ)) (_ : IsFHC ℱ),
      ContinuousLinearMap.IsComplementedSubspaceIso ℝ Z (CombSpace ℱ) := by
  let u₀ : UnconditionalSchauderBasis ℕ ℝ Z := u.normalize
  let b' := oneUncondBasis u
  have hb'_norm : b'.IsNormalized := isNormalized_oneUncondBasis u
  have hb'_one : IsOneUnconditional b' := isOneUnconditional_oneUncondBasis u
  let hFHC : IsFHC (prereqFamily b') := isFHC_prereqFamily hb'_norm hb'_one
  have : IsFHC (prereqFamily b') := hFHC
  refine ⟨prereqFamily b', hFHC, ?_⟩
  exact (ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv
    (oneUncondRenormEquiv u₀)).trans
    (isComplementedSubspaceIso_prereqFamily hb'_norm hb'_one)

end RenormBridge

/-! ### 5. Example 4.14: $\mathcal{F}(\ell_2)$ (`\label{exa-l2}`, `ZOO-fin.tex:721–750`) -/

section Example414

/-- Standard normalized $1$-unconditional basis of $\ell^2(\mathbb{N}, \mathbb{R})$. -/
def l2UncondBasis : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ) :=
  lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top

theorem l2UncondBasis_def :
    l2UncondBasis = lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top := by
  rfl

theorem isNormalized_l2UncondBasis : l2UncondBasis.IsNormalized := by
  rw [l2UncondBasis_def]
  exact lp.isNormalized_unconditionalBasis ENNReal.ofNat_ne_top

theorem l2UncondBasis_sum_apply (s : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ m ∈ s, a m • l2UncondBasis m : ℓ^2(ℕ, ℝ)) k = if k ∈ s then a k else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j t hjt ih =>
    rw [Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, ih,
      l2UncondBasis_def, lp.unconditionalBasis_apply]
    by_cases hkj : k = j
    · subst hkj; simp [hjt]
    · simp [hkj]

theorem norm_sq_l2 (y : ℓ^2(ℕ, ℝ)) : ‖y‖ ^ 2 = ∑' m : ℕ, (y m) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2] at h
  calc ‖y‖ ^ 2 = ‖y‖ ^ (2 : ℝ) := (Real.rpow_two ‖y‖).symm
    _ = ∑' m : ℕ, ‖y m‖ ^ (2 : ℝ) := h
    _ = ∑' m : ℕ, (y m) ^ 2 := tsum_congr fun m ↦ by
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem summable_sq_l2 (y : ℓ^2(ℕ, ℝ)) : Summable (fun m : ℕ ↦ (y m) ^ 2) := by
  have h := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2] at h
  exact h.congr fun m ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem isOneUnconditional_l2UncondBasis : IsOneUnconditional l2UncondBasis := by
  rw [isOneUnconditional_def]
  intro s a c hac
  set ya : ℓ^2(ℕ, ℝ) := ∑ m ∈ s, a m • l2UncondBasis m
  set yc : ℓ^2(ℕ, ℝ) := ∑ m ∈ s, c m • l2UncondBasis m
  have hsq : ‖ya‖ ^ 2 ≤ ‖yc‖ ^ 2 := by
    rw [norm_sq_l2 ya, norm_sq_l2 yc]
    refine (summable_sq_l2 ya).tsum_le_tsum (fun m ↦ ?_) (summable_sq_l2 yc)
    rw [l2UncondBasis_sum_apply, l2UncondBasis_sum_apply]
    split_ifs with hm
    · exact sq_le_sq.mpr (hac m hm)
    · exact le_rfl
  nlinarith [norm_nonneg ya, norm_nonneg yc]

/-- **The $\ell_2$ prerequisite family $\mathcal{F}(\ell_2)$ (Example 4.14,
`ZOO-fin.tex:721`)**. -/
def l2PrereqFamily : Set (Set ℕ) :=
  prereqFamily l2UncondBasis

theorem l2PrereqFamily_def : l2PrereqFamily = prereqFamily l2UncondBasis := by rfl

instance instIsFHCL2PrereqFamily : IsFHC l2PrereqFamily := by
  rw [l2PrereqFamily_def]
  exact isFHC_prereqFamily isNormalized_l2UncondBasis isOneUnconditional_l2UncondBasis

instance instIsCoverL2PrereqFamily : IsCover l2PrereqFamily :=
  instIsFHCL2PrereqFamily.toIsCover

instance instIsHereditaryL2PrereqFamily : IsHereditary l2PrereqFamily :=
  instIsFHCL2PrereqFamily.toIsHereditary

/-- Explicit $\ell_2$-sum characterization of $F \in \mathcal{F}(\ell_2)$:
$F \in \mathcal{F}(\ell_2) \iff F\text{ finite} \wedge
\sum_{m=0}^\infty (|F \cap B_m| / 2^{m+2})^2 \le 1$. -/
theorem mem_l2PrereqFamily_iff {F : Set ℕ} :
    F ∈ l2PrereqFamily ↔
      F.Finite ∧
        Summable (fun m : ℕ ↦
          (((F ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)) ^ 2) ∧
        (∑' m : ℕ,
          (((F ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)) ^ 2) ≤ 1 := by
  let w (m : ℕ) : ℝ := ((F ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)
  rw [l2PrereqFamily_def, mem_prereqFamily_iff]
  refine ⟨fun ⟨hFfin, σ, hσ_norm, hσ_eq⟩ ↦ ?_, fun ⟨hFfin, hw_sum, hw_le1⟩ ↦ ⟨hFfin, ?_⟩⟩
  · let S : Finset ℕ := hFfin.toFinset.image prereqBlockIdx
    have hw_zero : ∀ m ∉ S, w m ^ 2 = 0 := by
      intro m hm
      have hem : F ∩ (prereqBlock m : Set ℕ) = ∅ := by
        ext k
        simp only [mem_inter_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
        intro hkF hkBm
        exact hm (Finset.mem_image.mpr ⟨k, hFfin.mem_toFinset.mpr hkF,
          prereqBlockIdx_eq_of_mem hkBm⟩)
      simp [w, hem]
    have hw_summable : Summable (fun m : ℕ ↦ w m ^ 2) := summable_of_ne_finset_zero hw_zero
    refine ⟨hFfin, hw_summable, ?_⟩
    rw [tsum_eq_sum hw_zero]
    let y : ℓ^2(ℕ, ℝ) := ∑ m ∈ S, w m • l2UncondBasis m
    have hy_sq : ‖y‖ ^ 2 = ∑ m ∈ S, w m ^ 2 := by
      rw [norm_sq_l2 y, tsum_eq_sum (s := S)]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [l2UncondBasis_sum_apply]; simp [hm]
      · intro m hm; rw [l2UncondBasis_sum_apply]; simp [hm]
    have hσy : ∑ m ∈ S, w m ^ 2 = σ y := by
      dsimp only [y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul, hσ_eq m]; ring
    have hy_le : ‖y‖ ^ 2 ≤ ‖y‖ := by
      calc ‖y‖ ^ 2 = ∑ m ∈ S, w m ^ 2 := hy_sq
        _ = σ y := hσy
        _ ≤ |σ y| := le_abs_self _
        _ = ‖σ y‖ := rfl
        _ ≤ ‖σ‖ * ‖y‖ := σ.le_opNorm y
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hσ_norm (norm_nonneg y)
        _ = ‖y‖ := one_mul _
    have hy1 : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    calc ∑ m ∈ S, w m ^ 2 = ‖y‖ ^ 2 := hy_sq.symm
      _ ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy1
      _ = 1 := one_pow 2
  · let S : Finset ℕ := hFfin.toFinset.image prereqBlockIdx
    have hw_zero : ∀ m ∉ S, w m = 0 := by
      intro m hm
      have hem : F ∩ (prereqBlock m : Set ℕ) = ∅ := by
        ext k
        simp only [mem_inter_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
        intro hkF hkBm
        exact hm (Finset.mem_image.mpr ⟨k, hFfin.mem_toFinset.mpr hkF,
          prereqBlockIdx_eq_of_mem hkBm⟩)
      simp [w, hem]
    let σ : StrongDual ℝ ℓ^2(ℕ, ℝ) := ∑ m ∈ S, w m • l2UncondBasis.coord m
    refine ⟨σ, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_, fun m ↦ ?_⟩
    · rw [one_mul]
      have hcoord (m : ℕ) : l2UncondBasis.coord m y = y m := by
        have hproj : Tendsto (fun N : ℕ ↦
            (l2UncondBasis.proj (Finset.range N) y : ℓ^2(ℕ, ℝ)) m) atTop (𝓝 (y m)) := by
          have hc : Continuous (fun z : ℓ^2(ℕ, ℝ) ↦ z m) :=
            continuous_iff_continuousAt.mpr fun z ↦
              Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun z' hz' ↦ by
                rw [dist_eq_norm] at hz' ⊢
                exact (lp.norm_apply_le_norm (by norm_num) (z' - z) m).trans_lt hz'⟩
          exact (hc.tendsto y).comp (tendsto_proj_range_uncond l2UncondBasis y)
        refine tendsto_nhds_unique ?_ hproj
        refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN ↦ ?_
        have hmN : m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        rw [GeneralSchauderBasis.proj_apply, l2UncondBasis_sum_apply]
        simp [hmN]
      have hσy : σ y = ∑ m ∈ S, w m * y m := by
        dsimp only [σ]
        rw [FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hcoord m]
      have hcs : |∑ m ∈ S, w m * y m| ≤
          Real.sqrt (∑ m ∈ S, w m ^ 2) * Real.sqrt (∑ m ∈ S, (y m) ^ 2) := by
        calc |∑ m ∈ S, w m * y m|
            ≤ ∑ m ∈ S, |w m * y m| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ m ∈ S, |w m| * |y m| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ Real.sqrt (∑ m ∈ S, |w m| ^ 2) * Real.sqrt (∑ m ∈ S, |y m| ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt S (fun m ↦ |w m|) (fun m ↦ |y m|)
          _ = Real.sqrt (∑ m ∈ S, w m ^ 2) * Real.sqrt (∑ m ∈ S, (y m) ^ 2) := by
              simp only [sq_abs]
      have hSw : ∑ m ∈ S, w m ^ 2 ≤ 1 :=
        (hw_sum.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans hw_le1
      have hSy : ∑ m ∈ S, (y m) ^ 2 ≤ ‖y‖ ^ 2 :=
        ((summable_sq_l2 y).sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq (norm_sq_l2 y).symm
      calc ‖σ y‖ = |∑ m ∈ S, w m * y m| := by rw [hσy, Real.norm_eq_abs]
        _ ≤ Real.sqrt (∑ m ∈ S, w m ^ 2) * Real.sqrt (∑ m ∈ S, (y m) ^ 2) := hcs
        _ ≤ Real.sqrt 1 * Real.sqrt (‖y‖ ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hSw) (Real.sqrt_le_sqrt hSy)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = ‖y‖ := by rw [Real.sqrt_one, one_mul, Real.sqrt_sq (norm_nonneg y)]
    · dsimp only [σ]
      rw [FunLike.coe_sum, Finset.sum_apply]
      by_cases hm : m ∈ S
      · rw [Finset.sum_eq_single m]
        · simp [uncondBasis_coord_apply, w]
        · intro j _ hjm
          simp [uncondBasis_coord_apply, hjm]
        · intro hnot; exact absurd hm hnot
      · rw [Finset.sum_eq_zero fun j hj ↦ ?_]
        · exact (hw_zero m hm).symm
        · have hjm : j ≠ m := fun h ↦ hm (h ▸ hj)
          simp [uncondBasis_coord_apply, hjm]

/-- Explicit $\ell_2$-sum characterization of $A \in \overline{\mathcal{F}(\ell_2)}$. -/
theorem mem_cantorClosure_l2PrereqFamily_iff {A : Set ℕ} :
    A ∈ cantorClosure l2PrereqFamily ↔
      Summable (fun m : ℕ ↦
        (((A ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)) ^ 2) ∧
      (∑' m : ℕ,
        (((A ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)) ^ 2) ≤ 1 := by
  let f (m : ℕ) : ℝ := (((A ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)) ^ 2
  refine ⟨fun hA ↦ ?_, fun ⟨hsum, hle1⟩ ↦ ?_⟩
  · have hbound (S : Finset ℕ) : ∑ m ∈ S, f m ≤ 1 := by
      let I : Finset ℕ := S.biUnion prereqBlock
      obtain ⟨C, hC_mem, hC_eq⟩ := mem_cantorClosure_iff_finset.mp hA I
      have hCA_mem : C ∩ (I : Set ℕ) ∈ l2PrereqFamily :=
        IsHereditary.subset_mem inter_subset_left hC_mem
      rcases mem_l2PrereqFamily_iff.mp hCA_mem with ⟨_, hCA_sum, hCA_le⟩
      have heq_sum : ∑ m ∈ S, f m =
          ∑ m ∈ S, ((((C ∩ (I : Set ℕ)) ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) /
            (2 ^ (m + 2) : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun m hmS ↦ ?_
        have hset : A ∩ (prereqBlock m : Set ℕ) = (C ∩ (I : Set ℕ)) ∩ (prereqBlock m : Set ℕ) := by
          ext k
          simp only [mem_inter_iff, Finset.mem_coe]
          refine ⟨fun ⟨hkA, hkBm⟩ ↦ ?_, fun ⟨⟨hkC, hkI⟩, hkBm⟩ ↦ ⟨(hC_eq k hkI).mp hkC, hkBm⟩⟩
          have hkI : k ∈ I := Finset.mem_biUnion.mpr ⟨m, hmS, hkBm⟩
          exact ⟨⟨(hC_eq k hkI).mpr hkA, hkI⟩, hkBm⟩
        dsimp only [f]; rw [hset]
      rw [heq_sum]
      exact (hCA_sum.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans hCA_le
    have hsum : Summable f := summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
    exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩
  · rw [mem_cantorClosure_iff_finset]
    intro I
    let C : Set ℕ := A ∩ (I : Set ℕ)
    have hsq_le (m : ℕ) :
        (((C ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)) ^ 2 ≤
          (((A ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)) ^ 2 := by
      have hle_nc : (C ∩ (prereqBlock m : Set ℕ)).ncard ≤ (A ∩ (prereqBlock m : Set ℕ)).ncard :=
        Set.ncard_le_ncard (inter_subset_inter_left _ inter_subset_left)
          ((prereqBlock m).finite_toSet.subset inter_subset_right)
      have hnn1 : (0 : ℝ) ≤ ((C ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ) := by
        positivity
      have hnn2 : (0 : ℝ) ≤ ((A ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ) := by
        positivity
      exact sq_le_sq' (by linarith)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_nc) (by positivity))
    refine ⟨C, mem_l2PrereqFamily_iff.mpr ⟨I.finite_toSet.subset inter_subset_right,
      hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hsq_le,
      ((hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hsq_le).tsum_le_tsum hsq_le hsum).trans hle1⟩,
      fun k hk ↦ ⟨fun h ↦ h.1, fun hkA ↦ ⟨hkA, hk⟩⟩⟩

/-- **Example 4.14(1)**: $\ell^2(\mathbb{N}, \mathbb{R})$ embeds complementably into
$X_{\mathcal{F}(\ell_2)}$. -/
theorem isComplementedSubspaceIso_lp_two_l2PrereqFamily :
    ContinuousLinearMap.IsComplementedSubspaceIso ℝ ℓ^2(ℕ, ℝ) (CombSpace l2PrereqFamily) := by
  suffices ∀ (ℱ : Set (Set ℕ)) (_ : ℱ = prereqFamily l2UncondBasis) [IsFHC ℱ],
      ContinuousLinearMap.IsComplementedSubspaceIso ℝ ℓ^2(ℕ, ℝ) (CombSpace ℱ) from
    this l2PrereqFamily l2PrereqFamily_def
  rintro ℱ rfl _
  exact isComplementedSubspaceIso_prereqFamily isNormalized_l2UncondBasis
    isOneUnconditional_l2UncondBasis

/-- **Example 4.14(2)**: $X_{\mathcal{F}(\ell_2)}$ is **not** $\ell_1$-saturated
(`ZOO-fin.tex:722`), because it contains an isomorphic copy of the reflexive infinite-dimensional
space $\ell_2$. -/
theorem not_isSaturatedBy_lp_one_l2PrereqFamily :
    ¬ NormedSpace.IsSaturatedBy ℝ ℓ^1(ℕ, ℝ) (CombSpace l2PrereqFamily) := by
  intro hsat
  have hcopy_l2 : NormedSpace.ContainsCopy ℝ ℓ^2(ℕ, ℝ) (CombSpace l2PrereqFamily) := by
    suffices ∀ (ℱ : Set (Set ℕ)) (_ : ℱ = prereqFamily l2UncondBasis) [IsFHC ℱ],
        NormedSpace.ContainsCopy ℝ ℓ^2(ℕ, ℝ) (CombSpace ℱ) from
      this l2PrereqFamily l2PrereqFamily_def
    rintro ℱ rfl _
    exact ⟨prereqEmbedCLM isOneUnconditional_l2UncondBasis, 1 / 2, by norm_num,
      half_norm_le_norm_prereqEmbedCLM isNormalized_l2UncondBasis
        isOneUnconditional_l2UncondBasis⟩
  obtain ⟨M, hM_cl, ⟨eM⟩⟩ := NormedSpace.ContainsCopy.iff_exists_closedSubmodule_equiv.mp hcopy_l2
  have hM_not_fin : ¬ FiniteDimensional ℝ M := by
    intro hfin
    have : Module.Finite ℝ ℓ^2(ℕ, ℝ) := Module.Finite.equiv eM.toLinearEquiv
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
      (v := fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℝ))
      (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2))
  have hcopy_l1_M : NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) M := hsat M hM_cl hM_not_fin
  have hcopy_l1_l2 : NormedSpace.ContainsCopy ℝ ℓ^1(ℕ, ℝ) ℓ^2(ℕ, ℝ) :=
    (NormedSpace.ContainsCopy.congr (ContinuousLinearEquiv.refl ℝ ℓ^1(ℕ, ℝ)) eM).mp hcopy_l1_M
  obtain ⟨L, hL_cl, ⟨eL⟩⟩ :=
    NormedSpace.ContainsCopy.iff_exists_closedSubmodule_equiv.mp hcopy_l1_l2
  exact lp.not_surjective_inclusionInDoubleDual_one <|
    eL.surjective_inclusionInDoubleDual_iff.mp <|
      Submodule.surjective_inclusionInDoubleDual L hL_cl
        (lp.surjective_inclusionInDoubleDual (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top)

/-- **Example 4.14(3)**: $\mathcal{F}(\ell_2)$ fails $(U_S)$ (`ZOO-fin.tex:722`), witnessed by the
dyadic block sequence $(B_m)_{m \in \mathbb{N}}$. -/
theorem not_hasUniformSchur_l2PrereqFamily : ¬ HasUniformSchur l2PrereqFamily := by
  intro hU
  let F : ℕ → Set ℕ := fun m ↦ (prereqBlock m : Set ℕ)
  have hF_mem (m : ℕ) : F m ∈ l2PrereqFamily ∧ F m ≠ ∅ :=
    ⟨by rw [l2PrereqFamily_def]
        exact prereqBlock_mem_prereqFamily isNormalized_l2UncondBasis
          isOneUnconditional_l2UncondBasis m,
      Finset.coe_nonempty.mpr (prereqBlock_nonempty m) |>.ne_empty⟩
  obtain ⟨A, hA_cl, δ, hδ, hfreq⟩ :=
    (hasUniformSchur_iff_frequently l2PrereqFamily).mp hU F pairwise_disjoint_prereqBlock hF_mem
  rcases mem_cantorClosure_l2PrereqFamily_iff.mp hA_cl with ⟨hsum, _⟩
  have htend0 : Tendsto (fun m : ℕ ↦
      (((A ∩ F m).ncard : ℝ) / ((F m).ncard : ℝ)) ^ 2) atTop (𝓝 0) := by
    refine hsum.tendsto_atTop_zero.congr' (Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩)
    dsimp only [F]
    rw [Set.ncard_coe_finset, card_prereqBlock]
    push_cast; rfl
  have hev : ∀ᶠ m in atTop, (((A ∩ F m).ncard : ℝ) / ((F m).ncard : ℝ)) ^ 2 < δ ^ 2 :=
    htend0.eventually (gt_mem_nhds (sq_pos_of_pos hδ))
  obtain ⟨m, hm_ge, hm_lt⟩ := (hfreq.and_eventually hev).exists
  have hnn : (0 : ℝ) ≤ ((A ∩ F m).ncard : ℝ) / ((F m).ncard : ℝ) := by positivity
  nlinarith

private lemma sum_inv_sq_succ_le_two (N : ℕ) :
    ∑ r ∈ Finset.range N, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N _ =>
    clear * -
    suffices hstrong : ∀ n : ℕ, ∑ r ∈ Finset.range n, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤
        if n = 0 then 0 else 2 - 1 / (n : ℝ) by
      refine (hstrong (N + 1)).trans ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
      push_cast; linarith
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · simp only [Nat.succ_ne_zero, ↓reduceIte, hk.ne'] at ih ⊢
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hstep : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
          have hden : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) ^ 2 := by positivity
          rw [div_sub_div _ _ hk_pos.ne' (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        push_cast
        linarith

/-- **Example 4.14(4)**: $\mathcal{F}(\ell_2)$ satisfies $(\neg c_0)$ (`ZOO-fin.tex:724–749`). -/
theorem hasNoC0Property_l2PrereqFamily : HasNoC0Property l2PrereqFamily := by
  classical
  rw [hasNoC0Property_def]
  intro x m hx_fsupp
  rcases isFSuppNormBlockSeq_def l2PrereqFamily x m ▸ hx_fsupp with ⟨hx_blk, hx_supp⟩
  rcases isNormBlockSeq_def l2PrereqFamily x m ▸ hx_blk with ⟨_, hx_norm, _⟩
  have hx : IsNormBlockSeq l2PrereqFamily x m ∧
      ∀ k, Function.support (x k : ℕ → ℝ) ∈ l2PrereqFamily :=
    ⟨hx_blk, hx_supp⟩
  have hm_mono : StrictMono m := hx.1.strictMono
  let Fsupp (n : ℕ) : Finset ℕ := (IsFHC.finite (hx.2 n)).toFinset
  have hFsupp_ne (n : ℕ) : (Fsupp n).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    have hx0 : x n = 0 := by
      ext j
      by_contra hxj
      have hj : j ∈ Fsupp n := (IsFHC.finite (hx.2 n)).mem_toFinset.mpr hxj
      rw [hem] at hj; exact Finset.notMem_empty j hj
    have hnorm := hx_norm n
    rw [hx0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let D (n : ℕ) : Finset ℕ := (Fsupp n).image prereqBlockIdx
  have hD_ne (n : ℕ) : (D n).Nonempty := (hFsupp_ne n).image _
  have hex_next (N B : ℕ) : ∃ n ≥ N, B ≤ (D n).min' (hD_ne n) := by
    refine ⟨max N (2 ^ (B + 2)), le_max_left _ _, ?_⟩
    set n := max N (2 ^ (B + 2))
    refine Finset.le_min' _ _ _ fun k hkD ↦ ?_
    obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp hkD
    have hj_mem : j ∈ Function.support (x n : ℕ → ℝ) := (IsFHC.finite (hx.2 n)).mem_toFinset.mp hjF
    have hj_blk : j ∈ Finset.Ico (m n) (m (n + 1)) := by
      by_contra hnot
      exact hj_mem (hx.1.apply_eq_zero_of_notMem hnot)
    have hmn : 2 ^ (B + 2) ≤ j :=
      (le_max_right N (2 ^ (B + 2))).trans ((hm_mono.id_le n).trans (Finset.mem_Ico.mp hj_blk).1)
    by_contra hlt
    push Not at hlt
    have hmem := (mem_prereqBlock_iff.mp (mem_prereqBlock_prereqBlockIdx j)).2
    have hpow : 2 ^ (prereqBlockIdx j + 3) ≤ 2 ^ (B + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let φ : ℕ → ℕ := fun r ↦
    Nat.rec (hex_next 0 8).choose
      (fun r prev ↦ (hex_next (prev + 1) (max (r + 9) ((D prev).max' (hD_ne prev) + 1))).choose) r
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun r ↦
    (hex_next (φ r + 1) (max (r + 9) ((D (φ r)).max' (hD_ne (φ r)) + 1))).choose_spec.1
  have hD_min_ge (r : ℕ) : r + 8 ≤ (D (φ r)).min' (hD_ne (φ r)) := by
    cases r with
    | zero => exact (hex_next 0 8).choose_spec.2
    | succ r =>
      exact (le_max_left (r + 9) _).trans
        (hex_next (φ r + 1) (max (r + 9) ((D (φ r)).max' (hD_ne (φ r)) + 1))).choose_spec.2
  have hD_lt (r : ℕ) : (D (φ r)).max' (hD_ne (φ r)) < (D (φ (r + 1))).min' (hD_ne (φ (r + 1))) := by
    have hle : (D (φ r)).max' (hD_ne (φ r)) + 1 ≤ (D (φ (r + 1))).min' (hD_ne (φ (r + 1))) :=
      (le_max_right (r + 9) ((D (φ r)).max' (hD_ne (φ r)) + 1)).trans
        (hex_next (φ r + 1) (max (r + 9) ((D (φ r)).max' (hD_ne (φ r)) + 1))).choose_spec.2
    exact Nat.lt_of_succ_le hle
  have hD_max_lt_min {r₁ r₂ : ℕ} (hlt : r₁ < r₂) :
      (D (φ r₁)).max' (hD_ne (φ r₁)) < (D (φ r₂)).min' (hD_ne (φ r₂)) := by
    induction hlt with
    | refl => exact hD_lt r₁
    | step hprev ih =>
      exact ih.trans (lt_of_le_of_lt
        (Finset.min'_le _ _ (Finset.max'_mem _ _)) (hD_lt _))
  have hD_disj : Pairwise (Disjoint on fun r : ℕ ↦ (D (φ r) : Set ℕ)) := by
    intro r₁ r₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_coe] at hk₁ hk₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Finset.le_max' (D (φ r₁)) k hk₁
      have h2 := Finset.min'_le (D (φ r₂)) k hk₂
      have h3 := hD_max_lt_min hlt
      omega
    · have h1 := Finset.le_max' (D (φ r₂)) k hk₂
      have h2 := Finset.min'_le (D (φ r₁)) k hk₁
      have h3 := hD_max_lt_min hgt
      omega
  let Frk (r k : ℕ) : Finset ℕ := Fsupp (φ r) ∩ prereqBlock k
  let qrk (r k : ℕ) : ℕ := ((Frk r k).card + (4 * (r + 1) - 1)) / (4 * (r + 1))
  have hqrk_le (r k : ℕ) : qrk r k ≤ (Frk r k).card := by
    rcases Nat.eq_zero_or_pos (Frk r k).card with h0 | hpos
    · dsimp only [qrk]
      rw [h0, Nat.div_eq_of_lt (by omega : 0 + (4 * (r + 1) - 1) < 4 * (r + 1))]
    · dsimp only [qrk]
      have hmul : (Frk r k).card + (4 * (r + 1) - 1) ≤ 4 * (r + 1) * (Frk r k).card := by
        have h2 : 4 * (r + 1) - 1 < 4 * (r + 1) := by omega
        nlinarith
      exact Nat.div_le_of_le_mul hmul
  choose Erk hErk_sub hErk_card hErk_sum using fun r k ↦
    exists_powersetCard_sum_ge (Frk r k) (hqrk_le r k) (fun i ↦ |x (φ r) i|)
  let A : Set ℕ := ⋃ r : ℕ, ⋃ k ∈ D (φ r), (Erk r k : Set ℕ)
  have hA_inter (r k : ℕ) (hkD : k ∈ D (φ r)) :
      A ∩ (prereqBlock k : Set ℕ) = (Erk r k : Set ℕ) := by
    ext j
    simp only [A, mem_inter_iff, mem_iUnion, Finset.mem_coe]
    refine ⟨fun ⟨⟨r', k', hk'D, hjE⟩, hjBk⟩ ↦ ?_,
      fun hjE ↦ ⟨⟨r, k, hkD, hjE⟩, (Finset.mem_inter.mp (hErk_sub r k hjE)).2⟩⟩
    have hk'k : k' = k := by
      rw [← prereqBlockIdx_eq_of_mem (Finset.mem_inter.mp (hErk_sub r' k' hjE)).2,
        prereqBlockIdx_eq_of_mem hjBk]
    subst hk'k
    have hr'r : r' = r := by
      by_contra hne
      exact Set.disjoint_left.mp (hD_disj hne) hk'D hkD
    exact hr'r ▸ hjE
  have hA_inter_empty (k : ℕ) (hk : ∀ r, k ∉ D (φ r)) :
      A ∩ (prereqBlock k : Set ℕ) = ∅ := by
    ext j
    simp only [A, mem_inter_iff, mem_iUnion, Finset.mem_coe, mem_empty_iff_false, iff_false,
      not_and]
    rintro ⟨r', k', hk'D, hjE⟩ hjBk
    have hk'k : k' = k := by
      rw [← prereqBlockIdx_eq_of_mem (Finset.mem_inter.mp (hErk_sub r' k' hjE)).2,
        prereqBlockIdx_eq_of_mem hjBk]
    exact hk r' (hk'k ▸ hk'D)
  have hA_cl : A ∈ cantorClosure l2PrereqFamily := by
    rw [mem_cantorClosure_l2PrereqFamily_iff]
    let g (k : ℕ) : ℝ := (((A ∩ (prereqBlock k : Set ℕ)).ncard : ℝ) / (2 ^ (k + 2) : ℝ)) ^ 2
    have hr_bound (r : ℕ) :
        ∑ k ∈ D (φ r), g k ≤
          (1 / 8 : ℝ) * ((1 : ℝ) / ((r : ℝ) + 1) ^ 2) + (1 / 2 : ℝ) ^ (r + 8) := by
      have hFr_mem : (Fsupp (φ r) : Set ℕ) ∈ l2PrereqFamily := by
        have hset : (Fsupp (φ r) : Set ℕ) = Function.support (x (φ r) : ℕ → ℝ) :=
          IsFHC.finite (hx.2 (φ r)) |>.coe_toFinset
        rw [hset]; exact hx.2 (φ r)
      rcases mem_l2PrereqFamily_iff.mp hFr_mem with ⟨_, hFr_sum, hFr_le1⟩
      have hFr_D_le1 : ∑ k ∈ D (φ r), (((Frk r k).card : ℝ) / (2 ^ (k + 2) : ℝ)) ^ 2 ≤ 1 := by
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
          ((hFr_sum.sum_le_tsum (D (φ r)) fun _ _ ↦ sq_nonneg _).trans hFr_le1)
        have hset : ((Frk r k : Finset ℕ) : Set ℕ) =
            (Fsupp (φ r) : Set ℕ) ∩ (prereqBlock k : Set ℕ) := by ext j; simp [Frk]
        rw [← hset, Set.ncard_coe_finset]
      have hterm_le (k : ℕ) (hkD : k ∈ D (φ r)) :
          g k ≤ (1 / (8 * ((r : ℝ) + 1) ^ 2)) * (((Frk r k).card : ℝ) / (2 ^ (k + 2) : ℝ)) ^ 2 +
            2 * ((1 / 4 : ℝ) ^ (k + 2)) := by
        dsimp only [g]
        rw [hA_inter r k hkD, Set.ncard_coe_finset, hErk_card r k]
        have hq_le : (qrk r k : ℝ) ≤ ((Frk r k).card : ℝ) / (4 * ((r : ℝ) + 1)) + 1 := by
          have hnat : qrk r k * (4 * (r + 1)) ≤ (Frk r k).card + (4 * (r + 1) - 1) :=
            Nat.div_mul_le_self _ _
          have hreal : (qrk r k : ℝ) * (4 * ((r : ℝ) + 1)) ≤
              ((Frk r k).card : ℝ) + 4 * ((r : ℝ) + 1) := by
            have h1 : 1 ≤ 4 * (r + 1) := by omega
            have hcast : ((qrk r k * (4 * (r + 1)) : ℕ) : ℝ) ≤
                (((Frk r k).card + (4 * (r + 1)) : ℕ) : ℝ) := by
              exact_mod_cast hnat.trans (by omega)
            push_cast at hcast; linarith
          have hpos : (0 : ℝ) < 4 * ((r : ℝ) + 1) := by positivity
          calc (qrk r k : ℝ) = ((qrk r k : ℝ) * (4 * ((r : ℝ) + 1))) / (4 * ((r : ℝ) + 1)) := by
                field_simp
            _ ≤ (((Frk r k).card : ℝ) + 4 * ((r : ℝ) + 1)) / (4 * ((r : ℝ) + 1)) :=
                div_le_div_of_nonneg_right hreal hpos.le
            _ = ((Frk r k).card : ℝ) / (4 * ((r : ℝ) + 1)) + 1 := by field_simp
        set a := ((Frk r k).card : ℝ) / (4 * ((r : ℝ) + 1) * (2 ^ (k + 2) : ℝ))
        set b0 := (1 : ℝ) / (2 ^ (k + 2) : ℝ)
        have hdiv_le : (qrk r k : ℝ) / (2 ^ (k + 2) : ℝ) ≤ a + b0 := by
          calc (qrk r k : ℝ) / (2 ^ (k + 2) : ℝ)
              ≤ (((Frk r k).card : ℝ) / (4 * ((r : ℝ) + 1)) + 1) / (2 ^ (k + 2) : ℝ) :=
                div_le_div_of_nonneg_right hq_le (by positivity)
            _ = a + b0 := by dsimp only [a, b0]; field_simp
        have hsq2 : ((qrk r k : ℝ) / (2 ^ (k + 2) : ℝ)) ^ 2 ≤ 2 * a ^ 2 + 2 * b0 ^ 2 := by
          have h1 : ((qrk r k : ℝ) / (2 ^ (k + 2) : ℝ)) ^ 2 ≤ (a + b0) ^ 2 :=
            sq_le_sq' (by positivity |> fun h : (0 : ℝ) ≤ qrk r k / 2 ^ (k + 2) ↦ by
              have : 0 ≤ a + b0 := by positivity
              linarith) hdiv_le
          nlinarith [sq_nonneg (a - b0)]
        have ha2 : 2 * a ^ 2 =
            (1 / (8 * ((r : ℝ) + 1) ^ 2)) * (((Frk r k).card : ℝ) / (2 ^ (k + 2) : ℝ)) ^ 2 := by
          dsimp only [a]; field_simp; ring
        have hb2 : 2 * b0 ^ 2 = 2 * ((1 / 4 : ℝ) ^ (k + 2)) := by
          dsimp only [b0]
          rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm (k + 2) 2, pow_mul, ← one_div_pow]
          norm_num
        linarith
      have hgeom : ∑ k ∈ D (φ r), 2 * ((1 / 4 : ℝ) ^ (k + 2)) ≤ (1 / 2 : ℝ) ^ (r + 8) := by
        let mr := (D (φ r)).min' (hD_ne (φ r))
        have hmr : r + 8 ≤ mr := hD_min_ge r
        have hshift : InjOn (fun k ↦ k - mr) (D (φ r) : Set ℕ) := by
          intro k₁ hk₁ k₂ hk₂ heq
          have h1 := Finset.min'_le (D (φ r)) k₁ hk₁
          have h2 := Finset.min'_le (D (φ r)) k₂ hk₂
          dsimp only at heq; omega
        have hsum_geom : Summable (fun j : ℕ ↦ (1 / 4 : ℝ) ^ j) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        have hrew : ∑ k ∈ D (φ r), 2 * ((1 / 4 : ℝ) ^ (k + 2)) =
            2 * (1 / 4 : ℝ) ^ (mr + 2) *
              ∑ j ∈ (D (φ r)).image (fun k ↦ k - mr), (1 / 4 : ℝ) ^ j := by
          rw [Finset.sum_image hshift, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hkD ↦ ?_
          have hle := Finset.min'_le (D (φ r)) k hkD
          have hkeq : k + 2 = (mr + 2) + (k - mr) := by omega
          rw [hkeq, pow_add]; ring
        have htsum : ∑ j ∈ (D (φ r)).image (fun k ↦ k - mr), (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
          calc ∑ j ∈ (D (φ r)).image (fun k ↦ k - mr), (1 / 4 : ℝ) ^ j
              ≤ ∑' j : ℕ, (1 / 4 : ℝ) ^ j := hsum_geom.sum_le_tsum _ fun _ _ ↦ by positivity
            _ = (1 - (1 / 4 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
            _ = 4 / 3 := by norm_num
        have hpow_le : 2 * (1 / 4 : ℝ) ^ (mr + 2) * (4 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 8) := by
          calc 2 * (1 / 4 : ℝ) ^ (mr + 2) * (4 / 3 : ℝ)
              ≤ 2 * (1 / 4 : ℝ) ^ (r + 8 + 2) * (4 / 3 : ℝ) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
                  (by norm_num)
                exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = ((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ (r + 8)) * (1 / 2 : ℝ) ^ (r + 8) := by
                have h4 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
                rw [h4, ← pow_mul]
                have hexp : 2 * (r + 8 + 2) = 4 + (r + 8) + (r + 8) := by omega
                rw [hexp, pow_add, pow_add]
                ring
            _ ≤ 1 * (1 / 2 : ℝ) ^ (r + 8) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have h1 : (1 / 2 : ℝ) ^ (r + 8) ≤ 1 :=
                  pow_le_one₀ (by norm_num) (by norm_num)
                linarith
            _ = (1 / 2 : ℝ) ^ (r + 8) := one_mul _
        rw [hrew]
        exact (mul_le_mul_of_nonneg_left htsum (by positivity)).trans hpow_le
      calc ∑ k ∈ D (φ r), g k
          ≤ ∑ k ∈ D (φ r), ((1 / (8 * ((r : ℝ) + 1) ^ 2)) *
              (((Frk r k).card : ℝ) / (2 ^ (k + 2) : ℝ)) ^ 2 + 2 * ((1 / 4 : ℝ) ^ (k + 2))) :=
            Finset.sum_le_sum fun k hkD ↦ hterm_le k hkD
        _ = (1 / (8 * ((r : ℝ) + 1) ^ 2)) *
              (∑ k ∈ D (φ r), (((Frk r k).card : ℝ) / (2 ^ (k + 2) : ℝ)) ^ 2) +
            ∑ k ∈ D (φ r), 2 * ((1 / 4 : ℝ) ^ (k + 2)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (1 / (8 * ((r : ℝ) + 1) ^ 2)) * 1 + (1 / 2 : ℝ) ^ (r + 8) :=
            add_le_add (mul_le_mul_of_nonneg_left hFr_D_le1 (by positivity)) hgeom
        _ = (1 / 8 : ℝ) * ((1 : ℝ) / ((r : ℝ) + 1) ^ 2) + (1 / 2 : ℝ) ^ (r + 8) := by
            field_simp
    have hfinset_le1 (S : Finset ℕ) : ∑ k ∈ S, g k ≤ 1 := by
      let R : ℕ := S.sup id + 1
      have hsub : S.filter (fun k ↦ ∃ r, k ∈ D (φ r)) ⊆
          (Finset.range R).biUnion (fun r ↦ D (φ r)) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkS, r, hkD⟩
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr ?_, hkD⟩
        have h1 : r + 8 ≤ k := (hD_min_ge r).trans (Finset.min'_le _ _ hkD)
        have h2 : k ≤ S.sup id := Finset.le_sup (f := id) hkS
        dsimp only [R]; omega
      have hS_eq : ∑ k ∈ S, g k = ∑ k ∈ S.filter (fun k ↦ ∃ r, k ∈ D (φ r)), g k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hex
        · rfl
        · push Not at hex
          dsimp only [g]; simp [hA_inter_empty k hex]
      have hsum_half : ∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ (r + 8) ≤ 1 / 128 := by
        have hrew : ∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ (r + 8) =
            (1 / 256 : ℝ) * ∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [pow_add]; norm_num; ring
        have hgs : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        rw [hrew]
        calc (1 / 256 : ℝ) * ∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ r
            ≤ (1 / 256 : ℝ) * ∑' r : ℕ, (1 / 2 : ℝ) ^ r :=
              mul_le_mul_of_nonneg_left (hgs.sum_le_tsum _ fun _ _ ↦ by positivity) (by norm_num)
          _ = (1 / 256 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ = 1 / 128 := by norm_num
      calc ∑ k ∈ S, g k
          = ∑ k ∈ S.filter (fun k ↦ ∃ r, k ∈ D (φ r)), g k := hS_eq
        _ ≤ ∑ k ∈ (Finset.range R).biUnion (fun r ↦ D (φ r)), g k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        _ = ∑ r ∈ Finset.range R, ∑ k ∈ D (φ r), g k :=
            Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_coe.mp (hD_disj hne)
        _ ≤ ∑ r ∈ Finset.range R,
              ((1 / 8 : ℝ) * ((1 : ℝ) / ((r : ℝ) + 1) ^ 2) + (1 / 2 : ℝ) ^ (r + 8)) :=
            Finset.sum_le_sum fun r _ ↦ hr_bound r
        _ = (1 / 8 : ℝ) * (∑ r ∈ Finset.range R, (1 : ℝ) / ((r : ℝ) + 1) ^ 2) +
              ∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ (r + 8) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (1 / 8 : ℝ) * 2 + 1 / 128 :=
            add_le_add (mul_le_mul_of_nonneg_left (sum_inv_sq_succ_le_two R) (by norm_num))
              hsum_half
        _ ≤ 1 := by norm_num
    have hg_sum : Summable g := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfinset_le1
    exact ⟨hg_sum, hg_sum.tsum_le_of_sum_le hfinset_le1⟩
  have hproj_ge (r : ℕ) :
      ((4 * ((r : ℝ) + 1))⁻¹) ≤ ‖CombSpace.projCLM l2PrereqFamily A (x (φ r))‖ := by
    rw [norm_projCLM_eq_sum_of_support_mem (hx.2 (φ r)) A]
    have hpart : Fsupp (φ r) = (D (φ r)).biUnion (fun k ↦ Frk r k) := by
      ext j
      simp only [D, Frk, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter]
      exact ⟨fun hjF ↦ ⟨prereqBlockIdx j, ⟨j, hjF, rfl⟩, hjF, mem_prereqBlock_prereqBlockIdx j⟩,
        fun ⟨_, _, hjF, _⟩ ↦ hjF⟩
    have huniv : CombSpace.projCLM l2PrereqFamily univ (x (φ r)) = x (φ r) := by ext j; simp
    have hnorm1 : ∑ j ∈ Fsupp (φ r), |x (φ r) j| = 1 := by
      have h1 := hx_norm (φ r)
      rw [← huniv, norm_projCLM_eq_sum_of_support_mem (hx.2 (φ r)) univ] at h1
      simpa [Fsupp] using h1
    have hblock_ge (k : ℕ) (hkD : k ∈ D (φ r)) :
        ((4 * ((r : ℝ) + 1))⁻¹) * ∑ i ∈ Frk r k, |x (φ r) i| ≤
          ∑ i ∈ Frk r k, A.indicator (fun j ↦ |x (φ r) j|) i := by
      have hFrk_ne : (Frk r k).Nonempty := by
        obtain ⟨j, hjF, rfl⟩ := Finset.mem_image.mp hkD
        exact ⟨j, Finset.mem_inter.mpr ⟨hjF, mem_prereqBlock_prereqBlockIdx j⟩⟩
      have hq_pos : 0 < qrk r k := by
        dsimp only [qrk]
        have h1 : 1 ≤ (Frk r k).card := hFrk_ne.card_pos
        exact Nat.div_pos (by omega) (by omega)
      have hmul_ge : (Frk r k).card ≤ qrk r k * (4 * (r + 1)) := by
        dsimp only [qrk]
        set d := 4 * (r + 1)
        have hd : 0 < d := by omega
        have hmod := Nat.div_add_mod ((Frk r k).card + (d - 1)) d
        have hlt : ((Frk r k).card + (d - 1)) % d < d := Nat.mod_lt _ hd
        have hcomm : ((Frk r k).card + (d - 1)) / d * d = d * (((Frk r k).card + (d - 1)) / d) :=
          Nat.mul_comm _ _
        omega
      have havg : ((4 * ((r : ℝ) + 1))⁻¹) * ∑ i ∈ Frk r k, |x (φ r) i| ≤
          ∑ i ∈ Erk r k, |x (φ r) i| := by
        have hq_rpos : (0 : ℝ) < (qrk r k : ℝ) := Nat.cast_pos.mpr hq_pos
        have hr_rpos : (0 : ℝ) < 4 * ((r : ℝ) + 1) := by positivity
        have hcast : ((Frk r k).card : ℝ) ≤ (qrk r k : ℝ) * (4 * ((r : ℝ) + 1)) := by
          have hc : (((Frk r k).card : ℕ) : ℝ) ≤ ((qrk r k * (4 * (r + 1)) : ℕ) : ℝ) := by
            exact_mod_cast hmul_ge
          push_cast at hc; linarith
        refine le_of_mul_le_mul_left ?_ (mul_pos hq_rpos hr_rpos)
        calc ((qrk r k : ℝ) * (4 * ((r : ℝ) + 1))) *
              (((4 * ((r : ℝ) + 1))⁻¹) * ∑ i ∈ Frk r k, |x (φ r) i|)
            = (qrk r k : ℝ) * ∑ i ∈ Frk r k, |x (φ r) i| := by field_simp
          _ ≤ ((Frk r k).card : ℝ) * ∑ i ∈ Erk r k, |x (φ r) i| := hErk_sum r k
          _ ≤ ((qrk r k : ℝ) * (4 * ((r : ℝ) + 1))) * ∑ i ∈ Erk r k, |x (φ r) i| :=
              mul_le_mul_of_nonneg_right hcast
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      refine havg.trans ?_
      have hsub := hErk_sub r k
      calc ∑ i ∈ Erk r k, |x (φ r) i|
          = ∑ i ∈ Erk r k, A.indicator (fun j ↦ |x (φ r) j|) i :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hiA : i ∈ A := mem_iUnion.mpr ⟨r, mem_iUnion₂.mpr ⟨k, hkD, hi⟩⟩
              simp [hiA]
        _ ≤ ∑ i ∈ Frk r k, A.indicator (fun j ↦ |x (φ r) j|) i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
              Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) i
    change ((4 * ((r : ℝ) + 1))⁻¹) ≤ ∑ j ∈ Fsupp (φ r), A.indicator (fun i ↦ |x (φ r) i|) j
    calc ((4 * ((r : ℝ) + 1))⁻¹)
        = ((4 * ((r : ℝ) + 1))⁻¹) * ∑ j ∈ Fsupp (φ r), |x (φ r) j| := by rw [hnorm1, mul_one]
      _ = ((4 * ((r : ℝ) + 1))⁻¹) * ∑ k ∈ D (φ r), ∑ i ∈ Frk r k, |x (φ r) i| := by
          rw [hpart, Finset.sum_biUnion]
          intro k₁ _ k₂ _ hne
          exact Disjoint.mono inf_le_right inf_le_right
            (Finset.disjoint_coe.mp (pairwise_disjoint_prereqBlock hne))
      _ = ∑ k ∈ D (φ r), ((4 * ((r : ℝ) + 1))⁻¹) * ∑ i ∈ Frk r k, |x (φ r) i| := Finset.mul_sum ..
      _ ≤ ∑ k ∈ D (φ r), ∑ i ∈ Frk r k, A.indicator (fun j ↦ |x (φ r) j|) i :=
          Finset.sum_le_sum fun k hkD ↦ hblock_ge k hkD
      _ = ∑ j ∈ Fsupp (φ r), A.indicator (fun i ↦ |x (φ r) i|) j := by
          rw [hpart, Finset.sum_biUnion]
          intro k₁ _ k₂ _ hne
          exact Disjoint.mono inf_le_right inf_le_right
            (Finset.disjoint_coe.mp (pairwise_disjoint_prereqBlock hne))
  have htsum_top : ∑' n : ℕ, ENNReal.ofReal ‖CombSpace.projCLM l2PrereqFamily A (x n)‖ = ⊤ := by
    by_contra hne_top
    let f (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ‖CombSpace.projCLM l2PrereqFamily A (x n)‖
    have hsub_ne_top : ∑' r : ℕ, f (φ r) ≠ ⊤ :=
      ne_top_of_le_ne_top hne_top (tsum_comp_le_tsum_of_injective hφ_mono.injective f)
    have hs_sub : Summable (fun r : ℕ ↦ (f (φ r)).toReal) := ENNReal.summable_toReal hsub_ne_top
    have hs_inv : Summable (fun r : ℕ ↦ (4 * ((r : ℝ) + 1))⁻¹) :=
      hs_sub.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ by
        dsimp only [f]
        rw [ENNReal.toReal_ofReal (norm_nonneg _)]
        exact hproj_ge r
    have hs1 : Summable (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹) :=
      (hs_inv.mul_left 4).congr fun r ↦ by field_simp
    exact Real.not_summable_natCast_inv <|
      (summable_nat_add_iff 1).mp (hs1.congr fun r ↦ by push_cast; rfl)
  exact top_unique (htsum_top ▸ le_iSup₂
    (f := fun (B : Set ℕ) _ ↦
      ∑' n : ℕ, ENNReal.ofReal ‖CombSpace.projCLM l2PrereqFamily B (x n)‖) A hA_cl)

/-- **Example 4.14(5)**: $X_{\mathcal{F}(\ell_2)}$ contains no isomorphic copy of $c_0$
(`ZOO-fin.tex:722`). -/
theorem not_containsCopy_zeroAtInfty_l2PrereqFamily :
    ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace l2PrereqFamily) :=
  (not_containsCopy_zeroAtInfty_iff_hasNoC0Property l2PrereqFamily).mpr
    hasNoC0Property_l2PrereqFamily

end Example414

end Papers.arxiv_2404_01733
