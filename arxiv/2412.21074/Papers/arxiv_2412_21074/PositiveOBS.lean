module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "Relatively uniformly continuous semigroups on ordered vector spaces",
   arXiv:2412.21074, https://arxiv.org/abs/2412.21074v1, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130556. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21074.DomainRegularity
public import Papers.arxiv_2412_21074.Localization

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Positive $C_0$-Semigroups on Ordered Banach Spaces (`arXiv:2412.21074v1`, Section 4b)

Formalization of the main localization theorems for positive $C_0$-semigroups on ordered Banach
spaces (`\label{ob0 to ruc0}` and `\label{localization at zero of onbd in OBS}`) from Section 4 of
E. Emelyanov, N. Erkurşun-Özcan, and S. Gorokhova, *Relatively uniformly continuous semigroups on
ordered vector spaces* (`arXiv:2412.21074v1`), together with an infinite-dimensional joint
non-vacuity witness on `NormedSpace.ContDiffIcc 0 1 0`:

- `isRucAtZero_of_isOrderBoundedAtZero`: every positive `C₀`-semigroup on
  an ordered Banach space with a closed generating cone that is order bounded at zero is `ruc` at
  zero (established without requiring cone normality).
- `isRuc_tfae_of_pos`: six-way equivalence between
  `IsRuc`, `IsRucAtZero`, `IsOrderContinuousAtZero`, `IsOrderBoundedAtZero`, compact-interval orbit
  order boundedness, and collective symmetric-interval order boundedness (established without
  requiring cone normality).
- `contDiffZeroNegId`, `contDiffZeroDampingSemigroup`, and `positiveOBS_infiniteDim_joint_witness`:
  infinite-dimensional joint non-vacuity witness on `NormedSpace.ContDiffIcc 0 1 0` (`C^0[0, 1]`).

## Main declarations

- `Papers.arxiv_2412_21074.isRucAtZero_of_isOrderBoundedAtZero`
- `Papers.arxiv_2412_21074.isRuc_tfae_of_pos`
- `Papers.arxiv_2412_21074.contDiffZeroNegId`,
  `Papers.arxiv_2412_21074.contDiffZeroDampingSemigroup`,
  `Papers.arxiv_2412_21074.positiveOBS_infiniteDim_joint_witness`

## Source correspondence (`main.tex`, `arXiv:2412.21074v1`)

- `\label{ob0 to ruc0}` (`main.tex:794`): `isRucAtZero_of_isOrderBoundedAtZero` (generalizes: omits
  unused cone-normality assumption).
- `\label{localization at zero of onbd in OBS}` (`main.tex:821`): `isRuc_tfae_of_pos` (generalizes:
  omits unused cone-normality assumption).

## Formalization Notes

None in `\label{ob0 to ruc0}` or `\label{localization at zero of onbd in OBS}` (see
`README.md#formalization-notes` and `DomainRegularity` for the preceding Section 4 lemmas).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_21074

open scoped NNReal Nat Topology
open Filter NormedSpace OrderedVectorSpace PaperLib.OrderedVectorSpace TauCeti.Semigroups

/-!
### Lemma 4.4 and Theorem 4.5
-/

section MainOBSLocalization

/-- A positive `C₀`-semigroup on an ordered Banach space with a closed generating cone that is
order bounded at zero (`IsOrderBoundedAtZero`) is `ruc` at zero (`IsRucAtZero`). -/
theorem isRucAtZero_of_isOrderBoundedAtZero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (hclosed : IsClosed {x : X | 0 ≤ x})
    (hgen : IsGeneratingCone X) (S : StronglyContinuousSemigroup X)
    (hpos : ∀ s : ℝ, 0 ≤ s → ∀ x : X, 0 ≤ x → 0 ≤ S.realOperator s x)
    (hobz : IsOrderBoundedAtZero (toRealLinearSemigroup S)) :
    IsRucAtZero (toRealLinearSemigroup S) := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  refine isRucAtZero_iff.mpr fun x ↦ ?_
  obtain ⟨x₀, hx₀_dom, hx₀_lim⟩ := exists_domain_seq_tendsto S x
  obtain ⟨j, _, u₀, α_u₀, _, hαu₀⟩ :=
    subseq_ruTendsto_of_tendsto hclosed hgen hx₀_lim id strictMono_id
  let y : ℕ → S.domain := fun n ↦ ⟨x₀ (j (α_u₀ n)), hx₀_dom (j (α_u₀ n))⟩
  have hy_bd : ∀ n : ℕ,
      -(((n + 1 : ℕ) : ℝ)⁻¹ • u₀) ≤ (y n : X) - x ∧
        (y n : X) - x ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u₀ := fun n ↦ hαu₀ n (α_u₀ n) le_rfl
  have hu₀_nn : 0 ≤ u₀ := RuTendstoWith.nonneg ⟨α_u₀, ‹_›, hαu₀⟩
  have hy_ruc : ∀ n : ℕ, ∃ u_n : X, 0 ≤ u_n ∧ RuTendstoWith
      (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ S.realOperator (OrderDual.ofDual h).1 (y n : X))
      (y n : X) u_n := fun n ↦ by
    obtain ⟨qn, hqn⟩ := ruTendsto_domain hclosed hgen S hpos (y n)
    exact ⟨qn, RuTendstoWith.nonneg hqn, hqn⟩
  choose un hun_nn hun_ruc using hy_ruc
  let regSeq : ℕ → X := Nat.rec u₀ fun n _ ↦ un n
  have hregSeq_nn : ∀ m : ℕ, 0 ≤ regSeq m := fun m ↦ by
    cases m with
    | zero => exact hu₀_nn
    | succ n => exact hun_nn n
  obtain ⟨w, hw0, hw_bd⟩ := exists_tsum_scaled_bound hclosed hregSeq_nn
  let c0 : ℝ := ((2 : ℝ) ^ (0 + 1) * (‖regSeq 0‖ + 1))⁻¹
  have hc0_pos : 0 < c0 := by positivity
  have hu₀_le_w : u₀ ≤ c0⁻¹ • w := by
    have h1 := smul_le_smul_of_nonneg_left (hw_bd 0) (inv_nonneg.mpr hc0_pos.le)
    change c0⁻¹ • (c0 • u₀) ≤ c0⁻¹ • w at h1
    rwa [smul_smul, inv_mul_cancel₀ hc0_pos.ne', one_smul] at h1
  let cw : X := c0⁻¹ • w
  have hcw_nn : 0 ≤ cw := smul_nonneg (inv_nonneg.mpr hc0_pos.le) hw0
  obtain ⟨s₀, hs₀, _, ⟨b, hb⟩⟩ := isOrderBoundedAtZero_iff.mp hobz cw
  obtain ⟨v, _, _, hbv⟩ := exists_nonneg_neg_le_le b
  have hScw : ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → S.realOperator s cw ≤ v := fun s hs hs_le ↦ by
    have hmem := hb ⟨s, ⟨hs, hs_le⟩, rfl⟩
    simpa only [toRealLinearSemigroup_apply] using hmem.trans hbv
  let ck : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ ((k + 1) + 1) * (‖regSeq (k + 1)‖ + 1))⁻¹
  have hck_pos : ∀ k : ℕ, 0 < ck k := fun k ↦ by positivity
  let factor : ℕ → ℕ := fun k ↦ Nat.ceil ((ck k)⁻¹ * c0) + 1
  let mSeq : ℕ → ℕ := fun k ↦ (k + 1) * factor k - 1
  have hmSeq_eq : ∀ k : ℕ, mSeq k + 1 = (k + 1) * factor k := fun k ↦ by
    have hpos : 1 ≤ (k + 1) * factor k := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos _)
    dsimp only [mSeq]
    omega
  let h₁ : ℕ → ℝ := fun k ↦
    min s₀ (OrderDual.ofDual ((hun_ruc k).choose (mSeq k))).1
  have h₁_pos : ∀ k : ℕ, 0 < h₁ k := fun k ↦
    lt_min hs₀ (OrderDual.ofDual ((hun_ruc k).choose (mSeq k))).2
  obtain ⟨hSeq, hhSeq_anti, hhSeq_pos, hhSeq_le⟩ := exists_antitone_pos_le h₁ h₁_pos
  refine ⟨v + cw + cw, fun k ↦ OrderDual.toDual ⟨hSeq k, hhSeq_pos k⟩,
    fun _ _ hmn ↦ hhSeq_anti hmn, fun k h hh ↦ ?_⟩
  let s : ℝ := (OrderDual.ofDual h).1
  have hs_pos : 0 < s := (OrderDual.ofDual h).2
  have hs_le1 : s ≤ h₁ k := (show s ≤ hSeq k from hh).trans (hhSeq_le k)
  have hs_le_s0 : s ≤ s₀ := hs_le1.trans (min_le_left _ _)
  have hs_le_mk : (hun_ruc k).choose (mSeq k) ≤ h :=
    show s ≤ (OrderDual.ofDual ((hun_ruc k).choose (mSeq k))).1 from
      hs_le1.trans (min_le_right _ _)
  let ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hε0 : 0 ≤ ε := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmono_S : Monotone (S.realOperator s) := fun a₁ a₂ ha ↦
    sub_nonneg.mp
      (by rw [← ContinuousLinearMap.map_sub]; exact hpos s hs_pos.le _ (sub_nonneg.mpr ha))
  have hy_cw : -(ε • cw) ≤ (y k : X) - x ∧ (y k : X) - x ≤ ε • cw := by
    have hsc := smul_le_smul_of_nonneg_left hu₀_le_w hε0
    exact ⟨(neg_le_neg hsc).trans (hy_bd k).1, (hy_bd k).2.trans hsc⟩
  have hSy_diff_lo : -(ε • v) ≤ S.realOperator s (x - (y k : X)) := by
    have hlo : -(ε • cw) ≤ x - (y k : X) := by
      rw [← neg_sub (y k : X) x]
      exact neg_le_neg hy_cw.2
    have h1 := hmono_S hlo
    rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul] at h1
    have hsc := smul_le_smul_of_nonneg_left (hScw s hs_pos.le hs_le_s0) hε0
    exact (neg_le_neg hsc).trans h1
  have hSy_diff_hi : S.realOperator s (x - (y k : X)) ≤ ε • v := by
    have hhi : x - (y k : X) ≤ ε • cw := by
      rw [← neg_sub (y k : X) x]
      exact neg_le.mp hy_cw.1
    have h2 := hmono_S hhi
    rw [ContinuousLinearMap.map_smul] at h2
    have hsc := smul_le_smul_of_nonneg_left (hScw s hs_pos.le hs_le_s0) hε0
    exact h2.trans hsc
  have hunk_le : un k ≤ ((ck k)⁻¹ * c0) • cw := by
    have h1 := smul_le_smul_of_nonneg_left (hw_bd (k + 1)) (inv_nonneg.mpr (hck_pos k).le)
    change (ck k)⁻¹ • (ck k • un k) ≤ (ck k)⁻¹ • w at h1
    rw [smul_smul, inv_mul_cancel₀ (hck_pos k).ne', one_smul] at h1
    simpa only [cw, smul_smul, mul_assoc, mul_inv_cancel₀ hc0_pos.ne', mul_one] using h1
  have hm_bd := (hun_ruc k).choose_spec.2 (mSeq k) h hs_le_mk
  have hscale_le : ((mSeq k + 1 : ℕ) : ℝ)⁻¹ * ((ck k)⁻¹ * c0) ≤ ε := by
    rw [hmSeq_eq k]
    have hf_pos : (0 : ℝ) < factor k := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hceil : (ck k)⁻¹ * c0 ≤ (factor k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    calc ((((k + 1) * factor k : ℕ) : ℝ)⁻¹) * ((ck k)⁻¹ * c0)
        = ((k + 1 : ℕ) : ℝ)⁻¹ * (((ck k)⁻¹ * c0) / (factor k : ℝ)) := by
          push_cast; field_simp
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hf_pos).mpr hceil) hε0
      _ = ε := mul_one ε
  have hm_cw : ((mSeq k + 1 : ℕ) : ℝ)⁻¹ • un k ≤ ε • cw := by
    have h1 := smul_le_smul_of_nonneg_left hunk_le
      (by positivity : (0 : ℝ) ≤ ((mSeq k + 1 : ℕ) : ℝ)⁻¹)
    rw [smul_smul] at h1
    have h2 : (((mSeq k + 1 : ℕ) : ℝ)⁻¹ * ((ck k)⁻¹ * c0)) • cw ≤ ε • cw :=
      sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hscale_le) hcw_nn)
    exact h1.trans h2
  have hmid_lo : -(ε • cw) ≤ S.realOperator s (y k : X) - (y k : X) :=
    (neg_le_neg hm_cw).trans hm_bd.1
  have hmid_hi : S.realOperator s (y k : X) - (y k : X) ≤ ε • cw :=
    hm_bd.2.trans hm_cw
  have hEq : toRealLinearSemigroup S s x - x =
      S.realOperator s (x - (y k : X)) +
        (S.realOperator s (y k : X) - (y k : X)) + ((y k : X) - x) := by
    simp only [toRealLinearSemigroup_apply, ContinuousLinearMap.map_sub]
    abel
  change -(ε • (v + cw + cw)) ≤ toRealLinearSemigroup S s x - x ∧
    toRealLinearSemigroup S s x - x ≤ ε • (v + cw + cw)
  rw [hEq, smul_add, smul_add, neg_add, neg_add]
  exact ⟨add_le_add (add_le_add hSy_diff_lo hmid_lo) hy_cw.1,
    add_le_add (add_le_add hSy_diff_hi hmid_hi) hy_cw.2⟩

/-- **OBS Localization Equivalence**: six-way equivalence characterizing `IsRuc` for a positive
`C₀`-semigroup `(S(s))_{s ≥ 0}` on an ordered Banach space with a closed generating cone. -/
theorem isRuc_tfae_of_pos {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (hclosed : IsClosed {x : X | 0 ≤ x})
    (hgen : IsGeneratingCone X) (S : StronglyContinuousSemigroup X)
    (hpos : ∀ s : ℝ, 0 ≤ s → ∀ x : X, 0 ≤ x → 0 ≤ S.realOperator s x) :
    List.TFAE
      [ IsRuc (toRealLinearSemigroup S),
        IsRucAtZero (toRealLinearSemigroup S),
        IsOrderContinuousAtZero (toRealLinearSemigroup S),
        IsOrderBoundedAtZero (toRealLinearSemigroup S),
        ∀ (x : X) (M : ℝ), 0 ≤ M →
          BddBelow ((fun h : ℝ ↦ S.realOperator h x) '' Set.Icc 0 M) ∧
            BddAbove ((fun h : ℝ ↦ S.realOperator h x) '' Set.Icc 0 M),
        ∀ (x : X), 0 ≤ x → ∀ (M : ℝ), 0 ≤ M →
          BddBelow (⋃ h ∈ Set.Icc 0 M, S.realOperator h '' Set.Icc (-x) x) ∧
            BddAbove (⋃ h ∈ Set.Icc 0 M, S.realOperator h '' Set.Icc (-x) x) ] := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  have htfae := isOrderBoundedAtZero_tfae_of_pos hgen
    (T := toRealLinearSemigroup S) (toRealLinearSemigroup_add S)
    (fun s hs x hx ↦ by simpa [toRealLinearSemigroup_apply] using hpos s hs x hx)
  tfae_have 1 → 2 := fun hruc ↦ hruc.isRucAtZero (toRealLinearSemigroup_zero S)
  tfae_have 2 → 3 := fun hruc0 ↦ isOrderContinuousAtZero_of_isClosed_of_isRucAtZero hclosed hruc0
  tfae_have 3 → 4 := fun hoc ↦ hoc.isOrderBoundedAtZero (toRealLinearSemigroup_zero S)
  tfae_have 4 → 2 := fun hobz ↦ isRucAtZero_of_isOrderBoundedAtZero hclosed hgen S hpos hobz
  tfae_have 2 → 1 := fun hruc0 ↦
    isRuc_of_isRucAtZero_of_pos (toRealLinearSemigroup_zero S) (toRealLinearSemigroup_add S) hruc0
      fun s hs x hx ↦ by simpa [toRealLinearSemigroup_apply] using hpos s hs x hx
  have h12 := htfae.out 1 2
  have h13 := htfae.out 1 3
  tfae_have 4 ↔ 5 := by simpa [toRealLinearSemigroup_def] using h12
  tfae_have 4 ↔ 6 := by simpa [toRealLinearSemigroup_def] using h13
  tfae_finish

end MainOBSLocalization

/-! ### Infinite-Dimensional Intended-Domain Joint Non-Vacuity Witness (`ContDiffIcc 0 1 0`) -/

section NonVacuityWitness

/-- Multiplication by `-t` as a bounded linear operator on `ContDiffIcc (0 : ℝ) 1 0`. -/
def contDiffZeroNegId : ContDiffIcc (0 : ℝ) 1 0 →L[ℝ] ContDiffIcc (0 : ℝ) 1 0 :=
  let negCoord : ContDiffIcc (0 : ℝ) 1 0 := ContDiffIcc.ofContDiff (fun t ↦ -t) contDiff_id.neg
  LinearMap.mkContinuous
    { toFun := fun f ↦ negCoord * f
      map_add' := fun f g ↦ mul_add negCoord f g
      map_smul' := fun c f ↦ by
        ext t
        change (-t.1) * (c * f t) = c * ((-t.1) * f t)
        ring }
    1
    fun f ↦ by
      rw [one_mul, ContDiffIcc.norm_of_le_zero (Or.inl rfl)]
      refine ContDiffIcc.derivBound_zero_le_of_forall_le (negCoord * f) (norm_nonneg f) fun t ↦ ?_
      have h1 : |-t.1| ≤ 1 := by
        rw [abs_neg, abs_of_nonneg t.2.1]
        exact t.2.2
      have h2 : |f t| ≤ ‖f‖ := by
        simpa only [Real.norm_eq_abs] using ContDiffIcc.norm_apply_le_norm f t
      change |-t.1 * f t| ≤ ‖f‖
      rw [abs_mul]
      calc |-t.1| * |f t| ≤ 1 * |f t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |f t| := one_mul _
        _ ≤ ‖f‖ := h2

/-- Multiplicative formula for `contDiffZeroNegId`. -/
theorem contDiffZeroNegId_def (f : ContDiffIcc (0 : ℝ) 1 0) :
    contDiffZeroNegId f = ContDiffIcc.ofContDiff (fun t ↦ -t) contDiff_id.neg * f := by
  rfl

@[simp]
theorem contDiffZeroNegId_apply (f : ContDiffIcc (0 : ℝ) 1 0) (t : Set.Icc (0 : ℝ) 1) :
    contDiffZeroNegId f t = (-t.1) * f t := by
  rfl

/-- The positive `C₀`-semigroup `(S(s) f)(t) = e^(-s t) f(t)` on `ContDiffIcc 0 1 0`. -/
def contDiffZeroDampingSemigroup :
    StronglyContinuousSemigroup (ContDiffIcc (0 : ℝ) 1 0) :=
  StronglyContinuousSemigroup.ofBounded contDiffZeroNegId

/-- Definitional unfolding of `contDiffZeroDampingSemigroup`. -/
theorem contDiffZeroDampingSemigroup_def :
    contDiffZeroDampingSemigroup =
      StronglyContinuousSemigroup.ofBounded contDiffZeroNegId := by
  rfl

@[simp]
theorem contDiffZeroDampingSemigroup_realOperator_apply {s : ℝ} (hs : 0 ≤ s)
    (f : ContDiffIcc (0 : ℝ) 1 0) (t : Set.Icc (0 : ℝ) 1) :
    contDiffZeroDampingSemigroup.realOperator s f t = Real.exp (-s * t.1) * f t := by
  rw [contDiffZeroDampingSemigroup_def,
    StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ hs]
  let evalCLM : ContDiffIcc (0 : ℝ) 1 0 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g t
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun g ↦ by
        change ‖g t‖ ≤ 1 * ‖g‖
        rw [one_mul]
        exact ContDiffIcc.norm_apply_le_norm g t
  let L : (ContDiffIcc (0 : ℝ) 1 0 →L[ℝ] ContDiffIcc (0 : ℝ) 1 0) →L[ℝ] ℝ :=
    evalCLM.comp (ContinuousLinearMap.apply ℝ (ContDiffIcc (0 : ℝ) 1 0) f)
  have hpow : ∀ n : ℕ, ((s • contDiffZeroNegId) ^ n) f t = (-s * t.1) ^ n * f t := fun n ↦ by
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
        smul_apply, contDiffZeroNegId_apply, smul_eq_mul, ih, pow_succ']
      ring
  have hsumL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • contDiffZeroNegId)).mapL L
  have hsumR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-s * t.1)).smul_const (f t)
  have hterm : ∀ n : ℕ,
      L ((n !⁻¹ : ℝ) • (s • contDiffZeroNegId) ^ n) = (n !⁻¹ : ℝ) • (-s * t.1) ^ n * f t :=
    fun n ↦ by
      change ((n !⁻¹ : ℝ) • ((s • contDiffZeroNegId) ^ n)) f t = _
      rw [smul_apply, smul_apply, smul_eq_mul, hpow n, smul_eq_mul, mul_assoc]
  have hsumL' : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (-s * t.1) ^ n * f t)
      (L (NormedSpace.exp (s • contDiffZeroNegId))) := by
    simpa only [hterm] using hsumL
  have hsumR' : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • (-s * t.1) ^ n * f t)
      (Real.exp (-s * t.1) * f t) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using hsumR
  exact hsumL'.unique hsumR'

private lemma not_finiteDimensional_contDiffIcc_zero_one :
    ¬ FiniteDimensional ℝ (ContDiffIcc (0 : ℝ) 1 0) := by
  intro hfin
  let p : ℕ → ℝ := fun n ↦ 3 / (2 : ℝ) ^ (n + 2)
  have hp_mem : ∀ n : ℕ, p n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    dsimp only [p]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  let tent : ℕ → ContDiffIcc (0 : ℝ) 1 0 := fun n ↦
    ContDiffIcc.equivContinuousMapZero.symm
      ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ max 0 (1 - (2 : ℝ) ^ (n + 2) * |t.1 - p n|), by fun_prop⟩
  have hdiag : ∀ n : ℕ, tent n ⟨p n, hp_mem n⟩ = 1 := fun n ↦ by
    change max 0 (1 - (2 : ℝ) ^ (n + 2) * |p n - p n|) = 1
    simp
  have hoff : ∀ {m n : ℕ}, m ≠ n → tent m ⟨p n, hp_mem n⟩ = 0 := fun {m n} hne ↦ by
    change max 0 (1 - (2 : ℝ) ^ (m + 2) * |p n - p m|) = 0
    refine max_eq_left (sub_nonpos.mpr ?_)
    have hpow : (1 : ℝ) / (2 : ℝ) ^ (m + 2) ≤ |p n - p m| := by
      rcases hne.lt_or_gt with hlt | hgt
      · have h2le : (2 : ℝ) ^ (m + 3) ≤ (2 : ℝ) ^ (n + 2) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : m + 3 ≤ n + 2)
        have hpn : p n ≤ 3 / (2 : ℝ) ^ (m + 3) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h2le
        have hstep : 3 / (2 : ℝ) ^ (m + 3) + 1 / (2 : ℝ) ^ (m + 2) ≤ p m := by
          have hpow1 : (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 2) := by rw [pow_succ]; ring
          have h52 : (5 / 2 : ℝ) / (2 : ℝ) ^ (m + 2) ≤ 3 / (2 : ℝ) ^ (m + 2) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          have heq : 3 / (2 : ℝ) ^ (m + 3) + 1 / (2 : ℝ) ^ (m + 2) =
              (5 / 2 : ℝ) / (2 : ℝ) ^ (m + 2) := by
            rw [hpow1]
            ring
          change _ ≤ 3 / (2 : ℝ) ^ (m + 2)
          exact heq.symm ▸ h52
        have hsub : 1 / (2 : ℝ) ^ (m + 2) ≤ p m - p n := by linarith
        exact hsub.trans (le_abs.mpr (Or.inr (by linarith)))
      · have h2le : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : n + 2 ≤ m + 1)
        have hpn : 3 / (2 : ℝ) ^ (m + 1) ≤ p n :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h2le
        have hstep : p m + 1 / (2 : ℝ) ^ (m + 2) ≤ 3 / (2 : ℝ) ^ (m + 1) := by
          have hpow1 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
          have h23 : (2 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 3 / (2 : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          have heq : p m + 1 / (2 : ℝ) ^ (m + 2) = (2 : ℝ) / (2 : ℝ) ^ (m + 1) := by
            change 3 / (2 : ℝ) ^ (m + 2) + 1 / (2 : ℝ) ^ (m + 2) = _
            rw [hpow1]
            ring
          exact heq.symm ▸ h23
        have hsub : 1 / (2 : ℝ) ^ (m + 2) ≤ p n - p m := by linarith
        exact hsub.trans (le_abs_self _)
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2 : ℝ) ^ (m + 2))
    rwa [mul_one_div_cancel (by positivity : (2 : ℝ) ^ (m + 2) ≠ 0)] at hmul
  have hli : LinearIndependent ℝ tent := by
    refine linearIndependent_iff'.mpr fun s g hsum m hm ↦ ?_
    let evalHom : ContDiffIcc (0 : ℝ) 1 0 →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f ⟨p m, hp_mem m⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hev := congrArg evalHom hsum
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, evalHom, LinearMap.coe_mk,
      AddHom.coe_mk] at hev
    rw [Finset.sum_eq_single m (fun k _ hkm ↦ by rw [hoff hkm, mul_zero])
      (fun hnot ↦ (hnot hm).elim), hdiag m, mul_one] at hev
    exact hev
  exact Module.Finite.not_linearIndependent_of_infinite tent hli

/-- **Intended-domain joint non-vacuity witness**: `ContDiffIcc 0 1 0` is an infinite-dimensional
ordered Banach space with a closed generating normal cone, and `contDiffZeroDampingSemigroup` is a
non-identity positive `C₀`-semigroup jointly satisfying all hypotheses and equivalent conditions of
`isRuc_tfae_of_pos`. -/
theorem positiveOBS_infiniteDim_joint_witness :
    ¬ FiniteDimensional ℝ (ContDiffIcc (0 : ℝ) 1 0) ∧
    IsClosed {f : ContDiffIcc (0 : ℝ) 1 0 | 0 ≤ f} ∧
    IsGeneratingCone (ContDiffIcc (0 : ℝ) 1 0) ∧
    IsNormalCone (ContDiffIcc (0 : ℝ) 1 0) ∧
    contDiffZeroDampingSemigroup.realOperator 1 ≠
      ContinuousLinearMap.id ℝ (ContDiffIcc (0 : ℝ) 1 0) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ f : ContDiffIcc (0 : ℝ) 1 0, 0 ≤ f →
      0 ≤ contDiffZeroDampingSemigroup.realOperator s f) ∧
    IsRuc (toRealLinearSemigroup contDiffZeroDampingSemigroup) ∧
    IsRucAtZero (toRealLinearSemigroup contDiffZeroDampingSemigroup) ∧
    IsOrderContinuousAtZero (toRealLinearSemigroup contDiffZeroDampingSemigroup) ∧
    IsOrderBoundedAtZero (toRealLinearSemigroup contDiffZeroDampingSemigroup) := by
  have hclosed : IsClosed {f : ContDiffIcc (0 : ℝ) 1 0 | 0 ≤ f} :=
    orderClosedTopology_iff_isClosed_nonneg.mp inferInstance
  have hpos : ∀ s : ℝ, 0 ≤ s → ∀ f : ContDiffIcc (0 : ℝ) 1 0, 0 ≤ f →
      0 ≤ contDiffZeroDampingSemigroup.realOperator s f := fun s hs f hf t ↦ by
    rw [contDiffZeroDampingSemigroup_realOperator_apply hs]
    exact mul_nonneg (Real.exp_pos _).le (hf t)
  have hne : contDiffZeroDampingSemigroup.realOperator 1 ≠
      ContinuousLinearMap.id ℝ (ContDiffIcc (0 : ℝ) 1 0) := by
    intro heq
    have hpt := congrArg (fun T : ContDiffIcc (0 : ℝ) 1 0 →L[ℝ] ContDiffIcc (0 : ℝ) 1 0 ↦
      T 1 ⟨1, zero_le_one, le_rfl⟩) heq
    rw [contDiffZeroDampingSemigroup_realOperator_apply zero_le_one] at hpt
    change Real.exp (-1 * 1) * 1 = 1 at hpt
    simp only [mul_one] at hpt
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hobz : IsOrderBoundedAtZero (toRealLinearSemigroup contDiffZeroDampingSemigroup) :=
    isOrderBoundedAtZero_iff.mpr fun f ↦ by
      refine ⟨1, zero_lt_one, ⟨-(ContDiffIcc.const ‖f‖), ?_⟩, ⟨ContDiffIcc.const ‖f‖, ?_⟩⟩
      · rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩ t
        simp only [toRealLinearSemigroup_apply, contDiffZeroDampingSemigroup_realOperator_apply hs0]
        change -‖f‖ ≤ Real.exp (-s * t.1) * f t
        have hexp_le : Real.exp (-s * t.1) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs0, t.2.1])
        have hexp0 : 0 ≤ Real.exp (-s * t.1) := (Real.exp_pos _).le
        have hlo : -‖f‖ ≤ f t := by
          simpa only [Real.norm_eq_abs] using
            (abs_le.mp (ContDiffIcc.norm_apply_le_norm f t)).1
        calc -‖f‖ ≤ -(Real.exp (-s * t.1) * ‖f‖) :=
              neg_le_neg (mul_le_of_le_one_left (norm_nonneg f) hexp_le)
          _ = Real.exp (-s * t.1) * (-‖f‖) := by ring
          _ ≤ Real.exp (-s * t.1) * f t := mul_le_mul_of_nonneg_left hlo hexp0
      · rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩ t
        simp only [toRealLinearSemigroup_apply, contDiffZeroDampingSemigroup_realOperator_apply hs0]
        change Real.exp (-s * t.1) * f t ≤ ‖f‖
        have hexp_le : Real.exp (-s * t.1) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs0, t.2.1])
        have hexp0 : 0 ≤ Real.exp (-s * t.1) := (Real.exp_pos _).le
        have hhi : f t ≤ ‖f‖ := by
          simpa only [Real.norm_eq_abs] using
            (abs_le.mp (ContDiffIcc.norm_apply_le_norm f t)).2
        calc Real.exp (-s * t.1) * f t ≤ Real.exp (-s * t.1) * ‖f‖ :=
              mul_le_mul_of_nonneg_left hhi hexp0
          _ ≤ ‖f‖ := mul_le_of_le_one_left (norm_nonneg f) hexp_le
  have htfae := isRuc_tfae_of_pos hclosed ContDiffIcc.isGeneratingCone
    contDiffZeroDampingSemigroup hpos
  have hruc : IsRuc (toRealLinearSemigroup contDiffZeroDampingSemigroup) :=
    (htfae.out 4 1).mp hobz
  have hruc0 : IsRucAtZero (toRealLinearSemigroup contDiffZeroDampingSemigroup) :=
    (htfae.out 4 2).mp hobz
  have hoc0 : IsOrderContinuousAtZero (toRealLinearSemigroup contDiffZeroDampingSemigroup) :=
    (htfae.out 4 3).mp hobz
  exact ⟨not_finiteDimensional_contDiffIcc_zero_one, hclosed, ContDiffIcc.isGeneratingCone,
    ContDiffIcc.isNormalCone_zero, hne, hpos, hruc, hruc0, hoc0, hobz⟩

end NonVacuityWitness

end Papers.arxiv_2412_21074
