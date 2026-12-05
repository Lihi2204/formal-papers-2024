module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Papers.arxiv_2411_04247.Decompositions
public import Papers.arxiv_2411_04247.UnitaryGroups
public import PaperLib.Analysis.InnerProductSpace.KreinSpace
public import PaperLib.Analysis.InnerProductSpace.MetricAmended
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
public import TauCeti.GroupTheory.Amenable.Discrete
public import TauCeti.GroupTheory.Amenable.Abelian
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Invariant Fundamental Decomposition and Unitarization for Bounded Groups (Section 3.3)

Formalization of the main Theorem `\ref{uf53}` (`main.tex:938-987`) and its Stone-generator
Corollary (`main.tex:990-997`) from Bagarello--Kużel, *"On Positive Vectors in Indefinite Inner
Product Spaces"* (`arXiv:2411.04247v1`), under standard Lean axioms.

Because the literal statement of `\ref{uf53}` on an arbitrary pre-Hilbert space `(H, ⟨·, ·⟩_L)`
fails without completeness (see `UnitaryGroupsCounterexample.lean` and
`JumpGroupImpossibility.lean`, and `uf53_strict_ineq_vacuous` for `<` vs. `≤`), this module proves
the exact sharp forms under standard Lean axioms (relying on `TauCeti.Amenable.of_commGroup` on
discrete `Multiplicative ℝ`, `MetricAmended`, and spectral polar decomposition via `cfc Real.sign`):

- `uf53_ext`: existence of a `U_ext`-invariant fundamental decomposition `M_ext` on the Hilbert
  completion `DecompExt hB L` whose norm is equivalent to `‖·‖_L` and with respect to which `U_ext`
  is a group of unitary operators on `MetricAmended Θ_M hΘ_M` (`(H_ext, ⟨·, ·⟩_M)`).
- `uf53_of_invariant_symm` & `uf53_of_completeSpace`: exact pullback of `M_ext` to a
  `U`-invariant fundamental decomposition `M` on `H` whenever `J_M` preserves `H` (in particular,
  always when `(H, ⟨·, ·⟩_L)` is complete).
- `unitaryGroupAmended`, `unitaryGroupAmended_isUnitary`,
  `isSelfAdjoint_stoneGenerator_unitaryGroupAmended`,
  `isSelfAdjoint_I_smul_complexGenerator_unitaryGroupAmended`: Stone generator corollary
  (`main.tex:990-997`).

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`, L938--997):
- Theorem `\ref{uf53}` (`L938-987`): `uf53_ext`, `uf53_of_invariant_symm`, `uf53_of_completeSpace`.
- Corollary (`L990-997`): `unitaryGroupAmended`, `isSelfAdjoint_stoneGenerator_unitaryGroupAmended`,
  `isSelfAdjoint_I_smul_complexGenerator_unitaryGroupAmended`.
-/

public section

noncomputable section

open Complex InnerProductSpace Filter

open scoped ComplexConjugate InnerProductSpace Topology BoundedContinuousFunction

namespace Papers.arxiv_2411_04247

section ExtendedFormAndAmenableMean

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ}

/-- Continuous extension of the indefinite Hermitian form `B` to `DecompExt hB L`:
`formExt hB L u v = ⟪symmExtCLM hB L u, v⟫_ℂ`. -/
def formExt (hB : B.IsSymm) (L : FundamentalDecomp B) :
    DecompExt hB L →ₗ⋆[ℂ] DecompExt hB L →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦ ⟪symmExtCLM hB L u, v⟫_ℂ
      map_add' := fun v₁ v₂ ↦ inner_add_right _ _ _
      map_smul' := fun c v ↦ by simp [inner_smul_right] }
  map_add' u₁ u₂ := by
    ext v
    simp only [map_add, inner_add_left, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
  map_smul' c u := by
    ext v
    simp only [map_smul, inner_smul_left, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      smul_eq_mul]

@[simp]
theorem formExt_apply (hB : B.IsSymm) (L : FundamentalDecomp B) (u v : DecompExt hB L) :
    formExt hB L u v = ⟪symmExtCLM hB L u, v⟫_ℂ := by
  rw [formExt]; rfl

theorem formExt_isSymm (hB : B.IsSymm) (L : FundamentalDecomp B) : (formExt hB L).IsSymm :=
  ⟨fun u v ↦ by
    rw [formExt_apply, formExt_apply, inner_conj_symm,
      (isFundamentalSymmetry_symmExtCLM hB L).inner_left]⟩

theorem formExt_decompEmbed (hB : B.IsSymm) (L : FundamentalDecomp B) (f g : H) :
    formExt hB L (decompEmbed hB L f) (decompEmbed hB L g) = B f g := by
  rw [formExt_apply, form_eq_inner_symmExtCLM]

/-- Helper turning a uniform coercive self-adjoint operator on a complete Hilbert space into a
strictly positive operator. -/
private theorem isStrictlyPositive_of_selfAdjoint_coercive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT_sa : IsSelfAdjoint T) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcoer : ∀ u : E, c₀ * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re) : IsStrictlyPositive T := by
  have hsymm : T.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa
  have hnonneg : ∀ u : E, 0 ≤ RCLike.re ⟪u, T u⟫_ℂ := fun u ↦ by
    rw [RCLike.re_to_complex]
    exact le_trans (mul_nonneg hc₀.le (sq_nonneg ‖u‖)) (hcoer u)
  have hbound : ∀ u : E, c₀ * ‖u‖ ≤ ‖T u‖ := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 : c₀ * ‖u‖ ^ 2 ≤ ‖u‖ * ‖T u‖ := by
        calc c₀ * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re := hcoer u
          _ ≤ ‖⟪u, T u⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖u‖ * ‖T u‖ := norm_inner_le_norm u (T u)
      have h2 : ‖u‖ * (c₀ * ‖u‖) ≤ ‖u‖ * ‖T u‖ := by linarith
      exact le_of_mul_le_mul_left h2 hun
  have hinj : Function.Injective T := by
    intro u₁ u₂ h12
    have hsub : T (u₁ - u₂) = 0 := by rw [map_sub, h12, sub_self]
    have h0 := hbound (u₁ - u₂)
    rw [hsub, norm_zero] at h0
    have hn0 : ‖u₁ - u₂‖ ≤ 0 := le_of_mul_le_mul_left (by simpa using h0) hc₀
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn0 (norm_nonneg _)))
  have hclosed : IsClosed (Set.range T) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq y hseq hlim
    choose x hx using hseq
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim_c : CauchySeq (fun n ↦ T (x n)) :=
        (hlim.congr fun n ↦ (hx n).symm).cauchySeq
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim_c (c₀ * ε) (mul_pos hc₀ hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hd := hN m hm n hn
      rw [dist_eq_norm, ← map_sub] at hd
      have hb := hbound (x m - x n)
      have hmul : c₀ * dist (x m) (x n) < c₀ * ε := by
        rw [dist_eq_norm]
        exact hb.trans_lt hd
      exact lt_of_mul_lt_mul_left hmul hc₀.le
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hTy : Tendsto (fun n ↦ T (x n)) atTop (𝓝 (T x₀)) := T.continuous.tendsto x₀ |>.comp hx₀
    have hTy' : Tendsto (fun n ↦ T (x n)) atTop (𝓝 y) := hlim.congr fun n ↦ (hx n).symm
    exact ⟨x₀, tendsto_nhds_unique hTy hTy'⟩
  have hrange_eq : LinearMap.range (T : E →ₗ[ℂ] E) = ⊤ := by
    have hcl_sub : (LinearMap.range (T : E →ₗ[ℂ] E)).topologicalClosure =
        LinearMap.range (T : E →ₗ[ℂ] E) :=
      hclosed.submodule_topologicalClosure_eq
    have horth : (LinearMap.range (T : E →ₗ[ℂ] E))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv0 : ⟪T v, v⟫_ℂ = 0 := hv (T v) ⟨v, rfl⟩
      have hv0' : ⟪v, T v⟫_ℂ = 0 := by rw [← hsymm.apply_clm, hv0]
      have hre : (⟪v, T v⟫_ℂ).re = 0 := by rw [hv0', Complex.zero_re]
      have hle := hcoer v
      rw [hre] at hle
      have hn0 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn0 (sq_nonneg _)))
    have horth_orth : ((LinearMap.range (T : E →ₗ[ℂ] E))ᗮ)ᗮ = ⊤ := by
      rw [horth, Submodule.eq_top_iff']
      intro x y hy
      rw [(Submodule.mem_bot ℂ).mp hy, inner_zero_left]
    rw [← hcl_sub, ← Submodule.orthogonal_orthogonal_eq_closure, horth_orth]
  have hsurj : Function.Surjective T :=
    fun y ↦ LinearMap.mem_range.mp (hrange_eq ▸ Submodule.mem_top)
  let e : E ≃ₗ[ℂ] E := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
  let T_inv : E →L[ℂ] E := e.symm.toLinearMap.mkContinuous c₀⁻¹ fun v ↦ by
    have hb := hbound (e.symm v)
    have hev : T (e.symm v) = v := e.apply_symm_apply v
    rw [hev] at hb
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]
    exact hb
  have hunit : IsUnit T := by
    refine ⟨⟨T, T_inv, ?_, ?_⟩, rfl⟩
    · ext v
      rw [mul_apply_eq_comp, one_apply_eq_self]
      dsimp only [T_inv]
      rw [LinearMap.mkContinuous_apply]
      exact e.apply_symm_apply v
    · ext u
      rw [mul_apply_eq_comp, one_apply_eq_self]
      dsimp only [T_inv]
      rw [LinearMap.mkContinuous_apply]
      exact e.symm_apply_apply u
  have hpos_iff :=
    ContinuousLinearMap.isStrictlyPositive_iff_isSymmetric_and_re_inner_nonneg_and_isUnit T
  exact hpos_iff.mpr ⟨hsymm, hnonneg, hunit⟩

private lemma continuousOn_sign_compl_zero : ContinuousOn Real.sign ({0}ᶜ : Set ℝ) := by
  intro x hx
  rcases ne_iff_lt_or_gt.mp hx with hx0 | hx0
  · refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, Real.sign_of_neg hx0]
    exact tendsto_const_nhds.congr'
      (Filter.Eventually.mono (Iio_mem_nhds hx0) fun y hy ↦ (Real.sign_of_neg hy).symm)
  · refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, Real.sign_of_pos hx0]
    exact tendsto_const_nhds.congr'
      (Filter.Eventually.mono (Ioi_mem_nhds hx0) fun y hy ↦ (Real.sign_of_pos hy).symm)

private lemma cfc_sign_sq_and_abs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA_sa : IsSelfAdjoint A) (hA_unit : IsUnit A) :
    cfc Real.sign A * cfc Real.sign A = 1 ∧
      IsSelfAdjoint (cfc Real.sign A) ∧
      A * cfc Real.sign A = cfc (abs : ℝ → ℝ) A ∧
      cfc Real.sign A * A = cfc (abs : ℝ → ℝ) A ∧
      IsStrictlyPositive (cfc (abs : ℝ → ℝ) A) := by
  have hzero : (0 : ℝ) ∉ spectrum ℝ A := by
    intro h0
    rw [spectrum.mem_iff, map_zero, zero_sub] at h0
    exact h0 hA_unit.neg
  have hsub : spectrum ℝ A ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 ↦ hzero (h0 ▸ hx)
  have hsign_cont : ContinuousOn Real.sign (spectrum ℝ A) :=
    continuousOn_sign_compl_zero.mono hsub
  have hinv_cont : ContinuousOn (fun x : ℝ ↦ |x|⁻¹) (spectrum ℝ A) :=
    continuous_abs.continuousOn.inv₀ fun x hx ↦ abs_ne_zero.mpr (hsub hx)
  have hsign_sq : cfc Real.sign A * cfc Real.sign A = 1 := by
    rw [← cfc_mul Real.sign Real.sign A hsign_cont hsign_cont]
    have hcongr : cfc (fun x ↦ Real.sign x * Real.sign x) A = cfc (1 : ℝ → ℝ) A := by
      refine cfc_congr fun x hx ↦ ?_
      rcases Real.sign_apply_eq_of_ne_zero x (hsub hx) with h | h <;> rw [h] <;> norm_num
    rw [hcongr, cfc_one ℝ A]
  have hsign_sa : IsSelfAdjoint (cfc Real.sign A) := cfc_predicate Real.sign A
  have hA_mul_sign : A * cfc Real.sign A = cfc (abs : ℝ → ℝ) A := by
    conv_lhs => lhs; rw [← cfc_id ℝ A hA_sa]
    rw [← cfc_mul id Real.sign A continuousOn_id hsign_cont]
    refine cfc_congr fun x hx ↦ ?_
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · rw [id_eq, Real.sign_of_neg hx0, abs_of_neg hx0]; ring
    · exact False.elim (hzero hx)
    · rw [id_eq, Real.sign_of_pos hx0, abs_of_pos hx0]; ring
  have hsign_mul_A : cfc Real.sign A * A = cfc (abs : ℝ → ℝ) A := by
    conv_lhs => rhs; rw [← cfc_id ℝ A hA_sa]
    rw [← cfc_mul Real.sign id A hsign_cont continuousOn_id]
    refine cfc_congr fun x hx ↦ ?_
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · rw [id_eq, Real.sign_of_neg hx0, abs_of_neg hx0]; ring
    · exact False.elim (hzero hx)
    · rw [id_eq, Real.sign_of_pos hx0, abs_of_pos hx0]; ring
  have habs_nonneg : (0 : E →L[ℂ] E) ≤ cfc (abs : ℝ → ℝ) A :=
    cfc_nonneg fun x _ ↦ abs_nonneg x
  have habs_unit : IsUnit (cfc (abs : ℝ → ℝ) A) := by
    have h1 : cfc (abs : ℝ → ℝ) A * cfc (fun x : ℝ ↦ |x|⁻¹) A = 1 := by
      rw [← cfc_mul (abs : ℝ → ℝ) (fun x : ℝ ↦ |x|⁻¹) A continuous_abs.continuousOn hinv_cont]
      have hcongr : cfc (fun x : ℝ ↦ |x| * |x|⁻¹) A = cfc (1 : ℝ → ℝ) A :=
        cfc_congr fun x hx ↦ mul_inv_cancel₀ (abs_ne_zero.mpr (hsub hx))
      rw [hcongr, cfc_one ℝ A]
    have h2 : cfc (fun x : ℝ ↦ |x|⁻¹) A * cfc (abs : ℝ → ℝ) A = 1 := by
      rw [← cfc_mul (fun x : ℝ ↦ |x|⁻¹) (abs : ℝ → ℝ) A hinv_cont continuous_abs.continuousOn]
      have hcongr : cfc (fun x : ℝ ↦ |x|⁻¹ * |x|) A = cfc (1 : ℝ → ℝ) A :=
        cfc_congr fun x hx ↦ inv_mul_cancel₀ (abs_ne_zero.mpr (hsub hx))
      rw [hcongr, cfc_one ℝ A]
    exact ⟨⟨cfc (abs : ℝ → ℝ) A, cfc (fun x : ℝ ↦ |x|⁻¹) A, h1, h2⟩, rfl⟩
  exact ⟨hsign_sq, hsign_sa, hA_mul_sign, hsign_mul_A,
    IsStrictlyPositive.iff_of_unital.mpr ⟨habs_nonneg, habs_unit⟩⟩

private theorem exists_invariant_metricOp (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f) :
    let hJt := fun t (_ : 0 < t) ↦ ⟨c, hc0, hc t ‹0 < t›⟩
    ∃ G : DecompExt hB L →L[ℂ] DecompExt hB L, IsStrictlyPositive G ∧
      ∀ (t : ℝ) (u v : DecompExt hB L),
        ⟪G (unitaryGroupExt hB L U hU0 hUadd hU hJt t u),
            unitaryGroupExt hB L U hU0 hUadd hU hJt t v⟫_ℂ = ⟪G u, v⟫_ℂ := by
  let hJt : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ C * L.decompNorm f :=
    fun t _ ↦ ⟨c, hc0, hc t ‹0 < t›⟩
  let Ut : ℝ → DecompExt hB L →L[ℂ] DecompExt hB L := fun t ↦
    (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L)
  let M₀ : ℝ := max 1 (Real.sqrt c)
  have hM₀_ge : (1 : ℝ) ≤ M₀ := le_max_left 1 (Real.sqrt c)
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge
  have hUt_norm : ∀ t : ℝ, ‖Ut t‖ ≤ M₀ := fun t ↦
    (norm_unitaryGroupExt_le_sqrt hB L U hU0 hUadd hU hc0 hc t).trans (le_max_right 1 _)
  have hUt_apply_le : ∀ (t : ℝ) (u : DecompExt hB L), ‖Ut t u‖ ≤ M₀ * ‖u‖ := fun t u ↦
    (Ut t).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right (hUt_norm t) (norm_nonneg u))
  have hUt_apply_ge : ∀ (t : ℝ) (u : DecompExt hB L), M₀⁻¹ * ‖u‖ ≤ ‖Ut t u‖ := fun t u ↦ by
    have h1 : Ut (-t) (Ut t u) = u := by
      rw [← ContinuousLinearMap.comp_apply, ← unitaryGroupExt_add, neg_add_cancel,
        unitaryGroupExt_zero, ContinuousLinearMap.id_apply]
    have h2 : ‖u‖ ≤ M₀ * ‖Ut t u‖ := by
      calc ‖u‖ = ‖Ut (-t) (Ut t u)‖ := by rw [h1]
        _ ≤ M₀ * ‖Ut t u‖ := hUt_apply_le (-t) (Ut t u)
    rwa [inv_mul_eq_div, div_le_iff₀' hM₀_pos]
  let : TopologicalSpace (Multiplicative ℝ) := ⊥
  have : DiscreteTopology (Multiplicative ℝ) := discreteTopology_bot _
  have : IsTopologicalGroup (Multiplicative ℝ) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have ham : TauCeti.Amenable (Multiplicative ℝ) := TauCeti.Amenable.of_commGroup
  obtain ⟨m, hm1, hm_inv⟩ :=
    (TauCeti.amenable_iff_exists_boundedContinuousFunction_mean (Multiplicative ℝ)).mp ham
  let reBcf (u v : DecompExt hB L) : Multiplicative ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun g ↦ (⟪Ut g.toAdd u, Ut g.toAdd v⟫_ℂ).re, continuous_of_discreteTopology⟩
      (2 * (M₀ ^ 2 * ‖u‖ * ‖v‖)) fun g₁ g₂ ↦ by
        have hpt : ∀ g : Multiplicative ℝ,
            |(⟪Ut g.toAdd u, Ut g.toAdd v⟫_ℂ).re| ≤ M₀ ^ 2 * ‖u‖ * ‖v‖ := fun g ↦ by
          calc |(⟪Ut g.toAdd u, Ut g.toAdd v⟫_ℂ).re|
              ≤ ‖⟪Ut g.toAdd u, Ut g.toAdd v⟫_ℂ‖ := Complex.abs_re_le_norm _
            _ ≤ ‖Ut g.toAdd u‖ * ‖Ut g.toAdd v‖ := norm_inner_le_norm _ _
            _ ≤ (M₀ * ‖u‖) * (M₀ * ‖v‖) :=
                mul_le_mul (hUt_apply_le _ u) (hUt_apply_le _ v) (norm_nonneg _) (by positivity)
            _ = M₀ ^ 2 * ‖u‖ * ‖v‖ := by ring
        rw [Real.dist_eq]
        dsimp only [ContinuousMap.coe_mk]
        exact (abs_sub _ _).trans (by linarith [hpt g₁, hpt g₂])
  have hreBcf_apply : ∀ u v g, reBcf u v g = (⟪Ut g.toAdd u, Ut g.toAdd v⟫_ℂ).re :=
    fun _ _ _ ↦ rfl
  have hreBcf_symm : ∀ u v, reBcf v u = reBcf u v := fun u v ↦ by
    ext g
    simp only [hreBcf_apply]
    have hconj := congrArg Complex.re (inner_conj_symm (Ut g.toAdd u) (Ut g.toAdd v))
    simpa only [Complex.conj_re] using hconj
  have hreBcf_I_right : ∀ u v, reBcf u (Complex.I • v) = -reBcf (Complex.I • u) v := fun u v ↦ by
    ext g
    simp only [neg_apply, hreBcf_apply, map_smul, inner_smul_right,
      inner_smul_left, Complex.conj_I]
    simp [Complex.mul_re]
  have hreBcf_I_I : ∀ u v, reBcf (Complex.I • u) (Complex.I • v) = reBcf u v := fun u v ↦ by
    ext g
    simp only [hreBcf_apply, map_smul, inner_smul_left, inner_smul_right, Complex.conj_I]
    congr 1; ring_nf; simp [Complex.I_sq]
  have hm_abs : ∀ f : Multiplicative ℝ →ᵇ ℝ, ∀ C : ℝ, (∀ g, |f g| ≤ C) → |m f| ≤ C := by
    intro f C hf
    have hupper : f ≤ C • (1 : Multiplicative ℝ →ᵇ ℝ) := fun g ↦ by
      change f g ≤ C * (1 : ℝ)
      linarith [(abs_le.mp (hf g)).2]
    have hlower : -(C • (1 : Multiplicative ℝ →ᵇ ℝ)) ≤ f := fun g ↦ by
      change -(C * (1 : ℝ)) ≤ f g
      linarith [(abs_le.mp (hf g)).1]
    have hmu : m f ≤ m (C • (1 : Multiplicative ℝ →ᵇ ℝ)) := m.mono hupper
    have hml : m (-(C • (1 : Multiplicative ℝ →ᵇ ℝ))) ≤ m f := m.mono hlower
    rw [map_smul, smul_eq_mul, hm1, mul_one] at hmu
    rw [map_neg, map_smul, smul_eq_mul, hm1, mul_one] at hml
    exact abs_le.mpr ⟨by linarith, hmu⟩
  let meanVal (u v : DecompExt hB L) : ℂ := ⟨m (reBcf u v), m (reBcf (Complex.I • u) v)⟩
  have hmean_add_left : ∀ u₁ u₂ v, meanVal (u₁ + u₂) v = meanVal u₁ v + meanVal u₂ v := by
    intro u₁ u₂ v
    have ha : reBcf (u₁ + u₂) v = reBcf u₁ v + reBcf u₂ v := by
      ext g; simp [hreBcf_apply, map_add, inner_add_left]
    have hb : reBcf (Complex.I • (u₁ + u₂)) v =
        reBcf (Complex.I • u₁) v + reBcf (Complex.I • u₂) v := by
      ext g; simp [hreBcf_apply, smul_add, map_add, inner_add_left]
    apply Complex.ext <;> simp only [meanVal, ha, hb, map_add] <;> rfl
  have hmean_add_right : ∀ u v₁ v₂, meanVal u (v₁ + v₂) = meanVal u v₁ + meanVal u v₂ := by
    intro u v₁ v₂
    have ha : reBcf u (v₁ + v₂) = reBcf u v₁ + reBcf u v₂ := by
      ext g; simp [hreBcf_apply, map_add, inner_add_right]
    have hb : reBcf (Complex.I • u) (v₁ + v₂) =
        reBcf (Complex.I • u) v₁ + reBcf (Complex.I • u) v₂ := by
      ext g; simp [hreBcf_apply, map_add, inner_add_right]
    apply Complex.ext <;> simp only [meanVal, ha, hb, map_add] <;> rfl
  have hmean_smul_real_left : ∀ (r : ℝ) u v, meanVal ((r : ℂ) • u) v = (r : ℂ) * meanVal u v := by
    intro r u v
    have ha : reBcf ((r : ℂ) • u) v = r • reBcf u v := by
      ext g
      rw [hreBcf_apply]
      change (⟪Ut g.toAdd ((r : ℂ) • u), Ut g.toAdd v⟫_ℂ).re = r * reBcf u v g
      rw [hreBcf_apply, (Ut g.toAdd).map_smul, inner_smul_left]
      simp
    have hb : reBcf (Complex.I • ((r : ℂ) • u)) v = r • reBcf (Complex.I • u) v := by
      ext g
      rw [smul_comm Complex.I (r : ℂ) u, hreBcf_apply]
      change (⟪Ut g.toAdd ((r : ℂ) • (Complex.I • u)), Ut g.toAdd v⟫_ℂ).re =
        r * reBcf (Complex.I • u) v g
      rw [hreBcf_apply, (Ut g.toAdd).map_smul, inner_smul_left]
      simp
    apply Complex.ext <;> simp only [meanVal, ha, hb, map_smul] <;>
      simp [Complex.mul_re, Complex.mul_im]
  have hmean_I_left : ∀ u v, meanVal (Complex.I • u) v = (-Complex.I) * meanVal u v := by
    intro u v
    have hb : reBcf (Complex.I • (Complex.I • u)) v = -reBcf u v := by
      ext g
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      simp [hreBcf_apply]
    apply Complex.ext
    · simp [meanVal]
    · simp [meanVal, hb, map_neg]
  have hmean_smul_left : ∀ (c : ℂ) u v, meanVal (c • u) v = starRingEnd ℂ c * meanVal u v := by
    intro c u v
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have hsm : c • u = (c.re : ℂ) • u + (c.im : ℂ) • (Complex.I • u) := by
      conv_lhs => rw [hc]
      rw [add_smul, mul_smul]
    rw [hsm, hmean_add_left, hmean_smul_real_left, hmean_smul_real_left, hmean_I_left]
    have hconj : starRingEnd ℂ c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hconj]; ring
  have hmean_smul_real_right : ∀ (r : ℝ) u v, meanVal u ((r : ℂ) • v) = (r : ℂ) * meanVal u v := by
    intro r u v
    have ha : reBcf u ((r : ℂ) • v) = r • reBcf u v := by
      ext g
      rw [hreBcf_apply]
      change (⟪Ut g.toAdd u, Ut g.toAdd ((r : ℂ) • v)⟫_ℂ).re = r * reBcf u v g
      rw [hreBcf_apply, (Ut g.toAdd).map_smul, inner_smul_right]
      simp
    have hb : reBcf (Complex.I • u) ((r : ℂ) • v) = r • reBcf (Complex.I • u) v := by
      ext g
      rw [hreBcf_apply]
      change (⟪Ut g.toAdd (Complex.I • u), Ut g.toAdd ((r : ℂ) • v)⟫_ℂ).re =
        r * reBcf (Complex.I • u) v g
      rw [hreBcf_apply, (Ut g.toAdd).map_smul (r : ℂ) v, inner_smul_right]
      simp
    apply Complex.ext <;> simp only [meanVal, ha, hb, map_smul] <;>
      simp [Complex.mul_re, Complex.mul_im]
  have hmean_I_right : ∀ u v, meanVal u (Complex.I • v) = Complex.I * meanVal u v := by
    intro u v
    apply Complex.ext
    · simp [meanVal, hreBcf_I_right, map_neg]
    · simp [meanVal, hreBcf_I_I]
  have hmean_smul_right : ∀ (c : ℂ) u v, meanVal u (c • v) = c * meanVal u v := by
    intro c u v
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have hsm : c • v = (c.re : ℂ) • v + (c.im : ℂ) • (Complex.I • v) := by
      conv_lhs => rw [hc]
      rw [add_smul, mul_smul]
    rw [hsm, hmean_add_right, hmean_smul_real_right, hmean_smul_real_right, hmean_I_right]
    conv_rhs => lhs; rw [hc]
    ring
  have hmean_norm : ∀ u v, ‖meanVal u v‖ ≤ (2 * M₀ ^ 2) * ‖u‖ * ‖v‖ := fun u v ↦ by
    have hre_bd : |m (reBcf u v)| ≤ M₀ ^ 2 * ‖u‖ * ‖v‖ := hm_abs _ _ fun g ↦ by
      rw [hreBcf_apply]
      calc |(⟪Ut g.toAdd u, Ut g.toAdd v⟫_ℂ).re|
          ≤ ‖⟪Ut g.toAdd u, Ut g.toAdd v⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖Ut g.toAdd u‖ * ‖Ut g.toAdd v‖ := norm_inner_le_norm _ _
        _ ≤ (M₀ * ‖u‖) * (M₀ * ‖v‖) :=
            mul_le_mul (hUt_apply_le _ u) (hUt_apply_le _ v) (norm_nonneg _) (by positivity)
        _ = M₀ ^ 2 * ‖u‖ * ‖v‖ := by ring
    have him_bd : |m (reBcf (Complex.I • u) v)| ≤ M₀ ^ 2 * ‖u‖ * ‖v‖ := by
      have hbd := hm_abs (reBcf (Complex.I • u) v) (M₀ ^ 2 * ‖Complex.I • u‖ * ‖v‖) fun g ↦ by
        rw [hreBcf_apply]
        calc |(⟪Ut g.toAdd (Complex.I • u), Ut g.toAdd v⟫_ℂ).re|
            ≤ ‖⟪Ut g.toAdd (Complex.I • u), Ut g.toAdd v⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖Ut g.toAdd (Complex.I • u)‖ * ‖Ut g.toAdd v‖ := norm_inner_le_norm _ _
          _ ≤ (M₀ * ‖Complex.I • u‖) * (M₀ * ‖v‖) :=
              mul_le_mul (hUt_apply_le _ _) (hUt_apply_le _ _) (norm_nonneg _) (by positivity)
          _ = M₀ ^ 2 * ‖Complex.I • u‖ * ‖v‖ := by ring
      simpa only [norm_smul, Complex.norm_I, one_mul] using hbd
    calc ‖meanVal u v‖
        ≤ |(meanVal u v).re| + |(meanVal u v).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ M₀ ^ 2 * ‖u‖ * ‖v‖ + M₀ ^ 2 * ‖u‖ * ‖v‖ := add_le_add hre_bd him_bd
      _ = (2 * M₀ ^ 2) * ‖u‖ * ‖v‖ := by ring
  let meanSesqui : DecompExt hB L →L⋆[ℂ] DecompExt hB L →L[ℂ] ℂ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) meanVal
        hmean_add_left hmean_smul_left hmean_add_right hmean_smul_right)
      (2 * M₀ ^ 2) hmean_norm
  let G : DecompExt hB L →L[ℂ] DecompExt hB L :=
    InnerProductSpace.continuousLinearMapOfBilin meanSesqui
  have hG_inner : ∀ u v, ⟪G u, v⟫_ℂ = meanVal u v := fun u v ↦ by
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
    rfl
  have hG_sa : IsSelfAdjoint G := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [ContinuousLinearMap.coe_coe]
    rw [hG_inner u v, ← inner_conj_symm u (G v), hG_inner v u]
    apply Complex.ext
    · change (meanVal u v).re = (starRingEnd ℂ (meanVal v u)).re
      rw [Complex.conj_re]
      change m (reBcf u v) = m (reBcf v u)
      rw [hreBcf_symm]
    · change (meanVal u v).im = (starRingEnd ℂ (meanVal v u)).im
      rw [Complex.conj_im]
      change m (reBcf (Complex.I • u) v) = -m (reBcf (Complex.I • v) u)
      rw [hreBcf_symm v (Complex.I • u), hreBcf_I_right, map_neg]
  have hG_coer : ∀ u : DecompExt hB L, (M₀ ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ (⟪u, G u⟫_ℂ).re := fun u ↦ by
    rw [← inner_conj_symm u (G u), Complex.conj_re, hG_inner u u]
    change (M₀ ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ m (reBcf u u)
    have hlow : ((M₀ ^ 2)⁻¹ * ‖u‖ ^ 2) • (1 : Multiplicative ℝ →ᵇ ℝ) ≤ reBcf u u := fun g ↦ by
      change (M₀ ^ 2)⁻¹ * ‖u‖ ^ 2 * (1 : ℝ) ≤ reBcf u u g
      rw [mul_one, hreBcf_apply, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hg := hUt_apply_ge g.toAdd u
      have hsq : (M₀⁻¹ * ‖u‖) ^ 2 ≤ ‖Ut g.toAdd u‖ ^ 2 :=
        (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hg
      simpa only [mul_pow, inv_pow] using hsq
    have hm_low : m (((M₀ ^ 2)⁻¹ * ‖u‖ ^ 2) • (1 : Multiplicative ℝ →ᵇ ℝ)) ≤ m (reBcf u u) :=
      m.mono hlow
    rwa [map_smul, smul_eq_mul, hm1, mul_one] at hm_low
  have hG_sp : IsStrictlyPositive G :=
    isStrictlyPositive_of_selfAdjoint_coercive hG_sa (inv_pos.mpr (sq_pos_of_pos hM₀_pos)) hG_coer
  refine ⟨G, hG_sp, fun s u v ↦ ?_⟩
  change ⟪G (Ut s u), Ut s v⟫_ℂ = ⟪G u, v⟫_ℂ
  rw [hG_inner (Ut s u) (Ut s v), hG_inner u v]
  have hshift : ∀ x y,
      reBcf (Ut s x) (Ut s y) =
        (reBcf x y).compContinuous (ContinuousMap.mulLeft (Multiplicative.ofAdd (-s))⁻¹) :=
    fun x y ↦ by
      ext g
      change (⟪Ut g.toAdd (Ut s x), Ut g.toAdd (Ut s y)⟫_ℂ).re =
        (⟪Ut ((Multiplicative.ofAdd (-s))⁻¹ * g).toAdd x,
            Ut ((Multiplicative.ofAdd (-s))⁻¹ * g).toAdd y⟫_ℂ).re
      have hadd1 : Ut g.toAdd (Ut s x) = Ut (g.toAdd + s) x := by
        rw [← ContinuousLinearMap.comp_apply, ← unitaryGroupExt_add]
      have hadd2 : Ut g.toAdd (Ut s y) = Ut (g.toAdd + s) y := by
        rw [← ContinuousLinearMap.comp_apply, ← unitaryGroupExt_add]
      have hmul : ((Multiplicative.ofAdd (-s))⁻¹ * g).toAdd = g.toAdd + s := by
        simp [toAdd_mul, toAdd_ofAdd, add_comm]
      rw [hadd1, hadd2, hmul]
  have hre_eq : m (reBcf (Ut s u) (Ut s v)) = m (reBcf u v) := by
    rw [hshift u v, hm_inv]
  have him_eq : m (reBcf (Complex.I • Ut s u) (Ut s v)) = m (reBcf (Complex.I • u) v) := by
    rw [← map_smul (Ut s) Complex.I u, hshift (Complex.I • u) v, hm_inv]
  apply Complex.ext
  · exact hre_eq
  · exact him_eq

end ExtendedFormAndAmenableMean

section TheoremUf53

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ}

/-- Sharp completion form of Theorem `\ref{uf53}` (`main.tex:938-987`): if the evolved
fundamental symmetries `J_t` are uniformly bounded (`‖J_t f‖_L ≤ c ‖f‖_L` for `t > 0`, `f : H`),
then on the Hilbert completion `DecompExt hB L` there exists a `U_ext`-invariant fundamental
decomposition `M_ext : FundamentalDecomp (formExt hB L)` with symmetry `J_M = M_ext.toSymm`
such that `‖u‖_L` and `‖u‖_M` are equivalent, `(symmExtCLM hB L).comp J_M` is strictly positive,
and every `U_ext t` preserves `M_ext.decompInner` (making `U_ext` unitary in the amended
Hilbert space `MetricAmended ((symmExtCLM hB L).comp J_M) hΘ`). -/
theorem uf53_ext (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f) :
    let hJt := fun t (_ : 0 < t) ↦ ⟨c, hc0, hc t ‹0 < t›⟩
    ∃ (M_ext : FundamentalDecomp (formExt hB L)) (J_M : DecompExt hB L →L[ℂ] DecompExt hB L),
      (M_ext.toSymm = J_M.toLinearMap) ∧
      (∀ t : ℝ,
        Submodule.map (unitaryGroupExt hB L U hU0 hUadd hU hJt t :
          DecompExt hB L →L[ℂ] DecompExt hB L).toLinearMap M_ext.posSub = M_ext.posSub ∧
        Submodule.map (unitaryGroupExt hB L U hU0 hUadd hU hJt t :
          DecompExt hB L →L[ℂ] DecompExt hB L).toLinearMap M_ext.negSub = M_ext.negSub) ∧
      (∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
        (∀ u : DecompExt hB L, ‖u‖ ≤ α₁ * M_ext.decompNorm u) ∧
        (∀ u : DecompExt hB L, M_ext.decompNorm u ≤ α₂ * ‖u‖)) ∧
      (∀ (t : ℝ) (u v : DecompExt hB L),
        M_ext.decompInner (unitaryGroupExt hB L U hU0 hUadd hU hJt t u)
          (unitaryGroupExt hB L U hU0 hUadd hU hJt t v) = M_ext.decompInner u v) ∧
      IsStrictlyPositive ((symmExtCLM hB L).comp J_M) ∧
      (∀ u v : DecompExt hB L,
        M_ext.decompInner u v = ⟪u, ((symmExtCLM hB L).comp J_M) v⟫_ℂ) := by
  let hJt : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ C * L.decompNorm f :=
    fun t _ ↦ ⟨c, hc0, hc t ‹0 < t›⟩
  obtain ⟨G, hG, hG_inv⟩ := exists_invariant_metricOp hB L U hU0 hUadd hU hc0 hc
  let Ut : ℝ → DecompExt hB L →L[ℂ] DecompExt hB L := fun t ↦
    (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L)
  obtain ⟨uG, huG⟩ := hG.isUnit
  let G_inv : DecompExt hB L →L[ℂ] DecompExt hB L := ↑uG⁻¹
  have hGGinv : G.comp G_inv = ContinuousLinearMap.id ℂ _ := by
    have hmul : G * G_inv = 1 := by rw [← huG, uG.mul_inv]
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using hmul
  have hGinvG : G_inv.comp G = ContinuousLinearMap.id ℂ _ := by
    have hmul : G_inv * G = 1 := by rw [← huG, uG.inv_mul]
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using hmul
  let J_L : DecompExt hB L →L[ℂ] DecompExt hB L := symmExtCLM hB L
  let A₀ : DecompExt hB L →L[ℂ] DecompExt hB L := G_inv.comp J_L
  have hGA₀ : G.comp A₀ = J_L := by
    rw [← ContinuousLinearMap.comp_assoc, hGGinv, ContinuousLinearMap.id_comp]
  have hA₀_unit : IsUnit A₀ := by
    have huJL : IsUnit J_L := (isFundamentalSymmetry_symmExtCLM hB L).isUnit
    have huGinv : IsUnit G_inv := ⟨uG⁻¹, rfl⟩
    exact huGinv.mul huJL
  let K := MetricAmended G hG
  let conjG := MetricAmended.conjIota G hG
  let A : K →L[ℂ] K := conjG A₀
  have hA_inner : ∀ x y : K, ⟪A x, y⟫_ℂ = ⟪J_L x.val, y.val⟫_ℂ := fun x y ↦ by
    rw [MetricAmended.inner_def, MetricAmended.val_conjIota, ← hG.isSymmetric.apply_clm,
      ← ContinuousLinearMap.comp_apply, hGA₀]
  have hA_sa : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe]
    rw [hA_inner x y]
    dsimp only [J_L]
    rw [(isFundamentalSymmetry_symmExtCLM hB L).inner_left,
      ← inner_conj_symm x.val ((symmExtCLM hB L) y.val)]
    change (starRingEnd ℂ) ⟪J_L y.val, x.val⟫_ℂ = _
    rw [← hA_inner y x, inner_conj_symm]
  have hA_unit : IsUnit A := by
    obtain ⟨uA₀, huA₀⟩ := hA₀_unit
    refine ⟨⟨conjG (uA₀ : _), conjG ((↑uA₀⁻¹ : _)), ?_, ?_⟩, ?_⟩
    · dsimp only [conjG]
      rw [ContinuousLinearMap.mul_def, ← MetricAmended.conjIota_comp, ← ContinuousLinearMap.mul_def,
        uA₀.mul_inv, ContinuousLinearMap.one_def, MetricAmended.conjIota_id]; rfl
    · dsimp only [conjG]
      rw [ContinuousLinearMap.mul_def, ← MetricAmended.conjIota_comp, ← ContinuousLinearMap.mul_def,
        uA₀.inv_mul, ContinuousLinearMap.one_def, MetricAmended.conjIota_id]; rfl
    · dsimp only [conjG]; rw [huA₀]
  obtain ⟨hsign_sq, hsign_sa, hA_sign, hsign_A, habs_sp⟩ := cfc_sign_sq_and_abs hA_sa hA_unit
  let J_K : K →L[ℂ] K := cfc Real.sign A
  let V : ℝ → K →L[ℂ] K := fun t ↦ conjG (Ut t)
  have hV_unitary : ∀ t : ℝ, V t * V (-t) = 1 ∧ V (-t) * V t = 1 := fun t ↦ by
    dsimp only [V, conjG]
    constructor
    · rw [ContinuousLinearMap.mul_def, ← MetricAmended.conjIota_comp, ← unitaryGroupExt_add,
        add_neg_cancel, unitaryGroupExt_zero, MetricAmended.conjIota_id,
        ← ContinuousLinearMap.one_def]
    · rw [ContinuousLinearMap.mul_def, ← MetricAmended.conjIota_comp, ← unitaryGroupExt_add,
        neg_add_cancel, unitaryGroupExt_zero, MetricAmended.conjIota_id,
        ← ContinuousLinearMap.one_def]
  let hV_iso : ∀ t : ℝ, K ≃ₗᵢ[ℂ] K := fun t ↦
    { toLinearEquiv :=
        { (V t).toLinearMap with
          invFun := V (-t)
          left_inv := fun x ↦ by
            change V (-t) (V t x) = x
            rw [← mul_apply_eq_comp, (hV_unitary t).2, one_apply_eq_self]
          right_inv := fun x ↦ by
            change V t (V (-t) x) = x
            rw [← mul_apply_eq_comp, (hV_unitary t).1, one_apply_eq_self] }
      norm_map' := fun x ↦ by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [MetricAmended.norm_sq_eq, MetricAmended.norm_sq_eq]
        change (⟪(V t x).val, G (V t x).val⟫_ℂ).re = (⟪x.val, G x.val⟫_ℂ).re
        dsimp only [V, conjG]
        rw [MetricAmended.val_conjIota]
        rw [← inner_conj_symm (Ut t x.val) (G (Ut t x.val)), ← inner_conj_symm x.val (G x.val),
          Complex.conj_re, Complex.conj_re]
        change (⟪G (unitaryGroupExt hB L U hU0 hUadd hU hJt t x.val),
            unitaryGroupExt hB L U hU0 hUadd hU hJt t x.val⟫_ℂ).re = (⟪G x.val, x.val⟫_ℂ).re
        rw [hG_inv t x.val x.val] }
  have hV_conj_A : ∀ t : ℝ, (hV_iso t).conjStarAlgEquiv A = A := fun t ↦ by
    have hv_clm : (hV_iso t : K →L[ℂ] K) = V t := by ext1 z; rfl
    have hvs_clm : ((hV_iso t).symm : K →L[ℂ] K) = V (-t) := by ext1 z; rfl
    have hcomm : A.comp (V t) = (V t).comp A := by
      apply ContinuousLinearMap.ext
      intro x
      refine ext_inner_right ℂ fun y ↦ ?_
      have hy : y = V t (V (-t) y) := by
        have h := DFunLike.congr_fun (hV_unitary t).1 y
        simpa only [mul_apply_eq_comp, one_apply_eq_self] using h.symm
      rw [hy]
      have hVi : ∀ a b : K, ⟪V t a, V t b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b ↦ by
        have ha : (hV_iso t) a = V t a := by rw [← hv_clm]; rfl
        have hb : (hV_iso t) b = V t b := by rw [← hv_clm]; rfl
        rw [← ha, ← hb]
        exact (hV_iso t).inner_map_map a b
      have hVt_val : ∀ z : K, (V t z).val = Ut t z.val := fun z ↦
        MetricAmended.val_conjIota G hG (Ut t) z
      have hVnt_val : ∀ z : K, (V (-t) z).val = Ut (-t) z.val := fun z ↦
        MetricAmended.val_conjIota G hG (Ut (-t)) z
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hVi (A x) (V (-t) y),
        hA_inner x (V (-t) y), hA_inner (V t x) (V t (V (-t) y)), hVt_val, hVt_val, hVnt_val]
      exact unitaryGroupExt_preserves_form hB L U hU0 hUadd hU hJt t x.val (Ut (-t) y.val)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, hv_clm, hvs_clm]
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h1 := DFunLike.congr_fun hcomm (V (-t) x)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [← h1]
    have h2 := DFunLike.congr_fun (hV_unitary t).1 x
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h2
    rw [h2]
  have hV_comm_JK : ∀ t : ℝ, (V t).comp J_K = J_K.comp (V t) := fun t ↦ by
    have hv_clm : (hV_iso t : K →L[ℂ] K) = V t := by ext1 z; rfl
    have hvs_clm : ((hV_iso t).symm : K →L[ℂ] K) = V (-t) := by ext1 z; rfl
    have h0 : (0 : ℝ) ∉ spectrum ℝ A := by
      intro h0
      rw [spectrum.mem_iff, map_zero, zero_sub] at h0
      exact h0 hA_unit.neg
    have hsub : spectrum ℝ A ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0' ↦ h0 (h0' ▸ hx)
    have hconj_JK : (hV_iso t).conjStarAlgEquiv J_K = J_K := by
      dsimp only [J_K]
      have hmap := ((hV_iso t).conjStarAlgEquiv.toStarAlgHom).map_cfc Real.sign A
        (continuousOn_sign_compl_zero.mono hsub) (hV_iso t).continuous_conjStarAlgEquiv
      change (hV_iso t).conjStarAlgEquiv (cfc Real.sign A) =
        cfc Real.sign ((hV_iso t).conjStarAlgEquiv A) at hmap
      rw [hmap, hV_conj_A t]
    apply ContinuousLinearMap.ext
    intro x
    have hpt := DFunLike.congr_fun hconj_JK (V t x)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, hv_clm, hvs_clm,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hpt
    have hinv : V (-t) (V t x) = x := by
      have h := DFunLike.congr_fun (hV_unitary t).2 x
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
    rw [hinv] at hpt
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact hpt
  let J_M : DecompExt hB L →L[ℂ] DecompExt hB L :=
    (MetricAmended.iota (Θ := G) (hΘ := hG) : K →L[ℂ] DecompExt hB L).comp
      (J_K.comp ((MetricAmended.iota (Θ := G) (hΘ := hG)).symm : DecompExt hB L →L[ℂ] K))
  have hJ_M_conj : ∀ x : K, J_M x.val = (J_K x).val := fun x ↦ by
    cases x
    simp only [J_M, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      MetricAmended.iota_symm_apply, MetricAmended.iota_apply]
  have hJ_M_sq : J_M.comp J_M = ContinuousLinearMap.id ℂ _ := by
    ext u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have h1 : J_M (J_M u) = (J_K (J_K ⟨u⟩)).val := by
      simp only [J_M, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        MetricAmended.iota_symm_apply, MetricAmended.iota_apply]
      rfl
    rw [h1, ← mul_apply_eq_comp, hsign_sq, one_apply_eq_self]
  have hJ_M_invol : ∀ u : DecompExt hB L, J_M (J_M u) = u :=
    DFunLike.congr_fun hJ_M_sq
  have hJ_M_comm_Ut : ∀ t : ℝ, (Ut t).comp J_M = J_M.comp (Ut t) := fun t ↦ by
    ext u
    have hVt_val : ∀ z : K, (V t z).val = Ut t z.val := fun z ↦
      MetricAmended.val_conjIota G hG (Ut t) z
    have hp := congrArg MetricAmended.val (DFunLike.congr_fun (hV_comm_JK t) ⟨u⟩)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hVt_val] at hp
    have hJK_val : (J_K (V t ⟨u⟩)).val = (J_K ⟨Ut t u⟩).val := by
      congr 2; ext1; exact hVt_val ⟨u⟩
    rw [hJK_val] at hp
    change Ut t (J_M u) = J_M (Ut t u)
    rw [show J_M u = (J_K ⟨u⟩).val from hJ_M_conj ⟨u⟩,
      show J_M (Ut t u) = (J_K ⟨Ut t u⟩).val from hJ_M_conj ⟨Ut t u⟩]
    exact hp
  have hΘM_eq : ∀ u v : DecompExt hB L,
      formExt hB L (J_M u) v = ⟪cfc (abs : ℝ → ℝ) A ⟨u⟩, ⟨v⟩⟫_ℂ := fun u v ↦ by
    rw [formExt_apply, hJ_M_conj ⟨u⟩, ← hA_inner (J_K ⟨u⟩) ⟨v⟩, ← mul_apply_eq_comp, hA_sign]
  have hform_J_M_symm : ∀ u v : DecompExt hB L, formExt hB L (J_M u) v = formExt hB L u (J_M v) :=
    fun u v ↦ by
      rw [hΘM_eq u v, habs_sp.isSymmetric.apply_clm ⟨u⟩ ⟨v⟩, ← inner_conj_symm,
        ← hΘM_eq v u, (formExt_isSymm hB L).eq]
  let M_pos : Submodule ℂ (DecompExt hB L) := LinearMap.ker (1 - J_M.toLinearMap)
  let M_neg : Submodule ℂ (DecompExt hB L) := LinearMap.ker (1 + J_M.toLinearMap)
  have hmem_pos : ∀ u : DecompExt hB L, u ∈ M_pos ↔ J_M u = u := fun u ↦ by
    change u - J_M u = 0 ↔ J_M u = u
    rw [sub_eq_zero, eq_comm]
  have hmem_neg : ∀ v : DecompExt hB L, v ∈ M_neg ↔ J_M v = -v := fun v ↦ by
    change v + J_M v = 0 ↔ J_M v = -v
    rw [add_eq_zero_iff_eq_neg']
  let M_ext : FundamentalDecomp (formExt hB L) :=
    { posSub := M_pos
      negSub := M_neg
      pos_pos := by
        rw [isPositiveSubspace_iff]
        intro u hu hne
        have hJu := (hmem_pos u).mp hu
        have huK : (⟨u⟩ : K) ≠ 0 := fun h0 ↦ hne (congrArg MetricAmended.val h0)
        obtain ⟨δ, hδ, hcoer⟩ := InnerProductSpace.exists_coercive_bound habs_sp
        have hre : (formExt hB L u u).re = (⟪⟨u⟩, cfc (abs : ℝ → ℝ) A ⟨u⟩⟫_ℂ).re := by
          nth_rw 1 [← hJu]
          rw [hΘM_eq u u, ← habs_sp.isSymmetric.apply_clm]
        rw [hre]
        have hpos : 0 < δ * ‖(⟨u⟩ : K)‖ ^ 2 :=
          mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr huK))
        have hcoer_u := hcoer ⟨u⟩
        rw [RCLike.re_to_complex] at hcoer_u
        exact hpos.trans_le hcoer_u
      neg_neg := by
        rw [isNegativeSubspace_iff]
        intro v hv hne
        have hJv := (hmem_neg v).mp hv
        have hvK : (⟨v⟩ : K) ≠ 0 := fun h0 ↦ hne (congrArg MetricAmended.val h0)
        obtain ⟨δ, hδ, hcoer⟩ := InnerProductSpace.exists_coercive_bound habs_sp
        have hre : (formExt hB L v v).re = -(⟪⟨v⟩, cfc (abs : ℝ → ℝ) A ⟨v⟩⟫_ℂ).re := by
          have h1 : formExt hB L v v = -formExt hB L (J_M v) v := by
            rw [hJv, map_neg, LinearMap.neg_apply, neg_neg]
          rw [h1, hΘM_eq v v, Complex.neg_re, ← habs_sp.isSymmetric.apply_clm]
        rw [hre]
        have hpos : 0 < δ * ‖(⟨v⟩ : K)‖ ^ 2 :=
          mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hvK))
        have hcoer_v := hcoer ⟨v⟩
        rw [RCLike.re_to_complex] at hcoer_v
        linarith
      ortho := by
        intro u hu v hv
        have hJu := (hmem_pos u).mp hu
        have hJv := (hmem_neg v).mp hv
        have heq : formExt hB L u v = -formExt hB L u v := by
          calc formExt hB L u v = formExt hB L (J_M u) v := by rw [hJu]
            _ = formExt hB L u (J_M v) := hform_J_M_symm u v
            _ = -formExt hB L u v := by rw [hJv, map_neg]
        have h2 : (2 : ℂ) * formExt hB L u v = 0 := by linear_combination heq
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      compl := by
        rw [isCompl_iff, disjoint_iff, codisjoint_iff]
        constructor
        · rw [eq_bot_iff]
          intro u ⟨hu, hv⟩
          have hJu := (hmem_pos u).mp hu
          have hJu' := (hmem_neg u).mp hv
          have h2 : (2 : ℂ) • u = 0 := by
            rw [two_smul]
            calc u + u = J_M u + u := by rw [hJu]
              _ = -u + u := by rw [hJu']
              _ = 0 := neg_add_cancel u
          exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
        · rw [eq_top_iff]
          intro u _
          rw [Submodule.mem_sup]
          refine ⟨(1 / 2 : ℂ) • (u + J_M u), ?_, (1 / 2 : ℂ) • (u - J_M u), ?_, ?_⟩
          · rw [hmem_pos, map_smul, map_add, hJ_M_invol, add_comm]
          · rw [hmem_neg, map_smul, map_sub, hJ_M_invol, ← smul_neg, neg_sub]
          · rw [← smul_add, show (u + J_M u) + (u - J_M u) = (2 : ℂ) • u by module, smul_smul,
              show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] }
  have hM_toSymm : M_ext.toSymm = J_M.toLinearMap := by
    ext u
    have hsplit : u = (1 / 2 : ℂ) • (u + J_M u) + (1 / 2 : ℂ) • (u - J_M u) := by
      rw [← smul_add, show (u + J_M u) + (u - J_M u) = (2 : ℂ) • u by module, smul_smul,
        show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    have hp_mem : (1 / 2 : ℂ) • (u + J_M u) ∈ M_ext.posSub := by
      change _ ∈ M_pos
      rw [hmem_pos, map_smul, map_add, hJ_M_invol, add_comm]
    have hn_mem : (1 / 2 : ℂ) • (u - J_M u) ∈ M_ext.negSub := by
      change _ ∈ M_neg
      rw [hmem_neg, map_smul, map_sub, hJ_M_invol, ← smul_neg, neg_sub]
    have hp : M_ext.posProj u = (1 / 2 : ℂ) • (u + J_M u) := by
      conv_lhs => rw [hsplit]
      rw [map_add, M_ext.posProj_eq_self_of_mem hp_mem,
        M_ext.posProj_eq_zero_of_mem_neg hn_mem, add_zero]
    have hn : M_ext.negProj u = (1 / 2 : ℂ) • (u - J_M u) := by
      conv_lhs => rw [hsplit]
      rw [map_add, M_ext.negProj_eq_zero_of_mem_pos hp_mem,
        M_ext.negProj_eq_self_of_mem hn_mem, zero_add]
    rw [M_ext.toSymm_apply, hp, hn, ← smul_sub,
      show (u + J_M u) - (u - J_M u) = (2 : ℂ) • J_M u by module, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    rfl
  have hUt_inv : ∀ t : ℝ,
      Submodule.map (Ut t).toLinearMap M_ext.posSub = M_ext.posSub ∧
        Submodule.map (Ut t).toLinearMap M_ext.negSub = M_ext.negSub := fun t ↦ by
    have hcomm_apply : ∀ u, Ut t (J_M u) = J_M (Ut t u) := fun u ↦
      DFunLike.congr_fun (hJ_M_comm_Ut t) u
    have hUt_neg : ∀ u, Ut t (Ut (-t) u) = u := fun u ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← unitaryGroupExt_add, add_neg_cancel,
        unitaryGroupExt_zero, ContinuousLinearMap.id_apply]
    constructor
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        change Ut t u ∈ M_pos
        rw [hmem_pos, ← hcomm_apply, (hmem_pos u).mp hu]
      · intro u hu
        refine ⟨Ut (-t) u, ?_, hUt_neg u⟩
        change Ut (-t) u ∈ M_pos
        rw [hmem_pos]
        have h := congrArg (Ut (-t)) ((hmem_pos u).mp hu)
        have hcomm_neg : Ut (-t) (J_M u) = J_M (Ut (-t) u) := by
          simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hJ_M_comm_Ut (-t)) u
        exact hcomm_neg.symm.trans h
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        change Ut t v ∈ M_neg
        rw [hmem_neg, ← hcomm_apply, (hmem_neg v).mp hv, map_neg]
      · intro v hv
        refine ⟨Ut (-t) v, ?_, hUt_neg v⟩
        change Ut (-t) v ∈ M_neg
        rw [hmem_neg]
        have h := congrArg (Ut (-t)) ((hmem_neg v).mp hv)
        have hcomm_neg : Ut (-t) (J_M v) = J_M (Ut (-t) v) := by
          simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hJ_M_comm_Ut (-t)) v
        rw [map_neg] at h
        exact hcomm_neg.symm.trans h
  have hM_inner_eq : ∀ u v : DecompExt hB L,
      M_ext.decompInner u v = ⟪u, (J_L.comp J_M) v⟫_ℂ := fun u v ↦ by
    rw [M_ext.decompInner_def, hM_toSymm, ContinuousLinearMap.coe_coe,
      hform_J_M_symm u v, formExt_apply]
    dsimp only [J_L]
    rw [(isFundamentalSymmetry_symmExtCLM hB L).inner_left, ContinuousLinearMap.comp_apply]
    rfl
  have hΘM_sp : IsStrictlyPositive (J_L.comp J_M) := by
    have hΘM_inner : ∀ u v : DecompExt hB L,
        ⟪u, (J_L.comp J_M) v⟫_ℂ = ⟪cfc (abs : ℝ → ℝ) A ⟨u⟩, ⟨v⟩⟫_ℂ :=
      fun u v ↦ by rw [← hM_inner_eq, M_ext.decompInner_def, hM_toSymm,
        ContinuousLinearMap.coe_coe, hΘM_eq]
    have hΘM_sa : IsSelfAdjoint (J_L.comp J_M) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      change ⟪(J_L.comp J_M) u, v⟫_ℂ = ⟪u, (J_L.comp J_M) v⟫_ℂ
      rw [← inner_conj_symm ((J_L.comp J_M) u) v, hΘM_inner v u, hΘM_inner u v,
        habs_sp.isSymmetric.apply_clm ⟨v⟩ ⟨u⟩, inner_conj_symm]
    obtain ⟨δ, hδ, hcoer_abs⟩ := InnerProductSpace.exists_coercive_bound habs_sp
    obtain ⟨cK, hcK, hnorm_K⟩ := MetricAmended.exists_norm_symm_le (Θ := G) (hΘ := hG)
    refine isStrictlyPositive_of_selfAdjoint_coercive hΘM_sa (div_pos hδ (sq_pos_of_pos hcK))
      fun u ↦ ?_
    rw [hΘM_inner u u, habs_sp.isSymmetric.apply_clm ⟨u⟩ ⟨u⟩]
    have h1 := hcoer_abs ⟨u⟩
    rw [RCLike.re_to_complex] at h1
    have h2 : ‖u‖ ^ 2 ≤ cK ^ 2 * ‖(⟨u⟩ : K)‖ ^ 2 := by
      have hkn := (sq_le_sq₀ (norm_nonneg u) (mul_nonneg hcK.le (norm_nonneg _))).mpr
        (hnorm_K ⟨u⟩)
      rwa [mul_pow] at hkn
    calc (δ / cK ^ 2) * ‖u‖ ^ 2
        ≤ (δ / cK ^ 2) * (cK ^ 2 * ‖(⟨u⟩ : K)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hδ.le (sq_nonneg _))
      _ = δ * ‖(⟨u⟩ : K)‖ ^ 2 := by field_simp
      _ ≤ (⟪⟨u⟩, cfc (abs : ℝ → ℝ) A ⟨u⟩⟫_ℂ).re := h1
  obtain ⟨c₁, hc₁, hcoer_M⟩ := InnerProductSpace.exists_coercive_bound hΘM_sp
  let ΘM := J_L.comp J_M
  have hnorm_equiv :
      ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
        (∀ u : DecompExt hB L, ‖u‖ ≤ α₁ * M_ext.decompNorm u) ∧
        (∀ u : DecompExt hB L, M_ext.decompNorm u ≤ α₂ * ‖u‖) := by
    refine ⟨(Real.sqrt c₁)⁻¹, Real.sqrt (‖ΘM‖ + 1),
      inv_pos.mpr (Real.sqrt_pos.mpr hc₁), Real.sqrt_pos.mpr (by positivity), fun u ↦ ?_,
      fun u ↦ ?_⟩
    · have h1 : (Real.sqrt c₁ * ‖u‖) ^ 2 ≤ M_ext.decompNorm u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc₁.le, M_ext.decompNorm_sq (formExt_isSymm hB L),
          hM_inner_eq u u]
        simpa only [RCLike.re_to_complex] using hcoer_M u
      have h2 := le_of_sq_le_sq h1 (M_ext.decompNorm_nonneg u)
      rwa [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hc₁)]
    · have h1 : M_ext.decompNorm u ^ 2 ≤ (Real.sqrt (‖ΘM‖ + 1) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), M_ext.decompNorm_sq (formExt_isSymm hB L),
          hM_inner_eq u u]
        have hu := InnerProductSpace.re_inner_le_opNorm_mul_norm_sq ΘM u
        rw [RCLike.re_to_complex] at hu
        exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  have hU_unitary : ∀ (t : ℝ) (u v : DecompExt hB L),
      M_ext.decompInner (Ut t u) (Ut t v) = M_ext.decompInner u v := fun t u v ↦ by
    have hcomm_u : Ut t (J_M u) = J_M (Ut t u) := by
      simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hJ_M_comm_Ut t) u
    rw [M_ext.decompInner_def, M_ext.decompInner_def, hM_toSymm, ContinuousLinearMap.coe_coe]
    change formExt hB L (J_M (Ut t u)) (Ut t v) = formExt hB L (J_M u) v
    rw [← hcomm_u, formExt_apply, formExt_apply]
    exact unitaryGroupExt_preserves_form hB L U hU0 hUadd hU hJt t (J_M u) v
  exact ⟨M_ext, J_M, hM_toSymm, hUt_inv, hnorm_equiv, hU_unitary, hΘM_sp, hM_inner_eq⟩

/-- Pullback of `uf53_ext` to the uncompleted space `H` when `J_M` preserves
`Set.range (decompEmbed hB L)`. -/
theorem uf53_of_invariant_symm (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f)
    (h_pres : ∀ (M_ext : FundamentalDecomp (formExt hB L)),
      (∀ t : ℝ,
        Submodule.map (unitaryGroupExt hB L U hU0 hUadd hU
          (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t :
            DecompExt hB L →L[ℂ] DecompExt hB L).toLinearMap M_ext.posSub = M_ext.posSub ∧
        Submodule.map (unitaryGroupExt hB L U hU0 hUadd hU
          (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t :
            DecompExt hB L →L[ℂ] DecompExt hB L).toLinearMap M_ext.negSub = M_ext.negSub) →
      (∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
        (∀ u : DecompExt hB L, ‖u‖ ≤ α₁ * M_ext.decompNorm u) ∧
        (∀ u : DecompExt hB L, M_ext.decompNorm u ≤ α₂ * ‖u‖)) →
      ∀ f : H, ∃ g : H, M_ext.toSymm (decompEmbed hB L f) = decompEmbed hB L g) :
    ∃ M : FundamentalDecomp B,
      (∀ t : ℝ,
        Submodule.map (U t : H →ₗ[ℂ] H) M.posSub = M.posSub ∧
          Submodule.map (U t : H →ₗ[ℂ] H) M.negSub = M.negSub) ∧
      EquivalentDecompNorms L M ∧
      (∀ (t : ℝ) (f g : H), M.decompInner (U t f) (U t g) = M.decompInner f g) := by
  let hJt : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ C * L.decompNorm f :=
    fun t (_ : 0 < t) ↦ ⟨c, hc0, hc t ‹0 < t›⟩
  obtain ⟨M_ext, J_M, hM_symm, hUt_inv, ⟨α₁, α₂, hα₁, hα₂, hle₁, hle₂⟩, hU_unitary, _⟩ :=
    uf53_ext hB L U hU0 hUadd hU hc0 hc
  have hJM_range : ∀ f : H, ∃ g : H, M_ext.toSymm (decompEmbed hB L f) = decompEmbed hB L g :=
    h_pres M_ext hUt_inv ⟨α₁, α₂, hα₁, hα₂, hle₁, hle₂⟩
  have hinj : Function.Injective (decompEmbed hB L) := by
    intro f₁ f₂ h12
    have h0 : decompEmbed hB L (f₁ - f₂) = 0 := by rw [map_sub, h12, sub_self]
    have hnorm0 : L.decompNorm (f₁ - f₂) = 0 := by
      rw [← norm_decompEmbed hB L, h0, norm_zero]
    have hre0 : (L.decompInner (f₁ - f₂) (f₁ - f₂)).re = 0 := by
      rw [← L.decompNorm_sq hB, hnorm0, sq, zero_mul]
    have hinner0 : L.decompInner (f₁ - f₂) (f₁ - f₂) = 0 :=
      Complex.ext hre0 (by
        have hconj := L.decompInner_conj hB (f₁ - f₂) (f₁ - f₂)
        have him := congrArg Complex.im hconj
        simp only [Complex.conj_im, Complex.zero_im] at him ⊢
        linarith)
    exact sub_eq_zero.mp (L.decompInner_definite hB hinner0)
  let M : FundamentalDecomp B :=
    { posSub := Submodule.comap (decompEmbed hB L) M_ext.posSub
      negSub := Submodule.comap (decompEmbed hB L) M_ext.negSub
      pos_pos := by
        rw [isPositiveSubspace_iff]
        intro f hf hne
        have hmem : decompEmbed hB L f ∈ M_ext.posSub := hf
        have hene : decompEmbed hB L f ≠ 0 := fun h0 ↦ hne (hinj (h0.trans (map_zero _).symm))
        rw [← formExt_decompEmbed hB L f f]
        exact (isPositiveSubspace_iff.mp M_ext.pos_pos) _ hmem hene
      neg_neg := by
        rw [isNegativeSubspace_iff]
        intro f hf hne
        have hmem : decompEmbed hB L f ∈ M_ext.negSub := hf
        have hene : decompEmbed hB L f ≠ 0 := fun h0 ↦ hne (hinj (h0.trans (map_zero _).symm))
        rw [← formExt_decompEmbed hB L f f]
        exact (isNegativeSubspace_iff.mp M_ext.neg_neg) _ hmem hene
      ortho := by
        intro f hf g hg
        rw [← formExt_decompEmbed hB L f g]
        exact M_ext.ortho _ hf _ hg
      compl := by
        rw [isCompl_iff, disjoint_iff, codisjoint_iff]
        constructor
        · rw [eq_bot_iff]
          intro f ⟨hf, hg⟩
          have hbot : decompEmbed hB L f ∈ M_ext.posSub ⊓ M_ext.negSub := ⟨hf, hg⟩
          rw [M_ext.compl.disjoint.eq_bot, Submodule.mem_bot] at hbot
          exact (Submodule.mem_bot ℂ).mpr (hinj (hbot.trans (map_zero _).symm))
        · rw [eq_top_iff]
          intro f _
          obtain ⟨g, hg⟩ := hJM_range f
          have hpos_ext : decompEmbed hB L ((1 / 2 : ℂ) • (f + g)) ∈ M_ext.posSub := by
            rw [map_smul, map_add, ← hg]
            have heq : (1 / 2 : ℂ) • (decompEmbed hB L f + M_ext.toSymm (decompEmbed hB L f)) =
                M_ext.posProj (decompEmbed hB L f) := by
              rw [M_ext.toSymm_apply]
              have hsum := M_ext.posProj_add_negProj (decompEmbed hB L f)
              have h2 : (2 : ℂ) • M_ext.posProj (decompEmbed hB L f) =
                  decompEmbed hB L f +
                    (M_ext.posProj (decompEmbed hB L f) - M_ext.negProj (decompEmbed hB L f)) := by
                conv_rhs => lhs; rw [← hsum]
                module
              rw [← h2, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
            rw [heq]
            exact M_ext.posProj_mem _
          have hneg_ext : decompEmbed hB L ((1 / 2 : ℂ) • (f - g)) ∈ M_ext.negSub := by
            rw [map_smul, map_sub, ← hg]
            have heq : (1 / 2 : ℂ) • (decompEmbed hB L f - M_ext.toSymm (decompEmbed hB L f)) =
                M_ext.negProj (decompEmbed hB L f) := by
              rw [M_ext.toSymm_apply]
              have hsum := M_ext.posProj_add_negProj (decompEmbed hB L f)
              have h2 : (2 : ℂ) • M_ext.negProj (decompEmbed hB L f) =
                  decompEmbed hB L f -
                    (M_ext.posProj (decompEmbed hB L f) - M_ext.negProj (decompEmbed hB L f)) := by
                conv_rhs => lhs; rw [← hsum]
                module
              rw [← h2, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
            rw [heq]
            exact M_ext.negProj_mem _
          rw [Submodule.mem_sup]
          refine ⟨(1 / 2 : ℂ) • (f + g), hpos_ext, (1 / 2 : ℂ) • (f - g), hneg_ext, ?_⟩
          rw [← smul_add, show (f + g) + (f - g) = (2 : ℂ) • f by module, smul_smul,
            show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] }
  have hM_toSymm : ∀ f : H, decompEmbed hB L (M.toSymm f) = M_ext.toSymm (decompEmbed hB L f) := by
    intro f
    obtain ⟨g, hg⟩ := hJM_range f
    have hp_mem : M_ext.posProj (decompEmbed hB L f) =
        decompEmbed hB L ((1 / 2 : ℂ) • (f + g)) := by
      rw [map_smul, map_add, ← hg, M_ext.toSymm_apply]
      have hsum := M_ext.posProj_add_negProj (decompEmbed hB L f)
      have h2 : (2 : ℂ) • M_ext.posProj (decompEmbed hB L f) =
          decompEmbed hB L f + (M_ext.posProj (decompEmbed hB L f) -
            M_ext.negProj (decompEmbed hB L f)) := by
        conv_rhs => lhs; rw [← hsum]
        module
      rw [← h2, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    have hn_mem : M_ext.negProj (decompEmbed hB L f) =
        decompEmbed hB L ((1 / 2 : ℂ) • (f - g)) := by
      rw [map_smul, map_sub, ← hg, M_ext.toSymm_apply]
      have hsum := M_ext.posProj_add_negProj (decompEmbed hB L f)
      have h2 : (2 : ℂ) • M_ext.negProj (decompEmbed hB L f) =
          decompEmbed hB L f - (M_ext.posProj (decompEmbed hB L f) -
            M_ext.negProj (decompEmbed hB L f)) := by
        conv_rhs => lhs; rw [← hsum]
        module
      rw [← h2, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    have hpos_M : (1 / 2 : ℂ) • (f + g) ∈ M.posSub := by
      change decompEmbed hB L ((1 / 2 : ℂ) • (f + g)) ∈ M_ext.posSub
      rw [← hp_mem]; exact M_ext.posProj_mem _
    have hneg_M : (1 / 2 : ℂ) • (f - g) ∈ M.negSub := by
      change decompEmbed hB L ((1 / 2 : ℂ) • (f - g)) ∈ M_ext.negSub
      rw [← hn_mem]; exact M_ext.negProj_mem _
    have hsplit_f : f = (1 / 2 : ℂ) • (f + g) + (1 / 2 : ℂ) • (f - g) := by
      rw [← smul_add, show (f + g) + (f - g) = (2 : ℂ) • f by module, smul_smul,
        show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    have hMpos : M.posProj f = (1 / 2 : ℂ) • (f + g) := by
      conv_lhs => rw [hsplit_f]
      rw [map_add, M.posProj_eq_self_of_mem hpos_M, M.posProj_eq_zero_of_mem_neg hneg_M, add_zero]
    have hMneg : M.negProj f = (1 / 2 : ℂ) • (f - g) := by
      conv_lhs => rw [hsplit_f]
      rw [map_add, M.negProj_eq_zero_of_mem_pos hpos_M, M.negProj_eq_self_of_mem hneg_M, zero_add]
    have hMg : M.toSymm f = g := by
      rw [M.toSymm_apply, hMpos, hMneg, ← smul_sub,
        show (f + g) - (f - g) = (2 : ℂ) • g by module, smul_smul,
        show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    rw [hMg, hg]
  have hM_inner : ∀ f₁ f₂ : H,
      M.decompInner f₁ f₂ = M_ext.decompInner (decompEmbed hB L f₁) (decompEmbed hB L f₂) :=
    fun f₁ f₂ ↦ by
      rw [M.decompInner_def, ← formExt_decompEmbed hB L (M.toSymm f₁) f₂, hM_toSymm f₁,
        ← M_ext.decompInner_def]
  have hM_norm : ∀ f : H, M.decompNorm f = M_ext.decompNorm (decompEmbed hB L f) := fun f ↦ by
    rw [M.decompNorm_def, hM_inner f f, M_ext.decompNorm_def]
  refine ⟨M, fun t ↦ ?_,
    equivalentDecompNorms_iff.mpr ⟨⟨α₁, hα₁, fun f ↦ ?_⟩, ⟨α₂, hα₂, fun f ↦ ?_⟩⟩,
    fun t f g ↦ ?_⟩
  · constructor
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨f, hf, rfl⟩
        change decompEmbed hB L (U t f) ∈ M_ext.posSub
        rw [← unitaryGroupExt_decompEmbed hB L U hU0 hUadd hU hJt t f, ← (hUt_inv t).1]
        exact ⟨decompEmbed hB L f, hf, rfl⟩
      · intro f hf
        refine ⟨U (-t) f, ?_, ?_⟩
        · change decompEmbed hB L (U (-t) f) ∈ M_ext.posSub
          rw [← unitaryGroupExt_decompEmbed hB L U hU0 hUadd hU hJt (-t) f, ← (hUt_inv (-t)).1]
          exact ⟨decompEmbed hB L f, hf, rfl⟩
        · change (U t * U (-t)) f = f
          rw [← hUadd t (-t), add_neg_cancel, hU0, one_apply_eq_self]
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨f, hf, rfl⟩
        change decompEmbed hB L (U t f) ∈ M_ext.negSub
        rw [← unitaryGroupExt_decompEmbed hB L U hU0 hUadd hU hJt t f, ← (hUt_inv t).2]
        exact ⟨decompEmbed hB L f, hf, rfl⟩
      · intro f hf
        refine ⟨U (-t) f, ?_, ?_⟩
        · change decompEmbed hB L (U (-t) f) ∈ M_ext.negSub
          rw [← unitaryGroupExt_decompEmbed hB L U hU0 hUadd hU hJt (-t) f, ← (hUt_inv (-t)).2]
          exact ⟨decompEmbed hB L f, hf, rfl⟩
        · change (U t * U (-t)) f = f
          rw [← hUadd t (-t), add_neg_cancel, hU0, one_apply_eq_self]
  · rw [← norm_decompEmbed hB L, hM_norm f]
    exact hle₁ (decompEmbed hB L f)
  · rw [hM_norm f, ← norm_decompEmbed hB L]
    exact hle₂ (decompEmbed hB L f)
  · rw [hM_inner (U t f) (U t g), hM_inner f g,
      ← unitaryGroupExt_decompEmbed hB L U hU0 hUadd hU hJt t f,
      ← unitaryGroupExt_decompEmbed hB L U hU0 hUadd hU hJt t g]
    exact hU_unitary t (decompEmbed hB L f) (decompEmbed hB L g)

/-- Sharp completion-free form of Theorem `\ref{uf53}` when `(DecompSpace hB L)` is already
complete (Krein space case). -/
theorem uf53_of_completeSpace (hB : B.IsSymm) (L : FundamentalDecomp B)
    [CompleteSpace (DecompSpace hB L)]
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f) :
    ∃ M : FundamentalDecomp B,
      (∀ t : ℝ,
        Submodule.map (U t : H →ₗ[ℂ] H) M.posSub = M.posSub ∧
          Submodule.map (U t : H →ₗ[ℂ] H) M.negSub = M.negSub) ∧
      EquivalentDecompNorms L M ∧
      (∀ (t : ℝ) (f g : H), M.decompInner (U t f) (U t g) = M.decompInner f g) := by
  refine uf53_of_invariant_symm hB L U hU0 hUadd hU hc0 hc fun M_ext _ _ f ↦ ?_
  have hclosed : IsClosed (Set.range (decompEmbed hB L)) := by
    have hrange : Set.range (decompEmbed hB L) = Set.range (decompCoe hB L) := by
      ext u
      simp only [Set.mem_range, decompEmbed_apply, decompCoe_apply]
      exact ⟨fun ⟨g, h⟩ ↦ ⟨⟨g⟩, h⟩, fun ⟨⟨g⟩, h⟩ ↦ ⟨g, h⟩⟩
    rw [hrange, ← isSeqClosed_iff_isClosed]
    intro seq y hseq hlim
    choose x hx using hseq
    have hcauchy : CauchySeq x := by
      have hsc : CauchySeq (fun n ↦ decompCoe hB L (x n)) :=
        (hlim.congr fun n ↦ (hx n).symm).cauchySeq
      rw [Metric.cauchySeq_iff] at hsc ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hsc ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      simpa only [(decompCoe hB L).isometry.dist_eq] using hN m hm n hn
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim' : Tendsto (fun n ↦ decompCoe hB L (x n)) atTop (𝓝 (decompCoe hB L x₀)) :=
      (decompCoe hB L).continuous.tendsto x₀ |>.comp hx₀
    exact ⟨x₀, tendsto_nhds_unique hlim' (hlim.congr fun n ↦ (hx n).symm)⟩
  have hmem : M_ext.toSymm (decompEmbed hB L f) ∈ Set.range (decompEmbed hB L) := by
    rw [← hclosed.closure_eq, (denseRange_decompEmbed hB L).closure_range]
    exact Set.mem_univ _
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, hg.symm⟩

end TheoremUf53

section StoneGeneratorCorollary

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ}

/-- Strongly continuous group on the `M_ext`-amended Hilbert space
`MetricAmended ((symmExtCLM hB L).comp J_M) hΘ` realizing Theorem `\ref{uf53}` (`main.tex:951`)
and its Stone generator Corollary (`main.tex:990-997`). -/
def unitaryGroupAmended (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f)
    (J_M : DecompExt hB L →L[ℂ] DecompExt hB L)
    (hΘ : IsStrictlyPositive ((symmExtCLM hB L).comp J_M))
    (hcont : ∀ u : DecompExt hB L,
      ContinuousAt (fun t : ℝ ↦
        unitaryGroupExt hB L U hU0 hUadd hU (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t u) 0) :
    TauCeti.Semigroups.StronglyContinuousGroup
      (MetricAmended ((symmExtCLM hB L).comp J_M) hΘ) where
  toFun t :=
    (MetricAmended.conjIota ((symmExtCLM hB L).comp J_M) hΘ
      (unitaryGroupExt hB L U hU0 hUadd hU
        (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t)).restrictScalars ℝ
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    ext
    simp only [ContinuousLinearMap.coe_restrictScalars', MetricAmended.conjIota_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe]
    have hz := DFunLike.congr_fun
      (unitaryGroupExt_zero hB L U hU0 hUadd hU (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩))
      x.val
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply] using hz
  map_add' s t := by
    apply ContinuousLinearMap.ext
    intro x
    ext
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
      MetricAmended.conjIota_apply, ContinuousLinearEquiv.coe_coe]
    exact unitaryGroupExt_add_apply hB L U hU0 hUadd hU
      (fun r (_ : 0 < r) ↦ ⟨c, hc0, hc r ‹0 < r›⟩) s t x.val
  continuousAt_zero' x := by
    have hz : ((unitaryGroupExt hB L U hU0 hUadd hU
        (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) 0 :
          DecompExt hB L ≃L[ℂ] DecompExt hB L) :
        DecompExt hB L →L[ℂ] DecompExt hB L) x.val = x.val := by
      have hz0 := DFunLike.congr_fun
        (unitaryGroupExt_zero hB L U hU0 hUadd hU
          (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩))
        x.val
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply] using hz0
    have hz' : unitaryGroupExt hB L U hU0 hUadd hU
        (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) 0 x.val = x.val := hz
    have hcont' : Tendsto
        (fun t : ℝ ↦ unitaryGroupExt hB L U hU0 hUadd hU
          (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t x.val)
        (𝓝 0) (𝓝 x.val) := by
      simpa only [hz'] using (hcont x.val).tendsto
    have hiota : Continuous ((MetricAmended.iota
        (Θ := (symmExtCLM hB L).comp J_M) (hΘ := hΘ)).symm) :=
      ContinuousLinearEquiv.continuous _
    have h1 := (hiota.tendsto x.val).comp hcont'
    have hx0 : ((MetricAmended.iota
        (Θ := (symmExtCLM hB L).comp J_M) (hΘ := hΘ)).symm) x.val = x := by
      ext; simp
    have hzero : ((MetricAmended.conjIota ((symmExtCLM hB L).comp J_M) hΘ
        (unitaryGroupExt hB L U hU0 hUadd hU
          (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) 0)).restrictScalars ℝ) x = x := by
      ext
      rw [ContinuousLinearMap.coe_restrictScalars', MetricAmended.val_conjIota]
      exact hz
    rw [ContinuousAt, hzero, ← hx0]
    refine h1.congr' (Eventually.of_forall fun t ↦ ?_)
    ext
    dsimp only [Function.comp_def]
    rw [MetricAmended.iota_symm_apply, ContinuousLinearMap.coe_restrictScalars',
      MetricAmended.val_conjIota, MetricAmended.iota_symm_apply]
    rfl

theorem unitaryGroupAmended_apply (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f)
    (J_M : DecompExt hB L →L[ℂ] DecompExt hB L)
    (hΘ : IsStrictlyPositive ((symmExtCLM hB L).comp J_M))
    (hcont : ∀ u : DecompExt hB L,
      ContinuousAt (fun t : ℝ ↦
        unitaryGroupExt hB L U hU0 hUadd hU (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t u) 0)
    (t : ℝ) (x : MetricAmended ((symmExtCLM hB L).comp J_M) hΘ) :
    (unitaryGroupAmended hB L U hU0 hUadd hU hc0 hc J_M hΘ hcont t x).val =
      unitaryGroupExt hB L U hU0 hUadd hU (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t x.val := by
  rw [unitaryGroupAmended]
  exact MetricAmended.val_conjIota _ _ _ _

/-- Unitarity of `unitaryGroupAmended` in `MetricAmended ((symmExtCLM hB L).comp J_M) hΘ` when
`unitaryGroupExt` commutes with `J_M`. -/
theorem unitaryGroupAmended_isUnitary (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f)
    (J_M : DecompExt hB L →L[ℂ] DecompExt hB L)
    (hΘ : IsStrictlyPositive ((symmExtCLM hB L).comp J_M))
    (hcomm : ∀ (t : ℝ) (u : DecompExt hB L),
      J_M (unitaryGroupExt hB L U hU0 hUadd hU (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t u) =
        unitaryGroupExt hB L U hU0 hUadd hU (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t
          (J_M u))
    (hcont : ∀ u : DecompExt hB L,
      ContinuousAt (fun t : ℝ ↦
        unitaryGroupExt hB L U hU0 hUadd hU (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t u) 0) :
    (unitaryGroupAmended hB L U hU0 hUadd hU hc0 hc J_M hΘ hcont).IsUnitary :=
  TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t x y ↦ by
    rw [MetricAmended.inner_def, MetricAmended.inner_def, unitaryGroupAmended_apply,
      unitaryGroupAmended_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hcomm t y.val, ← (isFundamentalSymmetry_symmExtCLM hB L).inner_left x.val,
      ← (isFundamentalSymmetry_symmExtCLM hB L).inner_left
        (unitaryGroupExt hB L U hU0 hUadd hU _ t x.val)]
    have hpres := unitaryGroupExt_preserves_form hB L U hU0 hUadd hU
      (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t x.val (J_M y.val)
    exact hpres

/-- Strong continuity on `DecompExt hB L` deduced from pointwise continuity at `0` on `H` and
the uniform operator bound `‖U_ext t‖ ≤ √c`. -/
theorem unitaryGroupExt_continuousAt_zero_of_pointwise (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f)
    (hpt : ∀ f : H, Tendsto (fun t : ℝ ↦ L.decompNorm (U t f - f)) (𝓝 0) (𝓝 0))
    (u : DecompExt hB L) :
    ContinuousAt (fun t : ℝ ↦
      unitaryGroupExt hB L U hU0 hUadd hU (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t u) 0 := by
  let hJt : ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU s).toSymm f) ≤ C * L.decompNorm f :=
    fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hz := DFunLike.congr_fun
    (unitaryGroupExt_zero hB L U hU0 hUadd hU hJt) u
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply] at hz
  rw [hz]
  let M₀ : ℝ := max 1 (Real.sqrt c)
  have hM₀_ge : 1 ≤ M₀ := le_max_left 1 _
  have hM₀ : 0 < M₀ := zero_lt_one.trans_le hM₀_ge
  have hmem : u ∈ closure (Set.range (decompEmbed hB L)) :=
    (denseRange_decompEmbed hB L).closure_range ▸ Set.mem_univ u
  obtain ⟨_, ⟨f, rfl⟩, hfdist⟩ :=
    Metric.mem_closure_iff.mp hmem (ε / (3 * (M₀ + 1))) (by positivity)
  have hf_t := (Metric.tendsto_nhds.mp (hpt f)) (ε / 3) (by positivity)
  filter_upwards [hf_t] with t ht
  have hdist_f : dist (decompEmbed hB L f) u < ε / (3 * (M₀ + 1)) := by
    simpa only [dist_comm] using hfdist
  have htri := dist_triangle4
    (unitaryGroupExt hB L U hU0 hUadd hU hJt t u)
    (unitaryGroupExt hB L U hU0 hUadd hU hJt t (decompEmbed hB L f))
    (decompEmbed hB L f) u
  have h1 : dist (unitaryGroupExt hB L U hU0 hUadd hU hJt t u)
      (unitaryGroupExt hB L U hU0 hUadd hU hJt t (decompEmbed hB L f)) ≤
      M₀ * dist (decompEmbed hB L f) u := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖unitaryGroupExt hB L U hU0 hUadd hU hJt t (u - decompEmbed hB L f)‖
        ≤ ‖(unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L)‖ *
            ‖u - decompEmbed hB L f‖ :=
          (unitaryGroupExt hB L U hU0 hUadd hU hJt t :
            DecompExt hB L →L[ℂ] DecompExt hB L).le_opNorm _
      _ ≤ M₀ * ‖u - decompEmbed hB L f‖ := by
          gcongr
          exact (norm_unitaryGroupExt_le_sqrt hB L U hU0 hUadd hU hc0 hc t).trans (le_max_right _ _)
      _ = M₀ * dist (decompEmbed hB L f) u := by rw [dist_eq_norm, norm_sub_rev]
  have h2 : dist (unitaryGroupExt hB L U hU0 hUadd hU hJt t (decompEmbed hB L f))
      (decompEmbed hB L f) < ε / 3 := by
    rw [dist_eq_norm, unitaryGroupExt_decompEmbed, ← map_sub, norm_decompEmbed]
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (L.decompNorm_nonneg _)] using ht
  have h1' : M₀ * dist (decompEmbed hB L f) u < ε / 3 := by
    calc M₀ * dist (decompEmbed hB L f) u
        < M₀ * (ε / (3 * (M₀ + 1))) := mul_lt_mul_of_pos_left hdist_f hM₀
      _ = (M₀ / (3 * (M₀ + 1))) * ε := by ring
      _ < (1 / 3) * ε := mul_lt_mul_of_pos_right (by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith) hε
      _ = ε / 3 := by ring
  have h3' : dist (decompEmbed hB L f) u < ε / 3 := by
    calc dist (decompEmbed hB L f) u < ε / (3 * (M₀ + 1)) := hdist_f
      _ ≤ ε / 4 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
      _ < ε / 3 := by linarith
  linarith

/-- Corollary to Theorem `\ref{uf53}` (`main.tex:990-997`): under the uniform bound of
`\ref{uf53}` and strong continuity of `U_ext`, there exists a strictly positive operator `Θ_M`
inducing an equivalent amended Hilbert inner product `⟨·, ·⟩_M` in which `U_ext` is a unitary
strongly continuous group whose Stone generator `H` is self-adjoint (equivalently `i G_ℂ` is
self-adjoint where `G_ℂ` is the complex generator). -/
theorem cor_uf53_stoneGenerator (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f)
    (hcont : ∀ u : DecompExt hB L,
      ContinuousAt (fun t : ℝ ↦
        unitaryGroupExt hB L U hU0 hUadd hU (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t u) 0) :
    ∃ (M_ext : FundamentalDecomp (formExt hB L)) (J_M : DecompExt hB L →L[ℂ] DecompExt hB L)
      (hΘ : IsStrictlyPositive ((symmExtCLM hB L).comp J_M))
      (_ : ∀ (t : ℝ) (u : DecompExt hB L),
        J_M (unitaryGroupExt hB L U hU0 hUadd hU
          (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t u) =
          unitaryGroupExt hB L U hU0 hUadd hU
            (fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩) t (J_M u)),
      let U_amend := unitaryGroupAmended hB L U hU0 hUadd hU hc0 hc J_M hΘ hcont
      ∃ hU_unit : U_amend.IsUnitary,
        IsSelfAdjoint (U_amend.stoneGenerator hU_unit) ∧
          IsSelfAdjoint (Complex.I • U_amend.complexGenerator hU_unit) ∧
          (∀ u v : DecompExt hB L,
            M_ext.decompInner u v = ⟪u, ((symmExtCLM hB L).comp J_M) v⟫_ℂ) := by
  let hJt : ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU s).toSymm f) ≤ C * L.decompNorm f :=
    fun s (_ : 0 < s) ↦ ⟨c, hc0, hc s ‹0 < s›⟩
  obtain ⟨M_ext, J_M, hM_symm, hUt_inv, _, hU_unitary, hΘ, hM_inner⟩ :=
    uf53_ext hB L U hU0 hUadd hU hc0 hc
  have hcomm : ∀ (t : ℝ) (u : DecompExt hB L),
      J_M (unitaryGroupExt hB L U hU0 hUadd hU hJt t u) =
        unitaryGroupExt hB L U hU0 hUadd hU hJt t (J_M u) := fun t u ↦ by
    let Ut := (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L)
    have hsplit : u = M_ext.posProj u + M_ext.negProj u := (M_ext.posProj_add_negProj u).symm
    have hp : Ut (M_ext.posProj u) ∈ M_ext.posSub := by
      rw [← (hUt_inv t).1]; exact ⟨M_ext.posProj u, M_ext.posProj_mem u, rfl⟩
    have hn : Ut (M_ext.negProj u) ∈ M_ext.negSub := by
      rw [← (hUt_inv t).2]; exact ⟨M_ext.negProj u, M_ext.negProj_mem u, rfl⟩
    have hJM_eq : ∀ w : DecompExt hB L, J_M w = M_ext.toSymm w := fun w ↦ by
      rw [hM_symm]; rfl
    change J_M (Ut u) = Ut (J_M u)
    rw [hJM_eq (Ut u), hJM_eq u]
    have h1 : M_ext.toSymm (Ut u) = Ut (M_ext.posProj u) - Ut (M_ext.negProj u) := by
      have hu_s : Ut u = Ut (M_ext.posProj u) + Ut (M_ext.negProj u) := by
        nth_rw 1 [hsplit]; rw [map_add]
      rw [hu_s, M_ext.toSymm_apply, map_add, map_add,
        M_ext.posProj_eq_self_of_mem hp, M_ext.posProj_eq_zero_of_mem_neg hn, add_zero,
        M_ext.negProj_eq_zero_of_mem_pos hp, M_ext.negProj_eq_self_of_mem hn, zero_add]
    have h2 : Ut (M_ext.toSymm u) = Ut (M_ext.posProj u) - Ut (M_ext.negProj u) := by
      rw [M_ext.toSymm_apply, map_sub]
    exact h1.trans h2.symm
  let U_amend := unitaryGroupAmended hB L U hU0 hUadd hU hc0 hc J_M hΘ hcont
  have hU_unit : U_amend.IsUnitary :=
    unitaryGroupAmended_isUnitary hB L U hU0 hUadd hU hc0 hc J_M hΘ hcomm hcont
  refine ⟨M_ext, J_M, hΘ, hcomm, hU_unit,
    TauCeti.Semigroups.StronglyContinuousGroup.isSelfAdjoint_stoneGenerator U_amend hU_unit,
    LinearPMap.isSelfAdjoint_smul_of_adjoint_eq_neg Complex.I_re Complex.I_ne_zero
      hU_unit.complexGenerator_adjoint_eq_neg,
    hM_inner⟩

end StoneGeneratorCorollary

end Papers.arxiv_2411_04247
