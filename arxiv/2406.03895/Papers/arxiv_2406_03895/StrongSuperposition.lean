module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Arnau, Jose M. Calabuig, Ezgi
   Erdoğan, Enrique A. Sánchez Pérez, "Lattice Lipschitz superposition operators on Banach
   function spaces", arXiv:2406.03895, https://arxiv.org/abs/2406.03895. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.KoetheBochner
public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Multiplier
public import Papers.arxiv_2406_03895.LatticeLipschitz

/-!
# Strongly Lattice Lipschitz Superposition Operators and Fatou Representation

Formalization of Section 4 of R. Arnau, J. M. Calabuig, E. Erdoğan, and E. A. Sánchez Pérez,
*Lattice Lipschitz superposition operators on Banach function spaces*
(`main.tex`, `lines 994–1312`): pointwise superposition operators
associated to Köthe–Bochner kernels in `KoetheBochner μ (MultiplierSpace μ X Y) (LipZero ℝ 0)`,
Lipschitz continuity and optimal lattice Lipschitz bound functions, injectivity of the kernel-to-
operator correspondence, the Banach space `StronglyLatticeLipschitz μ X Y` and its isometric
identifications for endomorphisms and finite-measure Lebesgue spaces, countable-infimum simple-
function approximation, and the Fatou `L^∞`-approximation characterization with exact norm
supremum.

## Main declarations

- `koetheBochnerSuperposition`,
  `coeFn_toAEEqFun_koetheBochnerSuperposition`,
  `norm_koetheBochnerSuperposition_sub_le`,
  `lipschitzWith_koetheBochnerSuperposition`,
  `isLatticeLipschitzWith_koetheBochnerSuperposition`,
  `ae_norm_le_of_isLatticeLipschitzWith_koetheBochnerSuperposition`,
  `koetheBochnerSuperposition_injective`,
  `koetheBochnerOfAEStronglyMeasurable`,
  `ae_eq_iff_eq_of_ae_lipZero_rep`.
- `IsStronglyLatticeLipschitz`,
  `isStronglyLatticeLipschitz_iff_mem_range`,
  `StronglyLatticeLipschitz`,
  `StronglyLatticeLipschitz.koetheBochnerEquiv`,
  `StronglyLatticeLipschitz.endoEquivLpTop`,
  `StronglyLatticeLipschitz.subsingleton_lp_Icc_of_lt`,
  `StronglyLatticeLipschitz.lpEquivBochnerLp`,
  `clampLipZeroOp`,
  `not_isStronglyLatticeLipschitz_clampLipZeroOp_Icc`.
- `lpTopToMultiplierKoetheBochner`,
  `exists_monotone_ae_tendsto_norm_mul_of_simpleFunc_approx`,
  `StronglyLatticeLipschitz.exists_lpTop_approx_ciSup_norm_eq`,
  `isStronglyLatticeLipschitz_iff_exists_lpTop_approx`,
  `nontrivial_stronglyLatticeLipschitz_and_fatou_lp_two_one_Icc`.

## Source correspondence

- `\label{th1strong}` (`lines 995–1008`): `koetheBochnerSuperposition`,
  `coeFn_toAEEqFun_koetheBochnerSuperposition`, `norm_koetheBochnerSuperposition_sub_le`,
  `lipschitzWith_koetheBochnerSuperposition`,
  `isLatticeLipschitzWith_koetheBochnerSuperposition`,
  `ae_norm_le_of_isLatticeLipschitzWith_koetheBochnerSuperposition`,
  `koetheBochnerSuperposition_injective`, `koetheBochnerOfAEStronglyMeasurable`,
  `ae_eq_iff_eq_of_ae_lipZero_rep`,
  `koetheBochnerSuperposition_ofAEStronglyMeasurable_eq_iff`,
  `ae_norm_eq_of_koetheBochnerSuperposition_ofAEStronglyMeasurable_eq`,
  `koetheBochnerSuperposition_ofStronglyMeasurable_eq_iff`,
  `ae_norm_eq_of_koetheBochnerSuperposition_ofStronglyMeasurable_eq`.
- `lines 1091–1095`: `clampLipZeroOp`, `isLatticeLipschitzWith_one_clampLipZeroOp`,
  `not_isStronglyLatticeLipschitz_clampLipZeroOp_Icc`.
- `\label{defSSL}` (`lines 1100–1106`): `IsStronglyLatticeLipschitz`,
  `isStronglyLatticeLipschitz_iff_mem_range`, `IsStronglyLatticeLipschitz.map_zero`,
  `IsStronglyLatticeLipschitz.isLatticeLipschitz`,
  `IsStronglyLatticeLipschitz.exists_lipschitzWith`, `StronglyLatticeLipschitz`,
  `StronglyLatticeLipschitz.koetheBochnerEquiv`,
  `StronglyLatticeLipschitz.norm_koetheBochnerEquiv`.
- `lines 1109–1120`: `StronglyLatticeLipschitz.endoEquivLpTop`,
  `StronglyLatticeLipschitz.subsingleton_lp_Icc_of_lt`,
  `StronglyLatticeLipschitz.lpEquivBochnerLp`.
- `lines 1126–1154`: `exists_monotone_ae_tendsto_norm_mul_of_simpleFunc_approx`.
- `\label{repFat}` (`lines 1158–1187`): `lpTopToMultiplierKoetheBochner`,
  `StronglyLatticeLipschitz.exists_lpTop_approx_ciSup_norm_eq`,
  `isStronglyLatticeLipschitz_iff_exists_lpTop_approx`,
  `nontrivial_stronglyLatticeLipschitz_and_fatou_lp_two_one_Icc`.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_03895

/-! ### 1. Pointwise `LipZero` Helpers and Rational Density -/

section LipZeroHelpers

private lemma lipZero_continuous (φ : OptimalTransport.LipZero ℝ 0) : Continuous φ :=
  (OptimalTransport.LipZero.lipschitzWith_lipschitzConst φ).continuous

private lemma lipZero_abs_sub_le (φ : OptimalTransport.LipZero ℝ 0) (x y : ℝ) :
    |φ x - φ y| ≤ ‖φ‖ * |x - y| := by
  simpa only [OptimalTransport.LipZero.norm_def, Real.dist_eq] using
    OptimalTransport.LipZero.abs_sub_le_lipschitzConst_mul_dist φ x y

private lemma lipZero_abs_apply_le (φ : OptimalTransport.LipZero ℝ 0) (x : ℝ) :
    |φ x| ≤ ‖φ‖ * |x| := by
  simpa only [OptimalTransport.LipZero.norm_def, Real.dist_eq, sub_zero] using
    OptimalTransport.LipZero.abs_apply_le_lipschitzConst_mul_dist φ x

private lemma exists_rat_seq_tendsto (r : ℝ) :
    ∃ q : ℕ → ℚ, Tendsto (fun n ↦ (q n : ℝ)) atTop (nhds r) := by
  have hmem : r ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := by
    rw [(Rat.denseRange_cast (𝕜 := ℝ)).closure_eq]; exact Set.mem_univ r
  have hseq (n : ℕ) : ∃ q : ℚ, dist (q : ℝ) r < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨q, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hmem (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨q, by simpa only [dist_comm] using hd⟩
  choose q hq using hseq
  refine ⟨q, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hq n).trans_le ((one_div_le_one_div_of_le (by positivity) ?_).trans hN.le)⟩
  exact_mod_cast Nat.succ_le_succ hn

private lemma lipZero_eq_of_forall_rat {φ ψ : OptimalTransport.LipZero ℝ 0}
    (h : ∀ q : ℚ, φ (q : ℝ) = ψ (q : ℝ)) : φ = ψ := by
  refine DFunLike.ext φ ψ fun x ↦ ?_
  obtain ⟨q, hq⟩ := exists_rat_seq_tendsto x
  exact tendsto_nhds_unique (((lipZero_continuous φ).tendsto x).comp hq)
    ((((lipZero_continuous ψ).tendsto x).comp hq).congr fun n ↦ (h (q n)).symm)

private lemma lipZero_norm_le_of_forall_rat {φ : OptimalTransport.LipZero ℝ 0} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ p q : ℚ, |φ (p : ℝ) - φ (q : ℝ)| ≤ C * |(p : ℝ) - (q : ℝ)|) :
    ‖φ‖ ≤ C := by
  rw [OptimalTransport.LipZero.norm_def, OptimalTransport.LipZero.lipschitzConst_le_iff φ hC]
  intro x y; obtain ⟨p, hp⟩ := exists_rat_seq_tendsto x; obtain ⟨q, hq⟩ := exists_rat_seq_tendsto y
  have hlhs : Tendsto (fun n ↦ |φ (p n : ℝ) - φ (q n : ℝ)|) atTop (nhds |φ x - φ y|) :=
    ((((lipZero_continuous φ).tendsto x).comp hp).sub
      (((lipZero_continuous φ).tendsto y).comp hq)).abs
  have hrhs : Tendsto (fun n ↦ C * |(p n : ℝ) - (q n : ℝ)|) atTop (nhds (C * dist x y)) := by
    rw [Real.dist_eq]; exact tendsto_const_nhds.mul (hp.sub hq).abs
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ h (p n) (q n))

private lemma abs_ae_eq_fun_le_iff_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω →ₘ[μ] ℝ} : |a| ≤ |b| ↔ ∀ᵐ ω ∂μ, |a ω| ≤ |b ω| := by
  rw [← AEEqFun.coeFn_le]
  exact ⟨fun h ↦ by filter_upwards [h, AEEqFun.coeFn_abs a, AEEqFun.coeFn_abs b] with ω hω ha hb
                    rwa [ha, hb] at hω,
         fun h ↦ by filter_upwards [h, AEEqFun.coeFn_abs a, AEEqFun.coeFn_abs b] with ω hω ha hb
                    rwa [ha, hb]⟩

end LipZeroHelpers

/-! ### 2. Superposition Operators from `KoetheBochner μ (MultiplierSpace μ X Y) (LipZero ℝ 0)` -/

section KoetheBochnerSuperposition
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  [KoetheFunctionSpace μ Y]

private lemma koetheBochnerSuperposition_abs_le
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) (f : X) :
    |superpositionL0 μ X Φ.val
        (aemeasurable_eval_of_aestronglyMeasurable Φ.val.aestronglyMeasurable) f| ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ.normElement.mulOp |f|)| := by
  rw [abs_ae_eq_fun_le_iff_ae]
  filter_upwards [coeFn_superpositionL0 μ X Φ.val
      (aemeasurable_eval_of_aestronglyMeasurable Φ.val.aestronglyMeasurable) f,
    MultiplierSpace.coeFn_toAEEqFun_mulOp_apply Φ.normElement |f|, Φ.coeFn_toAEEqFun_normElement,
    (KoetheFunctionSpace.toAEEqFun_abs (μ := μ) f) ▸
      AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) f)] with ω hsup hmul hnp habs
  rw [MultiplierSpace.toAEEqFun_eq_val] at hnp; rw [hsup, hmul, hnp, habs]
  exact (lipZero_abs_apply_le (Φ.val ω) _).trans (le_abs_self _)

/-- Pointwise nonlinear superposition operator `T_Φ : X → Y` induced by a Köthe–Bochner kernel
`Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)`, characterized
`μ`-almost everywhere by `(T_Φ f) ω = Φ.val ω (f ω)`. -/
def koetheBochnerSuperposition
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) (f : X) : Y :=
  KoetheFunctionSpace.ofAbsLe (koetheBochnerSuperposition_abs_le Φ f)

/-- The `L⁰(μ)` image of `koetheBochnerSuperposition Φ f` coincides with `superpositionL0` of
`Φ.val` applied to `f`. -/
theorem toAEEqFun_koetheBochnerSuperposition
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) (f : X) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) (koetheBochnerSuperposition Φ f) =
      superpositionL0 μ X Φ.val
        (aemeasurable_eval_of_aestronglyMeasurable Φ.val.aestronglyMeasurable) f :=
  KoetheFunctionSpace.toAEEqFun_ofAbsLe (koetheBochnerSuperposition_abs_le Φ f)

/-- Almost-everywhere representative formula for `koetheBochnerSuperposition Φ f`. -/
theorem coeFn_toAEEqFun_koetheBochnerSuperposition
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) (f : X) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (koetheBochnerSuperposition Φ f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ (Φ.val ω) (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) := by
  rw [toAEEqFun_koetheBochnerSuperposition]; exact coeFn_superpositionL0 μ X Φ.val _ f

@[simp, grind =] theorem koetheBochnerSuperposition_zero_right
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    koetheBochnerSuperposition Φ 0 = 0 :=
  KoetheFunctionSpace.ext (μ := μ) <| by
    rw [toAEEqFun_koetheBochnerSuperposition, superpositionL0_zero, map_zero]

@[simp, grind =] theorem koetheBochnerSuperposition_zero_left :
    koetheBochnerSuperposition
      (0 : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) = 0 := by
  ext f; apply KoetheFunctionSpace.ext_ae (μ := μ); rw [Pi.zero_apply, map_zero]
  filter_upwards [coeFn_toAEEqFun_koetheBochnerSuperposition
      (0 : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) f,
    (AEEqFun.coeFn_zero :
      ((0 : Ω →ₘ[μ] OptimalTransport.LipZero ℝ 0) : Ω → OptimalTransport.LipZero ℝ 0) =ᵐ[μ] 0),
    (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)] with ω hsup h0Φ h0R
  rw [hsup, KoetheBochner.val_zero, h0Φ, Pi.zero_apply, OptimalTransport.LipZero.zero_apply,
    h0R, Pi.zero_apply]

/-- Operator-space additivity of `koetheBochnerSuperposition` in the kernel `Φ`. -/
@[simp, grind =] theorem koetheBochnerSuperposition_add
    (Φ Ψ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    koetheBochnerSuperposition (Φ + Ψ) =
      koetheBochnerSuperposition Φ + koetheBochnerSuperposition Ψ := by
  ext f; apply KoetheFunctionSpace.ext_ae (μ := μ); rw [Pi.add_apply, map_add]
  filter_upwards [coeFn_toAEEqFun_koetheBochnerSuperposition (Φ + Ψ) f,
    coeFn_toAEEqFun_koetheBochnerSuperposition Φ f,
    coeFn_toAEEqFun_koetheBochnerSuperposition Ψ f, AEEqFun.coeFn_add Φ.val Ψ.val,
    AEEqFun.coeFn_add (KoetheFunctionSpace.toAEEqFun (μ := μ) (koetheBochnerSuperposition Φ f))
      (KoetheFunctionSpace.toAEEqFun (μ := μ) (koetheBochnerSuperposition Ψ f))]
    with ω h12 h1 h2 hadd_val hadd_y
  rw [h12, KoetheBochner.val_add, hadd_val, Pi.add_apply, OptimalTransport.LipZero.add_apply,
    hadd_y, Pi.add_apply, h1, h2]

/-- Operator-space scalar homogeneity of `koetheBochnerSuperposition` in the kernel `Φ`. -/
@[simp, grind =] theorem koetheBochnerSuperposition_smul (c : ℝ)
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    koetheBochnerSuperposition (c • Φ) = c • koetheBochnerSuperposition Φ := by
  ext f; apply KoetheFunctionSpace.ext_ae (μ := μ); rw [Pi.smul_apply, map_smul]
  filter_upwards [coeFn_toAEEqFun_koetheBochnerSuperposition (c • Φ) f,
    coeFn_toAEEqFun_koetheBochnerSuperposition Φ f, AEEqFun.coeFn_smul c Φ.val,
    AEEqFun.coeFn_smul c
      (KoetheFunctionSpace.toAEEqFun (μ := μ) (koetheBochnerSuperposition Φ f))]
    with ω hc h1 hsm_val hsm_y
  rw [hc, KoetheBochner.val_smul, hsm_val, Pi.smul_apply, OptimalTransport.LipZero.smul_apply,
    hsm_y, Pi.smul_apply, smul_eq_mul, h1]

/-- Operator-space negation of `koetheBochnerSuperposition` in the kernel `Φ`. -/
@[simp, grind =] theorem koetheBochnerSuperposition_neg
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    koetheBochnerSuperposition (-Φ) = -koetheBochnerSuperposition Φ := by
  simpa only [neg_one_smul] using koetheBochnerSuperposition_smul (-1 : ℝ) Φ

/-- Operator-space subtraction of `koetheBochnerSuperposition` in the kernel `Φ`. -/
@[simp, grind =] theorem koetheBochnerSuperposition_sub
    (Φ Ψ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    koetheBochnerSuperposition (Φ - Ψ) =
      koetheBochnerSuperposition Φ - koetheBochnerSuperposition Ψ := by
  rw [sub_eq_add_neg, koetheBochnerSuperposition_add, koetheBochnerSuperposition_neg,
    ← sub_eq_add_neg]

/-- Norm Lipschitz bound `‖T_Φ f - T_Φ g‖ ≤ ‖Φ‖ * ‖f - g‖` for `koetheBochnerSuperposition Φ`. -/
theorem norm_koetheBochnerSuperposition_sub_le
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) (f g : X) :
    ‖koetheBochnerSuperposition Φ f - koetheBochnerSuperposition Φ g‖ ≤ ‖Φ‖ * ‖f - g‖ := by
  have hdom : |KoetheFunctionSpace.toAEEqFun (μ := μ)
      (koetheBochnerSuperposition Φ f - koetheBochnerSuperposition Φ g)| ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ.normElement.mulOp |f - g|)| := by
    rw [map_sub, abs_ae_eq_fun_le_iff_ae]
    filter_upwards [coeFn_toAEEqFun_koetheBochnerSuperposition Φ f,
      coeFn_toAEEqFun_koetheBochnerSuperposition Φ g,
      AEEqFun.coeFn_sub (KoetheFunctionSpace.toAEEqFun (μ := μ) (koetheBochnerSuperposition Φ f))
        (KoetheFunctionSpace.toAEEqFun (μ := μ) (koetheBochnerSuperposition Φ g)),
      MultiplierSpace.coeFn_toAEEqFun_mulOp_apply Φ.normElement |f - g|,
      Φ.coeFn_toAEEqFun_normElement,
      (KoetheFunctionSpace.toAEEqFun_abs (μ := μ) (f - g)) ▸
        AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) (f - g)),
      (map_sub (KoetheFunctionSpace.toAEEqFun (μ := μ)) f g) ▸
        AEEqFun.coeFn_sub (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
          (KoetheFunctionSpace.toAEEqFun (μ := μ) g)] with ω hfω hgω hsub_y hmul hnp habs hsub_x
    rw [MultiplierSpace.toAEEqFun_eq_val] at hnp
    rw [hsub_y, Pi.sub_apply, hfω, hgω, hmul, hnp, habs, hsub_x, Pi.sub_apply]
    exact (lipZero_abs_sub_le (Φ.val ω) _ _).trans (le_abs_self _)
  calc ‖koetheBochnerSuperposition Φ f - koetheBochnerSuperposition Φ g‖
      ≤ ‖Φ.normElement.mulOp |f - g|‖ :=
        KoetheFunctionSpace.norm_le_norm_of_abs_toAEEqFun_le (μ := μ) hdom
    _ ≤ ‖Φ.normElement‖ * ‖|f - g|‖ := Φ.normElement.norm_mulOp_apply_le |f - g|
    _ = ‖Φ‖ * ‖f - g‖ := by rw [KoetheBochner.norm_def, norm_abs_eq_norm]

/-- Norm growth bound `‖koetheBochnerSuperposition Φ f‖ ≤ ‖Φ‖ * ‖f‖`. -/
theorem norm_koetheBochnerSuperposition_le
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) (f : X) :
    ‖koetheBochnerSuperposition Φ f‖ ≤ ‖Φ‖ * ‖f‖ := by
  simpa only [koetheBochnerSuperposition_zero_right, sub_zero] using
    norm_koetheBochnerSuperposition_sub_le Φ f 0

/-- Every `Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)` induces a
`‖Φ‖₊`-Lipschitz operator `X → Y`. -/
theorem lipschitzWith_koetheBochnerSuperposition
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    LipschitzWith ‖Φ‖₊ (koetheBochnerSuperposition Φ) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [dist_eq_norm, coe_nnNorm] using norm_koetheBochnerSuperposition_sub_le Φ f g

/-- `koetheBochnerSuperposition Φ` is lattice Lipschitz with bound function `ω ↦ ‖Φ.val ω‖`. -/
theorem isLatticeLipschitzWith_koetheBochnerSuperposition
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    IsLatticeLipschitzWith μ (fun ω ↦ ‖Φ.val ω‖) (koetheBochnerSuperposition Φ) := by
  rw [isLatticeLipschitzWith_iff]; refine ⟨fun ω ↦ norm_nonneg (Φ.val ω), fun f g ↦ ?_⟩
  filter_upwards [coeFn_toAEEqFun_koetheBochnerSuperposition Φ f,
    coeFn_toAEEqFun_koetheBochnerSuperposition Φ g] with ω hfω hgω
  rw [hfω, hgω]; exact lipZero_abs_sub_le (Φ.val ω) _ _

/-- `koetheBochnerSuperposition Φ` is lattice Lipschitz from `X` to `Y`. -/
theorem isLatticeLipschitz_koetheBochnerSuperposition
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    IsLatticeLipschitz μ (koetheBochnerSuperposition Φ) := by
  rw [isLatticeLipschitz_def]
  exact ⟨fun ω ↦ ‖Φ.val ω‖, isLatticeLipschitzWith_koetheBochnerSuperposition Φ⟩

/-- **Minimality of the lattice Lipschitz bound function**: if `h : Ω → ℝ` satisfies the lattice
Lipschitz inequality for `koetheBochnerSuperposition Φ`, then `(fun ω ↦ ‖Φ.val ω‖) ≤ᵐ[μ] h`. -/
theorem ae_norm_le_of_isLatticeLipschitzWith_koetheBochnerSuperposition
    {Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)} {h : Ω → ℝ}
    (hh : IsLatticeLipschitzWith μ h (koetheBochnerSuperposition Φ)) :
    (fun ω ↦ ‖Φ.val ω‖) ≤ᵐ[μ] h := by
  obtain ⟨hh0, hh_ineq⟩ := (isLatticeLipschitzWith_iff μ).mp hh
  have hpq : ∀ r : ℚ × ℚ, ∀ᵐ ω ∂μ,
      |Φ.val ω (r.1 : ℝ) - Φ.val ω (r.2 : ℝ)| ≤ h ω * |(r.1 : ℝ) - (r.2 : ℝ)| := fun ⟨p, q⟩ ↦ by
    have hp := (KoetheFunctionSpace.toAEEqFun_const (μ := μ) (X := X) (p : ℝ)) ▸
      AEEqFun.coeFn_const Ω (p : ℝ)
    have hq := (KoetheFunctionSpace.toAEEqFun_const (μ := μ) (X := X) (q : ℝ)) ▸
      AEEqFun.coeFn_const Ω (q : ℝ)
    filter_upwards [hh_ineq (KoetheFunctionSpace.const μ X (p : ℝ))
        (KoetheFunctionSpace.const μ X (q : ℝ)),
      coeFn_toAEEqFun_koetheBochnerSuperposition Φ (KoetheFunctionSpace.const μ X (p : ℝ)),
      coeFn_toAEEqFun_koetheBochnerSuperposition Φ (KoetheFunctionSpace.const μ X (q : ℝ)),
      hp, hq] with ω hω hsup_p hsup_q hpω hqω
    rwa [hsup_p, hsup_q, hpω, hqω, Function.const_apply, Function.const_apply] at hω
  filter_upwards [ae_all_iff.mpr hpq] with ω hω
  exact lipZero_norm_le_of_forall_rat (hh0 ω) fun p q ↦ hω (p, q)

/-- Pointwise `LipZero ℝ 0` representation determines the kernel `μ`-almost everywhere: two
operators `T₁, T₂ : X → Y` represented `μ`-a.e. by `Φ_fn, Ψ_fn : Ω → OptimalTransport.LipZero ℝ 0`
are equal if and only if `Φ_fn =ᵐ[μ] Ψ_fn`. -/
theorem ae_eq_iff_eq_of_ae_lipZero_rep {Φ_fn Ψ_fn : Ω → OptimalTransport.LipZero ℝ 0}
    {T₁ T₂ : X → Y}
    (hT₁ : ∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T₁ f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Φ_fn ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω))
    (hT₂ : ∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T₂ f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Ψ_fn ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)) :
    Φ_fn =ᵐ[μ] Ψ_fn ↔ T₁ = T₂ := by
  refine ⟨fun hae ↦ funext fun f ↦ KoetheFunctionSpace.ext_ae (μ := μ) ?_, fun hT ↦ ?_⟩
  · filter_upwards [hT₁ f, hT₂ f, hae] with ω h₁ h₂ hΦΨ; rw [h₁, h₂, hΦΨ]
  · have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ, Φ_fn ω (q : ℝ) = Ψ_fn ω (q : ℝ) := fun q ↦ by
      have hc := (KoetheFunctionSpace.toAEEqFun_const (μ := μ) (X := X) (q : ℝ)) ▸
        AEEqFun.coeFn_const Ω (q : ℝ)
      have heq_f : T₁ (KoetheFunctionSpace.const μ X (q : ℝ)) =
          T₂ (KoetheFunctionSpace.const μ X (q : ℝ)) := congrFun hT _
      filter_upwards [hT₁ (KoetheFunctionSpace.const μ X (q : ℝ)),
        heq_f ▸ hT₂ (KoetheFunctionSpace.const μ X (q : ℝ)), hc] with ω h₁ h₂ hcω
      rw [hcω, Function.const_apply] at h₁ h₂; exact h₁.symm.trans h₂
    filter_upwards [ae_all_iff.mpr hq] with ω hω using lipZero_eq_of_forall_rat hω

/-- Injectivity of the Köthe–Bochner superposition map `Φ ↦ koetheBochnerSuperposition Φ`. -/
theorem koetheBochnerSuperposition_injective :
    Function.Injective (koetheBochnerSuperposition (μ := μ) (X := X) (Y := Y)) :=
  fun Φ Ψ h ↦ KoetheBochner.ext_ae <|
    (ae_eq_iff_eq_of_ae_lipZero_rep (coeFn_toAEEqFun_koetheBochnerSuperposition Φ)
      (coeFn_toAEEqFun_koetheBochnerSuperposition Ψ)).mpr h

@[simp, grind =] theorem koetheBochnerSuperposition_inj
    {Φ Ψ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)} :
    koetheBochnerSuperposition Φ = koetheBochnerSuperposition Ψ ↔ Φ = Ψ :=
  koetheBochnerSuperposition_injective.eq_iff

@[simp, grind =] theorem koetheBochnerSuperposition_eq_zero
    {Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)} :
    koetheBochnerSuperposition Φ = 0 ↔ Φ = 0 := by
  rw [← koetheBochnerSuperposition_zero_left (μ := μ) (X := X) (Y := Y),
    koetheBochnerSuperposition_inj]

/-- Bundle an `AEStronglyMeasurable` function `Φ_fn : Ω → OptimalTransport.LipZero ℝ 0` whose
pointwise norm profile lies in `MultiplierSpace μ X Y` as an element of
`KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)`. -/
def koetheBochnerOfAEStronglyMeasurable {Φ_fn : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : AEStronglyMeasurable Φ_fn μ)
    (hmul : ∃ g : MultiplierSpace μ X Y,
      KoetheFunctionSpace.toAEEqFun (μ := μ) g = AEEqFun.mk (fun ω ↦ ‖Φ_fn ω‖) hΦ.norm) :
    KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0) where
  val := AEEqFun.mk Φ_fn hΦ
  exists_toAEEqFun_eq_normProfile := by
    obtain ⟨g, hg⟩ := hmul; refine ⟨g, hg.trans (AEEqFun.ext ?_)⟩
    filter_upwards [AEEqFun.coeFn_mk (fun ω ↦ ‖Φ_fn ω‖) hΦ.norm,
      AEEqFun.coeFn_normProfile (AEEqFun.mk Φ_fn hΦ), AEEqFun.coeFn_mk Φ_fn hΦ]
      with ω hmk_n hnp hmk
    rw [hmk_n, hnp, hmk]

@[simp, grind =] theorem val_koetheBochnerOfAEStronglyMeasurable
    {Φ_fn : Ω → OptimalTransport.LipZero ℝ 0} (hΦ : AEStronglyMeasurable Φ_fn μ)
    (hmul : ∃ g : MultiplierSpace μ X Y,
      KoetheFunctionSpace.toAEEqFun (μ := μ) g = AEEqFun.mk (fun ω ↦ ‖Φ_fn ω‖) hΦ.norm) :
    (koetheBochnerOfAEStronglyMeasurable hΦ hmul).val = AEEqFun.mk Φ_fn hΦ := by rfl

/-- Function-representative equivalence for `AEStronglyMeasurable` kernels: two kernels induce the
same superposition operator `X → Y` if and only if they agree `μ`-almost everywhere. -/
theorem koetheBochnerSuperposition_ofAEStronglyMeasurable_eq_iff
    {Φ_fn Ψ_fn : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : AEStronglyMeasurable Φ_fn μ)
    (hΦ_mul : ∃ g : MultiplierSpace μ X Y,
      KoetheFunctionSpace.toAEEqFun (μ := μ) g = AEEqFun.mk (fun ω ↦ ‖Φ_fn ω‖) hΦ.norm)
    (hΨ : AEStronglyMeasurable Ψ_fn μ)
    (hΨ_mul : ∃ g : MultiplierSpace μ X Y,
      KoetheFunctionSpace.toAEEqFun (μ := μ) g = AEEqFun.mk (fun ω ↦ ‖Ψ_fn ω‖) hΨ.norm) :
    koetheBochnerSuperposition (koetheBochnerOfAEStronglyMeasurable hΦ hΦ_mul) =
      koetheBochnerSuperposition (koetheBochnerOfAEStronglyMeasurable hΨ hΨ_mul) ↔
      Φ_fn =ᵐ[μ] Ψ_fn := by
  rw [koetheBochnerSuperposition_inj, KoetheBochner.ext_iff,
    val_koetheBochnerOfAEStronglyMeasurable, val_koetheBochnerOfAEStronglyMeasurable,
    AEEqFun.mk_eq_mk]

/-- Equality of superposition operators induced by two `AEStronglyMeasurable` kernels implies
`μ`-a.e. equality of their pointwise Lipschitz-norm bound functions. -/
theorem ae_norm_eq_of_koetheBochnerSuperposition_ofAEStronglyMeasurable_eq
    {Φ_fn Ψ_fn : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : AEStronglyMeasurable Φ_fn μ)
    (hΦ_mul : ∃ g : MultiplierSpace μ X Y,
      KoetheFunctionSpace.toAEEqFun (μ := μ) g = AEEqFun.mk (fun ω ↦ ‖Φ_fn ω‖) hΦ.norm)
    (hΨ : AEStronglyMeasurable Ψ_fn μ)
    (hΨ_mul : ∃ g : MultiplierSpace μ X Y,
      KoetheFunctionSpace.toAEEqFun (μ := μ) g = AEEqFun.mk (fun ω ↦ ‖Ψ_fn ω‖) hΨ.norm)
    (heq : koetheBochnerSuperposition (koetheBochnerOfAEStronglyMeasurable hΦ hΦ_mul) =
      koetheBochnerSuperposition (koetheBochnerOfAEStronglyMeasurable hΨ hΨ_mul)) :
    (fun ω ↦ ‖Φ_fn ω‖) =ᵐ[μ] fun ω ↦ ‖Ψ_fn ω‖ :=
  ((koetheBochnerSuperposition_ofAEStronglyMeasurable_eq_iff hΦ hΦ_mul hΨ hΨ_mul).mp heq).fun_comp
    Norm.norm

/-- Function-representative equivalence for `StronglyMeasurable` kernels: two strongly measurable
kernels in `MultiplierSpace μ X Y` induce the same superposition operator `X → Y` if and only if
`Φ_fn =ᵐ[μ] Ψ_fn`. -/
theorem koetheBochnerSuperposition_ofStronglyMeasurable_eq_iff
    {Φ_fn Ψ_fn : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : StronglyMeasurable Φ_fn)
    (hΦ_mul : ∃ g : MultiplierSpace μ X Y, KoetheFunctionSpace.toAEEqFun (μ := μ) g =
      AEEqFun.mk (fun ω ↦ ‖Φ_fn ω‖) hΦ.aestronglyMeasurable.norm)
    (hΨ : StronglyMeasurable Ψ_fn)
    (hΨ_mul : ∃ g : MultiplierSpace μ X Y, KoetheFunctionSpace.toAEEqFun (μ := μ) g =
      AEEqFun.mk (fun ω ↦ ‖Ψ_fn ω‖) hΨ.aestronglyMeasurable.norm) :
    koetheBochnerSuperposition
        (koetheBochnerOfAEStronglyMeasurable hΦ.aestronglyMeasurable hΦ_mul) =
      koetheBochnerSuperposition
        (koetheBochnerOfAEStronglyMeasurable hΨ.aestronglyMeasurable hΨ_mul) ↔
      Φ_fn =ᵐ[μ] Ψ_fn :=
  koetheBochnerSuperposition_ofAEStronglyMeasurable_eq_iff hΦ.aestronglyMeasurable hΦ_mul
    hΨ.aestronglyMeasurable hΨ_mul

/-- Equality of superposition operators induced by two strongly measurable kernels implies `μ`-a.e.
equality of their pointwise Lipschitz-norm bound functions `ω ↦ ‖Φ_fn ω‖` and `ω ↦ ‖Ψ_fn ω‖`. -/
theorem ae_norm_eq_of_koetheBochnerSuperposition_ofStronglyMeasurable_eq
    {Φ_fn Ψ_fn : Ω → OptimalTransport.LipZero ℝ 0}
    (hΦ : StronglyMeasurable Φ_fn)
    (hΦ_mul : ∃ g : MultiplierSpace μ X Y, KoetheFunctionSpace.toAEEqFun (μ := μ) g =
      AEEqFun.mk (fun ω ↦ ‖Φ_fn ω‖) hΦ.aestronglyMeasurable.norm)
    (hΨ : StronglyMeasurable Ψ_fn)
    (hΨ_mul : ∃ g : MultiplierSpace μ X Y, KoetheFunctionSpace.toAEEqFun (μ := μ) g =
      AEEqFun.mk (fun ω ↦ ‖Ψ_fn ω‖) hΨ.aestronglyMeasurable.norm)
    (heq : koetheBochnerSuperposition
        (koetheBochnerOfAEStronglyMeasurable hΦ.aestronglyMeasurable hΦ_mul) =
      koetheBochnerSuperposition
        (koetheBochnerOfAEStronglyMeasurable hΨ.aestronglyMeasurable hΨ_mul)) :
    (fun ω ↦ ‖Φ_fn ω‖) =ᵐ[μ] fun ω ↦ ‖Ψ_fn ω‖ :=
  ((koetheBochnerSuperposition_ofStronglyMeasurable_eq_iff hΦ hΦ_mul hΨ hΨ_mul).mp heq).fun_comp
    Norm.norm

/-! ### 3. Strongly Lattice Lipschitz Operators and the Banach Space `SLL(X(μ), Y(μ))` -/

variable (μ) in
/-- An operator `T : X → Y` is *strongly lattice Lipschitz* over `(Ω, μ)` if there exists a
strongly measurable kernel `Φ : Ω → OptimalTransport.LipZero ℝ 0` whose Lipschitz-norm profile
`ω ↦ ‖Φ ω‖` belongs to `MultiplierSpace μ X Y` and which represents `T` by pointwise composition
`μ`-almost everywhere. -/
def IsStronglyLatticeLipschitz (T : X → Y) : Prop :=
  ∃ (Φ : Ω → OptimalTransport.LipZero ℝ 0) (hΦ : StronglyMeasurable Φ),
    (∃ g : MultiplierSpace μ X Y,
      KoetheFunctionSpace.toAEEqFun (μ := μ) g =
        AEEqFun.mk (fun ω ↦ ‖Φ ω‖) hΦ.aestronglyMeasurable.norm) ∧
    ∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)

variable (μ) in
theorem isStronglyLatticeLipschitz_def (T : X → Y) :
    IsStronglyLatticeLipschitz μ T =
      ∃ (Φ : Ω → OptimalTransport.LipZero ℝ 0) (hΦ : StronglyMeasurable Φ),
        (∃ g : MultiplierSpace μ X Y,
          KoetheFunctionSpace.toAEEqFun (μ := μ) g =
            AEEqFun.mk (fun ω ↦ ‖Φ ω‖) hΦ.aestronglyMeasurable.norm) ∧
        ∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) := by rfl

/-- Non-dependent `=ᵐ[μ]` characterization of `IsStronglyLatticeLipschitz`. -/
theorem isStronglyLatticeLipschitz_iff {T : X → Y} :
    IsStronglyLatticeLipschitz μ T ↔
      ∃ Φ : Ω → OptimalTransport.LipZero ℝ 0, StronglyMeasurable Φ ∧
        (∃ g : MultiplierSpace μ X Y,
          (KoetheFunctionSpace.toAEEqFun (μ := μ) g : Ω → ℝ) =ᵐ[μ] fun ω ↦ ‖Φ ω‖) ∧
        ∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) :=
  ⟨fun ⟨Φ, hΦ, ⟨g, hg⟩, hT⟩ ↦ ⟨Φ, hΦ, ⟨g, hg ▸ AEEqFun.coeFn_mk _ _⟩, hT⟩,
    fun ⟨Φ, hΦ, ⟨g, hg⟩, hT⟩ ↦
      ⟨Φ, hΦ, ⟨g, AEEqFun.ext (hg.trans (AEEqFun.coeFn_mk _ _).symm)⟩, hT⟩⟩

/-- `T : X → Y` is strongly lattice Lipschitz if and only if `T` lies in the range of
`koetheBochnerSuperposition`. -/
@[simp, grind =] theorem isStronglyLatticeLipschitz_iff_mem_range {T : X → Y} :
    IsStronglyLatticeLipschitz μ T ↔
      T ∈ Set.range (koetheBochnerSuperposition (μ := μ) (X := X) (Y := Y)) := by
  refine ⟨fun ⟨Φ, hΦ, hmul, hT⟩ ↦ ?_, fun ⟨Φ_kb, hΦ_kb⟩ ↦ ?_⟩
  · let Φ_kb := koetheBochnerOfAEStronglyMeasurable hΦ.aestronglyMeasurable hmul
    refine ⟨Φ_kb, funext fun f ↦ KoetheFunctionSpace.ext_ae (μ := μ) ?_⟩
    filter_upwards [coeFn_toAEEqFun_koetheBochnerSuperposition Φ_kb f,
      AEEqFun.coeFn_mk Φ hΦ.aestronglyMeasurable, hT f] with ω hsup hmk hTf
    rw [hsup, val_koetheBochnerOfAEStronglyMeasurable, hmk, hTf]
  · subst hΦ_kb
    let hsm : AEStronglyMeasurable Φ_kb.val μ := Φ_kb.val.aestronglyMeasurable
    let Φ : Ω → OptimalTransport.LipZero ℝ 0 := hsm.mk Φ_kb.val
    have hΦ : StronglyMeasurable Φ := hsm.stronglyMeasurable_mk
    have hae : (Φ_kb.val : Ω → OptimalTransport.LipZero ℝ 0) =ᵐ[μ] Φ := hsm.ae_eq_mk
    refine ⟨Φ, hΦ, ⟨Φ_kb.normElement, AEEqFun.ext ?_⟩, fun f ↦ ?_⟩
    · filter_upwards [Φ_kb.coeFn_toAEEqFun_normElement, hae,
        AEEqFun.coeFn_mk (fun ω ↦ ‖Φ ω‖) hΦ.aestronglyMeasurable.norm] with ω hnp haeω hmk
      rw [hnp, haeω, hmk]
    · filter_upwards [coeFn_toAEEqFun_koetheBochnerSuperposition Φ_kb f, hae] with ω hsup haeω
      rw [hsup, haeω]

/-- Every strongly lattice Lipschitz operator maps `0` to `0`. -/
theorem IsStronglyLatticeLipschitz.map_zero {T : X → Y} (hT : IsStronglyLatticeLipschitz μ T) :
    T 0 = 0 := by
  obtain ⟨Φ, rfl⟩ := isStronglyLatticeLipschitz_iff_mem_range.mp hT
  exact koetheBochnerSuperposition_zero_right Φ

/-- Every strongly lattice Lipschitz operator is lattice Lipschitz. -/
theorem IsStronglyLatticeLipschitz.isLatticeLipschitz {T : X → Y}
    (hT : IsStronglyLatticeLipschitz μ T) : IsLatticeLipschitz μ T := by
  obtain ⟨Φ, rfl⟩ := isStronglyLatticeLipschitz_iff_mem_range.mp hT
  exact isLatticeLipschitz_koetheBochnerSuperposition Φ

/-- Every strongly lattice Lipschitz operator is norm Lipschitz continuous. -/
theorem IsStronglyLatticeLipschitz.exists_lipschitzWith {T : X → Y}
    (hT : IsStronglyLatticeLipschitz μ T) : ∃ K : ℝ≥0, LipschitzWith K T := by
  obtain ⟨Φ, rfl⟩ := isStronglyLatticeLipschitz_iff_mem_range.mp hT
  exact ⟨‖Φ‖₊, lipschitzWith_koetheBochnerSuperposition Φ⟩

end KoetheBochnerSuperposition

/-- The Banach space `SLL(X(μ), Y(μ))` of strongly lattice Lipschitz operators from `X` to `Y`
over `(Ω, μ)`, normed by `‖Lip(Φ)‖_{ℳ(X, Y)}`. -/
@[ext]
structure StronglyLatticeLipschitz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    [KoetheFunctionSpace μ Y] where
  /-- Underlying nonlinear operator `X → Y`. -/
  toFun : X → Y
  /-- Proof that `toFun` is strongly lattice Lipschitz over `(Ω, μ)`. -/
  isStronglyLatticeLipschitz' : IsStronglyLatticeLipschitz μ toFun

namespace StronglyLatticeLipschitz

section BanachSpaceStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  [KoetheFunctionSpace μ Y]

/-- Function coercion on `StronglyLatticeLipschitz μ X Y`. -/
instance instFunLike : FunLike (StronglyLatticeLipschitz μ X Y) X Y where
  coe := toFun
  coe_injective _ _ := StronglyLatticeLipschitz.ext

@[simp, grind =] theorem coe_mk (T : X → Y) (hT : IsStronglyLatticeLipschitz μ T) :
    ((⟨T, hT⟩ : StronglyLatticeLipschitz μ X Y) : X → Y) = T := by rfl

/-- Every `T : StronglyLatticeLipschitz μ X Y` satisfies `IsStronglyLatticeLipschitz μ T`. -/
theorem isStronglyLatticeLipschitz (T : StronglyLatticeLipschitz μ X Y) :
    IsStronglyLatticeLipschitz μ T := T.isStronglyLatticeLipschitz'

/-- Canonical Köthe–Bochner representing kernel of `T : StronglyLatticeLipschitz μ X Y`. -/
def rep (T : StronglyLatticeLipschitz μ X Y) :
    KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0) :=
  ((isStronglyLatticeLipschitz_iff_mem_range (μ := μ)).mp T.isStronglyLatticeLipschitz').choose

theorem rep_def (T : StronglyLatticeLipschitz μ X Y) :
    T.rep = ((isStronglyLatticeLipschitz_iff_mem_range (μ := μ)).mp
      T.isStronglyLatticeLipschitz').choose := by rfl

@[simp, grind =] theorem koetheBochnerSuperposition_rep (T : StronglyLatticeLipschitz μ X Y) :
    koetheBochnerSuperposition T.rep = T :=
  ((isStronglyLatticeLipschitz_iff_mem_range (μ := μ)).mp T.isStronglyLatticeLipschitz').choose_spec

/-- `StronglyLatticeLipschitz.rep` is injective. -/
theorem rep_injective :
    Function.Injective (rep : StronglyLatticeLipschitz μ X Y →
      KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :=
  fun T₁ T₂ h ↦ DFunLike.coe_injective <| by
    rw [← koetheBochnerSuperposition_rep T₁, ← koetheBochnerSuperposition_rep T₂, h]

@[simp, grind =] theorem apply_zero (T : StronglyLatticeLipschitz μ X Y) : T 0 = 0 :=
  T.isStronglyLatticeLipschitz.map_zero

/-- Zero operator in `StronglyLatticeLipschitz μ X Y`. -/
instance instZero : Zero (StronglyLatticeLipschitz μ X Y) :=
  ⟨⟨0, isStronglyLatticeLipschitz_iff_mem_range.mpr ⟨0, koetheBochnerSuperposition_zero_left⟩⟩⟩

/-- Pointwise addition on `StronglyLatticeLipschitz μ X Y`. -/
instance instAdd : Add (StronglyLatticeLipschitz μ X Y) where
  add T₁ T₂ := ⟨T₁ + T₂, isStronglyLatticeLipschitz_iff_mem_range.mpr ⟨T₁.rep + T₂.rep, by
    rw [koetheBochnerSuperposition_add, koetheBochnerSuperposition_rep,
      koetheBochnerSuperposition_rep]⟩⟩

/-- Pointwise negation on `StronglyLatticeLipschitz μ X Y`. -/
instance instNeg : Neg (StronglyLatticeLipschitz μ X Y) where
  neg T := ⟨-T, isStronglyLatticeLipschitz_iff_mem_range.mpr
    ⟨-T.rep, by rw [koetheBochnerSuperposition_neg, koetheBochnerSuperposition_rep]⟩⟩

/-- Pointwise subtraction on `StronglyLatticeLipschitz μ X Y`. -/
instance instSub : Sub (StronglyLatticeLipschitz μ X Y) where
  sub T₁ T₂ := ⟨T₁ - T₂, isStronglyLatticeLipschitz_iff_mem_range.mpr ⟨T₁.rep - T₂.rep, by
    rw [koetheBochnerSuperposition_sub, koetheBochnerSuperposition_rep,
      koetheBochnerSuperposition_rep]⟩⟩

/-- Real scalar multiplication on `StronglyLatticeLipschitz μ X Y`. -/
instance instSMulReal : SMul ℝ (StronglyLatticeLipschitz μ X Y) where
  smul c T := ⟨c • T, isStronglyLatticeLipschitz_iff_mem_range.mpr
    ⟨c • T.rep, by rw [koetheBochnerSuperposition_smul, koetheBochnerSuperposition_rep]⟩⟩

/-- Natural-number scalar multiplication on `StronglyLatticeLipschitz μ X Y`. -/
instance instSMulNat : SMul ℕ (StronglyLatticeLipschitz μ X Y) := ⟨fun n T ↦ (n : ℝ) • T⟩

/-- Integer scalar multiplication on `StronglyLatticeLipschitz μ X Y`. -/
instance instSMulInt : SMul ℤ (StronglyLatticeLipschitz μ X Y) := ⟨fun z T ↦ (z : ℝ) • T⟩

theorem coe_zero : ((0 : StronglyLatticeLipschitz μ X Y) : X → Y) = 0 := by rfl
@[simp, grind =] theorem zero_apply (f : X) : (0 : StronglyLatticeLipschitz μ X Y) f = 0 := by rfl
theorem coe_add (T₁ T₂ : StronglyLatticeLipschitz μ X Y) :
    ((T₁ + T₂ : StronglyLatticeLipschitz μ X Y) : X → Y) = T₁ + T₂ := by rfl
@[simp, grind =] theorem add_apply (T₁ T₂ : StronglyLatticeLipschitz μ X Y) (f : X) :
    (T₁ + T₂) f = T₁ f + T₂ f := by rfl
theorem coe_neg (T : StronglyLatticeLipschitz μ X Y) :
    ((-T : StronglyLatticeLipschitz μ X Y) : X → Y) = -T := by rfl
@[simp, grind =] theorem neg_apply (T : StronglyLatticeLipschitz μ X Y) (f : X) :
    (-T) f = -T f := by rfl
theorem coe_sub (T₁ T₂ : StronglyLatticeLipschitz μ X Y) :
    ((T₁ - T₂ : StronglyLatticeLipschitz μ X Y) : X → Y) = T₁ - T₂ := by rfl
@[simp, grind =] theorem sub_apply (T₁ T₂ : StronglyLatticeLipschitz μ X Y) (f : X) :
    (T₁ - T₂) f = T₁ f - T₂ f := by rfl
theorem coe_smul (c : ℝ) (T : StronglyLatticeLipschitz μ X Y) :
    ((c • T : StronglyLatticeLipschitz μ X Y) : X → Y) = c • T := by rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (T : StronglyLatticeLipschitz μ X Y) (f : X) :
    (c • T) f = c • T f := by rfl

/-- Additive commutative group structure on `StronglyLatticeLipschitz μ X Y`. -/
instance instAddCommGroup : AddCommGroup (StronglyLatticeLipschitz μ X Y) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun T n ↦ Nat.cast_smul_eq_nsmul ℝ n (T : X → Y))
    (fun T z ↦ Int.cast_smul_eq_zsmul ℝ z (T : X → Y))

/-- Real vector-space structure on `StronglyLatticeLipschitz μ X Y`. -/
instance instModule : Module ℝ (StronglyLatticeLipschitz μ X Y) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } coe_smul

@[simp, grind =] theorem rep_zero : (0 : StronglyLatticeLipschitz μ X Y).rep = 0 :=
  koetheBochnerSuperposition_injective (by rw [koetheBochnerSuperposition_rep, coe_zero,
    koetheBochnerSuperposition_zero_left])

@[simp, grind =] theorem rep_add (T₁ T₂ : StronglyLatticeLipschitz μ X Y) :
    (T₁ + T₂).rep = T₁.rep + T₂.rep :=
  koetheBochnerSuperposition_injective (by rw [koetheBochnerSuperposition_rep, coe_add,
    koetheBochnerSuperposition_add, koetheBochnerSuperposition_rep, koetheBochnerSuperposition_rep])

@[simp, grind =] theorem rep_neg (T : StronglyLatticeLipschitz μ X Y) : (-T).rep = -T.rep :=
  koetheBochnerSuperposition_injective (by rw [koetheBochnerSuperposition_rep, coe_neg,
    koetheBochnerSuperposition_neg, koetheBochnerSuperposition_rep])

@[simp, grind =] theorem rep_sub (T₁ T₂ : StronglyLatticeLipschitz μ X Y) :
    (T₁ - T₂).rep = T₁.rep - T₂.rep :=
  koetheBochnerSuperposition_injective (by rw [koetheBochnerSuperposition_rep, coe_sub,
    koetheBochnerSuperposition_sub, koetheBochnerSuperposition_rep, koetheBochnerSuperposition_rep])

@[simp, grind =] theorem rep_smul (c : ℝ) (T : StronglyLatticeLipschitz μ X Y) :
    (c • T).rep = c • T.rep :=
  koetheBochnerSuperposition_injective (by rw [koetheBochnerSuperposition_rep, coe_smul,
    koetheBochnerSuperposition_smul, koetheBochnerSuperposition_rep])

/-- Normed additive group structure on `StronglyLatticeLipschitz μ X Y` defined by
`‖T‖ = ‖T.rep‖ = ‖T.rep.normElement‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (StronglyLatticeLipschitz μ X Y) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun T ↦ ‖T.rep‖
      map_zero' := by rw [rep_zero, norm_zero]
      neg' := fun T ↦ by rw [rep_neg, norm_neg]
      add_le' := fun T₁ T₂ ↦ by rw [rep_add]; exact norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun T h0 ↦
        rep_injective ((norm_eq_zero.mp h0).trans rep_zero.symm) }

/-- Defining equation `‖T‖ = ‖T.rep‖` for the norm on `StronglyLatticeLipschitz μ X Y`. -/
theorem norm_def (T : StronglyLatticeLipschitz μ X Y) : ‖T‖ = ‖T.rep‖ := by rfl

/-- Real normed-space structure on `StronglyLatticeLipschitz μ X Y`. -/
instance instNormedSpace : NormedSpace ℝ (StronglyLatticeLipschitz μ X Y) where
  norm_smul_le c T := by rw [norm_def, norm_def, rep_smul, norm_smul]

private def ofSuperposition
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    StronglyLatticeLipschitz μ X Y :=
  ⟨koetheBochnerSuperposition Φ, isStronglyLatticeLipschitz_iff_mem_range.mpr ⟨Φ, rfl⟩⟩

private lemma rep_ofSuperposition
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    (ofSuperposition Φ).rep = Φ :=
  koetheBochnerSuperposition_injective (koetheBochnerSuperposition_rep (ofSuperposition Φ))

/-- Canonical surjective linear isometry identifying
`KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)` with
`StronglyLatticeLipschitz μ X Y`. -/
def koetheBochnerEquiv :
    KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0) ≃ₗᵢ[ℝ]
      StronglyLatticeLipschitz μ X Y where
  toFun := ofSuperposition
  invFun := rep
  left_inv := rep_ofSuperposition
  right_inv T := DFunLike.coe_injective (koetheBochnerSuperposition_rep T)
  map_add' Φ Ψ := DFunLike.coe_injective (koetheBochnerSuperposition_add Φ Ψ)
  map_smul' c Φ := DFunLike.coe_injective (koetheBochnerSuperposition_smul c Φ)
  norm_map' Φ := congrArg norm (rep_ofSuperposition Φ)

@[simp, grind =] theorem koetheBochnerEquiv_apply
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) (f : X) :
    koetheBochnerEquiv Φ f = koetheBochnerSuperposition Φ f := by rfl

theorem coe_koetheBochnerEquiv
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    (koetheBochnerEquiv Φ : X → Y) = koetheBochnerSuperposition Φ := by rfl

@[simp, grind =] theorem koetheBochnerEquiv_symm_apply (T : StronglyLatticeLipschitz μ X Y) :
    koetheBochnerEquiv.symm T = T.rep := by rfl

/-- The `SLL(X(μ), Y(μ))` norm of `koetheBochnerEquiv Φ` equals the multiplier norm
`‖Φ.normElement‖` of `ω ↦ ‖Φ.val ω‖` in `MultiplierSpace μ X Y`. -/
theorem norm_koetheBochnerEquiv
    (Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)) :
    ‖koetheBochnerEquiv Φ‖ = ‖Φ.normElement‖ :=
  (koetheBochnerEquiv.norm_map Φ).trans (KoetheBochner.norm_def Φ)

/-- Banach completeness of `StronglyLatticeLipschitz μ X Y`. -/
instance instCompleteSpace : CompleteSpace (StronglyLatticeLipschitz μ X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_kb : CauchySeq (fun n ↦ koetheBochnerEquiv.symm (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    have hd : ∀ m n, dist (koetheBochnerEquiv.symm (u m)) (koetheBochnerEquiv.symm (u n)) =
        dist (u m) (u n) := fun m n ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, koetheBochnerEquiv.symm.norm_map]
    simpa only [hd] using hu
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete hu_kb
  exact ⟨koetheBochnerEquiv Φ, by simpa only [Function.comp_def,
    koetheBochnerEquiv.apply_symm_apply] using (koetheBochnerEquiv.continuous.tendsto Φ).comp hΦ⟩

/-- Norm Lipschitz bound `‖T f - T g‖ ≤ ‖T‖ * ‖f - g‖` for `T : StronglyLatticeLipschitz μ X Y`. -/
theorem norm_apply_sub_le (T : StronglyLatticeLipschitz μ X Y) (f g : X) :
    ‖T f - T g‖ ≤ ‖T‖ * ‖f - g‖ := by
  have hT : (T : X → Y) = koetheBochnerSuperposition T.rep :=
    (koetheBochnerSuperposition_rep T).symm
  rw [congrFun hT f, congrFun hT g, norm_def]
  exact norm_koetheBochnerSuperposition_sub_le T.rep f g

/-- Pointwise norm bound `‖T f‖ ≤ ‖T‖ * ‖f‖` for `T : StronglyLatticeLipschitz μ X Y`. -/
theorem norm_apply_le (T : StronglyLatticeLipschitz μ X Y) (f : X) : ‖T f‖ ≤ ‖T‖ * ‖f‖ := by
  simpa only [apply_zero, sub_zero] using norm_apply_sub_le T f 0

/-- Every `T : StronglyLatticeLipschitz μ X Y` is `‖T‖₊`-Lipschitz continuous. -/
theorem lipschitzWith (T : StronglyLatticeLipschitz μ X Y) : LipschitzWith ‖T‖₊ T :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [dist_eq_norm, coe_nnNorm] using norm_apply_sub_le T f g

/-- `T : StronglyLatticeLipschitz μ X Y` is lattice Lipschitz with optimal bound
`ω ↦ ‖T.rep.val ω‖`. -/
theorem isLatticeLipschitzWith (T : StronglyLatticeLipschitz μ X Y) :
    IsLatticeLipschitzWith μ (fun ω ↦ ‖T.rep.val ω‖) T := by
  rw [← koetheBochnerSuperposition_rep T]; exact isLatticeLipschitzWith_koetheBochnerSuperposition _

/-- Every `T : StronglyLatticeLipschitz μ X Y` is lattice Lipschitz. -/
theorem isLatticeLipschitz (T : StronglyLatticeLipschitz μ X Y) : IsLatticeLipschitz μ T := by
  rw [isLatticeLipschitz_def]; exact ⟨_, T.isLatticeLipschitzWith⟩

/-- Optimal lower bound property of `ω ↦ ‖T.rep.val ω‖` among all lattice Lipschitz bounds of `T`.
-/
theorem ae_norm_le_of_isLatticeLipschitzWith (T : StronglyLatticeLipschitz μ X Y) {h : Ω → ℝ}
    (hh : IsLatticeLipschitzWith μ h T) : (fun ω ↦ ‖T.rep.val ω‖) ≤ᵐ[μ] h := by
  rw [← koetheBochnerSuperposition_rep T] at hh
  exact ae_norm_le_of_isLatticeLipschitzWith_koetheBochnerSuperposition hh

/-- Whenever `MultiplierSpace μ X Y` is a subsingleton, `StronglyLatticeLipschitz μ X Y` is a
subsingleton. -/
theorem subsingleton_of_subsingleton_multiplierSpace [Subsingleton (MultiplierSpace μ X Y)] :
    Subsingleton (StronglyLatticeLipschitz μ X Y) :=
  Subsingleton.intro fun T₁ T₂ ↦ koetheBochnerEquiv.symm.injective <| by
    have h₁ : koetheBochnerEquiv.symm T₁ = 0 := norm_eq_zero.mp <| by
      rw [KoetheBochner.norm_def, Subsingleton.elim (koetheBochnerEquiv.symm T₁).normElement 0,
        norm_zero]
    have h₂ : koetheBochnerEquiv.symm T₂ = 0 := norm_eq_zero.mp <| by
      rw [KoetheBochner.norm_def, Subsingleton.elim (koetheBochnerEquiv.symm T₂).normElement 0,
        norm_zero]
    exact h₁.trans h₂.symm

end BanachSpaceStructure

/-! #### Endomorphism and Finite-Measure Lebesgue Isometric Characterizations -/

section CongrKoethe
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z₁ Z₂ E : Type*}
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
  [Lattice Z₁] [IsOrderedAddMonoid Z₁] [PosSMulMono ℝ Z₁] [HasSolidNorm Z₁]
  [KoetheFunctionSpace μ Z₁]
  [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [CompleteSpace Z₂]
  [Lattice Z₂] [IsOrderedAddMonoid Z₂] [PosSMulMono ℝ Z₂] [HasSolidNorm Z₂]
  [KoetheFunctionSpace μ Z₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def koetheBochnerCongrKoethe (e : Z₁ ≃ₗᵢ[ℝ] Z₂)
    (he : ∀ z : Z₁,
      KoetheFunctionSpace.toAEEqFun (μ := μ) (e z) = KoetheFunctionSpace.toAEEqFun (μ := μ) z) :
    KoetheBochner μ Z₁ E ≃ₗᵢ[ℝ] KoetheBochner μ Z₂ E where
  toFun Φ := ⟨Φ.val, ⟨e Φ.normElement, by rw [he, Φ.toAEEqFun_normElement]⟩⟩
  invFun Ψ := ⟨Ψ.val, ⟨e.symm Ψ.normElement, by
    rw [← he (e.symm Ψ.normElement), e.apply_symm_apply, Ψ.toAEEqFun_normElement]⟩⟩
  left_inv _ := KoetheBochner.ext rfl
  right_inv _ := KoetheBochner.ext rfl
  map_add' _ _ := KoetheBochner.ext rfl
  map_smul' _ _ := KoetheBochner.ext rfl
  norm_map' Φ := by
    let Ψ : KoetheBochner μ Z₂ E := ⟨Φ.val, ⟨e Φ.normElement, by rw [he, Φ.toAEEqFun_normElement]⟩⟩
    have hnormEl : Ψ.normElement = e Φ.normElement := KoetheFunctionSpace.ext (μ := μ) <| by
      rw [Ψ.toAEEqFun_normElement, he, Φ.toAEEqFun_normElement]
    change ‖Ψ‖ = ‖Φ‖; rw [KoetheBochner.norm_def, KoetheBochner.norm_def, hnormEl, e.norm_map]

private lemma val_koetheBochnerCongrKoethe (e : Z₁ ≃ₗᵢ[ℝ] Z₂)
    (he : ∀ z : Z₁,
      KoetheFunctionSpace.toAEEqFun (μ := μ) (e z) = KoetheFunctionSpace.toAEEqFun (μ := μ) z)
    (Φ : KoetheBochner μ Z₁ E) : (koetheBochnerCongrKoethe e he Φ).val = Φ.val := rfl

private lemma val_koetheBochnerCongrKoethe_symm (e : Z₁ ≃ₗᵢ[ℝ] Z₂)
    (he : ∀ z : Z₁,
      KoetheFunctionSpace.toAEEqFun (μ := μ) (e z) = KoetheFunctionSpace.toAEEqFun (μ := μ) z)
    (Ψ : KoetheBochner μ Z₂ E) : ((koetheBochnerCongrKoethe e he).symm Ψ).val = Ψ.val := rfl

end CongrKoethe

section Endomorphisms
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]

/-- **Endomorphism characterization of `StronglyLatticeLipschitz`**: for any Banach function space
`X` over `(Ω, μ)`, `StronglyLatticeLipschitz μ X X` is linearly isometric to the Bochner space
`Lp (OptimalTransport.LipZero ℝ 0) ∞ μ`. -/
def endoEquivLpTop :
    StronglyLatticeLipschitz μ X X ≃ₗᵢ[ℝ] Lp (OptimalTransport.LipZero ℝ 0) ∞ μ :=
  koetheBochnerEquiv.symm.trans <|
    (koetheBochnerCongrKoethe (MultiplierSpace.equivLpTop μ X) fun h ↦ by
      rw [KoetheFunctionSpace.toAEEqFun_lp, MultiplierSpace.coe_equivLpTop,
        MultiplierSpace.toAEEqFun_eq_val]).trans
      (KoetheBochner.lpEquivBochnerLp (μ := μ) (r := ∞) (E := OptimalTransport.LipZero ℝ 0))

@[simp, grind =] theorem coe_endoEquivLpTop (T : StronglyLatticeLipschitz μ X X) :
    (endoEquivLpTop T : Ω →ₘ[μ] OptimalTransport.LipZero ℝ 0) = T.rep.val := by
  change (KoetheBochner.lpEquivBochnerLp
    (koetheBochnerCongrKoethe (MultiplierSpace.equivLpTop μ X) _
      (koetheBochnerEquiv.symm T)) : Ω →ₘ[μ] OptimalTransport.LipZero ℝ 0) = T.rep.val
  rw [KoetheBochner.coe_lpEquivBochnerLp, val_koetheBochnerCongrKoethe,
    koetheBochnerEquiv_symm_apply]

/-- Almost-everywhere evaluation formula for `endoEquivLpTop.symm Φ` on `X`. -/
theorem coeFn_toAEEqFun_endoEquivLpTop_symm_apply
    (Φ : Lp (OptimalTransport.LipZero ℝ 0) ∞ μ) (f : X) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (endoEquivLpTop.symm Φ f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ (Φ ω) (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) := by
  let Ψ := (koetheBochnerCongrKoethe (MultiplierSpace.equivLpTop μ X) fun h ↦ by
    rw [KoetheFunctionSpace.toAEEqFun_lp, MultiplierSpace.coe_equivLpTop,
      MultiplierSpace.toAEEqFun_eq_val]).symm (KoetheBochner.lpEquivBochnerLp.symm Φ)
  have hΨ : Ψ.val = (Φ : Ω →ₘ[μ] OptimalTransport.LipZero ℝ 0) :=
    (val_koetheBochnerCongrKoethe_symm _ _ _).trans (KoetheBochner.val_lpEquivBochnerLp_symm Φ)
  change (KoetheFunctionSpace.toAEEqFun (μ := μ) (koetheBochnerEquiv Ψ f) : Ω → ℝ) =ᵐ[μ] _
  rw [koetheBochnerEquiv_apply, ← hΨ]; exact coeFn_toAEEqFun_koetheBochnerSuperposition Ψ f

end Endomorphisms

/-- **Triviality of `StronglyLatticeLipschitz` from `L^p([0, 1])` to `L^q([0, 1])` for `p < q`**:
for `1 ≤ p < q ≤ ∞` on `μ₀ = volume.restrict (Set.Icc 0 1)`, the only strongly lattice Lipschitz
operator from `Lp ℝ p μ₀` to `Lp ℝ q μ₀` is `0`. -/
theorem subsingleton_lp_Icc_of_lt {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p < q) :
    Subsingleton (StronglyLatticeLipschitz ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ p ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℝ q ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) := by
  have hsub := MultiplierSpace.subsingleton_lp_Icc_of_lt (p := p) (q := q) hpq
  exact subsingleton_of_subsingleton_multiplierSpace

section LebesgueBochner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- **Lebesgue–Bochner characterization of `StronglyLatticeLipschitz`**: over a finite measure
space `(Ω, μ)`, for `1 ≤ q ≤ p < ∞` and `1 ≤ r ≤ ∞` satisfying `q⁻¹ = p⁻¹ + r⁻¹`,
`StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ)` is linearly isometric to the Bochner space
`Lp (OptimalTransport.LipZero ℝ 0) r μ`. -/
def lpEquivBochnerLp (hp : p ≠ ∞) (hq_le_p : q ≤ p) (hqr : q⁻¹ = p⁻¹ + r⁻¹) :
    StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ) ≃ₗᵢ[ℝ]
      Lp (OptimalTransport.LipZero ℝ 0) r μ :=
  koetheBochnerEquiv.symm.trans <|
    (koetheBochnerCongrKoethe (MultiplierSpace.lpEquivLp hp hq_le_p hqr) fun h ↦ by
      rw [KoetheFunctionSpace.toAEEqFun_lp, MultiplierSpace.coe_lpEquivLp,
        MultiplierSpace.toAEEqFun_eq_val]).trans
      (KoetheBochner.lpEquivBochnerLp (μ := μ) (r := r) (E := OptimalTransport.LipZero ℝ 0))

@[simp, grind =] theorem coe_lpEquivBochnerLp (hp : p ≠ ∞) (hq_le_p : q ≤ p)
    (hqr : q⁻¹ = p⁻¹ + r⁻¹) (T : StronglyLatticeLipschitz μ (Lp ℝ p μ) (Lp ℝ q μ)) :
    (lpEquivBochnerLp hp hq_le_p hqr T : Ω →ₘ[μ] OptimalTransport.LipZero ℝ 0) = T.rep.val := by
  change (KoetheBochner.lpEquivBochnerLp
    (koetheBochnerCongrKoethe (MultiplierSpace.lpEquivLp hp hq_le_p hqr) _
      (koetheBochnerEquiv.symm T)) : Ω →ₘ[μ] OptimalTransport.LipZero ℝ 0) = T.rep.val
  rw [KoetheBochner.coe_lpEquivBochnerLp, val_koetheBochnerCongrKoethe,
    koetheBochnerEquiv_symm_apply]

/-- Almost-everywhere evaluation formula for `(lpEquivBochnerLp hp hq_le_p hqr).symm Φ`. -/
theorem coeFn_toAEEqFun_lpEquivBochnerLp_symm_apply (hp : p ≠ ∞) (hq_le_p : q ≤ p)
    (hqr : q⁻¹ = p⁻¹ + r⁻¹) (Φ : Lp (OptimalTransport.LipZero ℝ 0) r μ) (f : Lp ℝ p μ) :
    ((lpEquivBochnerLp hp hq_le_p hqr).symm Φ f : Ω → ℝ) =ᵐ[μ] fun ω ↦ (Φ ω) (f ω) := by
  let Ψ := (koetheBochnerCongrKoethe (MultiplierSpace.lpEquivLp hp hq_le_p hqr) fun h ↦ by
    rw [KoetheFunctionSpace.toAEEqFun_lp, MultiplierSpace.coe_lpEquivLp,
      MultiplierSpace.toAEEqFun_eq_val]).symm (KoetheBochner.lpEquivBochnerLp.symm Φ)
  have hΨ : Ψ.val = (Φ : Ω →ₘ[μ] OptimalTransport.LipZero ℝ 0) :=
    (val_koetheBochnerCongrKoethe_symm _ _ _).trans (KoetheBochner.val_lpEquivBochnerLp_symm Φ)
  have hsup := coeFn_toAEEqFun_koetheBochnerSuperposition Ψ f
  rw [KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp, hΨ] at hsup
  exact hsup

end LebesgueBochner

end StronglyLatticeLipschitz

/-! #### Benchmark Counterexample Separating `IsLatticeLipschitz` from `IsStronglyLatticeLipschitz`
-/

section ClampCounterexample

private def clampLipZero : OptimalTransport.LipZero ℝ 0 where
  toFun x := max (-1 : ℝ) (min x 1)
  lipschitz := ⟨1, (LipschitzWith.id.min_const 1).const_max (-1 : ℝ)⟩
  map_zero_pt := by simp

section GeneralClamp
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

private lemma clampLipZero_memLp_top (f : X) :
    MemLp (fun ω ↦ clampLipZero (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)) ∞ μ :=
  memLp_top_of_bound
    (((lipZero_continuous clampLipZero).measurable.comp
      (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable).aestronglyMeasurable) 1
    (Eventually.of_forall fun ω ↦ by
      change ‖max (-1 : ℝ) (min (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) 1)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_right _ 1)⟩)

/-- The bounded truncation superposition operator `f ↦ max (-1) (min f 1)` from a Köthe function
space `X` into `Lp ℝ ∞ μ`, represented by the constant `StronglyMeasurable` kernel `clampLipZero`.
-/
def clampLipZeroOp (f : X) : Lp ℝ ∞ μ := (clampLipZero_memLp_top μ f).toLp _

private lemma coeFn_clampLipZeroOp (f : X) : (clampLipZeroOp μ f : Ω → ℝ) =ᵐ[μ]
    fun ω ↦ max (-1 : ℝ) (min (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) 1) :=
  (clampLipZero_memLp_top μ f).coeFn_toLp

/-- `clampLipZeroOp μ` is `1`-lattice Lipschitz from `X` into `Lp ℝ ∞ μ`. -/
theorem isLatticeLipschitzWith_one_clampLipZeroOp :
    IsLatticeLipschitzWith μ 1 (clampLipZeroOp μ (X := X)) := by
  rw [isLatticeLipschitzWith_iff]; refine ⟨fun _ ↦ zero_le_one, fun f g ↦ ?_⟩
  filter_upwards [coeFn_clampLipZeroOp μ f, coeFn_clampLipZeroOp μ g] with ω hfω hgω
  rw [KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp, hfω, hgω,
    Pi.one_apply, one_mul]
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
    ((LipschitzWith.id.min_const (1 : ℝ)).const_max (-1 : ℝ)).dist_le_mul
      (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) (KoetheFunctionSpace.toAEEqFun (μ := μ) g ω)

end GeneralClamp

/-- On `μ₀ = volume.restrict (Set.Icc 0 1)`, `clampLipZeroOp μ₀ : Lp ℝ 1 μ₀ → Lp ℝ ∞ μ₀` is
`1`-lattice Lipschitz, maps `0` to `0`, and is represented by a constant strongly measurable
`LipZero ℝ 0` kernel, yet is not strongly lattice Lipschitz because `ℳ(L¹, L^∞) = {0}`. -/
theorem not_isStronglyLatticeLipschitz_clampLipZeroOp_Icc :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    IsLatticeLipschitzWith μ₀ 1 (clampLipZeroOp μ₀ (X := Lp ℝ 1 μ₀)) ∧
      clampLipZeroOp μ₀ (0 : Lp ℝ 1 μ₀) = 0 ∧
      ¬ IsStronglyLatticeLipschitz μ₀ (clampLipZeroOp μ₀ (X := Lp ℝ 1 μ₀)) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  refine ⟨isLatticeLipschitzWith_one_clampLipZeroOp μ₀, ?_, fun hstrong ↦ ?_⟩
  · apply KoetheFunctionSpace.ext_ae (μ := μ₀)
    filter_upwards [coeFn_clampLipZeroOp μ₀ (0 : Lp ℝ 1 μ₀),
      Lp.coeFn_zero ℝ 1 μ₀, Lp.coeFn_zero ℝ ∞ μ₀] with ω h1 h01 h0top
    rw [KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp, h1,
      KoetheFunctionSpace.toAEEqFun_lp, h01, h0top, Pi.zero_apply]; norm_num
  · have hsub : Subsingleton (StronglyLatticeLipschitz μ₀ (Lp ℝ 1 μ₀) (Lp ℝ ∞ μ₀)) :=
      StronglyLatticeLipschitz.subsingleton_lp_Icc_of_lt (by norm_num : (1 : ℝ≥0∞) < ∞)
    let T : StronglyLatticeLipschitz μ₀ (Lp ℝ 1 μ₀) (Lp ℝ ∞ μ₀) := ⟨clampLipZeroOp μ₀, hstrong⟩
    have happ : clampLipZeroOp μ₀ (KoetheFunctionSpace.constOne μ₀ (Lp ℝ 1 μ₀)) = 0 :=
      DFunLike.congr_fun (Subsingleton.elim T 0) (KoetheFunctionSpace.constOne μ₀ (Lp ℝ 1 μ₀))
    have hae1 : (clampLipZeroOp μ₀ (KoetheFunctionSpace.constOne μ₀ (Lp ℝ 1 μ₀)) : ℝ → ℝ) =ᵐ[μ₀]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [coeFn_clampLipZeroOp μ₀ (KoetheFunctionSpace.constOne μ₀ (Lp ℝ 1 μ₀)),
        (KoetheFunctionSpace.toAEEqFun_constOne (μ := μ₀) (X := Lp ℝ 1 μ₀)) ▸
          AEEqFun.coeFn_const ℝ (1 : ℝ)] with ω h1 hc
      rw [h1, hc, Function.const_apply]; norm_num
    have hae0 : ∀ᵐ _ ∂μ₀, (1 : ℝ) = 0 := by
      filter_upwards [hae1, happ ▸ Lp.coeFn_zero ℝ ∞ μ₀] with ω h1 h0 using h1.symm.trans h0
    have hμ₀_univ : μ₀ Set.univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
    exact hμ₀_univ
      (by rw [← show {ω : ℝ | ¬ (1 : ℝ) = 0} = Set.univ by ext; simp]; exact ae_iff.mp hae0)

end ClampCounterexample

/-! ### 4. Countable-Infimum Simple Approximation and the Fatou Representation Theorem -/

section FatouRepresentation

private lemma tendsto_ciInf_add_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha : Tendsto a atTop (nhds L)) :
    Tendsto (fun n ↦ ⨅ j : ℕ, a (n + j)) atTop (nhds L) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlo : L - ε / 2 ≤ ⨅ j : ℕ, a (n + j) := le_ciInf fun j ↦ by
    have hj := hN (n + j) (hn.trans (Nat.le_add_right n j))
    rw [Real.dist_eq, abs_lt] at hj; linarith
  have hhi : (⨅ j : ℕ, a (n + j)) < L + ε / 2 := by
    have h0 := hN n hn; rw [Real.dist_eq, abs_lt] at h0
    have h0_lt : a (n + 0) < L + ε / 2 := by simp only [Nat.add_zero]; linarith [h0.2]
    exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ ha0 (n + j)⟩ 0).trans_lt h0_lt
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

section InclusionAndSimpleApprox
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  [KoetheFunctionSpace μ Y]

/-- Continuous linear embedding of `Lp (OptimalTransport.LipZero ℝ 0) ∞ μ` into
`KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)` induced by the Köthe
range inclusion `X(μ) ⊆ Y(μ)`. -/
def lpTopToMultiplierKoetheBochner
    (hXY : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Y))) :
    Lp (OptimalTransport.LipZero ℝ 0) ∞ μ →L[ℝ]
      KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0) :=
  let hbfs :=
    (MultiplierSpace.isBanachFunctionSpace_iff_range_subset (μ := μ) (X := X) (Y := Y)).mpr hXY
  @KoetheBochner.ofLpTop Ω _ μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)
    _ _ _ _ _ _ _ _ hbfs _ _

theorem lpTopToMultiplierKoetheBochner_def
    (hXY : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Y))) :
    lpTopToMultiplierKoetheBochner hXY =
      (let hbfs :=
        (MultiplierSpace.isBanachFunctionSpace_iff_range_subset (μ := μ) (X := X) (Y := Y)).mpr hXY
      @KoetheBochner.ofLpTop Ω _ μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)
        _ _ _ _ _ _ _ _ hbfs _ _) := by rfl

@[simp, grind =] theorem val_lpTopToMultiplierKoetheBochner
    (hXY : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Y)))
    (Ψ : Lp (OptimalTransport.LipZero ℝ 0) ∞ μ) :
    (lpTopToMultiplierKoetheBochner hXY Ψ).val = (Ψ : Ω →ₘ[μ] OptimalTransport.LipZero ℝ 0) := by
  let hbfs :=
    (MultiplierSpace.isBanachFunctionSpace_iff_range_subset (μ := μ) (X := X) (Y := Y)).mpr hXY
  rw [lpTopToMultiplierKoetheBochner_def]
  exact @KoetheBochner.val_ofLpTop Ω _ μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)
    _ _ _ _ _ _ _ _ hbfs _ _ Ψ

/-- Almost-everywhere representative identity for `lpTopToMultiplierKoetheBochner`. -/
theorem coeFn_val_lpTopToMultiplierKoetheBochner
    (hXY : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Y)))
    (Ψ : Lp (OptimalTransport.LipZero ℝ 0) ∞ μ) :
    ((lpTopToMultiplierKoetheBochner hXY Ψ).val : Ω → OptimalTransport.LipZero ℝ 0) =ᵐ[μ] Ψ := by
  rw [val_lpTopToMultiplierKoetheBochner]

private lemma monotone_and_ae_tendsto_seqInf_mul
    (hXY : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Y)))
    {Φ : Ω → OptimalTransport.LipZero ℝ 0}
    (Φ_seq : ℕ → Lp (OptimalTransport.LipZero ℝ 0) ∞ μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Φ_seq n ω) atTop (nhds (Φ ω))) (f : X) :
    let g : ℕ → Y := fun k ↦ (lpTopToMultiplierKoetheBochner hXY (Φ_seq k)).normElement.mulOp |f|
    ∃ (hg0 : ∀ k, 0 ≤ g k),
      let h : ℕ → Y := fun n ↦
        KoetheFunctionSpace.seqInfOfNonneg (μ := μ) (fun j ↦ g (n + j)) (fun j ↦ hg0 (n + j))
      (∀ n, 0 ≤ h n) ∧ (∀ n, h n ≤ g n) ∧ Monotone h ∧
        (∀ n, (KoetheFunctionSpace.toAEEqFun (μ := μ) (h n) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ ⨅ j : ℕ, ‖Φ_seq (n + j) ω‖ * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (h n) ω) atTop
          (nhds (‖Φ ω‖ * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|)) := by
  let m : ℕ → MultiplierSpace μ X Y :=
    fun k ↦ (lpTopToMultiplierKoetheBochner hXY (Φ_seq k)).normElement
  let g : ℕ → Y := fun k ↦ (m k).mulOp |f|
  have hm_ae : ∀ k, (m k).val =ᵐ[μ] fun ω ↦ ‖Φ_seq k ω‖ := fun k ↦ by
    simpa only [MultiplierSpace.toAEEqFun_eq_val, val_lpTopToMultiplierKoetheBochner] using
      (lpTopToMultiplierKoetheBochner hXY (Φ_seq k)).coeFn_toAEEqFun_normElement
  have hg_ae : ∀ k, (KoetheFunctionSpace.toAEEqFun (μ := μ) (g k) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ‖Φ_seq k ω‖ * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| := fun k ↦ by
    filter_upwards [MultiplierSpace.coeFn_toAEEqFun_mulOp_apply (m k) |f|, hm_ae k,
      (KoetheFunctionSpace.toAEEqFun_abs (μ := μ) f) ▸
        AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) f)] with ω hmul hmω habs
    rw [hmul, hmω, habs]
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ by
    rw [← KoetheFunctionSpace.ae_nonneg_iff_nonneg (μ := μ)]
    filter_upwards [hg_ae k] with ω hω
    rw [Pi.zero_apply, hω]; exact mul_nonneg (norm_nonneg _) (abs_nonneg _)
  refine ⟨hg0, ?_⟩
  let h : ℕ → Y := fun n ↦
    KoetheFunctionSpace.seqInfOfNonneg (μ := μ) (fun j ↦ g (n + j)) (fun j ↦ hg0 (n + j))
  have hh0 : ∀ n, 0 ≤ h n := fun n ↦
    (KoetheFunctionSpace.isGLB_range_seqInfOfNonneg (μ := μ) (fun j ↦ g (n + j)) _).2
      (Set.forall_mem_range.mpr fun j ↦ hg0 (n + j))
  have hhg : ∀ n, h n ≤ g n := fun n ↦ by
    simpa only [Nat.add_zero] using
      (KoetheFunctionSpace.isGLB_range_seqInfOfNonneg (μ := μ) (fun j ↦ g (n + j)) _).1
        (Set.mem_range_self 0)
  have hmono : Monotone h := fun n₁ n₂ hn ↦
    (KoetheFunctionSpace.isGLB_range_seqInfOfNonneg (μ := μ) (fun j ↦ g (n₂ + j)) _).2 <|
      Set.forall_mem_range.mpr fun j ↦ by
        rw [show n₂ + j = n₁ + ((n₂ - n₁) + j) by omega]
        exact (KoetheFunctionSpace.isGLB_range_seqInfOfNonneg (μ := μ) (fun i ↦ g (n₁ + i)) _).1
          (Set.mem_range_self ((n₂ - n₁) + j))
  have hh_ae : ∀ n, (KoetheFunctionSpace.toAEEqFun (μ := μ) (h n) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ⨅ j : ℕ, ‖Φ_seq (n + j) ω‖ * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| :=
    fun n ↦ by
      filter_upwards [KoetheFunctionSpace.coeFn_toAEEqFun_seqInfOfNonneg (μ := μ)
          (fun j ↦ g (n + j)) (fun j ↦ hg0 (n + j)),
        ae_all_iff.mpr fun j ↦ hg_ae (n + j)] with ω hinfω hgω
      exact hinfω.trans (iInf_congr hgω)
  refine ⟨hh0, hhg, hmono, hh_ae, ?_⟩
  filter_upwards [hlim, ae_all_iff.mpr hh_ae] with ω hlimω hhω
  exact (tendsto_ciInf_add_of_tendsto (fun _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _))
    (hlimω.norm.mul_const _)).congr fun n ↦ (hhω n).symm

/-- **Countable-infimum simple-function approximation in `Y(μ)`**: under `X(μ) ⊆ Y(μ)`, if a
sequence of `LipZero ℝ 0`-valued simple functions `Φ_seq` converges `μ`-almost everywhere to `Φ`,
then for every `f : X` both `ω ↦ Φ_seq n ω (toAEEqFun f ω)` and `ω ↦ ‖Φ_seq n ω‖ * |toAEEqFun f ω|`
lie in `Y(μ)`, and the countable infima `h_n = ⨅ k ≥ n, ‖Φ_seq k(·)‖ |f(·)|` form a nonnegative
monotone sequence in `Y` converging `μ`-almost everywhere to `ω ↦ ‖Φ ω‖ * |toAEEqFun f ω|`. -/
theorem exists_monotone_ae_tendsto_norm_mul_of_simpleFunc_approx
    (hXY : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Y)))
    {Φ : Ω → OptimalTransport.LipZero ℝ 0}
    (Φ_seq : ℕ → SimpleFunc Ω (OptimalTransport.LipZero ℝ 0))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Φ_seq n ω) atTop (nhds (Φ ω))) (f : X) :
    (∀ n : ℕ, ∃ y : Y, (KoetheFunctionSpace.toAEEqFun (μ := μ) y : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ Φ_seq n ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)) ∧
      ∃ h : ℕ → Y, (∀ n, 0 ≤ h n) ∧ Monotone h ∧
        (∀ n, (KoetheFunctionSpace.toAEEqFun (μ := μ) (h n) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ ⨅ j : ℕ, ‖Φ_seq (n + j) ω‖ * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (h n) ω) atTop
          (nhds (‖Φ ω‖ * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|)) := by
  have hmem_top : ∀ n, MemLp (Φ_seq n) ∞ μ := fun n ↦
    memLp_top_of_bound (Φ_seq n).aestronglyMeasurable (∑ φ ∈ (Φ_seq n).range, ‖φ‖)
      (Eventually.of_forall fun ω ↦
        Finset.single_le_sum (fun φ _ ↦ norm_nonneg φ) ((Φ_seq n).mem_range_self ω))
  let Ψ : ℕ → Lp (OptimalTransport.LipZero ℝ 0) ∞ μ := fun n ↦ (hmem_top n).toLp (Φ_seq n)
  have hΨ_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Ψ n ω) atTop (nhds (Φ ω)) := by
    filter_upwards [hlim, ae_all_iff.mpr fun n ↦ (hmem_top n).coeFn_toLp] with ω hω hcoe
    exact hω.congr fun n ↦ (hcoe n).symm
  refine ⟨fun n ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hXY ⟨simpleSuperpositionOp μ X (Φ_seq n) f, rfl⟩
    exact ⟨y, hy ▸ coeFn_toAEEqFun_simpleSuperpositionOp μ X (Φ_seq n) f⟩
  · obtain ⟨hg0, hh0, -, hmono, hh_ae, htend⟩ := monotone_and_ae_tendsto_seqInf_mul hXY Ψ hΨ_lim f
    refine ⟨_, hh0, hmono, fun n ↦ ?_, htend⟩
    filter_upwards [hh_ae n, ae_all_iff.mpr fun j ↦ (hmem_top (n + j)).coeFn_toLp] with ω hhω hcoe
    exact hhω.trans (iInf_congr fun j ↦ by rw [hcoe j])

/-- **Exact-norm `L^∞` approximation of strongly lattice Lipschitz operators**: under `X(μ) ⊆ Y(μ)`,
every `T : StronglyLatticeLipschitz μ X Y` admits a strongly measurable representing kernel
`Φ : Ω → OptimalTransport.LipZero ℝ 0` and `Φ_seq : ℕ → Lp (OptimalTransport.LipZero ℝ 0) ∞ μ`
converging `μ`-almost everywhere to `Φ` with `‖lpTopToMultiplierKoetheBochner hXY (Φ_seq n)‖ ≤ ‖T‖`
for all `n` and `⨆ n : ℕ, ‖lpTopToMultiplierKoetheBochner hXY (Φ_seq n)‖ = ‖T‖`. -/
theorem StronglyLatticeLipschitz.exists_lpTop_approx_ciSup_norm_eq
    (hXY : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Y)))
    (T : StronglyLatticeLipschitz μ X Y) :
    ∃ (Φ : Ω → OptimalTransport.LipZero ℝ 0)
      (Φ_seq : ℕ → Lp (OptimalTransport.LipZero ℝ 0) ∞ μ),
      StronglyMeasurable Φ ∧
      (∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ Φ_seq n ω) atTop (nhds (Φ ω))) ∧
      (∀ n : ℕ, ‖lpTopToMultiplierKoetheBochner hXY (Φ_seq n)‖ ≤ ‖T‖) ∧
      (⨆ n : ℕ, ‖lpTopToMultiplierKoetheBochner hXY (Φ_seq n)‖) = ‖T‖ := by
  have hbfs : IsBanachFunctionSpace μ (MultiplierSpace μ X Y) :=
    (MultiplierSpace.isBanachFunctionSpace_iff_range_subset (μ := μ) (X := X) (Y := Y)).mpr hXY
  let hsm : AEStronglyMeasurable T.rep.val μ := T.rep.val.aestronglyMeasurable
  let Φ : Ω → OptimalTransport.LipZero ℝ 0 := hsm.mk T.rep.val
  have hΦ_sm : StronglyMeasurable Φ := hsm.stronglyMeasurable_mk
  have hΦ_ae : (T.rep.val : Ω → OptimalTransport.LipZero ℝ 0) =ᵐ[μ] Φ := hsm.ae_eq_mk
  have hT_rep : ∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) := fun f ↦ by
    rw [(congrFun T.koetheBochnerSuperposition_rep f).symm]
    filter_upwards [coeFn_toAEEqFun_koetheBochnerSuperposition T.rep f, hΦ_ae] with ω hsup haeω
    rw [hsup, haeω]
  obtain ⟨s, hs⟩ := id hΦ_sm
  have hΦ_norm_meas : Measurable (fun ω ↦ ‖Φ ω‖) :=
    measurable_of_tendsto_metrizable (fun k ↦ ((s k).map Norm.norm).measurable)
      (tendsto_pi_nhds.mpr fun ω ↦ (hs ω).norm)
  let B : ℕ → Set Ω := fun k ↦ {ω : Ω | ‖s k ω‖ < ‖Φ ω‖}
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    measurableSet_lt ((s k).map Norm.norm).measurable hΦ_norm_meas
  let ψ : ℕ → Ω → OptimalTransport.LipZero ℝ 0 := fun k ↦ Set.piecewise (B k) (s k) Φ
  have hψ_sm : ∀ k, StronglyMeasurable (ψ k) := fun k ↦
    StronglyMeasurable.piecewise (hB_meas k) (s k).stronglyMeasurable hΦ_sm
  have hψ_norm_le_s : ∀ k ω, ‖ψ k ω‖ ≤ ‖s k ω‖ := fun k ω ↦ by
    dsimp only [ψ, Set.piecewise]; split_ifs with hω; exacts [le_rfl, not_lt.mp hω]
  have hψ_norm_le_Φ : ∀ k ω, ‖ψ k ω‖ ≤ ‖Φ ω‖ := fun k ω ↦ by
    dsimp only [ψ, Set.piecewise]; split_ifs with hω; exacts [hω.le, le_rfl]
  have hψ_mem : ∀ k, MemLp (ψ k) ∞ μ := fun k ↦
    memLp_top_of_bound (hψ_sm k).aestronglyMeasurable (∑ φ ∈ (s k).range, ‖φ‖)
      (Eventually.of_forall fun ω ↦ (hψ_norm_le_s k ω).trans
        (Finset.single_le_sum (fun φ _ ↦ norm_nonneg φ) ((s k).mem_range_self ω)))
  let ψ_lp : ℕ → Lp (OptimalTransport.LipZero ℝ 0) ∞ μ := fun k ↦ (hψ_mem k).toLp (ψ k)
  have hψ_tend : ∀ ω, Tendsto (fun k ↦ ψ k ω) atTop (nhds (Φ ω)) := fun ω ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp (hs ω))
    dsimp only [ψ, Set.piecewise]
    split_ifs; exacts [le_rfl, by rw [sub_self, norm_zero]; positivity]
  have hψ_lp_ae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ψ_lp k ω) atTop (nhds (Φ ω)) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hψ_mem k).coeFn_toLp] with ω hcoe
    exact (hψ_tend ω).congr fun k ↦ (hcoe k).symm
  have hψ_norm_le_T : ∀ k, ‖lpTopToMultiplierKoetheBochner hXY (ψ_lp k)‖ ≤ ‖T‖ := fun k ↦ by
    rw [KoetheBochner.norm_def, T.norm_def, KoetheBochner.norm_def]
    refine KoetheFunctionSpace.norm_le_norm_of_abs_toAEEqFun_le (μ := μ) ?_
    rw [abs_ae_eq_fun_le_iff_ae]
    filter_upwards [(lpTopToMultiplierKoetheBochner hXY (ψ_lp k)).coeFn_toAEEqFun_normElement,
      (hψ_mem k).coeFn_toLp, T.rep.coeFn_toAEEqFun_normElement, hΦ_ae] with ω hnp₁ hcoe hnp₂ haeω
    rw [hnp₁, val_lpTopToMultiplierKoetheBochner, hcoe, hnp₂, haeω,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact hψ_norm_le_Φ k ω
  let u₁ : MultiplierSpace μ X Y := KoetheFunctionSpace.constOne μ (MultiplierSpace μ X Y)
  by_cases hu₁0 : ‖u₁‖ = 0
  · have hT0 : ‖T‖ = 0 := by
      have hu₁_eq : u₁ = 0 := norm_eq_zero.mp hu₁0
      have h10 : AEEqFun.const Ω (1 : ℝ) = (0 : Ω →ₘ[μ] ℝ) := by
        have h1 := KoetheFunctionSpace.toAEEqFun_constOne (μ := μ) (X := MultiplierSpace μ X Y)
        rwa [show KoetheFunctionSpace.constOne μ (MultiplierSpace μ X Y) = u₁ from rfl,
          hu₁_eq, map_zero, eq_comm] at h1
      have hz0 : T.rep.normElement = 0 := KoetheFunctionSpace.ext (μ := μ) <| AEEqFun.ext <| by
        rw [map_zero]
        filter_upwards [h10 ▸ AEEqFun.coeFn_const Ω (1 : ℝ),
          (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)] with ω hc h0
        exfalso; exact one_ne_zero (hc.symm.trans h0)
      rw [T.norm_def, KoetheBochner.norm_def, hz0, norm_zero]
    have hψ0 : ∀ n, ‖lpTopToMultiplierKoetheBochner hXY (ψ_lp n)‖ = 0 := fun n ↦
      le_antisymm ((hψ_norm_le_T n).trans_eq hT0) (norm_nonneg _)
    refine ⟨Φ, ψ_lp, hΦ_sm, hT_rep, hψ_lp_ae, hψ_norm_le_T, ?_⟩
    simp_rw [hψ0, hT0]; exact ciSup_const
  · have hu₁_pos : 0 < ‖u₁‖ := lt_of_le_of_ne (norm_nonneg u₁) (Ne.symm hu₁0)
    let c : ℝ := ‖T‖ / ‖u₁‖
    have hc0 : 0 ≤ c := div_nonneg (norm_nonneg T) hu₁_pos.le
    let φ₀ : OptimalTransport.LipZero ℝ 0 := OptimalTransport.LipZero.linearEmbed c
    let Ψ₀ : Lp (OptimalTransport.LipZero ℝ 0) ∞ μ := (memLp_top_const φ₀).toLp (fun _ : Ω ↦ φ₀)
    have hΨ₀_norm : ‖lpTopToMultiplierKoetheBochner hXY Ψ₀‖ = ‖T‖ := by
      have hel : (lpTopToMultiplierKoetheBochner hXY Ψ₀).normElement = c • u₁ := by
        apply KoetheFunctionSpace.ext_ae (μ := μ)
        rw [map_smul, show u₁ = KoetheFunctionSpace.constOne μ (MultiplierSpace μ X Y) from rfl,
          KoetheFunctionSpace.toAEEqFun_constOne]
        filter_upwards [(lpTopToMultiplierKoetheBochner hXY Ψ₀).coeFn_toAEEqFun_normElement,
          (memLp_top_const φ₀).coeFn_toLp, AEEqFun.coeFn_smul c (AEEqFun.const Ω (1 : ℝ)),
          AEEqFun.coeFn_const Ω (1 : ℝ)] with ω hnp hcoe hsm hc1
        rw [hnp, val_lpTopToMultiplierKoetheBochner, hcoe,
          OptimalTransport.LipZero.norm_linearEmbed, abs_of_nonneg hc0, hsm, Pi.smul_apply, hc1,
          Function.const_apply, smul_eq_mul, mul_one]
      rw [KoetheBochner.norm_def, hel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0,
        div_mul_cancel₀ ‖T‖ hu₁_pos.ne']
    let Φ_seq : ℕ → Lp (OptimalTransport.LipZero ℝ 0) ∞ μ := fun n ↦
      match n with | 0 => Ψ₀ | k + 1 => ψ_lp k
    have hbound : ∀ n : ℕ, ‖lpTopToMultiplierKoetheBochner hXY (Φ_seq n)‖ ≤ ‖T‖ := fun n ↦ by
      cases n with | zero => exact hΨ₀_norm.le | succ k => exact hψ_norm_le_T k
    have hlim_seq : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Φ_seq n ω) atTop (nhds (Φ ω)) := by
      filter_upwards [hψ_lp_ae] with ω hω using (tendsto_add_atTop_iff_nat 1).mp hω
    exact ⟨Φ, Φ_seq, hΦ_sm, hT_rep, hlim_seq, hbound, le_antisymm (ciSup_le hbound)
      (hΨ₀_norm.symm.trans_le (le_ciSup ⟨‖T‖, Set.forall_mem_range.mpr hbound⟩ 0))⟩

end InclusionAndSimpleApprox

section FatouEquivalence
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  [KoetheFunctionSpace μ Y] [HasFatouProperty μ Y]

/-- **Fatou `L^∞`-approximation characterization of `IsStronglyLatticeLipschitz`**: when
`X(μ) ⊆ Y(μ)` and `Y` has the (weak) Fatou property, an operator `T : X → Y` is strongly lattice
Lipschitz if and only if `T` is represented `μ`-almost everywhere by a strongly measurable kernel
`Φ : Ω → OptimalTransport.LipZero ℝ 0` that is the `μ`-a.e. pointwise limit of a sequence in
`Lp (OptimalTransport.LipZero ℝ 0) ∞ μ` with bounded norms in
`KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)`. -/
theorem isStronglyLatticeLipschitz_iff_exists_lpTop_approx
    (hXY : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := X)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Y)))
    {T : X → Y} :
    IsStronglyLatticeLipschitz μ T ↔
      ∃ (Φ : Ω → OptimalTransport.LipZero ℝ 0)
        (Φ_seq : ℕ → Lp (OptimalTransport.LipZero ℝ 0) ∞ μ),
        StronglyMeasurable Φ ∧
        (∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)) ∧
        BddAbove (Set.range fun n ↦ ‖lpTopToMultiplierKoetheBochner hXY (Φ_seq n)‖) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Φ_seq n ω) atTop (nhds (Φ ω)) := by
  refine ⟨fun hT ↦ ?_, fun ⟨Φ, Φ_seq, hΦ, hT_rep, hbdd, hlim⟩ ↦ ?_⟩
  · let T_sll : StronglyLatticeLipschitz μ X Y := ⟨T, hT⟩
    obtain ⟨Φ, Φ_seq, hΦ, hT_rep, hlim, hle, _⟩ := T_sll.exists_lpTop_approx_ciSup_norm_eq hXY
    exact ⟨Φ, Φ_seq, hΦ, hT_rep, ⟨‖T_sll‖, Set.forall_mem_range.mpr hle⟩, hlim⟩
  · obtain ⟨M, hM⟩ := hbdd
    let v : Ω →ₘ[μ] ℝ := AEEqFun.mk (fun ω ↦ ‖Φ ω‖) hΦ.aestronglyMeasurable.norm
    have hmul_abs : ∀ f : X, ∃ y : Y,
        KoetheFunctionSpace.toAEEqFun (μ := μ) y =
          v * KoetheFunctionSpace.toAEEqFun (μ := μ) |f| := fun f ↦ by
      obtain ⟨hg0, hh0, hhg, hmono, -, htend⟩ :=
        monotone_and_ae_tendsto_seqInf_mul hXY Φ_seq hlim f
      let g : ℕ → Y := fun k ↦
        (lpTopToMultiplierKoetheBochner hXY (Φ_seq k)).normElement.mulOp |f|
      let h : ℕ → Y := fun n ↦
        KoetheFunctionSpace.seqInfOfNonneg (μ := μ) (fun j ↦ g (n + j)) (fun j ↦ hg0 (n + j))
      have hnorm_bdd : BddAbove (Set.range fun n ↦ ‖h n‖) := by
        refine ⟨M * ‖f‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
        have hle_gn : ‖h n‖ ≤ ‖g n‖ := HasSolidNorm.solid <| by
          rw [abs_of_nonneg (hh0 n), abs_of_nonneg (hg0 n)]; exact hhg n
        calc ‖h n‖ ≤ ‖g n‖ := hle_gn
          _ ≤ ‖(lpTopToMultiplierKoetheBochner hXY (Φ_seq n)).normElement‖ * ‖|f|‖ :=
              MultiplierSpace.norm_mulOp_apply_le _ |f|
          _ ≤ M * ‖f‖ := by
              rw [← KoetheBochner.norm_def, norm_abs_eq_norm]
              exact mul_le_mul_of_nonneg_right (hM (Set.mem_range_self n)) (norm_nonneg f)
      have hae_lim : ∀ᵐ ω ∂μ,
          Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (h n) ω) atTop
            (nhds ((v * KoetheFunctionSpace.toAEEqFun (μ := μ) |f|) ω)) := by
        filter_upwards [htend, AEEqFun.coeFn_mul v (KoetheFunctionSpace.toAEEqFun (μ := μ) |f|),
          AEEqFun.coeFn_mk (fun ω ↦ ‖Φ ω‖) hΦ.aestronglyMeasurable.norm,
          (KoetheFunctionSpace.toAEEqFun_abs (μ := μ) f) ▸
            AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) f)] with ω ht hm hv habs
        rwa [hm, Pi.mul_apply, hv, habs]
      exact HasFatouProperty.exists_toAEEqFun_eq_of_monotone hmono hnorm_bdd hae_lim
    let g_mul : MultiplierSpace μ X Y :=
      { val := v
        exists_toAEEqFun_eq_mul := fun f ↦ by
          obtain ⟨y, hy⟩ := hmul_abs f
          refine KoetheFunctionSpace.exists_of_abs_le (v * KoetheFunctionSpace.toAEEqFun (μ := μ) f)
            y ?_
          rw [hy, abs_ae_eq_fun_le_iff_ae]
          filter_upwards [AEEqFun.coeFn_mul v (KoetheFunctionSpace.toAEEqFun (μ := μ) f),
            AEEqFun.coeFn_mul v (KoetheFunctionSpace.toAEEqFun (μ := μ) |f|),
            AEEqFun.coeFn_mk (fun ω ↦ ‖Φ ω‖) hΦ.aestronglyMeasurable.norm,
            (KoetheFunctionSpace.toAEEqFun_abs (μ := μ) f) ▸
              AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) f)]
            with ω hm₁ hm₂ hv habs
          rw [hm₁, hm₂, Pi.mul_apply, Pi.mul_apply, hv, habs, abs_mul, abs_mul, abs_abs] }
    exact ⟨Φ, hΦ, ⟨g_mul, rfl⟩, hT_rep⟩

end FatouEquivalence

/-! #### Joint Non-Vacuity Witness on Distinct Lebesgue Spaces `L²([0, 1]) → L¹([0, 1])` -/

/-- Non-degenerate joint witness on `μ₀ = volume.restrict (Set.Icc 0 1)` with `X = Lp ℝ 2 μ₀` and
`Y = Lp ℝ 1 μ₀`: all hypotheses of the Fatou representation theorem hold simultaneously and
`StronglyLatticeLipschitz μ₀ (Lp ℝ 2 μ₀) (Lp ℝ 1 μ₀)` is nontrivial. -/
theorem nontrivial_stronglyLatticeLipschitz_and_fatou_lp_two_one_Icc :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    IsBanachFunctionSpace μ₀ (Lp ℝ 2 μ₀) ∧
      IsBanachFunctionSpace μ₀ (Lp ℝ 1 μ₀) ∧
      HasFatouProperty μ₀ (Lp ℝ 1 μ₀) ∧
      (Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ₀) (X := Lp ℝ 2 μ₀)) ⊆
        Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ₀) (X := Lp ℝ 1 μ₀))) ∧
      Nontrivial (StronglyLatticeLipschitz μ₀ (Lp ℝ 2 μ₀) (Lp ℝ 1 μ₀)) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hqr : (1 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1).symm
  have hsub : Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ₀) (X := Lp ℝ 2 μ₀)) ⊆
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ₀) (X := Lp ℝ 1 μ₀)) :=
    (MultiplierSpace.isBanachFunctionSpace_iff_range_subset
      (μ := μ₀) (X := Lp ℝ 2 μ₀) (Y := Lp ℝ 1 μ₀)).mp
        MultiplierSpace.nontrivial_and_subsingleton_lp_Icc.2.1
  let e := StronglyLatticeLipschitz.lpEquivBochnerLp (μ := μ₀) (p := 2) (q := 1) (r := 2)
    (by norm_num) (by norm_num) hqr
  let φ₁ : OptimalTransport.LipZero ℝ 0 := OptimalTransport.LipZero.linearEmbed 1
  let Ψ₁ : Lp (OptimalTransport.LipZero ℝ 0) 2 μ₀ := (memLp_const φ₁).toLp (fun _ : ℝ ↦ φ₁)
  have hΨ₁_ne : Ψ₁ ≠ 0 := fun h0 ↦ by
    have hae : ∀ᵐ _ ∂μ₀, (1 : ℝ) = 0 := by
      filter_upwards [(memLp_const φ₁).coeFn_toLp,
        h0 ▸ Lp.coeFn_zero (OptimalTransport.LipZero ℝ 0) 2 μ₀] with ω h1 h2
      have hφ0 : φ₁ = 0 := h1.symm.trans h2
      simpa only [φ₁, OptimalTransport.LipZero.linearEmbed_apply, one_mul,
        OptimalTransport.LipZero.zero_apply] using DFunLike.congr_fun hφ0 1
    have hμ₀_univ : μ₀ Set.univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
    exact hμ₀_univ
      (by rw [← show {ω : ℝ | ¬ (1 : ℝ) = 0} = Set.univ by ext; simp]; exact ae_iff.mp hae)
  exact ⟨inferInstance, inferInstance, inferInstance, hsub,
    @Equiv.nontrivial _ _ e.toEquiv ⟨⟨Ψ₁, 0, hΨ₁_ne⟩⟩⟩

end FatouRepresentation

end Papers.arxiv_2406_03895
