module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Papers.arxiv_2411_09430.AbstractFramework

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Banach Function Spaces, Disjoint Unions, and Köthe Duals

Section 4.c (`main.tex` lines 1803--1852) of `arXiv:2411.09430`: Köthe/Banach function spaces,
the Fatou property, disjoint-union measure spaces (`disjointUnionMeasure`, `directSumEval`),
function Köthe duals (`FunctionKotheDualOn`), and the canonical linear isometric equivalence
`(⨁ X_γ)_E^× ≃ₗᵢ (⨁ X_γ^×)_{E^×}` (`directSumKotheDualEquiv`).

## Source correspondence

- `main.tex` §4.c (lines 1803--1852).

## Formalization notes

See `IdealWeakTopologies` for §4.c notes on (P4), (P5), and Lemma 4.c.2.
-/

public noncomputable section
namespace Papers.arxiv_2411_09430
open Filter MeasureTheory Metric TopologicalSpace Topology
open Set hiding ext
open scoped ENNReal NNReal

/-! ### 1. Köthe Function Spaces, Banach Function Spaces, and Fatou Property -/

/-- Köthe function space structure relative to `eval : V → Ω → ℝ`. -/
class IsKotheFunctionSpaceOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (eval : V → Ω → ℝ) : Prop where
  aestronglyMeasurable : ∀ f : V, AEStronglyMeasurable (eval f) μ
  ae_ext : ∀ f g : V, eval f =ᵐ[μ] eval g → f = g
  ae_add : ∀ f g : V, eval (f + g) =ᵐ[μ] eval f + eval g
  ae_smul : ∀ (c : ℝ) (f : V), eval (c • f) =ᵐ[μ] c • eval f
  solid : ∀ (f : V) (g : Ω → ℝ), AEStronglyMeasurable g μ →
    (∀ᵐ ω ∂μ, |g ω| ≤ |eval f ω|) → ∃ h : V, eval h =ᵐ[μ] g ∧ ‖h‖ ≤ ‖f‖

/-- Köthe function space structure on `X` equipped with `CoeFun X (fun _ ↦ Ω → ℝ)`. -/
class IsKotheFunctionSpace (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [CoeFun X (fun _ ↦ Ω → ℝ)] :
    Prop where
  aestronglyMeasurable : ∀ f : X, AEStronglyMeasurable f μ
  ae_ext : ∀ f g : X, (f : Ω → ℝ) =ᵐ[μ] g → f = g
  coe_add : ∀ f g : X, ⇑(f + g) =ᵐ[μ] ⇑f + ⇑g
  coe_smul : ∀ (c : ℝ) (f : X), ⇑(c • f) =ᵐ[μ] c • ⇑f
  solid : ∀ (f : X) (g : Ω → ℝ), AEStronglyMeasurable g μ →
    (∀ᵐ ω ∂μ, |g ω| ≤ |f ω|) → ∃ h : X, ⇑h =ᵐ[μ] g ∧ ‖h‖ ≤ ‖f‖

instance IsKotheFunctionSpace.toOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [CoeFun X (fun _ ↦ Ω → ℝ)]
    [IsKotheFunctionSpace Ω μ X] : IsKotheFunctionSpaceOn μ X (fun x : X ↦ ⇑x) where
  aestronglyMeasurable := IsKotheFunctionSpace.aestronglyMeasurable
  ae_ext := IsKotheFunctionSpace.ae_ext; ae_add := IsKotheFunctionSpace.coe_add
  ae_smul := IsKotheFunctionSpace.coe_smul; solid := IsKotheFunctionSpace.solid

/-- Classical Bennett--Sharpley Banach function space over `(Ω, μ)` with (P4) and (P5). -/
class IsBanachFunctionSpace (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [CoeFun X (fun _ ↦ Ω → ℝ)] :
    Prop extends IsKotheFunctionSpace Ω μ X where
  mem_indicator_of_measure_lt_top :
    ∀ s : Set Ω, MeasurableSet s → μ s < ∞ → ∃ e : X, ⇑e =ᵐ[μ] s.indicator 1
  exists_integral_indicator_mul_le : ∀ s : Set Ω, MeasurableSet s → μ s < ∞ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X, IntegrableOn (f : Ω → ℝ) s μ ∧ ∫ ω in s, |f ω| ∂μ ≤ C * ‖f‖

/-- Fatou property on `(V, eval)` over `(Ω, μ)`. -/
def HasFunctionFatouPropertyOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {V : Type*}
    [NormedAddCommGroup V] (eval : V → Ω → ℝ) : Prop :=
  ∀ (u : ℕ → V) (g : Ω → ℝ), (∀ n, ∀ᵐ ω ∂μ, 0 ≤ eval (u n) ω) →
    (∀ m n, m ≤ n → ∀ᵐ ω ∂μ, eval (u m) ω ≤ eval (u n) ω) →
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ eval (u n) ω) atTop (𝓝 (g ω))) →
    BddAbove (Set.range fun n ↦ ‖u n‖) → ∃ z : V, eval z =ᵐ[μ] g ∧ ‖z‖ = ⨆ n, ‖u n‖

/-- Fatou property on a Banach function space `X` over `(Ω, μ)`. -/
abbrev HasFunctionFatouProperty (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [CoeFun X (fun _ ↦ Ω → ℝ)] : Prop :=
  HasFunctionFatouPropertyOn μ (fun x : X ↦ ⇑x)

section KotheFunctionSpaceAPI
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (eval : V → Ω → ℝ)
  [IsKotheFunctionSpaceOn μ V eval]
theorem kotheFun_ae_zero : eval (0 : V) =ᵐ[μ] 0 :=
  (IsKotheFunctionSpaceOn.ae_add (μ := μ) (eval := eval) 0 0).mono fun _ h ↦ by simpa using h
theorem kotheFun_ae_sub (f g : V) : eval (f - g) =ᵐ[μ] eval f - eval g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
  filter_upwards [IsKotheFunctionSpaceOn.ae_add (μ := μ) (eval := eval) f ((-1 : ℝ) • g),
    IsKotheFunctionSpaceOn.ae_smul (μ := μ) (eval := eval) (-1 : ℝ) g] with ω ha hn
  simpa [sub_eq_add_neg] using ha.trans (congrArg (eval f ω + ·) hn)
theorem kotheFun_norm_le_of_ae_abs_le {f g : V} (h : ∀ᵐ ω ∂μ, |eval f ω| ≤ |eval g ω|) :
    ‖f‖ ≤ ‖g‖ :=
  let ⟨z, hz, hzn⟩ := IsKotheFunctionSpaceOn.solid (μ := μ) (eval := eval) g (eval f)
    (IsKotheFunctionSpaceOn.aestronglyMeasurable f) h
  IsKotheFunctionSpaceOn.ae_ext (μ := μ) (eval := eval) z f hz ▸ hzn
theorem kotheFun_norm_le_of_ae_coe_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [CoeFun X (fun _ ↦ Ω → ℝ)] [IsKotheFunctionSpace Ω μ X] {f g : X}
    (h : ∀ᵐ ω ∂μ, |f ω| ≤ |g ω|) : ‖f‖ ≤ ‖g‖ :=
  kotheFun_norm_le_of_ae_abs_le (μ := μ) (fun x : X ↦ ⇑x) h
private lemma kotheFunAbsOn_ex (f : V) :
    ∃ h : V, eval h =ᵐ[μ] (fun ω ↦ |eval f ω|) ∧ ‖h‖ ≤ ‖f‖ :=
  IsKotheFunctionSpaceOn.solid (μ := μ) (eval := eval) f (fun ω ↦ |eval f ω|)
    ((IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := μ) (eval := eval) f).norm.congr
      (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)) (Eventually.of_forall fun _ ↦ by simp)
/-- Pointwise modulus `|eval f|` represented inside `V`. -/
def kotheFunAbsOn (f : V) : V := (kotheFunAbsOn_ex (μ := μ) eval f).choose
theorem kotheFunAbsOn_ae (f : V) :
    eval (kotheFunAbsOn (μ := μ) eval f) =ᵐ[μ] fun ω ↦ |eval f ω| :=
  (kotheFunAbsOn_ex (μ := μ) eval f).choose_spec.1
theorem norm_kotheFunAbsOn (f : V) : ‖kotheFunAbsOn (μ := μ) eval f‖ = ‖f‖ :=
  le_antisymm (kotheFunAbsOn_ex (μ := μ) eval f).choose_spec.2 (kotheFun_norm_le_of_ae_abs_le eval
    ((kotheFunAbsOn_ae (μ := μ) eval f).mono fun _ hω ↦ by simp [hω]))
theorem kotheFun_ae_le_tsum_of_ae_nonneg {w : ℕ → V} (hw_sum : Summable w)
    (hw_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ eval (w k) ω) (n : ℕ) :
    ∀ᵐ ω ∂μ, eval (w n) ω ≤ eval (∑' k, w k) ω := by
  classical
  have hnn {u : ℕ → V} {z : V} (hu : Tendsto u atTop (𝓝 z))
      (hu_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ eval (u k) ω) : ∀ᵐ ω ∂μ, 0 ≤ eval z ω := by
    obtain ⟨h, hh, _⟩ := IsKotheFunctionSpaceOn.solid (μ := μ) (eval := eval) z
      (fun ω ↦ min (eval z ω) 0) ((IsKotheFunctionSpaceOn.aestronglyMeasurable (μ := μ)
        (eval := eval) z).inf aestronglyMeasurable_const) (Eventually.of_forall fun ω ↦ by
          rcases le_total (eval z ω) 0 with hz | hz <;> simp [hz, abs_of_nonpos])
    have h0 : ‖h‖ = 0 := le_antisymm (ge_of_tendsto' (by simpa using (hu.sub_const z).norm)
      fun k ↦ kotheFun_norm_le_of_ae_abs_le (μ := μ) eval <| by
        filter_upwards [hh, hu_nn k, kotheFun_ae_sub (μ := μ) eval (u k) z] with ω h1 h2 h3
        rw [h1, h3, Pi.sub_apply]; rcases le_total (eval z ω) 0 with hz | hz
        · rw [min_eq_left hz, abs_of_nonpos hz]; linarith [le_abs_self (eval (u k) ω - eval z ω)]
        · simp [min_eq_right hz]) (norm_nonneg h)
    filter_upwards [hh, norm_eq_zero.mp h0 ▸ kotheFun_ae_zero (μ := μ) eval] with ω h1 h2
    rw [h1, Pi.zero_apply] at h2; linarith [min_le_left (eval z ω) 0]
  have hsum_nn (s : Finset ℕ) : ∀ᵐ ω ∂μ, 0 ≤ eval (∑ k ∈ s, w k) ω := by
    induction s using Finset.induction_on with
    | empty => simpa using (kotheFun_ae_zero (μ := μ) eval).mono fun _ h ↦ h.symm.le
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; filter_upwards [IsKotheFunctionSpaceOn.ae_add (μ := μ)
        (eval := eval) (w a) (∑ k ∈ s, w k), hw_nn a, ih] with ω h ha0 hs
      rw [h, Pi.add_apply]; exact add_nonneg ha0 hs
  have hlim := ((hw_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (n + 1))).sub_const
    (w n)).congr fun M ↦ (Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))).symm
  filter_upwards [hnn hlim fun M ↦ hsum_nn _, kotheFun_ae_sub (μ := μ) eval (∑' k, w k) (w n)]
    with ω h1 h2; rw [h2, Pi.sub_apply] at h1; linarith
end KotheFunctionSpaceAPI

/-- Every `Lp ℝ p μ` (`1 ≤ p ≤ ∞`) is a classical Banach function space. -/
instance instIsBanachFunctionSpaceLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] : IsBanachFunctionSpace Ω μ (Lp ℝ p μ) where
  aestronglyMeasurable := Lp.aestronglyMeasurable; ae_ext _ _ h := Lp.ext h
  coe_add := Lp.coeFn_add; coe_smul := Lp.coeFn_smul
  solid f g hg hle := by
    let hm : MemLp g p μ := (Lp.memLp f).mono hg (hle.mono fun _ h ↦ by simpa [Real.norm_eq_abs])
    exact ⟨hm.toLp g, hm.coeFn_toLp, by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ((eLpNorm_congr_ae hm.coeFn_toLp).trans_le
        (eLpNorm_mono_ae hg (hle.mono fun _ h ↦ by simpa [Real.norm_eq_abs])))⟩
  mem_indicator_of_measure_lt_top _ hs hfin :=
    ⟨indicatorConstLp p hs hfin.ne 1, indicatorConstLp_coeFn⟩
  exists_integral_indicator_mul_le s hs hfin := by
    have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    refine ⟨(μ s).toReal ^ (1 - 1 / p.toReal), by positivity, fun f ↦
      ⟨((Lp.memLp f).restrict s).integrable hp.elim, ?_⟩⟩
    have hfp : (μ s) ^ (1 - 1 / p.toReal) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr <|
      by rcases eq_or_ne p ∞ with rfl | hpt; · simp
         exact div_le_self zero_le_one (by simpa using ENNReal.toReal_mono hpt hp.elim)) hfin.ne
    have hn : eLpNorm (f : Ω → ℝ) 1 (μ.restrict s) = ENNReal.ofReal (∫ ω in s, |f ω| ∂μ) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f).restrict,
        ← ofReal_integral_norm_eq_lintegral_eNorm (((Lp.memLp f).restrict s).integrable hp.elim)]
      exact congrArg ENNReal.ofReal
        (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s) hp.elim
      (Lp.aestronglyMeasurable f).restrict
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h1
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hfp) <|
      hn ▸ h1.trans (mul_le_mul_of_nonneg_right
        (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity))
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ← Lp.norm_def, mul_comm] at hr

/-- Every `Lp ℝ 1 μ` satisfies `HasFunctionFatouProperty`. -/
theorem hasFunctionFatouProperty_lp_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    HasFunctionFatouProperty Ω μ (Lp ℝ 1 μ) := by
  intro u g hu_nn hu_mono hu_lim hbdd; let fn : ℕ → Ω → ℝ := fun n ↦ ⇑(u n)
  have hmono : ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → fn m ω ≤ fn n ω := ae_all_iff.mpr fun m ↦
    ae_all_iff.mpr fun n ↦ if hmn : m ≤ n then (hu_mono m n hmn).mono fun _ h _ ↦ h
      else Eventually.of_forall fun _ h ↦ absurd h hmn
  have hnn : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ fn n ω := ae_all_iff.mpr hu_nn
  have he_le : eLpNorm g 1 μ ≤ ENNReal.ofReal (⨆ n, ‖u n‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ Lp.aestronglyMeasurable (u n)) hu_lim)]
    refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone (f := fun n ω ↦ ‖fn n ω‖ₑ)
      (F := fun ω ↦ ‖g ω‖ₑ) (fun n ↦ (Lp.aestronglyMeasurable (u n)).eNorm) ?_
      (hu_lim.mono fun _ h ↦ h.eNorm)) (Eventually.of_forall fun n ↦ ?_)
    · filter_upwards [hnn, hmono] with ω h0 hm m n hmn
      simp only [Real.eNorm_of_nonneg (h0 m), Real.eNorm_of_nonneg (h0 n)]
      exact ENNReal.ofReal_le_ofReal (hm m n hmn)
    · rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (u n)),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u n)), ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd n)
  have hg_mem : MemLp g 1 μ := he_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_mem.toLp g, hg_mem.coeFn_toLp, le_antisymm ((Lp.norm_def _).trans_le <|
    (eLpNorm_congr_ae hg_mem.coeFn_toLp).symm ▸ ENNReal.toReal_le_of_le_ofReal
      ((norm_nonneg (u 0)).trans (le_ciSup hbdd 0)) he_le) (ciSup_le fun n ↦ ?_)⟩
  rw [Lp.norm_def, Lp.norm_def]; refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [hnn, hmono, hu_lim, hg_mem.coeFn_toLp] with ω h0 hm hl h2
  change ‖fn n ω‖ ≤ ‖(⇑(hg_mem.toLp g) : Ω → ℝ) ω‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h2, abs_of_nonneg (h0 n),
    abs_of_nonneg (ge_of_tendsto hl (Eventually.of_forall h0))]
  exact ge_of_tendsto hl (eventually_atTop.mpr ⟨n, fun k hk ↦ hm n k hk⟩)

/-! ### 2. Disjoint Union Measure Spaces and Direct Sums -/
section DisjointUnion
variable {Γ : Type*} {Ω : Γ → Type*}
private lemma sigmaMk_preimage_image_ne {γ γ' : Γ} (h : γ' ≠ γ) (s : Set (Ω γ)) :
    Sigma.mk γ' ⁻¹' (Sigma.mk γ '' s) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hEq⟩ ↦ h (congrArg Sigma.fst hEq).symm
variable [∀ γ, MeasurableSpace (Ω γ)]
/-- Canonical sigma embedding `Sigma.mk γ : Ω γ → Σ γ', Ω γ'` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_sigmaMk (γ : Γ) :
    MeasurableEmbedding (Sigma.mk γ : Ω γ → Σ γ', Ω γ') where
  injective := sigma_mk_injective; measurable _ hs := MeasurableSpace.measurableSet_iInf.mp hs γ
  measurableSet_image' s hs := by
    classical rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]; intro γ'
    change MeasurableSet (Sigma.mk γ' ⁻¹' (Sigma.mk γ '' s)); by_cases h : γ' = γ
    · subst h; rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · rw [sigmaMk_preimage_image_ne h s]; exact MeasurableSet.empty
/-- Sum measure `m(A) = ∑_{γ ∈ Γ} μ_γ(A ∩ Ω_γ)` on the disjoint union `Δ = Σ γ, Ω γ`. -/
def disjointUnionMeasure (μ : ∀ γ, Measure (Ω γ)) : Measure (Σ γ, Ω γ) :=
  Measure.sum fun γ ↦ (μ γ).map (Sigma.mk γ)
theorem disjointUnionMeasure_def (μ : ∀ γ, Measure (Ω γ)) :
    disjointUnionMeasure μ = Measure.sum fun γ ↦ (μ γ).map (Sigma.mk γ) := by rfl
theorem disjointUnionMeasure_apply (μ : ∀ γ, Measure (Ω γ)) {s : Set (Σ γ, Ω γ)}
    (hs : MeasurableSet s) : disjointUnionMeasure μ s = ∑' γ, μ γ (Sigma.mk γ ⁻¹' s) :=
  (disjointUnionMeasure_def μ ▸ Measure.sum_apply _ hs).trans <|
    tsum_congr fun γ ↦ Measure.map_apply (measurableEmbedding_sigmaMk γ).measurable hs
theorem disjointUnionMeasure_image_sigmaMk (μ : ∀ γ, Measure (Ω γ)) (γ : Γ)
    {s : Set (Ω γ)} (hs : MeasurableSet s) : disjointUnionMeasure μ (Sigma.mk γ '' s) = μ γ s := by
  classical
  rw [disjointUnionMeasure_apply μ ((measurableEmbedding_sigmaMk γ).measurableSet_image.mpr hs),
    tsum_eq_single γ (fun _ hne ↦ by rw [sigmaMk_preimage_image_ne hne s, measure_empty]),
    Set.preimage_image_eq _ sigma_mk_injective]
instance instSigmaFiniteDisjointUnionMeasure [Countable Γ] (μ : ∀ γ, Measure (Ω γ))
    [∀ γ, SigmaFinite (μ γ)] : SigmaFinite (disjointUnionMeasure μ) := by
  by_cases hne : Nonempty Γ
  · obtain ⟨dec, hdec⟩ := exists_surjective_nat (Γ × ℕ)
    exact ⟨⟨⟨fun k ↦ Sigma.mk (dec k).1 '' spanningSets (μ (dec k).1) (dec k).2, fun _ ↦ trivial,
      fun k ↦ (disjointUnionMeasure_image_sigmaMk μ (dec k).1 (measurableSet_spanningSets
        (μ (dec k).1) (dec k).2)).symm ▸ measure_spanningSets_lt_top (μ (dec k).1) (dec k).2,
      Set.eq_univ_of_forall fun ⟨γ, ω⟩ ↦
        let ⟨n, hn⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets (μ γ)).symm ▸ Set.mem_univ ω)
        let ⟨k, hk⟩ := hdec (γ, n); Set.mem_iUnion.mpr ⟨k, hk ▸ ⟨ω, hn, rfl⟩⟩⟩⟩⟩
  · have : IsEmpty Γ := not_nonempty_iff.mp hne
    exact ⟨⟨⟨fun _ ↦ ∅, fun _ ↦ trivial, by simp, Set.eq_univ_of_forall fun p ↦ isEmptyElim p.1⟩⟩⟩
theorem aestronglyMeasurable_disjointUnion_iff [Countable Γ] (μ : ∀ γ, Measure (Ω γ))
    (f : (Σ γ, Ω γ) → ℝ) : AEStronglyMeasurable f (disjointUnionMeasure μ) ↔
      ∀ γ, AEStronglyMeasurable (fun ω ↦ f ⟨γ, ω⟩) (μ γ) :=
  (disjointUnionMeasure_def μ ▸ aestronglyMeasurable_sum_measure_iff).trans
    (forall_congr' fun γ ↦ (measurableEmbedding_sigmaMk γ).aestronglyMeasurable_map_iff)
theorem ae_disjointUnion_iff [Countable Γ] (μ : ∀ γ, Measure (Ω γ)) {p : (Σ γ, Ω γ) → Prop} :
    (∀ᵐ x ∂disjointUnionMeasure μ, p x) ↔ ∀ γ, ∀ᵐ ω ∂(μ γ), p ⟨γ, ω⟩ :=
  (disjointUnionMeasure_def μ ▸ Measure.ae_sum_iff).trans
    (forall_congr' fun γ ↦ (measurableEmbedding_sigmaMk γ).ae_map_iff)
theorem integrable_disjointUnion_iff [Countable Γ] (μ : ∀ γ, Measure (Ω γ))
    (f : (Σ γ, Ω γ) → ℝ) : Integrable f (disjointUnionMeasure μ) ↔
      (∀ γ, Integrable (fun ω ↦ f ⟨γ, ω⟩) (μ γ)) ∧ Summable (fun γ ↦ ∫ ω, ‖f ⟨γ, ω⟩‖ ∂(μ γ)) := by
  rw [disjointUnionMeasure_def, integrable_sum_measure_iff]
  exact and_congr (forall_congr' fun γ ↦ (measurableEmbedding_sigmaMk γ).integrable_map_iff)
    ⟨fun h ↦ h.congr fun γ ↦ (measurableEmbedding_sigmaMk γ).integral_map (fun x ↦ ‖f x‖),
     fun h ↦ h.congr fun γ ↦ ((measurableEmbedding_sigmaMk γ).integral_map (fun x ↦ ‖f x‖)).symm⟩
theorem integral_disjointUnion (μ : ∀ γ, Measure (Ω γ)) {f : (Σ γ, Ω γ) → ℝ}
    (hf : Integrable f (disjointUnionMeasure μ)) :
    ∫ q, f q ∂disjointUnionMeasure μ = ∑' γ, ∫ ω, f ⟨γ, ω⟩ ∂(μ γ) :=
  (disjointUnionMeasure_def μ ▸ integral_sum_measure hf).trans <|
    tsum_congr fun γ ↦ (measurableEmbedding_sigmaMk γ).integral_map f
end DisjointUnion
section DirectSumKotheSpace
variable {Γ E : Type*} {Ω : Γ → Type*} {X : Γ → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
  [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, CoeFun (X γ) (fun _ ↦ Ω γ → ℝ)]
/-- Evaluation of `x : DirectSumSeq Γ E X` as a scalar function on `Σ γ, Ω γ`. -/
def directSumEval (x : DirectSumSeq Γ E X) (p : Σ γ, Ω γ) : ℝ := x p.1 p.2
@[simp, grind =] theorem directSumEval_apply (x : DirectSumSeq Γ E X) (γ : Γ) (ω : Ω γ) :
    directSumEval x ⟨γ, ω⟩ = x γ ω := by rfl
variable [Countable Γ] [∀ γ, MeasurableSpace (Ω γ)] {μ : ∀ γ, Measure (Ω γ)}
  [∀ γ, NormedSpace ℝ (X γ)] [∀ γ, CompleteSpace (X γ)]
  [∀ γ, IsKotheFunctionSpace (Ω γ) (μ γ) (X γ)]
instance instIsKotheFunctionSpaceOnDirectSumSeq :
    IsKotheFunctionSpaceOn (disjointUnionMeasure μ) (DirectSumSeq Γ E X) directSumEval where
  aestronglyMeasurable x := (aestronglyMeasurable_disjointUnion_iff μ _).mpr fun γ ↦
    IsKotheFunctionSpace.aestronglyMeasurable (x γ)
  ae_ext x y hxy := DirectSumSeq.ext (funext fun γ ↦ IsKotheFunctionSpace.ae_ext (x γ) (y γ) <|
    (ae_disjointUnion_iff μ (p := fun q ↦ directSumEval x q = directSumEval y q)).mp hxy γ)
  ae_add x y := (ae_disjointUnion_iff μ).mpr fun γ ↦ IsKotheFunctionSpace.coe_add (x γ) (y γ)
  ae_smul c x := (ae_disjointUnion_iff μ).mpr fun γ ↦ IsKotheFunctionSpace.coe_smul c (x γ)
  solid f g hg hle := by
    choose hγ hhγ_ae hhγ_norm using fun γ ↦ IsKotheFunctionSpace.solid (f γ) (fun ω ↦ g ⟨γ, ω⟩)
      ((aestronglyMeasurable_disjointUnion_iff μ g).mp hg γ)
      ((ae_disjointUnion_iff μ (p := fun q ↦ |g q| ≤ |directSumEval f q|)).mp hle γ)
    obtain ⟨np, hnp_eq, hnp_norm⟩ := IsBanachSequenceSpace.solid (normProfile f) (fun γ ↦ ‖hγ γ‖)
      fun γ ↦ by rw [abs_norm, normProfile_apply, abs_of_nonneg (norm_nonneg _)]; exact hhγ_norm γ
    refine ⟨⟨hγ, np, hnp_eq⟩, (ae_disjointUnion_iff μ).mpr hhγ_ae, ?_⟩
    rw [DirectSumSeq.norm_def, IsBanachSequenceSpace.ext (Γ := Γ)
      (normProfile (⟨hγ, np, hnp_eq⟩ : DirectSumSeq Γ E X)) np fun γ ↦ by simp [hnp_eq γ]]
    exact hnp_norm.trans_eq (norm_normProfile f)
/-- Fatou property lifts to `(⨁ X_γ)_E` on `(Σ γ, Ω γ, disjointUnionMeasure μ)`. -/
theorem hasFunctionFatouPropertyOn_directSumSeq (hFE : HasFatouProperty Γ E)
    (hFX : ∀ γ, HasFunctionFatouProperty (Ω γ) (μ γ) (X γ)) :
    HasFunctionFatouPropertyOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) := by
  intro u g hu_nn hu_mono hu_lim hbdd; obtain ⟨M, hM⟩ := hbdd
  have hM_ge (n) : ‖u n‖ ≤ M := hM ⟨n, rfl⟩
  have hbdd_c (γ) : BddAbove (Set.range fun n ↦ ‖u n γ‖) := ⟨M * ‖seqSingle Γ E γ‖⁻¹, by
    rintro _ ⟨n, rfl⟩; rw [le_mul_inv_iff₀ (norm_seqSingle_pos (Γ := Γ) (E := E) γ)]
    exact (norm_apply_mul_norm_seqSingle_le (u n) γ).trans (hM_ge n)⟩
  choose zγ hzγ_ae hzγ_norm using fun γ ↦ hFX γ (fun n ↦ u n γ) (fun ω ↦ g ⟨γ, ω⟩)
    (fun n ↦ (ae_disjointUnion_iff μ).mp (hu_nn n) γ)
    (fun m n hmn ↦ (ae_disjointUnion_iff μ).mp (hu_mono m n hmn) γ)
    ((ae_disjointUnion_iff μ).mp hu_lim γ) (hbdd_c γ)
  have hp_mono (m n) (hmn : m ≤ n) : SeqLe Γ (normProfile (u m)) (normProfile (u n)) :=
    seqLe_iff.mpr fun γ ↦ (normProfile_apply (u m) γ ▸ normProfile_apply (u n) γ ▸
      kotheFun_norm_le_of_ae_coe_le (μ := μ γ) (by
        filter_upwards [(ae_disjointUnion_iff μ).mp (hu_nn m) γ,
          (ae_disjointUnion_iff μ).mp (hu_mono m n hmn) γ] with ω h0 hm
        simp only [directSumEval_apply] at h0 hm
        rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hm)]; exact hm))
  obtain ⟨e, he_eq, he_norm⟩ := (hasFatouProperty_iff_def.mp hFE) (fun n ↦ normProfile (u n))
    (fun γ ↦ ‖zγ γ‖) (fun n ↦ isSeqNonneg_iff.mpr fun γ ↦ by simp) hp_mono (fun γ ↦ by
      simp_rw [normProfile_apply, hzγ_norm γ]
      exact tendsto_atTop_ciSup (fun m n hmn ↦ by
        simpa [normProfile_apply] using seqLe_iff.mp (hp_mono m n hmn) γ) (hbdd_c γ))
    ⟨M, by rintro _ ⟨n, rfl⟩; simp [hM_ge n]⟩
  exact ⟨⟨zγ, e, he_eq⟩, (ae_disjointUnion_iff μ).mpr hzγ_ae, by
    rw [DirectSumSeq.norm_def, IsBanachSequenceSpace.ext (Γ := Γ)
      (normProfile (⟨zγ, e, he_eq⟩ : DirectSumSeq Γ E X)) e fun γ ↦ by simp [he_eq γ], he_norm]
    simp_rw [norm_normProfile]⟩
end DirectSumKotheSpace

/-! ### 3. Köthe Duals of Banach Function Spaces and `(⨁ X_γ)_E^× ≃ₗᵢ (⨁ X_γ^×)_{E^×}` -/

section FunctionKotheDualSection
/-- The *Köthe dual* `X^×` of `(V, eval)` over `(Ω, μ)`. -/
@[ext] structure FunctionKotheDualOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {V : Type*} (eval : V → Ω → ℝ) where
  /-- Underlying `μ`-a.e. equivalence class of measurable functions on `Ω`. -/
  toAEEqFun : Ω →ₘ[μ] ℝ
  integrable_mul' : ∀ f : V, Integrable (fun ω ↦ toAEEqFun ω * eval f ω) μ
/-- The Köthe dual `X^×` of a Köthe/Banach function space `X` over `(Ω, μ)`. -/
abbrev FunctionKotheDual (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [CoeFun X (fun _ ↦ Ω → ℝ)] := FunctionKotheDualOn μ (fun x : X ↦ ⇑x)
/-- Spanning support condition ensuring `‖g‖ = 0 → g = 0` on `FunctionKotheDualOn μ eval`. -/
class HasFullSupportOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {V : Type*}
    (eval : V → Ω → ℝ) : Prop where
  exists_covering : ∃ s : ℕ → Set Ω, (⋃ k, s k) = Set.univ ∧
    ∀ k, ∃ f : V, ∀ᵐ ω ∂μ, ω ∈ s k → eval f ω ≠ 0

section BasicDual
open FunctionKotheDualOn (ext)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Type*} {eval : V → Ω → ℝ}
instance FunctionKotheDualOn.instCoeFun :
    CoeFun (FunctionKotheDualOn μ eval) (fun _ ↦ Ω → ℝ) := ⟨fun g ↦ ⇑g.toAEEqFun⟩
theorem FunctionKotheDualOn.ae_ext (g₁ g₂ : FunctionKotheDualOn μ eval)
    (h : (g₁ : Ω → ℝ) =ᵐ[μ] g₂) : g₁ = g₂ := ext (AEEqFun.ext h)
theorem FunctionKotheDualOn.aestronglyMeasurable (g : FunctionKotheDualOn μ eval) :
    AEStronglyMeasurable (g : Ω → ℝ) μ := g.toAEEqFun.aestronglyMeasurable
theorem FunctionKotheDualOn.integrable_mul (g : FunctionKotheDualOn μ eval) (f : V) :
    Integrable (fun ω ↦ g ω * eval f ω) μ := g.integrable_mul' f
theorem FunctionKotheDualOn.integrable_eval_mul (g : FunctionKotheDualOn μ eval) (f : V) :
    Integrable (fun ω ↦ eval f ω * g ω) μ :=
  (g.integrable_mul f).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
theorem FunctionKotheDualOn.integrable_smul_mul (c : ℝ) (g : FunctionKotheDualOn μ eval)
    (f : V) : Integrable (fun ω ↦ (c • g.toAEEqFun) ω * eval f ω) μ :=
  ((g.integrable_mul f).const_mul c).congr ((AEEqFun.coeFn_smul c g.toAEEqFun).mono fun _ h ↦ by
    dsimp only; rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc])

instance FunctionKotheDualOn.instAddCommGroup : AddCommGroup (FunctionKotheDualOn μ eval) where
  zero := ⟨0, fun _ ↦ (integrable_zero _ _ _).congr
    ((AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)).mono fun _ h ↦ by simp [h])⟩
  add a b := ⟨a.toAEEqFun + b.toAEEqFun, fun f ↦ ((a.integrable_mul f).add
    (b.integrable_mul f)).congr ((AEEqFun.coeFn_add a.toAEEqFun b.toAEEqFun).mono fun _ h ↦ by
      dsimp only; simp [h, add_mul])⟩
  neg g := ⟨-g.toAEEqFun, fun f ↦ (g.integrable_mul f).neg.congr
    ((AEEqFun.coeFn_neg g.toAEEqFun).mono fun _ h ↦ by dsimp only; simp [h])⟩
  sub a b := ⟨a.toAEEqFun - b.toAEEqFun, fun f ↦ ((a.integrable_mul f).sub
    (b.integrable_mul f)).congr ((AEEqFun.coeFn_sub a.toAEEqFun b.toAEEqFun).mono fun _ h ↦ by
      dsimp only; simp [h, sub_mul])⟩
  nsmul n g := ⟨n • g.toAEEqFun, fun f ↦
    (Nat.cast_smul_eq_nsmul ℝ n g.toAEEqFun) ▸ g.integrable_smul_mul n f⟩
  zsmul n g := ⟨n • g.toAEEqFun, fun f ↦
    (Int.cast_smul_eq_zsmul ℝ n g.toAEEqFun) ▸ g.integrable_smul_mul n f⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n g := ext (succ_nsmul g.toAEEqFun n)
  zsmul_zero' _ := ext (zero_zsmul _); zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
instance FunctionKotheDualOn.instModule : Module ℝ (FunctionKotheDualOn μ eval) where
  smul c g := ⟨c • g.toAEEqFun, g.integrable_smul_mul c⟩
  one_smul _ := ext (one_smul ℝ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); zero_smul _ := ext (zero_smul ℝ _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)
theorem FunctionKotheDualOn.coe_zero : ((0 : FunctionKotheDualOn μ eval) : Ω → ℝ) =ᵐ[μ] 0 :=
  show (⇑(0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0 from AEEqFun.coeFn_zero
theorem FunctionKotheDualOn.coe_add (g₁ g₂ : FunctionKotheDualOn μ eval) :
    (⇑(g₁ + g₂) : Ω → ℝ) =ᵐ[μ] ⇑g₁ + ⇑g₂ :=
  show (⇑(g₁.toAEEqFun + g₂.toAEEqFun) : Ω → ℝ) =ᵐ[μ] _ from AEEqFun.coeFn_add _ _
theorem FunctionKotheDualOn.coe_smul (c : ℝ) (g : FunctionKotheDualOn μ eval) :
    (⇑(c • g) : Ω → ℝ) =ᵐ[μ] c • ⇑g :=
  show (⇑(c • g.toAEEqFun) : Ω → ℝ) =ᵐ[μ] _ from AEEqFun.coeFn_smul _ _
noncomputable instance FunctionKotheDualOn.instNorm [Norm V] :
    Norm (FunctionKotheDualOn μ eval) :=
  ⟨fun g ↦ sSup { r : ℝ | ∃ f : V, ‖f‖ ≤ 1 ∧ r = ∫ ω, |g ω * eval f ω| ∂μ }⟩
theorem FunctionKotheDualOn.norm_def [Norm V] (g : FunctionKotheDualOn μ eval) :
    ‖g‖ = sSup { r : ℝ | ∃ f : V, ‖f‖ ≤ 1 ∧ r = ∫ ω, |g ω * eval f ω| ∂μ } := by rfl
private lemma ae_zero_of_forall_integral_abs_mul_eq_zero [HasFullSupportOn μ eval]
    (g : FunctionKotheDualOn μ eval) (hz : ∀ f : V, ∫ ω, |g ω * eval f ω| ∂μ = 0) : g = 0 := by
  obtain ⟨s, hs_univ, hs_f⟩ := HasFullSupportOn.exists_covering (μ := μ) (eval := eval)
  choose f hf using hs_f
  have hzero (k) : ∀ᵐ ω ∂μ, g ω * eval (f k) ω = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (g.integrable_mul (f k)).abs).mp (hz (f k))).mono fun _ hω ↦ abs_eq_zero.mp hω
  refine g.ae_ext 0 ?_; filter_upwards [ae_all_iff.mpr hzero, ae_all_iff.mpr hf,
    FunctionKotheDualOn.coe_zero (μ := μ) (eval := eval)] with ω h1 h2 h3
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hs_univ ▸ Set.mem_univ ω)
  exact ((mul_eq_zero.mp (h1 k)).resolve_right (h2 k hk)).trans (h3.trans (Pi.zero_apply ω)).symm
end BasicDual

section KotheDualNormed
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {eval : V → Ω → ℝ}
  [IsKotheFunctionSpaceOn μ V eval]
theorem FunctionKotheDualOn.bddAbove_normSet (g : FunctionKotheDualOn μ eval) :
    BddAbove { r : ℝ | ∃ f : V, ‖f‖ ≤ 1 ∧ r = ∫ ω, |g ω * eval f ω| ∂μ } := by
  by_contra hunb; rw [not_bddAbove_iff] at hunb
  choose f hf_norm hf_gt using fun n : ℕ ↦ show ∃ f : V,
      ‖f‖ ≤ 1 ∧ (4 : ℝ) ^ n < ∫ ω, |g ω * eval f ω| ∂μ from
    let ⟨_, ⟨f, hf, hr⟩, hgt⟩ := hunb ((4 : ℝ) ^ n); ⟨f, hf, hr ▸ hgt⟩
  let w : ℕ → V := fun n ↦ (1 / 2 : ℝ) ^ n • kotheFunAbsOn (μ := μ) eval (f n)
  have hw_sum : Summable w := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_kotheFunAbsOn]
      exact mul_le_of_le_one_right (by positivity) (hf_norm n)
  have hw_nn (n) : ∀ᵐ ω ∂μ, 0 ≤ eval (w n) ω := by
    filter_upwards [IsKotheFunctionSpaceOn.ae_smul (μ := μ) (eval := eval) ((1 / 2 : ℝ) ^ n)
      (kotheFunAbsOn (μ := μ) eval (f n)), kotheFunAbsOn_ae (μ := μ) eval (f n)] with _ hs ha
    rw [hs, Pi.smul_apply, smul_eq_mul, ha]; positivity
  have hbound (n : ℕ) : (2 : ℝ) ^ n < ∫ ω, |g ω * eval (∑' k, w k) ω| ∂μ := by
    have hle : ∀ᵐ ω ∂μ, (1 / 2 : ℝ) ^ n * |g ω * eval (f n) ω| ≤ |g ω * eval (∑' k, w k) ω| := by
      filter_upwards [kotheFun_ae_le_tsum_of_ae_nonneg (μ := μ) eval hw_sum hw_nn n,
        IsKotheFunctionSpaceOn.ae_smul (μ := μ) (eval := eval) ((1 / 2 : ℝ) ^ n)
          (kotheFunAbsOn (μ := μ) eval (f n)),
        kotheFunAbsOn_ae (μ := μ) eval (f n)] with ω hz hs ha
      rw [abs_mul, abs_mul, mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← ha, ← smul_eq_mul, ← Pi.smul_apply, ← hs]; exact hz.trans (le_abs_self _)
    have h1 : (2 : ℝ) ^ n < (1 / 2 : ℝ) ^ n * ∫ ω, |g ω * eval (f n) ω| ∂μ := by
      rw [show (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]
      exact mul_lt_mul_of_pos_left (hf_gt n) (by positivity)
    exact h1.trans_le ((integral_const_mul ((1 / 2 : ℝ) ^ n) _).symm ▸ integral_mono_ae
      ((g.integrable_mul (f n)).abs.const_mul _) (g.integrable_mul _).abs hle)
  obtain ⟨N, hN⟩ := exists_nat_gt (∫ ω, |g ω * eval (∑' k, w k) ω| ∂μ)
  exact (hN.trans_le (mod_cast (Nat.lt_two_pow_self (n := N)).le)).not_gt (hbound N)
private lemma funKotheDual_normSet_nonempty (g : FunctionKotheDualOn μ eval) :
    ({ r : ℝ | ∃ f : V, ‖f‖ ≤ 1 ∧ r = ∫ ω, |g ω * eval f ω| ∂μ }).Nonempty :=
  ⟨0, 0, by simp, eq_comm.mpr <| integral_eq_zero_of_ae <|
    (kotheFun_ae_zero (μ := μ) eval).mono fun _ h ↦ by simp [h]⟩
private lemma integral_abs_mul_le_norm_of_le_one (g : FunctionKotheDualOn μ eval) {f : V}
    (hf : ‖f‖ ≤ 1) : ∫ ω, |g ω * eval f ω| ∂μ ≤ ‖g‖ := le_csSup g.bddAbove_normSet ⟨f, hf, rfl⟩
private lemma funKotheDual_norm_zero : ‖(0 : FunctionKotheDualOn μ eval)‖ = 0 :=
  le_antisymm (csSup_le (funKotheDual_normSet_nonempty 0) fun _ ⟨_, _, hr⟩ ↦ hr ▸ le_of_eq
    (integral_eq_zero_of_ae ((FunctionKotheDualOn.coe_zero (μ := μ) (eval := eval)).mono
      fun _ h ↦ by simp [h]))) ((integral_abs_mul_le_norm_of_le_one 0 (f := 0) (by simp)).trans'
    (integral_nonneg fun _ ↦ abs_nonneg _))
theorem integral_abs_mul_le_norm_funKotheDual (g : FunctionKotheDualOn μ eval) (f : V) :
    ∫ ω, |g ω * eval f ω| ∂μ ≤ ‖g‖ * ‖f‖ := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp only [norm_zero, mul_zero]; rw [integral_eq_zero_of_ae]
    exact (kotheFun_ae_zero (μ := μ) eval).mono fun _ h ↦ by simp [h]
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hinv : ∫ ω, |g ω * eval (‖f‖⁻¹ • f) ω| ∂μ = ‖f‖⁻¹ * ∫ ω, |g ω * eval f ω| ∂μ := by
      rw [← integral_const_mul]; refine integral_congr_ae <|
        (IsKotheFunctionSpaceOn.ae_smul (μ := μ) (eval := eval) ‖f‖⁻¹ f).mono fun ω h ↦ ?_
      dsimp only; rw [h, Pi.smul_apply, smul_eq_mul, mul_left_comm, abs_mul,
        abs_of_pos (inv_pos.mpr hf_pos)]
    have hle := integral_abs_mul_le_norm_of_le_one g (f := ‖f‖⁻¹ • f) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne'])
    rwa [hinv, inv_mul_le_iff₀ hf_pos, mul_comm] at hle
theorem FunctionKotheDualOn.normedSpaceCore [HasFullSupportOn μ eval] :
    NormedSpace.Core ℝ (FunctionKotheDualOn μ eval) where
  norm_nonneg g := (integral_nonneg fun _ ↦ abs_nonneg _).trans
    (integral_abs_mul_le_norm_of_le_one g (f := 0) (by simp))
  norm_smul c g := by
    rcases eq_or_ne c 0 with rfl | hc; · simp [funKotheDual_norm_zero]
    rw [FunctionKotheDualOn.norm_def, FunctionKotheDualOn.norm_def, Real.norm_eq_abs]
    have h1 (f : V) : ∫ ω, |(c • g) ω * eval f ω| ∂μ = |c| * ∫ ω, |g ω * eval f ω| ∂μ :=
      (integral_const_mul |c| _).symm ▸ integral_congr_ae
        ((FunctionKotheDualOn.coe_smul c g).mono fun _ hω ↦ by
          dsimp only; rw [hω, Pi.smul_apply, smul_eq_mul, mul_assoc, abs_mul])
    exact le_antisymm (csSup_le (funKotheDual_normSet_nonempty (c • g)) fun _ ⟨f, hf, hr⟩ ↦
      hr ▸ (h1 f).symm ▸ mul_le_mul_of_nonneg_left (integral_abs_mul_le_norm_of_le_one g hf)
        (abs_nonneg c)) ((le_div_iff₀' (abs_pos.mpr hc)).mp <| csSup_le
      (funKotheDual_normSet_nonempty g) fun _ ⟨f, hf, hr⟩ ↦ by
        rw [hr, le_div_iff₀' (abs_pos.mpr hc), ← h1]
        exact integral_abs_mul_le_norm_of_le_one _ hf)
  norm_triangle g₁ g₂ := csSup_le (funKotheDual_normSet_nonempty (g₁ + g₂)) fun _ ⟨f, hf, hr⟩ ↦
    hr ▸ (integral_mono_ae ((g₁ + g₂).integrable_mul f).abs
      ((g₁.integrable_mul f).abs.add (g₂.integrable_mul f).abs)
      ((FunctionKotheDualOn.coe_add g₁ g₂).mono fun _ h ↦ by
        simp only [h, Pi.add_apply, add_mul]; exact abs_add_le _ _)).trans
      ((integral_add (g₁.integrable_mul f).abs (g₂.integrable_mul f).abs).symm ▸ add_le_add
        (integral_abs_mul_le_norm_of_le_one g₁ hf) (integral_abs_mul_le_norm_of_le_one g₂ hf))
  norm_eq_zero_iff g := ⟨fun hg ↦ ae_zero_of_forall_integral_abs_mul_eq_zero g fun f ↦
    le_antisymm ((integral_abs_mul_le_norm_funKotheDual g f).trans_eq (by rw [hg, zero_mul]))
      (integral_nonneg fun _ ↦ abs_nonneg _), fun h ↦ h ▸ funKotheDual_norm_zero⟩
noncomputable instance FunctionKotheDualOn.instNormedAddCommGroup [HasFullSupportOn μ eval] :
    NormedAddCommGroup (FunctionKotheDualOn μ eval) :=
  NormedAddCommGroup.ofCore FunctionKotheDualOn.normedSpaceCore
noncomputable instance FunctionKotheDualOn.instNormedSpace [HasFullSupportOn μ eval] :
    NormedSpace ℝ (FunctionKotheDualOn μ eval) :=
  NormedSpace.ofCore FunctionKotheDualOn.normedSpaceCore
end KotheDualNormed

instance HasFullSupportOn.of_bfs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CoeFun X (fun _ ↦ Ω → ℝ)] [IsBanachFunctionSpace Ω μ X] :
    HasFullSupportOn μ (fun x : X ↦ ⇑x) where
  exists_covering := ⟨spanningSets μ, iUnion_spanningSets μ, fun k ↦
    let ⟨e, he⟩ := IsBanachFunctionSpace.mem_indicator_of_measure_lt_top (X := X)
      (spanningSets μ k) (measurableSet_spanningSets μ k) (measure_spanningSets_lt_top μ k)
    ⟨e, he.mono fun _ hω hmem ↦ by simp [hω, hmem]⟩⟩
instance HasFullSupportOn.directSumSeq {Γ E : Type*} {Ω : Γ → Type*} {X : Γ → Type*}
    [Countable Γ] [∀ γ, MeasurableSpace (Ω γ)] {μ : ∀ γ, Measure (Ω γ)}
    [∀ γ, SigmaFinite (μ γ)] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
    [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)] [∀ γ, CompleteSpace (X γ)]
    [∀ γ, CoeFun (X γ) (fun _ ↦ Ω γ → ℝ)] [∀ γ, IsBanachFunctionSpace (Ω γ) (μ γ) (X γ)] :
    HasFullSupportOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) where
  exists_covering := by
    by_cases hne : Nonempty Γ
    · obtain ⟨dec, hdec⟩ := exists_surjective_nat (Γ × ℕ)
      refine ⟨fun k ↦ Sigma.mk (dec k).1 '' spanningSets (μ (dec k).1) (dec k).2,
        Set.eq_univ_of_forall fun ⟨γ, ω⟩ ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets (μ γ)).symm ▸ Set.mem_univ ω)
        obtain ⟨k, hk⟩ := hdec (γ, n); exact Set.mem_iUnion.mpr ⟨k, hk ▸ ⟨ω, hn, rfl⟩⟩
      · obtain ⟨e, he⟩ := IsBanachFunctionSpace.mem_indicator_of_measure_lt_top (X := X (dec k).1)
          (spanningSets (μ (dec k).1) (dec k).2) (measurableSet_spanningSets _ _)
          (measure_spanningSets_lt_top _ _)
        refine ⟨coordEmbed (dec k).1 e, (ae_disjointUnion_iff μ).mpr fun γ' ↦ ?_⟩
        by_cases h : γ' = (dec k).1
        · subst h; exact he.mono fun _ hω ⟨_, hω', hEq⟩ ↦ by
            rw [sigma_mk_injective hEq] at hω'; simp [directSumEval_apply, hω, hω']
        · exact Eventually.of_forall fun _ ⟨_, _, hEq⟩ ↦ (h (congrArg Sigma.fst hEq).symm).elim
    · have : IsEmpty Γ := not_nonempty_iff.mp hne
      exact ⟨fun _ ↦ ∅, Set.eq_univ_of_forall fun p ↦ isEmptyElim p.1,
        fun _ ↦ ⟨0, Eventually.of_forall fun _ hp ↦ False.elim hp⟩⟩
theorem funKotheDual_mem_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CoeFun X (fun _ ↦ Ω → ℝ)] [IsBanachFunctionSpace Ω μ X]
    (s : Set Ω) (hs : MeasurableSet s) (hfin : μ s < ∞) :
    ∃ g : FunctionKotheDual Ω μ X, (g : Ω → ℝ) =ᵐ[μ] s.indicator 1 := by
  obtain ⟨_, _, hC⟩ := IsBanachFunctionSpace.exists_integral_indicator_mul_le (X := X) s hs hfin
  have hm : AEStronglyMeasurable (s.indicator (1 : Ω → ℝ)) μ :=
    ((measurable_const : Measurable fun _ : Ω ↦ (1 : ℝ)).indicator hs).aestronglyMeasurable
  refine ⟨⟨AEEqFun.mk (s.indicator 1) hm, fun f ↦
    ((integrable_indicator_iff hs).mpr (hC f).1).congr ((AEEqFun.coeFn_mk (s.indicator 1)
      hm).mono fun ω hω ↦ by dsimp only; rw [hω]; by_cases h : ω ∈ s <;> simp [h])⟩,
    AEEqFun.coeFn_mk _ hm⟩
end FunctionKotheDualSection

section DirectSumDualEquiv
variable {Γ E : Type*} {Ω : Γ → Type*} {X : Γ → Type*} [Countable Γ]
  [∀ γ, MeasurableSpace (Ω γ)] {μ : ∀ γ, Measure (Ω γ)}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CoeFun E (fun _ ↦ Γ → ℝ)]
  [IsBanachSequenceSpace Γ E] [∀ γ, NormedAddCommGroup (X γ)]
  [∀ γ, NormedSpace ℝ (X γ)] [∀ γ, CoeFun (X γ) (fun _ ↦ Ω γ → ℝ)]
private def restrictToFiberDual
    (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)))
    (γ : Γ) : FunctionKotheDual (Ω γ) (μ γ) (X γ) :=
  let hm := (aestronglyMeasurable_disjointUnion_iff μ _).mp g.aestronglyMeasurable γ
  ⟨AEEqFun.mk (fun ω ↦ g ⟨γ, ω⟩) hm, fun v ↦ (((integrable_disjointUnion_iff μ _).mp
    (g.integrable_mul (coordEmbed (E := E) (X := X) γ v))).1 γ).congr <|
      (AEEqFun.coeFn_mk _ hm).mono fun _ hω ↦ by
        dsimp only at hω ⊢; rw [← hω, directSumEval_apply, coordEmbed_apply_self]⟩
private lemma restrictToFiberDual_ae
    (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))) (γ : Γ) :
    (restrictToFiberDual (μ := μ) g γ : Ω γ → ℝ) =ᵐ[μ γ] fun ω ↦ g ⟨γ, ω⟩ :=
  AEEqFun.coeFn_mk _ ((aestronglyMeasurable_disjointUnion_iff μ _).mp g.aestronglyMeasurable γ)
variable [∀ γ, SigmaFinite (μ γ)] [∀ γ, CompleteSpace (X γ)]
  [∀ γ, IsBanachFunctionSpace (Ω γ) (μ γ) (X γ)]
omit [Countable Γ] in
private lemma normProfile_dual_toFun_mul_abs
    (G : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ FunctionKotheDual (Ω γ) (μ γ) (X γ)))
    (a : E) (γ : Γ) : |normProfile G γ * a γ| = ‖G γ‖ * |a γ| := by
  rw [abs_mul, show (normProfile G).toFun γ = ‖G γ‖ from normProfile_apply G γ,
    abs_of_nonneg (norm_nonneg _)]
private lemma finite_sum_norm_restrictToFiberDual_le
    (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)))
    (a : E) (F : Finset Γ) : ∑ γ ∈ F, ‖restrictToFiberDual (μ := μ) g γ‖ * |a γ| ≤ ‖g‖ * ‖a‖ := by
  classical
  let r := restrictToFiberDual (μ := μ) g; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let S : ℝ := ∑ γ ∈ F, |a γ|; let η : ℝ := δ / (S + 1)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hη : 0 < η := div_pos hδ (by linarith)
  choose v hv_norm hv_int using fun γ : Γ ↦ show ∃ v : X γ, ‖v‖ ≤ 1 ∧
    ‖r γ‖ - η ≤ ∫ ω, |r γ ω * v ω| ∂(μ γ) from
      let ⟨_, ⟨v, hv, hrfl⟩, hr⟩ := exists_lt_of_lt_csSup (funKotheDual_normSet_nonempty (r γ))
        (by rw [← FunctionKotheDualOn.norm_def]; exact sub_lt_self _ hη); ⟨v, hv, hrfl ▸ hr.le⟩
  let f_fun : ∀ γ, X γ := fun γ ↦ if γ ∈ F then |a γ| • v γ else 0
  obtain ⟨np, hnp_eq, hnp_norm⟩ := IsBanachSequenceSpace.solid (seqAbs Γ E a)
    (fun γ ↦ ‖f_fun γ‖) fun γ ↦ by
      dsimp only [f_fun]; split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _), seqAbs_apply, abs_abs,
          abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (abs_nonneg _) (hv_norm γ)
      · simp
  let f : DirectSumSeq Γ E X := ⟨f_fun, np, hnp_eq⟩
  have hf_norm : ‖f‖ ≤ ‖a‖ := (DirectSumSeq.norm_def f).trans_le <|
    (IsBanachSequenceSpace.ext (Γ := Γ) (normProfile f) np fun γ ↦
      (normProfile_apply f γ).trans (hnp_eq γ).symm) ▸ hnp_norm.trans_eq (norm_seqAbs a)
  have hsumm : Summable fun γ ↦ ∫ ω, |r γ ω * f γ ω| ∂(μ γ) :=
    ((integrable_disjointUnion_iff μ _).mp (g.integrable_mul f).abs).2.congr fun γ ↦
      integral_congr_ae ((restrictToFiberDual_ae g γ).mono fun _ hω ↦ by
        dsimp only [r]; simp only [Real.norm_eq_abs, abs_abs, directSumEval_apply]; rw [hω])
  have hF_eq : ∑ γ ∈ F, |a γ| * ∫ ω, |r γ ω * v γ ω| ∂(μ γ) =
      ∑ γ ∈ F, ∫ ω, |r γ ω * f γ ω| ∂(μ γ) := Finset.sum_congr rfl fun γ hγ ↦ by
    rw [← integral_const_mul]; refine integral_congr_ae <|
      (IsKotheFunctionSpace.coe_smul |a γ| (v γ)).mono fun ω hω ↦ ?_
    change |a γ| * |r γ ω * v γ ω| = |r γ ω * f_fun γ ω|
    dsimp only [f_fun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hγ h, hω, Pi.smul_apply,
      smul_eq_mul, ← abs_of_nonneg (abs_nonneg (a γ)), ← abs_mul, abs_of_nonneg (abs_nonneg _)]
    congr 1; ring
  have htsum : ∑' γ, ∫ ω, |r γ ω * f γ ω| ∂(μ γ) =
      ∫ q, |g q * directSumEval f q| ∂disjointUnionMeasure μ :=
    (tsum_congr fun γ ↦ integral_congr_ae ((restrictToFiberDual_ae g γ).mono fun _ hω ↦ by
      dsimp only [directSumEval]; rw [hω])).trans (integral_disjointUnion μ
        (g.integrable_mul f).abs).symm
  refine (Finset.sum_le_sum fun γ _ ↦ show ‖r γ‖ * |a γ| ≤
    |a γ| * ∫ ω, |r γ ω * v γ ω| ∂(μ γ) + η * |a γ| by
      linarith [mul_le_mul_of_nonneg_right (hv_int γ) (abs_nonneg (a γ)),
        mul_comm (|a γ|) (∫ ω, |r γ ω * v γ ω| ∂(μ γ))]).trans ?_
  rw [Finset.sum_add_distrib, hF_eq, ← Finset.mul_sum]
  exact add_le_add ((hsumm.sum_le_tsum F fun _ _ ↦ integral_nonneg fun _ ↦
    abs_nonneg _).trans (htsum.trans_le <| (integral_abs_mul_le_norm_funKotheDual g f).trans
      (mul_le_mul_of_nonneg_left hf_norm (norm_nonneg g))))
    ((show η * S = δ * (S / (S + 1)) by dsimp only [η]; ring) ▸
      mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).mpr (by linarith)))
private def directSumDualToSeq
    (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))) :
    DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ FunctionKotheDual (Ω γ) (μ γ) (X γ)) :=
  ⟨restrictToFiberDual g, ⟨fun γ ↦ ‖restrictToFiberDual (μ := μ) g γ‖, fun a ↦
    summable_of_sum_le (fun _ ↦ abs_nonneg _) fun F ↦ by
      simpa only [abs_mul, abs_norm] using finite_sum_norm_restrictToFiberDual_le g a F⟩,
    fun _ ↦ rfl⟩
private def directSumDualOfSeq
    (G : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ FunctionKotheDual (Ω γ) (μ γ) (X γ))) :
    FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) :=
  let gf : (Σ γ, Ω γ) → ℝ := fun q ↦ G q.1 q.2
  have hm := (aestronglyMeasurable_disjointUnion_iff μ gf).mpr fun γ ↦ (G γ).aestronglyMeasurable
  ⟨AEEqFun.mk gf hm, fun f ↦ (integrable_disjointUnion_iff μ _).mpr ⟨fun γ ↦
    ((G γ).integrable_mul (f γ)).congr (((ae_disjointUnion_iff μ).mp (AEEqFun.coeFn_mk gf hm)
      γ).mono fun _ hω ↦ by simp [gf, hω]),
      ((normProfile G).summable_abs_mul (normProfile f)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun γ ↦ by
          have heq : ∫ ω, ‖AEEqFun.mk gf hm ⟨γ, ω⟩ * directSumEval f ⟨γ, ω⟩‖ ∂(μ γ) =
              ∫ ω, |G γ ω * f γ ω| ∂(μ γ) :=
            integral_congr_ae (((ae_disjointUnion_iff μ).mp (AEEqFun.coeFn_mk gf hm) γ).mono
              fun _ hω ↦ by dsimp only; rw [hω, Real.norm_eq_abs]; rfl)
          rw [heq]; refine (integral_abs_mul_le_norm_funKotheDual (G γ) (f γ)).trans_eq ?_
          rw [normProfile_dual_toFun_mul_abs G (normProfile f) γ, normProfile_apply f γ,
            abs_of_nonneg (norm_nonneg _)]⟩⟩
private lemma directSumDualOfSeq_apply_ae
    (G : DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ FunctionKotheDual (Ω γ) (μ γ) (X γ))) (γ : Γ) :
    (fun ω ↦ (directSumDualOfSeq (μ := μ) G : (Σ γ', Ω γ') → ℝ) ⟨γ, ω⟩) =ᵐ[μ γ] fun ω ↦ G γ ω :=
  (ae_disjointUnion_iff μ).mp (AEEqFun.coeFn_mk (fun q : Σ γ, Ω γ ↦ G q.1 q.2) _) γ

/-- Canonical linear isometric equivalence `(⨁ X_γ)_E^× ≃ₗᵢ (⨁ X_γ^×)_{E^×}` (`main.tex` §4.c). -/
def directSumKotheDualEquiv :
    FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X)) ≃ₗᵢ[ℝ]
      DirectSumSeq Γ (KotheDual Γ E) (fun γ ↦ FunctionKotheDual (Ω γ) (μ γ) (X γ)) where
  toFun := directSumDualToSeq; invFun := directSumDualOfSeq
  map_add' g₁ g₂ := DirectSumSeq.ext (funext fun γ ↦ FunctionKotheDualOn.ae_ext _ _ <| by
    filter_upwards [restrictToFiberDual_ae (g₁ + g₂) γ,
      (ae_disjointUnion_iff μ).mp (FunctionKotheDualOn.coe_add g₁ g₂) γ,
      restrictToFiberDual_ae g₁ γ, restrictToFiberDual_ae g₂ γ,
      FunctionKotheDualOn.coe_add (restrictToFiberDual g₁ γ)
        (restrictToFiberDual g₂ γ)] with ω h1 h2 h3 h4 h5
    exact h1.trans (h2.trans (by rw [Pi.add_apply, ← h3, ← h4, ← Pi.add_apply, ← h5]; rfl)))
  map_smul' c g := DirectSumSeq.ext (funext fun γ ↦ FunctionKotheDualOn.ae_ext _ _ <| by
    filter_upwards [restrictToFiberDual_ae (c • g) γ,
      (ae_disjointUnion_iff μ).mp (FunctionKotheDualOn.coe_smul c g) γ,
      restrictToFiberDual_ae g γ,
      FunctionKotheDualOn.coe_smul c (restrictToFiberDual g γ)] with ω h1 h2 h3 h4
    exact h1.trans (h2.trans (by
      change _ = ⇑(c • restrictToFiberDual g γ) ω; rw [Pi.smul_apply, smul_eq_mul, ← h3]
      exact h4.symm)))
  left_inv g := FunctionKotheDualOn.ae_ext _ _ <| (ae_disjointUnion_iff μ).mpr fun γ ↦
    (directSumDualOfSeq_apply_ae (directSumDualToSeq g) γ).trans (restrictToFiberDual_ae g γ)
  right_inv G := DirectSumSeq.ext (funext fun γ ↦ FunctionKotheDualOn.ae_ext _ _ <|
    (restrictToFiberDual_ae (directSumDualOfSeq G) γ).trans (directSumDualOfSeq_apply_ae G γ))
  norm_map' g := le_antisymm (by
    rw [DirectSumSeq.norm_def, KotheDual.norm_def]
    refine csSup_le ⟨0, 0, by simp, by simp [coe_zero (Γ := Γ) (E := E)]⟩ fun _ ⟨a, ha, hr⟩ ↦
      hr ▸ (Summable.tsum_le_of_sum_le ((normProfile (directSumDualToSeq g)).summable_abs_mul a)
        fun F ↦ (Finset.sum_congr rfl fun γ _ ↦
          normProfile_dual_toFun_mul_abs (directSumDualToSeq g) a γ).trans_le
            (finite_sum_norm_restrictToFiberDual_le g a F)).trans
          (mul_le_of_le_one_right (norm_nonneg g) ha)) (by
    rw [FunctionKotheDualOn.norm_def]
    refine csSup_le (funKotheDual_normSet_nonempty g) fun _ ⟨f, hf, hr⟩ ↦ ?_
    have hle_t (γ) : ∫ ω, |restrictToFiberDual (μ := μ) g γ ω * f γ ω| ∂(μ γ) ≤
        |normProfile (directSumDualToSeq g) γ * normProfile f γ| := by
      rw [normProfile_dual_toFun_mul_abs _ _ γ, normProfile_apply f γ,
        abs_of_nonneg (norm_nonneg _)]
      exact integral_abs_mul_le_norm_funKotheDual _ (f γ)
    have hsumm : Summable fun γ ↦ ∫ ω, |restrictToFiberDual (μ := μ) g γ ω * f γ ω| ∂(μ γ) :=
      ((normProfile (directSumDualToSeq g)).summable_abs_mul (normProfile f)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hle_t
    have hint_eq : ∫ q, |g q * directSumEval f q| ∂disjointUnionMeasure μ =
        ∑' γ, ∫ ω, |restrictToFiberDual (μ := μ) g γ ω * f γ ω| ∂(μ γ) :=
      (integral_disjointUnion μ (g.integrable_mul f).abs).trans <| tsum_congr fun γ ↦
        integral_congr_ae ((restrictToFiberDual_ae g γ).mono fun _ hω ↦ by
          change |g ⟨γ, _⟩ * f γ _| = |restrictToFiberDual (μ := μ) g γ _ * f γ _|; rw [hω])
    rw [hr, hint_eq]; exact ((hsumm.tsum_le_tsum hle_t ((normProfile
      (directSumDualToSeq g)).summable_abs_mul (normProfile f))).trans
        (tsum_abs_mul_le_norm_kotheDual _ _)).trans (by
          rw [norm_normProfile, norm_normProfile]
          exact mul_le_of_le_one_right (norm_nonneg _) hf))
theorem directSumKotheDualEquiv_apply_ae (g : FunctionKotheDualOn (disjointUnionMeasure μ)
    (directSumEval (E := E) (X := X))) (γ : Γ) :
    (directSumKotheDualEquiv g γ : Ω γ → ℝ) =ᵐ[μ γ] fun ω ↦ g ⟨γ, ω⟩ :=
  restrictToFiberDual_ae g γ
theorem directSumKotheDualEquiv_symm_apply_ae (G : DirectSumSeq Γ (KotheDual Γ E)
    (fun γ ↦ FunctionKotheDual (Ω γ) (μ γ) (X γ))) (γ : Γ) :
    (fun ω ↦ ((directSumKotheDualEquiv (μ := μ) (E := E) (X := X)).symm G :
      (Σ γ', Ω γ') → ℝ) ⟨γ, ω⟩) =ᵐ[μ γ] fun ω ↦ G γ ω :=
  directSumDualOfSeq_apply_ae G γ
theorem integral_directSumEval_mul_eq_tsum (x : DirectSumSeq Γ E X)
    (g : FunctionKotheDualOn (disjointUnionMeasure μ) (directSumEval (E := E) (X := X))) :
    ∫ q, directSumEval x q * g q ∂disjointUnionMeasure μ =
      ∑' γ, ∫ ω, x γ ω * (directSumKotheDualEquiv g γ) ω ∂(μ γ) :=
  (integral_disjointUnion μ (g.integrable_eval_mul x)).trans <| tsum_congr fun γ ↦
    integral_congr_ae ((directSumKotheDualEquiv_apply_ae g γ).mono
      fun _ hω ↦ by dsimp only [directSumEval]; rw [hω])
end DirectSumDualEquiv
end Papers.arxiv_2411_09430
