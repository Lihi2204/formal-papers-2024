module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritika Singhal, N. Shravan Kumar,
   "Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform",
   arXiv:2410.09462, https://arxiv.org/abs/2410.09462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.ArensRegularity
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2410_09462.ApproxIdentity
public import TauCeti.MeasureTheory.Function.Lp.Duality

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Characterization of $L^1$-$L^p$ Weyl Multipliers (Section 4)

Formalizes Section 4 of Singhal and Shravan Kumar, *Characterization of vector-valued
$L^1$-$L^p$ multipliers for Weyl transform* (`arXiv:2410.09462`):

* `IsNormingSet`, `lpDualPairing`, `prop_4_1_dual`, `lpDualPairing_eq_zero_iff`,
  `lpToDualOfDualLp`: **Proposition 4.1** (`dual`).
* `dualTwistedShift`, `dualLeftActionLp`, `dualTwistedShiftLp`, `oplusOp`, `norm_oplusOp_le`,
  `oplusOpBilin`, `coeFn_oplusOp`, `lpDualPairing_twistedConvLpRight`: **Lemma 4.2** and
  $\langle \nu \times f, h \rangle = \langle \nu, f \oplus h \rangle$.
* `divideontimesOp`, `remark_4_4_reason`: **Definition 4.3** and **Remark 4.4** (`reason`).
* `prop_4_5_weylMultiplier_iff`: **Proposition 4.5** (`prop`).
* `theorem_4_6_main`, `theorem_4_6_nonvacuous_witness`: **Theorem 4.6** (`main`, Main Theorem 2)
  and a non-degenerate non-vacuity witness on $G = \mathbb{T}$, $A = \mathbb{C}^2$, $p = 2$.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise QuantumHarmonic

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Proposition 4.1 (`dual`) — Isometric Norming Embedding of $L^{p'}(A^*)$ -/

section DualPairing

/-- A subset $Y \subseteq E^*$ of the topological dual of a complex normed space $E$ is *norming*
for $E$ if $\sup_{\varphi \in Y \setminus \{0\}} \frac{\|\varphi(x)\|}{\|\varphi\|} = \|x\|$
for every $x \in E$ (Section 4 of `arXiv:2410.09462`). -/
def IsNormingSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Set (StrongDual ℂ E)) : Prop :=
  ∀ x : E, (⨆ φ : {φ : StrongDual ℂ E // φ ∈ Y ∧ φ ≠ 0}, ‖φ.1 x‖ / ‖φ.1‖) = ‖x‖

/-- Definitional unfolding of `IsNormingSet`. -/
lemma isNormingSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Set (StrongDual ℂ E)) :
    IsNormingSet Y =
      (∀ x : E, (⨆ φ : {φ : StrongDual ℂ E // φ ∈ Y ∧ φ ≠ 0}, ‖φ.1 x‖ / ‖φ.1‖) = ‖x‖) := by rfl

/-- Characterization of `IsNormingSet`. -/
@[simp]
theorem isNormingSet_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Set (StrongDual ℂ E)) :
    IsNormingSet Y ↔
      ∀ x : E, (⨆ φ : {φ : StrongDual ℂ E // φ ∈ Y ∧ φ ≠ 0}, ‖φ.1 x‖ / ‖φ.1‖) = ‖x‖ := by rfl

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma integrable_dualPairing_coeFn (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (g : Lp (StrongDual ℂ E) q (phaseMeasure μG)) (f : Lp E p (phaseMeasure μG)) :
    Integrable (fun z ↦ (g z) (f z)) (phaseMeasure μG) :=
  have := hpq.symm
  (((Lp.memLp g).norm).integrable_mul ((Lp.memLp f).norm)).mono'
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := ℂ)).continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable g).prodMk (Lp.aestronglyMeasurable f)))
    (.of_forall fun z ↦ ContinuousLinearMap.le_opNorm (g z) (f z))

private lemma norm_integral_dualPairing_le (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (g : Lp (StrongDual ℂ E) q (phaseMeasure μG)) (f : Lp E p (phaseMeasure μG)) :
    ‖∫ z, (g z) (f z) ∂phaseMeasure μG‖ ≤ ‖g‖ * ‖f‖ := by
  have := hpq.symm
  have h1 : ‖∫ z, (g z) (f z) ∂phaseMeasure μG‖ ≤ ∫ z, ‖g z‖ * ‖f z‖ ∂phaseMeasure μG :=
    (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (((Lp.memLp g).norm).integrable_mul ((Lp.memLp f).norm))
      (.of_forall fun z ↦ ContinuousLinearMap.le_opNorm (g z) (f z)))
  have h2 : ‖∫ z, ‖g z‖ * ‖f z‖ ∂phaseMeasure μG‖ₑ ≤
      eLpNorm (⇑g) q (phaseMeasure μG) * eLpNorm (⇑f) p (phaseMeasure μG) := by
    simpa only [eLpNorm_norm (⇑g) (Lp.aestronglyMeasurable g),
      eLpNorm_norm (⇑f) (Lp.aestronglyMeasurable f)]
      using TauCeti.enorm_integral_mul_le (p := q) (q := p)
        (u := fun z ↦ ‖g z‖) (v := fun z ↦ ‖f z‖) (μ := phaseMeasure μG)
  have hnn : 0 ≤ ∫ z, ‖g z‖ * ‖f z‖ ∂phaseMeasure μG :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hne : eLpNorm (⇑g) q (phaseMeasure μG) * eLpNorm (⇑f) p (phaseMeasure μG) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.memLp g).eLpNorm_lt_top.ne (Lp.memLp f).eLpNorm_lt_top.ne
  calc ‖∫ z, (g z) (f z) ∂phaseMeasure μG‖
      ≤ (ENNReal.ofReal (∫ z, ‖g z‖ * ‖f z‖ ∂phaseMeasure μG)).toReal := by
        rwa [ENNReal.toReal_ofReal hnn]
    _ ≤ (eLpNorm (⇑g) q (phaseMeasure μG) * eLpNorm (⇑f) p (phaseMeasure μG)).toReal :=
        ENNReal.toReal_mono hne (by simpa [Real.eNorm_eq_ofReal hnn] using h2)
    _ = ‖g‖ * ‖f‖ := by rw [ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def]

private def lpDualPairingCLM (μG : Measure G) [μG.IsHaarMeasure]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    (g : Lp (StrongDual ℂ E) q (phaseMeasure μG)) :
    StrongDual ℂ (Lp E p (phaseMeasure μG)) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ∫ z, (g z) (f z) ∂phaseMeasure μG
       map_add' := fun f₁ f₂ ↦ by
         rw [← integral_add (integrable_dualPairing_coeFn μG hpq g f₁)
           (integrable_dualPairing_coeFn μG hpq g f₂)]
         exact integral_congr_ae <| by
           filter_upwards [Lp.coeFn_add f₁ f₂] with z hz; rw [hz, Pi.add_apply, map_add]
       map_smul' := fun c f ↦ by
         rw [RingHom.id_apply, ← integral_smul]
         exact integral_congr_ae <| by
           filter_upwards [Lp.coeFn_smul c f] with z hz; rw [hz, Pi.smul_apply, map_smul] } :
      Lp E p (phaseMeasure μG) →ₗ[ℂ] ℂ)
    ‖g‖ (norm_integral_dualPairing_le μG hpq g)

private lemma exists_unit_re_ge (ψ : StrongDual ℂ E) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ a : E, ‖a‖ ≤ 1 ∧ (1 - δ) * ‖ψ‖ ≤ (ψ a).re := by
  by_cases hψ : ψ = 0
  · subst hψ; exact ⟨0, by simp, by simp⟩
  · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    have ⟨b, hb⟩ : ∃ b : E, (1 - δ) * ‖ψ‖ * ‖b‖ < ‖ψ b‖ := by
      by_contra h; push Not at h
      linarith [ContinuousLinearMap.opNorm_le_bound ψ (by nlinarith) h, mul_pos hδ hpos]
    have hbn : 0 < ‖b‖ := norm_pos_iff.mpr fun hb0 ↦ by subst hb0; simp at hb
    let b₁ : E := ((‖b‖⁻¹ : ℝ) : ℂ) • b
    have hb₁ : ‖b₁‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hbn.le),
        inv_mul_cancel₀ hbn.ne']
    have hψb₁ : (1 - δ) * ‖ψ‖ < ‖ψ b₁‖ := by
      rw [show ‖ψ b₁‖ = ‖b‖⁻¹ * ‖ψ b‖ by
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hbn.le)],
        lt_inv_mul_iff₀ hbn, mul_comm ‖b‖]; exact hb
    have hψb₁_pos : 0 < ‖ψ b₁‖ := (mul_pos (by linarith) hpos).trans hψb₁
    let c : ℂ := starRingEnd ℂ (ψ b₁) / (‖ψ b₁‖ : ℂ)
    refine ⟨c • b₁, ?_, ?_⟩
    · rw [norm_smul, hb₁, mul_one, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hψb₁_pos.le, div_self hψb₁_pos.ne']
    · have hval : ψ (c • b₁) = (‖ψ b₁‖ : ℂ) := by
        rw [map_smul, smul_eq_mul, div_mul_eq_mul_div,
          show starRingEnd ℂ (ψ b₁) * ψ b₁ = ((‖ψ b₁‖ : ℂ) ^ 2) by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow],
          sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hψb₁_pos.ne')]
      rw [hval, Complex.ofReal_re]; exact hψb₁.le

private lemma norm_le_opNorm_lpDualPairingCLM (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    (g : Lp (StrongDual ℂ E) q (phaseMeasure μG)) :
    ‖g‖ ≤ ‖lpDualPairingCLM μG p q hpq g‖ := by
  classical
  have := hpq.symm; set φ := lpDualPairingCLM μG p q hpq g
  set g₀ := (Lp.aestronglyMeasurable g).mk (⇑g)
  have hg₀_sm := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hg_ae := (Lp.aestronglyMeasurable g).ae_eq_mk
  obtain ⟨ψ, hψ_dense⟩ : ∃ ψ : ℕ → StrongDual ℂ E, Set.range g₀ ⊆ closure (Set.range ψ) := by
    obtain ⟨S, _, hS_count, hS_dense⟩ := hg₀_sm.isSeparable_range.exists_countable_dense_subset
    have hS_ne : S.Nonempty := by
      by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0; rw [h0, closure_empty] at hS_dense
      exact (Set.range_nonempty g₀).ne_empty (Set.subset_empty_iff.mp hS_dense)
    obtain ⟨ψ, hψ⟩ := hS_count.exists_eq_range hS_ne; exact ⟨ψ, hψ ▸ hS_dense⟩
  have hkey : ∀ (s : SimpleFunc (G × PontryaginDual G) ℝ), MemLp s p (phaseMeasure μG) →
      ‖∫ z, ‖g z‖ * s z ∂phaseMeasure μG‖ₑ ≤ ‖φ‖ₑ * eLpNorm s p (phaseMeasure μG) := by
    intro s hs
    have hstep : ∀ δ : ℝ, 0 < δ → δ < 1 / 3 →
        (1 - 3 * δ) * ∫ z, ‖g z‖ * |s z| ∂phaseMeasure μG ≤
          ‖φ‖ * (eLpNorm s p (phaseMeasure μG)).toReal := by
      intro δ hδ hδ3
      choose a ha_norm ha_re using fun n ↦ exists_unit_re_ge (ψ n) hδ (by linarith)
      let Eset : ℕ → Set (G × PontryaginDual G) :=
        fun n ↦ {z | 0 < ‖g₀ z‖ ∧ ‖g₀ z - ψ n‖ < δ * ‖g₀ z‖}
      have hD_meas : ∀ n, MeasurableSet (disjointed Eset n) :=
        MeasurableSet.disjointed fun n ↦
          (measurableSet_lt measurable_const hg₀_sm.norm.measurable).inter
            (measurableSet_lt (hg₀_sm.sub stronglyMeasurable_const).norm.measurable
              (measurable_const.mul hg₀_sm.norm.measurable))
      let D := disjointed Eset
      have hD_union : ⋃ n, D n = {z | g₀ z ≠ 0} := by
        rw [iUnion_disjointed]; ext z; simp only [mem_iUnion, mem_ofPred_eq, Eset, norm_pos_iff]
        refine ⟨fun ⟨_, hnz, _⟩ ↦ hnz, fun hnz ↦ ?_⟩
        obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hψ_dense ⟨z, rfl⟩)
          (δ * ‖g₀ z‖) (mul_pos hδ (norm_pos_iff.mpr hnz))
        exact ⟨n, hnz, by simpa [dist_eq_norm] using hn⟩
      let u : G × PontryaginDual G → E :=
        fun z ↦ if h : ∃ n, z ∈ D n then a (Classical.choose h) else 0
      have hu_sm : StronglyMeasurable u := by
        refine stronglyMeasurable_of_tendsto atTop
          (f := fun N z ↦ ∑ n ∈ Finset.range N, (D n).indicator (fun _ ↦ a n) z)
          (fun N ↦ Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦
            stronglyMeasurable_const.indicator (hD_meas n)) (tendsto_pi_nhds.mpr fun z ↦ ?_)
        by_cases hz : ∃ n, z ∈ D n
        · set n₀ := Classical.choose hz; have hn₀ := Classical.choose_spec hz
          refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN ↦ ?_
          simp only [u, hz, ↓reduceDIte]
          rw [Finset.sum_eq_single n₀
            (fun n _ hne ↦ Set.indicator_of_notMem
              (fun hn ↦ Set.disjoint_left.mp (disjoint_disjointed Eset hne) hn hn₀) _)
            (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hN)) hnot),
            Set.indicator_of_mem hn₀]
        · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
          simp only [u, hz, ↓reduceDIte]
          exact Finset.sum_eq_zero fun n _ ↦ Set.indicator_of_notMem (fun hn ↦ hz ⟨n, hn⟩) _
      have hu_re : ∀ z, (1 - 3 * δ) * ‖g₀ z‖ ≤ ((g₀ z) (u z)).re := fun z ↦ by
        by_cases hgz : g₀ z = 0
        · simp [hgz]
        · have hz : ∃ n, z ∈ D n := Set.mem_iUnion.mp (by rw [hD_union]; exact hgz)
          set n₀ := Classical.choose hz
          have hn₀ : z ∈ Eset n₀ := disjointed_subset Eset n₀ (Classical.choose_spec hz)
          simp only [u, hz, ↓reduceDIte]
          have hψ_ge : (1 - δ) * ‖g₀ z‖ ≤ ‖ψ n₀‖ := by
            linarith [norm_sub_norm_le (g₀ z) (ψ n₀), hn₀.2]
          have herr : ‖(g₀ z - ψ n₀) (a n₀)‖ ≤ δ * ‖g₀ z‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans <|
              (mul_le_mul hn₀.2.le (ha_norm n₀) (norm_nonneg _)
                (by positivity)).trans_eq (mul_one _)
          have hre_diff : -((g₀ z - ψ n₀) (a n₀)).re ≤ δ * ‖g₀ z‖ := by
            linarith [(abs_le.mp (Complex.abs_re_le_norm ((g₀ z - ψ n₀) (a n₀)))).1]
          have hsplit : ((g₀ z) (a n₀)).re = ((ψ n₀) (a n₀)).re + ((g₀ z - ψ n₀) (a n₀)).re := by
            rw [← Complex.add_re]; congr 1; simp
          have hsq : (1 - 3 * δ) * ‖g₀ z‖ ≤ ((1 - δ) * (1 - δ) - δ) * ‖g₀ z‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
          linarith [ha_re n₀, mul_le_mul_of_nonneg_left hψ_ge (by linarith : 0 ≤ 1 - δ)]
      let v : G × PontryaginDual G → E := fun z ↦ ((|s z| : ℝ) : ℂ) • u z
      have hv_norm : ∀ z, ‖v z‖ ≤ ‖s z‖ := fun z ↦ by
        dsimp only [v]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _), Real.norm_eq_abs]
        have hu1 : ‖u z‖ ≤ 1 := by dsimp only [u]; split_ifs; exacts [ha_norm _, by simp]
        exact (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)).trans_eq (mul_one _)
      have hv_mem : MemLp v p (phaseMeasure μG) :=
        hs.norm.mono' ((Complex.continuous_ofReal.comp_stronglyMeasurable
          (continuous_abs.comp_stronglyMeasurable s.stronglyMeasurable)).smul
            hu_sm).aestronglyMeasurable (.of_forall hv_norm)
      set vLp := hv_mem.toLp v
      have hvLp_norm : ‖vLp‖ ≤ (eLpNorm s p (phaseMeasure μG)).toReal := by
        rw [Lp.norm_def]
        exact ENNReal.toReal_mono hs.eLpNorm_lt_top.ne
          ((eLpNorm_congr_ae hv_mem.coeFn_toLp).trans_le
            (eLpNorm_mono hv_mem.aestronglyMeasurable hv_norm))
      have hint_gv := integrable_dualPairing_coeFn μG hpq g vLp
      have hint_gs : Integrable (fun z ↦ ‖g z‖ * |s z|) (phaseMeasure μG) :=
        (((Lp.memLp g).norm).integrable_mul hs.norm).congr
          (.of_forall fun z ↦ by simp [Real.norm_eq_abs])
      have hmono : (1 - 3 * δ) * ∫ z, ‖g z‖ * |s z| ∂phaseMeasure μG ≤
          ∫ z, ((g z) (vLp z)).re ∂phaseMeasure μG := by
        rw [← integral_const_mul]
        refine integral_mono_ae (hint_gs.const_mul _) (Complex.reCLM.integrable_comp hint_gv) ?_
        filter_upwards [hg_ae, hv_mem.coeFn_toLp] with z hz1 hz2
        rw [hz1, hz2]; dsimp only [v]
        rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        linarith [mul_le_mul_of_nonneg_left (hu_re z) (abs_nonneg (s z))]
      calc (1 - 3 * δ) * ∫ z, ‖g z‖ * |s z| ∂phaseMeasure μG
          ≤ (∫ z, (g z) (vLp z) ∂phaseMeasure μG).re := by
            simpa [Complex.reCLM_apply] using
              hmono.trans_eq (Complex.reCLM.integral_comp_comm hint_gv)
        _ ≤ ‖φ vLp‖ := Complex.re_le_norm _
        _ ≤ ‖φ‖ * ‖vLp‖ := ContinuousLinearMap.le_opNorm φ vLp
        _ ≤ ‖φ‖ * (eLpNorm s p (phaseMeasure μG)).toReal :=
            mul_le_mul_of_nonneg_left hvLp_norm (norm_nonneg _)
    have hreal : ∫ z, ‖g z‖ * |s z| ∂phaseMeasure μG ≤
        ‖φ‖ * (eLpNorm s p (phaseMeasure μG)).toReal := by
      by_contra hlt; push Not at hlt
      set I := ∫ z, ‖g z‖ * |s z| ∂phaseMeasure μG
      set R := ‖φ‖ * (eLpNorm s p (phaseMeasure μG)).toReal
      have hI_pos : 0 < I := lt_of_le_of_lt (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) hlt
      set δ := min (1 / 6) ((I - R) / (6 * I))
      have h3δ : 3 * δ * I ≤ (I - R) / 2 :=
        calc 3 * δ * I ≤ 3 * ((I - R) / (6 * I)) * I := by gcongr; exact min_le_right _ _
          _ = (I - R) / 2 := by field_simp [hI_pos.ne']; ring
      linarith [hstep δ (lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity)))
        (lt_of_le_of_lt (min_le_left _ _) (by norm_num))]
    have habs : ‖∫ z, ‖g z‖ * s z ∂phaseMeasure μG‖ ≤
        ‖φ‖ * (eLpNorm s p (phaseMeasure μG)).toReal :=
      (norm_integral_le_integral_norm _).trans <| by
        simpa only [norm_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] using hreal
    rw [← ofReal_norm, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal habs).trans_eq <| by
      rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal hs.eLpNorm_lt_top.ne]
  have heLp : eLpNorm (⇑g) q (phaseMeasure μG) ≤ ‖φ‖ₑ := by
    rw [← eLpNorm_norm (⇑g) (Lp.aestronglyMeasurable g)]
    exact ((Lp.memLp g).norm).eLpNorm_le_of_forall_enorm_integral_mul_le hkey
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono (by simp) heLp).trans_eq
    (by rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)])

/-- Canonical linear isometry $g \mapsto \phi_g$ from $L^q(G \times \widehat{G}; E^*)$ into
$(L^p(G \times \widehat{G}; E))^*$ given by
$\langle f, \phi_g \rangle = \int_{G \times \widehat{G}} \langle f(z), g(z) \rangle\,dz$
for conjugate exponents $p, q$ (`Proposition 4.1` of `arXiv:2410.09462`). -/
def lpDualPairing (μG : Measure G) [μG.IsHaarMeasure]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) :
    Lp (StrongDual ℂ E) q (phaseMeasure μG) →ₗᵢ[ℂ] StrongDual ℂ (Lp E p (phaseMeasure μG)) where
  toFun := lpDualPairingCLM μG p q hpq
  map_add' g₁ g₂ := by
    ext f
    change ∫ z, ((g₁ + g₂ : Lp (StrongDual ℂ E) q (phaseMeasure μG)) z) (f z) ∂phaseMeasure μG =
      (∫ z, (g₁ z) (f z) ∂phaseMeasure μG) + ∫ z, (g₂ z) (f z) ∂phaseMeasure μG
    rw [← integral_add (integrable_dualPairing_coeFn μG hpq g₁ f)
      (integrable_dualPairing_coeFn μG hpq g₂ f)]
    exact integral_congr_ae <| by
      filter_upwards [Lp.coeFn_add g₁ g₂] with z hz; rw [hz, Pi.add_apply]; rfl
  map_smul' c g := by
    ext f
    change ∫ z, ((c • g : Lp (StrongDual ℂ E) q (phaseMeasure μG)) z) (f z) ∂phaseMeasure μG =
      c • ∫ z, (g z) (f z) ∂phaseMeasure μG
    rw [← integral_smul]
    exact integral_congr_ae <| by
      filter_upwards [Lp.coeFn_smul c g] with z hz; rw [hz, Pi.smul_apply]; rfl
  norm_map' g := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) (norm_integral_dualPairing_le μG hpq g))
    (norm_le_opNorm_lpDualPairingCLM μG hpq g)

/-- Evaluation formula for `lpDualPairing`. -/
theorem lpDualPairing_apply (μG : Measure G) [μG.IsHaarMeasure]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (g : Lp (StrongDual ℂ E) q (phaseMeasure μG)) (f : Lp E p (phaseMeasure μG)) :
    lpDualPairing μG p q hpq g f = ∫ z, (g z) (f z) ∂phaseMeasure μG := by rfl

private lemma exists_dual_simpleFunc_attaining (μG : Measure G) [μG.IsHaarMeasure]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp : p ≠ ∞)
    (sf : Lp.simpleFunc E p (phaseMeasure μG)) (hsf : (sf : Lp E p (phaseMeasure μG)) ≠ 0) :
    ∃ g : Lp (StrongDual ℂ E) q (phaseMeasure μG),
      g ≠ 0 ∧ ‖lpDualPairing μG p q hpq g (sf : Lp E p (phaseMeasure μG))‖ / ‖g‖ =
        ‖(sf : Lp E p (phaseMeasure μG))‖ := by
  set f : Lp E p (phaseMeasure μG) := (sf : Lp E p (phaseMeasure μG))
  set s := Lp.simpleFunc.toSimpleFunc sf
  have hs_ae : (⇑f) =ᵐ[phaseMeasure μG] s := (Lp.simpleFunc.toSimpleFunc_eq_toFun sf).symm
  have hs_mem : MemLp s p (phaseMeasure μG) := (Lp.memLp _).ae_eq hs_ae
  have hsf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hsf
  choose ψ hψ_norm hψ_eval using fun y : E ↦ exists_dual_vector'' (𝕜 := ℂ) y
  by_cases hp1 : p = 1
  · subst hp1; have hq_top : q = ∞ := hpq.symm.eq_top_iff_eq_one.mpr rfl; subst hq_top
    let gs := s.map ψ
    have hgs_mem : MemLp gs ∞ (phaseMeasure μG) :=
      memLp_top_of_bound gs.aestronglyMeasurable 1 (.of_forall fun z ↦ hψ_norm (s z))
    set g := hgs_mem.toLp gs
    have hg_norm_le : ‖g‖ ≤ 1 := by
      have hle : eLpNorm (⇑g) ∞ (phaseMeasure μG) ≤ 1 := by
        rw [eLpNorm_congr_ae hgs_mem.coeFn_toLp, eLpNorm_exponent_top gs.aestronglyMeasurable]
        simpa only [gs, SimpleFunc.coe_map, Function.comp_def, ENNReal.ofReal_one] using
          eLpNormEssSup_le_of_ae_bound (μ := phaseMeasure μG) (.of_forall fun z ↦ hψ_norm (s z))
      rw [Lp.norm_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
    have hpair : lpDualPairing μG 1 ∞ hpq g f = (‖f‖ : ℂ) := by
      have hint_eq : (fun z ↦ (g z) (f z)) =ᵐ[phaseMeasure μG]
          fun z ↦ Complex.ofRealCLM ‖f z‖ := by
        filter_upwards [hgs_mem.coeFn_toLp, hs_ae] with z hz1 hz2
        rw [hz1, hz2]; exact hψ_eval (s z)
      rw [lpDualPairing_apply, integral_congr_ae hint_eq,
        Complex.ofRealCLM.integral_comp_comm (L1.integrable_coeFn _).norm]
      change ((∫ z, ‖f z‖ ∂phaseMeasure μG : ℝ) : ℂ) = _; rw [L1.norm_eq_integral_norm]
    have hg_eq : ‖g‖ = 1 := le_antisymm hg_norm_le <| by
      have hle := norm_integral_dualPairing_le μG hpq g f
      rw [← lpDualPairing_apply μG 1 ∞ hpq, hpair, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)] at hle; nlinarith
    refine ⟨g, norm_pos_iff.mp (by linarith), ?_⟩
    rw [hpair, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hg_eq, div_one]
  · have hp_gt1 : 1 < p := lt_of_le_of_ne Fact.out (Ne.symm hp1)
    have hq_ne_top : q ≠ ∞ := (hpq.symm.lt_top_iff_one_lt.mpr hp_gt1).ne
    have hp_r : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp_gt1
    have hq_r : 1 < q.toReal := by
      simpa using ENNReal.toReal_strict_mono hq_ne_top
        (hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp))
    have hinv_real : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
      have h1 := congr_arg ENNReal.toReal hpq.inv_add_inv_eq_one
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hpq.ne_zero)
        (ENNReal.inv_ne_top.mpr hpq.symm.ne_zero),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h1
    have hp0 : p.toReal ≠ 0 := by linarith
    have hq0 : q.toReal ≠ 0 := by linarith
    have hq_exp : (p.toReal - 1) * q.toReal = p.toReal := by
      field_simp [hp0, hq0] at hinv_real ⊢; linarith
    have hexp_add : p.toReal / q.toReal + 1 = p.toReal := by
      field_simp [hp0, hq0] at hinv_real ⊢; linarith
    let gs : SimpleFunc (G × PontryaginDual G) (StrongDual ℂ E) :=
      s.map fun y ↦ ((‖y‖ ^ (p.toReal - 1) : ℝ) : ℂ) • ψ y
    have hgs_norm : ∀ z, ‖gs z‖ ≤ ‖s z‖ ^ (p.toReal - 1) := fun z ↦ by
      dsimp only [gs]; rw [SimpleFunc.map_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact (mul_le_mul_of_nonneg_left (hψ_norm _) (by positivity)).trans_eq (mul_one _)
    have hgs_eval : ∀ z, (gs z) (s z) = Complex.ofRealCLM (‖s z‖ ^ p.toReal) := fun z ↦ by
      dsimp only [gs]
      change ((‖s z‖ ^ (p.toReal - 1) : ℝ) : ℂ) * (ψ (s z)) (s z) = ((‖s z‖ ^ p.toReal : ℝ) : ℂ)
      rw [hψ_eval (s z)]
      change ((‖s z‖ ^ (p.toReal - 1) : ℝ) : ℂ) * ((‖s z‖ : ℝ) : ℂ) = ((‖s z‖ ^ p.toReal : ℝ) : ℂ)
      rw [← Complex.ofReal_mul]; congr 1; by_cases hsz : ‖s z‖ = 0
      · rw [hsz, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hsz)).ne', sub_add_cancel]
    have hgs_eLp : eLpNorm gs q (phaseMeasure μG) ≤
        (eLpNorm s p (phaseMeasure μG)) ^ (p.toReal / q.toReal) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq.symm.ne_zero hq_ne_top gs.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq.ne_zero hp s.aestronglyMeasurable,
        ← ENNReal.rpow_mul,
        show 1 / p.toReal * (p.toReal / q.toReal) = 1 / q.toReal by field_simp [hp0]]
      gcongr with z
      rw [← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ q.toReal),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p.toReal)]
      exact ENNReal.ofReal_le_ofReal <|
        (Real.rpow_le_rpow (norm_nonneg _) (hgs_norm z) (by linarith)).trans_eq
          (by rw [← Real.rpow_mul (norm_nonneg _), hq_exp])
    have hgs_mem : MemLp gs q (phaseMeasure μG) :=
      memLp_iff.mpr (hgs_eLp.trans_lt
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hs_mem.eLpNorm_lt_top.ne))
    set g := hgs_mem.toLp gs
    have hg_norm_le : ‖g‖ ≤ ‖f‖ ^ (p.toReal / q.toReal) := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgs_mem.coeFn_toLp, eLpNorm_congr_ae hs_ae,
        ENNReal.toReal_rpow]
      exact ENNReal.toReal_mono
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hs_mem.eLpNorm_lt_top.ne) hgs_eLp
    have hlint_eq : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p.toReal) ∂phaseMeasure μG) =
        eLpNorm (⇑f) p (phaseMeasure μG) ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq.ne_zero hp (Lp.aestronglyMeasurable _),
        ← ENNReal.rpow_mul, one_div_mul_cancel hp0, ENNReal.rpow_one]
      exact lintegral_congr fun z ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
    have hsf_rpow_int : Integrable (fun z ↦ ‖f z‖ ^ p.toReal) (phaseMeasure μG) :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _).norm)
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp
        (hlint_eq ▸ ENNReal.rpow_ne_top_of_nonneg (by linarith) (Lp.memLp _).eLpNorm_lt_top.ne)
    have hpair : lpDualPairing μG p q hpq g f = ((‖f‖ ^ p.toReal : ℝ) : ℂ) := by
      have hint_eq : (fun z ↦ (g z) (f z)) =ᵐ[phaseMeasure μG]
          fun z ↦ Complex.ofRealCLM (‖f z‖ ^ p.toReal) := by
        filter_upwards [hgs_mem.coeFn_toLp, hs_ae] with z hz1 hz2
        rw [hz1, hz2]; exact hgs_eval z
      rw [lpDualPairing_apply, integral_congr_ae hint_eq,
        Complex.ofRealCLM.integral_comp_comm hsf_rpow_int]
      change ((∫ z, ‖f z‖ ^ p.toReal ∂phaseMeasure μG : ℝ) : ℂ) = _
      rw [integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsf_rpow_int.aestronglyMeasurable,
        hlint_eq, ← ENNReal.toReal_rpow, Lp.norm_def]
    have hpow : ‖f‖ ^ p.toReal = ‖f‖ ^ (p.toReal / q.toReal) * ‖f‖ := by
      rw [← Real.rpow_add_one hsf_pos.ne', hexp_add]
    have hg_eq : ‖g‖ = ‖f‖ ^ (p.toReal / q.toReal) :=
      le_antisymm hg_norm_le <| by
        have hle := norm_integral_dualPairing_le μG hpq g f
        rw [← lpDualPairing_apply μG p q hpq, hpair, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hpow] at hle
        exact le_of_mul_le_mul_right hle hsf_pos
    refine ⟨g, norm_pos_iff.mp (by rw [hg_eq]; exact Real.rpow_pos_of_pos hsf_pos _), ?_⟩
    rw [hpair, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      hg_eq, hpow, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hsf_pos _).ne']

/-- **Proposition 4.1 (`dual`)**: For $1 \le p < \infty$ with conjugate exponent $q$, the linear
isometry `lpDualPairing μG p q hpq` maps $L^q(G \times \widehat{G}; E^*)$ onto a closed subspace
of $(L^p(G \times \widehat{G}; E))^*$ that is norming for $L^p(G \times \widehat{G}; E)$. -/
theorem prop_4_1_dual (μG : Measure G) [μG.IsHaarMeasure]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp : p ≠ ∞) :
    IsClosed (Set.range (lpDualPairing (E := E) μG p q hpq)) ∧
    IsNormingSet (Set.range (lpDualPairing (E := E) μG p q hpq)) := by
  refine ⟨(lpDualPairing (E := E) μG p q hpq).isometry.isUniformInducing.isComplete_range.isClosed,
    ?_⟩
  rw [isNormingSet_iff]; intro f
  set S := {φ : StrongDual ℂ (Lp E p (phaseMeasure μG)) //
    φ ∈ Set.range (lpDualPairing (E := E) μG p q hpq) ∧ φ ≠ 0}
  have hle : ∀ φ : S, ‖φ.1 f‖ / ‖φ.1‖ ≤ ‖f‖ := fun φ ↦ by
    rw [div_le_iff₀ (norm_pos_iff.mpr φ.2.2), mul_comm]; exact ContinuousLinearMap.le_opNorm φ.1 f
  have hbdd : BddAbove (Set.range fun φ : S ↦ ‖φ.1 f‖ / ‖φ.1‖) :=
    ⟨‖f‖, by rintro _ ⟨φ, rfl⟩; exact hle φ⟩
  by_cases hf0 : f = 0
  · subst hf0; simp only [map_zero, norm_zero, zero_div]; exact Real.iSup_const_zero
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hdense := Lp.simpleFunc.denseRange hp (E := E) (μ := phaseMeasure μG)
    have hne : Nonempty S := by
      obtain ⟨sf, hsf⟩ := hdense.exists_dist_lt f hf_pos
      have hsf_ne : (sf : Lp E p (phaseMeasure μG)) ≠ 0 := fun h0 ↦ by
        rw [h0, dist_zero_right] at hsf; linarith
      obtain ⟨g, hg, _⟩ := exists_dual_simpleFunc_attaining μG hpq hp sf hsf_ne
      exact ⟨⟨lpDualPairing μG p q hpq g, ⟨g, rfl⟩,
        fun h0 ↦ hg ((lpDualPairing μG p q hpq).injective (by rw [h0, map_zero]))⟩⟩
    refine le_antisymm (ciSup_le hle) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨sf, hsf⟩ := hdense.exists_dist_lt f (lt_min (half_pos hε) (half_pos hf_pos))
    set sLp : Lp E p (phaseMeasure μG) := (sf : Lp E p (phaseMeasure μG))
    have hdist : ‖f - sLp‖ < min (ε / 2) (‖f‖ / 2) := by
      simpa only [dist_eq_norm, norm_sub_rev] using hsf
    have hsf_ne : sLp ≠ 0 := fun h0 ↦ by
      rw [h0, sub_zero] at hdist; linarith [min_le_right (ε / 2) (‖f‖ / 2)]
    obtain ⟨g, hg, hrat⟩ := exists_dual_simpleFunc_attaining μG hpq hp sf hsf_ne
    have hφ_ne : lpDualPairing μG p q hpq g ≠ 0 :=
      fun h0 ↦ hg ((lpDualPairing μG p q hpq).injective (by rw [h0, map_zero]))
    let φ : S := ⟨lpDualPairing μG p q hpq g, ⟨g, rfl⟩, hφ_ne⟩
    have h1 : ‖φ.1 sLp‖ - ‖φ.1 (f - sLp)‖ ≤ ‖φ.1 f‖ := by
      have heq : φ.1 sLp = φ.1 f - φ.1 (f - sLp) := by rw [map_sub]; abel
      linarith [heq ▸ norm_sub_le (φ.1 f) (φ.1 (f - sLp))]
    have h2 : ‖φ.1 (f - sLp)‖ / ‖φ.1‖ ≤ ‖f - sLp‖ := by
      rw [div_le_iff₀ (norm_pos_iff.mpr hφ_ne), mul_comm]; exact ContinuousLinearMap.le_opNorm φ.1 _
    have h4 : ‖sLp‖ - ‖f - sLp‖ ≤ ‖φ.1 f‖ / ‖φ.1‖ := by
      rw [← hrat, ← LinearIsometry.norm_map (lpDualPairing (E := E) μG p q hpq) g]
      linarith [show ‖φ.1 sLp‖ / ‖φ.1‖ - ‖φ.1 (f - sLp)‖ / ‖φ.1‖ ≤ ‖φ.1 f‖ / ‖φ.1‖ by
        rw [← sub_div]; exact div_le_div_of_nonneg_right h1 (norm_nonneg _)]
    linarith [le_ciSup hbdd φ, norm_sub_norm_le f sLp, min_le_left (ε / 2) (‖f‖ / 2)]

/-- Separation of points by `lpDualPairing` for $1 \le p < \infty$. -/
theorem lpDualPairing_eq_zero_iff (μG : Measure G) [μG.IsHaarMeasure]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp : p ≠ ∞)
    (f : Lp E p (phaseMeasure μG)) :
    (∀ h : Lp (StrongDual ℂ E) q (phaseMeasure μG), lpDualPairing μG p q hpq h f = 0) ↔ f = 0 := by
  refine ⟨fun h ↦ norm_eq_zero.mp ?_, fun h0 h ↦ by rw [h0, map_zero]⟩
  have hnorm := (prop_4_1_dual (E := E) μG p q hpq hp).2
  rw [isNormingSet_iff] at hnorm; rw [← hnorm f]
  have hzero : ∀ φ : {φ : StrongDual ℂ (Lp E p (phaseMeasure μG)) //
      φ ∈ Set.range (lpDualPairing (E := E) μG p q hpq) ∧ φ ≠ 0},
      ‖φ.1 f‖ / ‖φ.1‖ = 0 := by rintro ⟨_, ⟨g, rfl⟩, _⟩; rw [h g, norm_zero, zero_div]
  simp_rw [hzero]; exact Real.iSup_const_zero

private def lpToDualOfDualLpCLM (μG : Measure G) [μG.IsHaarMeasure]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (f : Lp E p (phaseMeasure μG)) :
    StrongDual ℂ (Lp (StrongDual ℂ E) q (phaseMeasure μG)) :=
  LinearMap.mkContinuous
    ({ toFun := fun h ↦ lpDualPairing μG p q hpq h f
       map_add' := fun _ _ ↦ by rw [map_add]; rfl
       map_smul' := fun _ _ ↦ by rw [map_smul]; rfl } :
      Lp (StrongDual ℂ E) q (phaseMeasure μG) →ₗ[ℂ] ℂ)
    ‖f‖ (fun h ↦ by
      change ‖lpDualPairing μG p q hpq h f‖ ≤ ‖f‖ * ‖h‖
      rw [lpDualPairing_apply, mul_comm]; exact norm_integral_dualPairing_le μG hpq h f)

/-- Canonical isometric embedding $L^p(G \times \widehat{G}; E) \hookrightarrow
(L^q(G \times \widehat{G}; E^*))^*$ for $1 \le p < \infty$ with conjugate exponent $q$,
given by $f \mapsto (h \mapsto \langle f, \phi_h \rangle)$. -/
def lpToDualOfDualLp (μG : Measure G) [μG.IsHaarMeasure]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp : p ≠ ∞) :
    Lp E p (phaseMeasure μG) →ₗᵢ[ℂ] StrongDual ℂ (Lp (StrongDual ℂ E) q (phaseMeasure μG)) where
  toFun f := lpToDualOfDualLpCLM μG p q hpq f
  map_add' f₁ f₂ := by ext h; exact map_add (lpDualPairing μG p q hpq h) f₁ f₂
  map_smul' c f := by ext h; exact map_smul (lpDualPairing μG p q hpq h) c f
  norm_map' f := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun h ↦ by
      change ‖lpDualPairing μG p q hpq h f‖ ≤ ‖f‖ * ‖h‖
      rw [lpDualPairing_apply, mul_comm]; exact norm_integral_dualPairing_le μG hpq h f) <| by
    by_cases hf0 : f = 0
    · subst hf0; rw [norm_zero]; exact norm_nonneg _
    · have hnorm := (prop_4_1_dual (E := E) μG p q hpq hp).2
      rw [isNormingSet_iff] at hnorm; rw [← hnorm f]
      have hne : Nonempty {φ : StrongDual ℂ (Lp E p (phaseMeasure μG)) //
          φ ∈ Set.range (lpDualPairing (E := E) μG p q hpq) ∧ φ ≠ 0} := by
        by_contra hempty; rw [not_nonempty_iff] at hempty
        exact hf0 (norm_eq_zero.mp ((hnorm f).symm.trans (Real.iSup_of_isEmpty _)))
      refine ciSup_le ?_; rintro ⟨φ, ⟨h, rfl⟩, hφ⟩
      rw [LinearIsometry.norm_map,
        div_le_iff₀ (norm_pos_iff.mpr fun h0 ↦ hφ (by rw [h0, map_zero]))]
      exact ContinuousLinearMap.le_opNorm (lpToDualOfDualLpCLM μG p q hpq f) h

/-- Evaluation formula for `lpToDualOfDualLp`. -/
@[simp]
theorem lpToDualOfDualLp_apply (μG : Measure G) [μG.IsHaarMeasure]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp : p ≠ ∞)
    (f : Lp E p (phaseMeasure μG)) (h : Lp (StrongDual ℂ E) q (phaseMeasure μG)) :
    lpToDualOfDualLp μG p q hpq hp f h = lpDualPairing μG p q hpq h f := by rfl

end DualPairing

/-! ### Section 2: Lemma 4.2 — The Dual-Space Pairing Action $\oplus$ -/

section DualTwistedShiftDef

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pointwise adjoint twisted shift
$\tilde{h}_{(x, \chi)}(x', \chi') = \chi(x') h(x' x, \chi' \chi)$ (`CWM.tex:469`, Lemma 4.2). -/
def dualTwistedShift (r : G × PontryaginDual G) (g : G × PontryaginDual G → E) :
    G × PontryaginDual G → E :=
  fun z ↦ (r.2 z.1 : ℂ) • g (z * r)

/-- Evaluation of `dualTwistedShift`. -/
@[simp]
theorem dualTwistedShift_apply (r : G × PontryaginDual G) (g : G × PontryaginDual G → E)
    (z : G × PontryaginDual G) :
    dualTwistedShift r g z = (r.2 z.1 : ℂ) • g (z * r) := by rfl

end DualTwistedShiftDef

section OplusOp

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

private def dualLeftActionOp (a : A) : StrongDual ℂ A →L[ℂ] StrongDual ℂ A :=
  LinearMap.mkContinuous
    ({ toFun := fun φ ↦ BanachAlgebra.dualLeftAction ℂ A a φ
       map_add' := fun φ₁ φ₂ ↦ by ext x; simp [BanachAlgebra.dualLeftAction_apply]
       map_smul' := fun c φ ↦ by ext x; simp [BanachAlgebra.dualLeftAction_apply] } :
      StrongDual ℂ A →ₗ[ℂ] StrongDual ℂ A)
    ‖a‖ (fun φ ↦ by
      change ‖BanachAlgebra.dualLeftAction ℂ A a φ‖ ≤ ‖a‖ * ‖φ‖
      rw [mul_comm]; exact BanachAlgebra.norm_dualLeftAction_le a φ)

/-- Pointwise left Arens action $g \mapsto a \odot g$ on $L^q(G \times \widehat{G}; A^*)$. -/
def dualLeftActionLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) :
    Lp (StrongDual ℂ A) q (phaseMeasure μG) →L[ℂ] Lp (StrongDual ℂ A) q (phaseMeasure μG) :=
  (dualLeftActionOp a).compLpL q (phaseMeasure μG)

/-- Almost-everywhere evaluation of `dualLeftActionLp`. -/
theorem coeFn_dualLeftActionLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (g : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    (dualLeftActionLp μG q a g : G × PontryaginDual G → StrongDual ℂ A) =ᵐ[phaseMeasure μG]
      fun z ↦ BanachAlgebra.dualLeftAction ℂ A a (g z) :=
  (dualLeftActionOp a).coeFn_compLp g

/-- Norm bound for `dualLeftActionLp`. -/
theorem norm_dualLeftActionLp_le (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (g : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    ‖dualLeftActionLp μG q a g‖ ≤ ‖a‖ * ‖g‖ :=
  (ContinuousLinearMap.norm_compLp_le (dualLeftActionOp a) g).trans <|
    mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun φ ↦ by
        change ‖BanachAlgebra.dualLeftAction ℂ A a φ‖ ≤ ‖a‖ * ‖φ‖
        rw [mul_comm]; exact BanachAlgebra.norm_dualLeftAction_le a φ)
      (norm_nonneg g)

private lemma dualLeftActionLp_add (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a b : A) :
    dualLeftActionLp μG q (a + b) = dualLeftActionLp μG q a + dualLeftActionLp μG q b := by
  ext1 g; apply Lp.ext
  filter_upwards [coeFn_dualLeftActionLp μG q (a + b) g,
    Lp.coeFn_add (dualLeftActionLp μG q a g) (dualLeftActionLp μG q b g),
    coeFn_dualLeftActionLp μG q a g, coeFn_dualLeftActionLp μG q b g] with z h1 h2 h3 h4
  change (dualLeftActionLp μG q (a + b) g) z =
    (dualLeftActionLp μG q a g + dualLeftActionLp μG q b g) z
  rw [h1, h2, Pi.add_apply, h3, h4]; ext x; simp [BanachAlgebra.dualLeftAction_apply, mul_add]

private lemma dualLeftActionLp_smul (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (c : ℂ) (a : A) :
    dualLeftActionLp μG q (c • a) = c • dualLeftActionLp μG q a := by
  ext1 g; apply Lp.ext
  filter_upwards [coeFn_dualLeftActionLp μG q (c • a) g,
    Lp.coeFn_smul c (dualLeftActionLp μG q a g),
    coeFn_dualLeftActionLp μG q a g] with z h1 h2 h3
  change (dualLeftActionLp μG q (c • a) g) z = (c • dualLeftActionLp μG q a g) z
  rw [h1, h2, Pi.smul_apply, h3]; ext x; simp [BanachAlgebra.dualLeftAction_apply, mul_smul_comm]

private def flipSndPhase (z : G × PontryaginDual G) : G × PontryaginDual G := (z.1, z.2⁻¹)

private lemma measurePreserving_flipSndPhase (μG : Measure G) [μG.IsHaarMeasure] :
    MeasurePreserving (flipSndPhase (G := G)) (phaseMeasure μG) (phaseMeasure μG) := by
  have : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  have : (PontryaginDual.dualMeasure μG).Regular :=
    Measure.regular_of_locallyCompact_secondCountable _
  rw [phaseMeasure_def]
  exact (MeasurePreserving.id μG).prod
    (Measure.measurePreserving_inv (PontryaginDual.dualMeasure μG))

private def flipSndLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp E q (phaseMeasure μG) →ₗᵢ[ℂ] Lp E q (phaseMeasure μG) where
  toFun g := ((Lp.memLp g).comp_measurePreserving (measurePreserving_flipSndPhase μG)).toLp
    (⇑g ∘ flipSndPhase)
  map_add' g₁ g₂ := by
    apply Lp.ext; have hmp := measurePreserving_flipSndPhase μG
    filter_upwards [((Lp.memLp (g₁ + g₂)).comp_measurePreserving hmp).coeFn_toLp,
      Lp.coeFn_add (((Lp.memLp g₁).comp_measurePreserving hmp).toLp _)
        (((Lp.memLp g₂).comp_measurePreserving hmp).toLp _),
      ((Lp.memLp g₁).comp_measurePreserving hmp).coeFn_toLp,
      ((Lp.memLp g₂).comp_measurePreserving hmp).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_add g₁ g₂)] with z h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]; exact h5
  map_smul' c g := by
    apply Lp.ext; have hmp := measurePreserving_flipSndPhase μG
    filter_upwards [((Lp.memLp (c • g)).comp_measurePreserving hmp).coeFn_toLp,
      Lp.coeFn_smul c (((Lp.memLp g).comp_measurePreserving hmp).toLp _),
      ((Lp.memLp g).comp_measurePreserving hmp).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c g)] with z h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; exact h4
  norm_map' g := by
    have hmp := measurePreserving_flipSndPhase μG
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    change eLpNorm (⇑(((Lp.memLp g).comp_measurePreserving hmp).toLp _)) q (phaseMeasure μG) = _
    rw [eLpNorm_congr_ae ((Lp.memLp g).comp_measurePreserving hmp).coeFn_toLp]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) hmp

private lemma coeFn_flipSndLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : Lp E q (phaseMeasure μG)) :
    (flipSndLp μG q g : G × PontryaginDual G → E) =ᵐ[phaseMeasure μG]
      fun z ↦ g (flipSndPhase z) :=
  ((Lp.memLp g).comp_measurePreserving (measurePreserving_flipSndPhase μG)).coeFn_toLp

/-- Adjoint twisted shift on $L^q(G \times \widehat{G}; E)$ as a linear isometry:
$(\tilde{h}_r)(z) = r_2(z_1) h(z r)$. -/
def dualTwistedShiftLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (r : G × PontryaginDual G) :
    Lp E q (phaseMeasure μG) →ₗᵢ[ℂ] Lp E q (phaseMeasure μG) where
  toFun g := ((r.2 r.1 : ℂ)⁻¹) •
    flipSndLp μG q (twistedRightTranslateLp μG q (r.1⁻¹, r.2) (flipSndLp μG q g))
  map_add' _ _ := by rw [map_add, map_add, map_add, smul_add]
  map_smul' _ _ := by rw [RingHom.id_apply, map_smul, map_smul, map_smul, smul_comm]
  norm_map' g := by
    change ‖((r.2 r.1 : ℂ)⁻¹) •
      flipSndLp μG q (twistedRightTranslateLp μG q (r.1⁻¹, r.2) (flipSndLp μG q g))‖ = ‖g‖
    rw [norm_smul, norm_inv, Circle.norm_coe, inv_one, one_mul,
      LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

/-- Almost-everywhere evaluation of `dualTwistedShiftLp`. -/
theorem coeFn_dualTwistedShiftLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (r : G × PontryaginDual G) (g : Lp E q (phaseMeasure μG)) :
    (dualTwistedShiftLp μG q r g : G × PontryaginDual G → E) =ᵐ[phaseMeasure μG]
      dualTwistedShift r g := by
  have hmp_f := measurePreserving_flipSndPhase μG
  have hmp_r := measurePreserving_mul_right (phaseMeasure μG) (r.1⁻¹, r.2)⁻¹
  filter_upwards [Lp.coeFn_smul ((r.2 r.1 : ℂ)⁻¹)
      (flipSndLp μG q (twistedRightTranslateLp μG q (r.1⁻¹, r.2) (flipSndLp μG q g))),
    coeFn_flipSndLp μG q (twistedRightTranslateLp μG q (r.1⁻¹, r.2) (flipSndLp μG q g)),
    hmp_f.quasiMeasurePreserving.ae
      (coeFn_twistedRightTranslateLp μG q (r.1⁻¹, r.2) (flipSndLp μG q g)),
    hmp_f.quasiMeasurePreserving.ae (hmp_r.quasiMeasurePreserving.ae
      (coeFn_flipSndLp μG q g))] with z h1 h2 h3 h4
  have hdef : (dualTwistedShiftLp μG q r g : G × PontryaginDual G → E) z =
      (((r.2 r.1 : ℂ)⁻¹) •
        flipSndLp μG q (twistedRightTranslateLp μG q (r.1⁻¹, r.2) (flipSndLp μG q g))) z := rfl
  rw [hdef, h1, Pi.smul_apply, h2, h3, twistedRightTranslate_apply, h4, dualTwistedShift_apply]
  simp only [flipSndPhase, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
    inv_inv, mul_inv_rev, map_mul, Circle.coe_mul, smul_smul]
  rw [show (z.1 * r.1, r.2 * z.2) = z * r from Prod.ext rfl (mul_comm _ _)]
  congr 1; rw [← mul_assoc, mul_comm ((r.2 r.1 : ℂ)⁻¹), mul_assoc,
    inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one]

/-- Strong continuity of `r ↦ dualTwistedShiftLp μG q r g` for $1 \le q < \infty$. -/
theorem continuous_dualTwistedShiftLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (g : Lp E q (phaseMeasure μG)) :
    Continuous (fun r : G × PontryaginDual G ↦ dualTwistedShiftLp μG q r g) :=
  ((continuous_char_eval.comp (continuous_snd.prodMk continuous_fst)).inv₀
    (fun _ ↦ Circle.coe_ne_zero _)).smul
    ((flipSndLp μG q).continuous.comp
      ((continuous_twistedRightTranslateLp μG hq (flipSndLp μG q g)).comp
        (continuous_fst.inv.prodMk continuous_snd)))

private lemma continuous_dualLeftActionLp_uncurry (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Continuous (fun pair : A × Lp (StrongDual ℂ A) q (phaseMeasure μG) ↦
      dualLeftActionLp μG q pair.1 pair.2) := by
  rw [Metric.continuous_iff]; rintro ⟨a₀, g₀⟩ ε hε
  set M := ‖a₀‖ + ‖g₀‖ + 2
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), by positivity, ?_⟩
  rintro ⟨a, h⟩ hdist
  have hd : max ‖a - a₀‖ ‖h - g₀‖ < min 1 (ε / (2 * M)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using hdist
  have ha2 : ‖a - a₀‖ < ε / (2 * M) := (le_max_left _ _).trans_lt (hd.trans_le (min_le_right _ _))
  have hh1 : ‖h - g₀‖ < 1 := (le_max_right _ _).trans_lt (hd.trans_le (min_le_left _ _))
  have hh2 : ‖h - g₀‖ < ε / (2 * M) := (le_max_right _ _).trans_lt (hd.trans_le (min_le_right _ _))
  have hh_bd : ‖h‖ ≤ ‖g₀‖ + 1 := by linarith [norm_sub_norm_le h g₀]
  rw [dist_eq_norm]
  have hsplit : dualLeftActionLp μG q a h - dualLeftActionLp μG q a₀ g₀ =
      dualLeftActionLp μG q (a - a₀) h + dualLeftActionLp μG q a₀ (h - g₀) := by
    have hsub : dualLeftActionLp μG q (a - a₀) =
        dualLeftActionLp μG q a - dualLeftActionLp μG q a₀ := by
      rw [sub_eq_add_neg, dualLeftActionLp_add, ← neg_one_smul ℂ a₀, dualLeftActionLp_smul,
        neg_one_smul, ← sub_eq_add_neg]
    rw [hsub, sub_apply, map_sub]; abel
  have h1 : ‖dualLeftActionLp μG q (a - a₀) h‖ < ε / 2 :=
    calc ‖dualLeftActionLp μG q (a - a₀) h‖ ≤ ‖a - a₀‖ * ‖h‖ := norm_dualLeftActionLp_le ..
      _ ≤ ‖a - a₀‖ * M := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₀]) (norm_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right ha2 hM
      _ = ε / 2 := by field_simp [hM.ne']
  have h2 : ‖dualLeftActionLp μG q a₀ (h - g₀)‖ < ε / 2 :=
    calc ‖dualLeftActionLp μG q a₀ (h - g₀)‖ ≤ ‖a₀‖ * ‖h - g₀‖ := norm_dualLeftActionLp_le ..
      _ ≤ M * ‖h - g₀‖ := mul_le_mul_of_nonneg_right (by linarith [norm_nonneg g₀]) (norm_nonneg _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hh2 hM
      _ = ε / 2 := by field_simp [hM.ne']
  rw [hsplit]
  linarith [norm_add_le (dualLeftActionLp μG q (a - a₀) h) (dualLeftActionLp μG q a₀ (h - g₀))]

private lemma integrable_dualLeftAction_dualTwistedShiftLp (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    Integrable (fun r ↦ dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r g))
      (phaseMeasure μG) := by
  have h1 : AEStronglyMeasurable (fun r ↦ f r) (phaseMeasure μG) := Lp.aestronglyMeasurable f
  have h2 : AEStronglyMeasurable (fun r ↦ dualTwistedShiftLp μG q r g) (phaseMeasure μG) :=
    (continuous_dualTwistedShiftLp μG hq g).aestronglyMeasurable
  have hmeas := (continuous_dualLeftActionLp_uncurry μG q).comp_aestronglyMeasurable (h1.prodMk h2)
  dsimp only at hmeas
  refine ((L1.integrable_coeFn f).norm.mul_const ‖g‖).mono' hmeas (.of_forall fun r ↦ ?_)
  exact (norm_dualLeftActionLp_le μG q (f r) (dualTwistedShiftLp μG q r g)).trans_eq
    (by rw [(dualTwistedShiftLp μG q r).norm_map g])

/-- **Lemma 4.2** pairing operation $f \oplus g \in L^q(G \times \widehat{G}; A^*)$ for
$f \in L^1(G \times \widehat{G}; A)$ and $g \in L^q(G \times \widehat{G}; A^*)$ ($1 < q < \infty$),
defined via Bochner integration and agreeing a.e. with
$(f \oplus g)(x', \chi') = \int_{G \times \widehat{G}} (L^t_{(x', \chi')} f)(x, \chi) \odot
g(x, \chi)\,dx\,d\chi$. -/
def oplusOp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (_hq1 : 1 < q) (_hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    Lp (StrongDual ℂ A) q (phaseMeasure μG) :=
  ∫ r, dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r g) ∂phaseMeasure μG

/-- Definitional unfolding of `oplusOp`. -/
lemma oplusOp_def (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    oplusOp μG q hq1 hq f g =
      ∫ r, dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r g) ∂phaseMeasure μG := by rfl

/-- **Lemma 4.2 norm bound**: `‖f ⊕ g‖_q ≤ ‖f‖_1 * ‖g‖_q`. -/
theorem norm_oplusOp_le (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    ‖oplusOp μG q hq1 hq f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [oplusOp_def]
  calc ‖∫ r, dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r g) ∂phaseMeasure μG‖
      ≤ ∫ r, ‖dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r g)‖ ∂phaseMeasure μG :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ r, ‖f r‖ * ‖g‖ ∂phaseMeasure μG :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((L1.integrable_coeFn f).norm.mul_const ‖g‖) (.of_forall fun r ↦
            (norm_dualLeftActionLp_le μG q (f r) _).trans_eq (by rw [LinearIsometry.norm_map]))
    _ = ‖f‖ * ‖g‖ := by rw [integral_mul_const, L1.norm_eq_integral_norm]

private def oplusOpLM (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞) :
    Lp A 1 (phaseMeasure μG) →ₗ[ℂ]
      Lp (StrongDual ℂ A) q (phaseMeasure μG) →ₗ[ℂ]
        Lp (StrongDual ℂ A) q (phaseMeasure μG) where
  toFun f :=
    { toFun := oplusOp μG q hq1 hq f
      map_add' := fun g₁ g₂ ↦ by
        simp only [oplusOp_def]
        rw [← integral_add (integrable_dualLeftAction_dualTwistedShiftLp μG hq f g₁)
          (integrable_dualLeftAction_dualTwistedShiftLp μG hq f g₂)]
        congr 1; ext1 r; simp [map_add]
      map_smul' := fun c g ↦ by
        simp only [oplusOp_def, RingHom.id_apply, ← integral_smul]
        congr 1; ext1 r; simp [map_smul] }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, oplusOp_def]
    rw [← integral_add (integrable_dualLeftAction_dualTwistedShiftLp μG hq f₁ g)
      (integrable_dualLeftAction_dualTwistedShiftLp μG hq f₂ g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f₁ f₂] with r hr; rw [hr, Pi.add_apply, dualLeftActionLp_add]; rfl
  map_smul' c f := LinearMap.ext fun g ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, oplusOp_def,
      ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with r hr; rw [hr, Pi.smul_apply, dualLeftActionLp_smul]; rfl

/-- Continuous $\mathbb{C}$-bilinear map $(f, g) \mapsto f \oplus g$ from
$L^1(G \times \widehat{G}; A) \times L^q(G \times \widehat{G}; A^*)$ to
$L^q(G \times \widehat{G}; A^*)$. -/
def oplusOpBilin (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞) :
    Lp A 1 (phaseMeasure μG) →L[ℂ]
      Lp (StrongDual ℂ A) q (phaseMeasure μG) →L[ℂ]
        Lp (StrongDual ℂ A) q (phaseMeasure μG) :=
  (oplusOpLM (A := A) μG q hq1 hq).mkContinuous₂ 1 fun f g ↦ by
    rw [one_mul]; exact norm_oplusOp_le μG q hq1 hq f g

/-- Evaluation of `oplusOpBilin`. -/
@[simp]
theorem oplusOpBilin_apply (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    oplusOpBilin μG q hq1 hq f g = oplusOp μG q hq1 hq f g := by rfl

private lemma measurePreserving_shear_add (μG : Measure G) [μG.IsHaarMeasure] :
    MeasurePreserving
      (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦ (pair.1 * pair.2, pair.2))
      ((phaseMeasure μG).prod (phaseMeasure μG))
      ((phaseMeasure μG).prod (phaseMeasure μG)) := by
  have hmeas : Measurable (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
      (pair.1 * pair.2, pair.2)) := (measurable_fst.mul measurable_snd).prodMk measurable_snd
  refine ⟨hmeas, (Measure.ext fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm hs, Measure.prod_apply_symm (hmeas hs)]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x ↦ (x, y)) ⁻¹' ((fun pair ↦ (pair.1 * pair.2, pair.2)) ⁻¹' s) =
      (· * y) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply (measurable_mul_const y) (hs.preimage measurable_prodMk_right),
    (measurePreserving_mul_right (phaseMeasure μG) y).map_eq]

private lemma integrableOn_of_memLp_fin {E : Type*} [NormedAddCommGroup E]
    (μG : Measure G) [μG.IsHaarMeasure] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : G × PontryaginDual G → E} (hf : MemLp f q (phaseMeasure μG))
    {s : Set (G × PontryaginDual G)} (hμs : phaseMeasure μG s < ∞) :
    IntegrableOn f s (phaseMeasure μG) :=
  have : IsFiniteMeasure ((phaseMeasure μG).restrict s) := ⟨by simp [hμs]⟩
  (hf.restrict s).integrable Fact.out

private lemma setIntegral_norm_le_fin {E : Type*} [NormedAddCommGroup E]
    (μG : Measure G) [μG.IsHaarMeasure] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : G × PontryaginDual G → E} (hf : MemLp f q (phaseMeasure μG))
    {s : Set (G × PontryaginDual G)} (hμs : phaseMeasure μG s < ∞) :
    ∫ z in s, ‖f z‖ ∂phaseMeasure μG ≤
      (phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * (eLpNorm f q (phaseMeasure μG)).toReal := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := f)
    (μ := (phaseMeasure μG).restrict s) (Fact.out : 1 ≤ q) zero_lt_one
  have h1_eq : (eLpNorm f 1 ((phaseMeasure μG).restrict s)).toReal =
      ∫ z in s, ‖f z‖ ∂phaseMeasure μG := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hf := hf.aestronglyMeasurable.restrict),
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
        hf.aestronglyMeasurable.restrict.norm]
    congr 1; exact lintegral_congr fun z ↦ by simp
  rw [← h1_eq]
  have hbound : eLpNorm f 1 ((phaseMeasure μG).restrict s) ≤
      eLpNorm f q (phaseMeasure μG) * (phaseMeasure μG s) ^ (1 - q.toReal⁻¹) := by
    refine h1.trans ?_
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, one_div]
    exact mul_le_mul_of_nonneg_right (eLpNorm_mono_measure f Measure.restrict_le_self) bot_le
  have hne : eLpNorm f q (phaseMeasure μG) * (phaseMeasure μG s) ^ (1 - q.toReal⁻¹) ≠ ∞ := by
    refine ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne (ENNReal.rpow_ne_top_of_nonneg ?_ hμs.ne)
    rcases eq_or_ne q ∞ with rfl | hqt
    · simp
    · linarith [inv_le_one_of_one_le₀ (ENNReal.toReal_mono hqt (Fact.out : 1 ≤ q))]
  exact (ENNReal.toReal_mono hne hbound).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm])

private def setIntegralDualLpCLM (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {s : Set (G × PontryaginDual G)}
    (hs : MeasurableSet s) (hμs : phaseMeasure μG s < ∞) :
    Lp (StrongDual ℂ A) q (phaseMeasure μG) →L[ℂ] StrongDual ℂ A :=
  LinearMap.mkContinuous
    ({ toFun := fun g ↦ ∫ z in s, g z ∂phaseMeasure μG
       map_add' := fun g₁ g₂ ↦ by
         rw [← integral_add (integrableOn_of_memLp_fin μG (Lp.memLp g₁) hμs)
           (integrableOn_of_memLp_fin μG (Lp.memLp g₂) hμs)]
         exact setIntegral_congr_ae hs <| by
           filter_upwards [Lp.coeFn_add g₁ g₂] with z hz _; rw [hz, Pi.add_apply]
       map_smul' := fun c g ↦ by
         rw [RingHom.id_apply, ← integral_smul]
         exact setIntegral_congr_ae hs <| by
           filter_upwards [Lp.coeFn_smul c g] with z hz _; rw [hz, Pi.smul_apply] } :
      Lp (StrongDual ℂ A) q (phaseMeasure μG) →ₗ[ℂ] StrongDual ℂ A)
    ((phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹))
    (fun g ↦ (norm_integral_le_integral_norm _).trans <| by
      simpa only [Lp.norm_def] using setIntegral_norm_le_fin μG (Lp.memLp g) hμs)

/-- Almost-everywhere pointwise representation of `oplusOp` matching Lemma 4.2 (`CWM.tex:365`):
`(f ⊕ g)(x', χ') = ∫ (L^t_{(x', χ')} f)(x, χ) ⊙ g(x, χ) dx dχ`. -/
theorem coeFn_oplusOp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (f : Lp A 1 (phaseMeasure μG)) (g : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    (oplusOp μG q hq1 hq f g : G × PontryaginDual G → StrongDual ℂ A) =ᵐ[phaseMeasure μG]
      fun p' ↦ ∫ p, BanachAlgebra.dualLeftAction ℂ A (twistedLeftTranslate p' (⇑f) p) (g p)
        ∂phaseMeasure μG := by
  have hcont_act : Continuous (fun pair : A × StrongDual ℂ A ↦
      BanachAlgebra.dualLeftAction ℂ A pair.1 pair.2) := by
    simp_rw [BanachAlgebra.dualLeftAction_def]
    exact (((ContinuousLinearMap.mul ℂ A).flip.bilinearTranspose).continuous.comp
      continuous_snd).clm_apply continuous_fst
  have hmeas_prod : AEStronglyMeasurable
      (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        BanachAlgebra.dualLeftAction ℂ A (f pair.2) (dualTwistedShift pair.2 (⇑g) pair.1))
      ((phaseMeasure μG).prod (phaseMeasure μG)) :=
    hcont_act.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable f).comp_snd (μ := phaseMeasure μG)).prodMk
        ((continuous_char_eval.comp ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_fst))).aestronglyMeasurable.smul
          (((Lp.aestronglyMeasurable g).comp_fst (ν := phaseMeasure μG)).comp_measurePreserving
            (measurePreserving_shear_add μG))))
  have hint_prod_on : ∀ {s : Set (G × PontryaginDual G)}, MeasurableSet s →
      phaseMeasure μG s < ∞ →
      Integrable (Function.uncurry fun p' r ↦
          BanachAlgebra.dualLeftAction ℂ A (f r) (dualTwistedShift r (⇑g) p'))
        (((phaseMeasure μG).restrict s).prod (phaseMeasure μG)) := by
    intro s hs hμs
    have hms : AEStronglyMeasurable
        (Function.uncurry fun p' r ↦
          BanachAlgebra.dualLeftAction ℂ A (f r) (dualTwistedShift r (⇑g) p'))
        (((phaseMeasure μG).restrict s).prod (phaseMeasure μG)) :=
      hmeas_prod.mono_measure (Measure.prod_mono (Measure.restrict_le_self (s := s)) le_rfl)
    rw [integrable_prod_iff' hms]
    have hslice_ae : ∀ r, (dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r g) :
          G × PontryaginDual G → StrongDual ℂ A) =ᵐ[phaseMeasure μG]
        fun p' ↦ BanachAlgebra.dualLeftAction ℂ A (f r) (dualTwistedShift r (⇑g) p') := fun r ↦ by
      filter_upwards [coeFn_dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r g),
        coeFn_dualTwistedShiftLp μG q r g] with p' h1 h2; rw [h1, h2]
    refine ⟨.of_forall fun r ↦ integrableOn_of_memLp_fin μG ((Lp.memLp _).ae_eq (hslice_ae r)) hμs,
      Integrable.mono' ((L1.integrable_coeFn f).norm.const_mul
        ((phaseMeasure μG s).toReal ^ (1 - q.toReal⁻¹) * ‖g‖))
        (hms.norm.comp_measurePreserving (Measure.measurePreserving_swap
          (μ := phaseMeasure μG) (ν := (phaseMeasure μG).restrict s))).integral_prod_right'
        (.of_forall fun r ↦ ?_)⟩
    rw [Real.norm_of_nonneg (setIntegral_nonneg hs fun _ _ ↦ norm_nonneg _)]
    have h1 := setIntegral_norm_le_fin μG ((Lp.memLp _).ae_eq (hslice_ae r)) hμs
    have h2 : (eLpNorm
        (fun p' ↦ BanachAlgebra.dualLeftAction ℂ A (f r) (dualTwistedShift r (⇑g) p'))
        q (phaseMeasure μG)).toReal ≤ ‖f r‖ * ‖g‖ := by
      rw [← eLpNorm_congr_ae (hslice_ae r), ← Lp.norm_def]
      exact (norm_dualLeftActionLp_le μG q (f r) _).trans_eq (by rw [LinearIsometry.norm_map])
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  have hcov : ∀ p', (∫ r, BanachAlgebra.dualLeftAction ℂ A (f r) (dualTwistedShift r (⇑g) p')
        ∂phaseMeasure μG) =
      ∫ p, BanachAlgebra.dualLeftAction ℂ A (twistedLeftTranslate p' (⇑f) p) (g p)
        ∂phaseMeasure μG := fun p' ↦ by
    have hmp : MeasurePreserving (MeasurableEquiv.mulRight p')
        (phaseMeasure μG) (phaseMeasure μG) := measurePreserving_mul_right (phaseMeasure μG) p'
    rw [← hmp.integral_comp' (g := fun p ↦
      BanachAlgebra.dualLeftAction ℂ A (twistedLeftTranslate p' (⇑f) p) (g p))]
    congr 1; funext r
    change _ = BanachAlgebra.dualLeftAction ℂ A (twistedLeftTranslate p' (⇑f) (r * p')) (g (r * p'))
    rw [twistedLeftTranslate_apply, dualTwistedShift_apply, mul_inv_cancel_right,
      show (r * p').2 * p'.2⁻¹ = r.2 by rw [Prod.snd_mul, mul_inv_cancel_right], mul_comm r p']
    ext x; simp [BanachAlgebra.dualLeftAction_apply, mul_smul_comm]
  refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := phaseMeasure μG)
    (fun s _ hμs ↦ integrableOn_of_memLp_fin μG (Lp.memLp _) hμs)
    (fun s hs hμs ↦
      (hint_prod_on hs hμs).integral_prod_left.congr (.of_forall fun p' ↦ hcov p'))
    fun s hs hμs ↦ ?_
  change setIntegralDualLpCLM μG q hs hμs (oplusOp μG q hq1 hq f g) = _
  rw [oplusOp_def, ← (setIntegralDualLpCLM μG q hs hμs).integral_comp_comm
    (integrable_dualLeftAction_dualTwistedShiftLp μG hq f g)]
  have hstep : (fun r ↦ setIntegralDualLpCLM μG q hs hμs
        (dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r g))) =
      fun r ↦ ∫ p' in s, BanachAlgebra.dualLeftAction ℂ A (f r) (dualTwistedShift r (⇑g) p')
        ∂phaseMeasure μG := funext fun r ↦ setIntegral_congr_ae hs <| by
    filter_upwards [coeFn_dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r g),
      coeFn_dualTwistedShiftLp μG q r g] with p' hp1 hp2 _; rw [hp1, hp2]
  rw [hstep, ← integral_integral_swap (hint_prod_on hs hμs)]
  congr 1; funext p'; exact hcov p'

/-- Adjoint identity for `dualTwistedShiftLp` and `twistedRightTranslateLp`:
$\langle T^t_r \nu, h \rangle = \langle \nu, \tilde{h}_r \rangle$. -/
theorem lpDualPairing_twistedRightTranslateLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (r : G × PontryaginDual G) (h : Lp (StrongDual ℂ E) q (phaseMeasure μG))
    (ν : Lp E p (phaseMeasure μG)) :
    lpDualPairing μG p q hpq h (twistedRightTranslateLp μG p r ν) =
      lpDualPairing μG p q hpq (dualTwistedShiftLp μG q r h) ν := by
  rw [lpDualPairing_apply, lpDualPairing_apply]
  have hL : (fun z ↦ (h z) (twistedRightTranslateLp μG p r ν z)) =ᵐ[phaseMeasure μG]
      fun z ↦ (h z) (twistedRightTranslate r (⇑ν) z) := by
    filter_upwards [coeFn_twistedRightTranslateLp μG p r ν] with z hz; rw [hz]
  have hR : (fun w ↦ (dualTwistedShiftLp μG q r h w) (ν w)) =ᵐ[phaseMeasure μG]
      fun w ↦ (dualTwistedShift r (⇑h) w) (ν w) := by
    filter_upwards [coeFn_dualTwistedShiftLp μG q r h] with w hw; rw [hw]
  rw [integral_congr_ae hL, integral_congr_ae hR]
  have hmp : MeasurePreserving (MeasurableEquiv.mulRight r)
      (phaseMeasure μG) (phaseMeasure μG) := measurePreserving_mul_right (phaseMeasure μG) r
  rw [← hmp.integral_comp' (g := fun z ↦ (h z) (twistedRightTranslate r (⇑ν) z))]
  congr 1; ext w
  change (h (w * r)) (twistedRightTranslate r (⇑ν) (w * r)) = _
  rw [twistedRightTranslate_apply, dualTwistedShift_apply, mul_inv_cancel_right,
    Prod.fst_mul, mul_inv_cancel_right, map_smul]; rfl

/-- Duality identity (`CWM.tex:362`, Remark 4.4): for $\nu \in L^p(G \times \widehat{G}; A)$,
$f \in L^1(G \times \widehat{G}; A)$, and $h \in L^{p'}(G \times \widehat{G}; A^*)$
($1 < p < \infty$), $\langle \nu \times f, h \rangle = \langle \nu, f \oplus h \rangle$. -/
theorem lpDualPairing_twistedConvLpRight [CompleteSpace A] (μG : Measure G) [μG.IsHaarMeasure]
    (p p' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ p')] (hpq : p.HolderConjugate p')
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (ν : Lp A p (phaseMeasure μG)) (f : Lp A 1 (phaseMeasure μG))
    (h : Lp (StrongDual ℂ A) p' (phaseMeasure μG)) :
    lpDualPairing μG p p' hpq h (twistedConvLpRight μG p ν f) =
      lpDualPairing μG p p' hpq (oplusOp μG p'
        (hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp))
        (hpq.symm.lt_top_iff_one_lt.mpr hp1).ne f h) ν := by
  have hp' : p' ≠ ∞ := (hpq.symm.lt_top_iff_one_lt.mpr hp1).ne
  rw [twistedConvLpRight_def, oplusOp_def,
    ← (lpDualPairing μG p p' hpq h).integral_comp_comm
      (integrable_rightMul_twistedRightTranslateLp μG hp ν f),
    ← lpToDualOfDualLp_apply μG p p' hpq hp ν,
    ← (lpToDualOfDualLp μG p p' hpq hp ν).integral_comp_comm
      (integrable_dualLeftAction_dualTwistedShiftLp μG hp' f h)]
  congr 1; ext r
  change lpDualPairing μG p p' hpq h (rightMulLp μG p (f r) (twistedRightTranslateLp μG p r ν)) =
    lpDualPairing μG p p' hpq (dualLeftActionLp μG p' (f r) (dualTwistedShiftLp μG p' r h)) ν
  have hact :
      lpDualPairing μG p p' hpq h (rightMulLp μG p (f r) (twistedRightTranslateLp μG p r ν)) =
      lpDualPairing μG p p' hpq (dualLeftActionLp μG p' (f r) h)
        (twistedRightTranslateLp μG p r ν) := by
    rw [lpDualPairing_apply, lpDualPairing_apply]; refine integral_congr_ae ?_
    filter_upwards [coeFn_rightMulLp μG p (f r) (twistedRightTranslateLp μG p r ν),
      coeFn_dualLeftActionLp μG p' (f r) h] with z hz1 hz2
    rw [hz1, hz2, BanachAlgebra.dualLeftAction_apply]
  have hcomm : dualTwistedShiftLp μG p' r (dualLeftActionLp μG p' (f r) h) =
      dualLeftActionLp μG p' (f r) (dualTwistedShiftLp μG p' r h) := by
    apply Lp.ext; have hmp := measurePreserving_mul_right (phaseMeasure μG) r
    filter_upwards [coeFn_dualTwistedShiftLp μG p' r (dualLeftActionLp μG p' (f r) h),
      coeFn_dualLeftActionLp μG p' (f r) (dualTwistedShiftLp μG p' r h),
      hmp.quasiMeasurePreserving.ae (coeFn_dualLeftActionLp μG p' (f r) h),
      coeFn_dualTwistedShiftLp μG p' r h] with z h1 h2 h3 h4
    rw [h1, h2, dualTwistedShift_apply, h3, h4, dualTwistedShift_apply]
    ext x; simp [BanachAlgebra.dualLeftAction_apply]
  rw [hact, lpDualPairing_twistedRightTranslateLp, hcomm]

/-! ### Section 3: Definition 4.3 and Remark 4.4 (`reason`) — The $\divideontimes$ Action -/

/-- **Definition 4.3**: For $1 < p < \infty$ with conjugate exponent $p'$,
$\nu \in (L^{p'}(G \times \widehat{G}; A^*))^*$, and $f \in L^1(G \times \widehat{G}; A)$,
define $\nu \divideontimes f \in (L^{p'}(G \times \widehat{G}; A^*))^*$ by
$\langle \nu \divideontimes f, h \rangle := \nu(f \oplus h)$. -/
def divideontimesOp (μG : Measure G) [μG.IsHaarMeasure]
    (p p' : ℝ≥0∞) [Fact (1 ≤ p')] (hpq : p.HolderConjugate p')
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (ν : StrongDual ℂ (Lp (StrongDual ℂ A) p' (phaseMeasure μG)))
    (f : Lp A 1 (phaseMeasure μG)) :
    StrongDual ℂ (Lp (StrongDual ℂ A) p' (phaseMeasure μG)) :=
  ν.comp (oplusOpBilin μG p' (hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp))
    (hpq.symm.lt_top_iff_one_lt.mpr hp1).ne f)

/-- Evaluation formula for `divideontimesOp`. -/
@[simp]
theorem divideontimesOp_apply (μG : Measure G) [μG.IsHaarMeasure]
    (p p' : ℝ≥0∞) [Fact (1 ≤ p')] (hpq : p.HolderConjugate p')
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (ν : StrongDual ℂ (Lp (StrongDual ℂ A) p' (phaseMeasure μG)))
    (f : Lp A 1 (phaseMeasure μG)) (h : Lp (StrongDual ℂ A) p' (phaseMeasure μG)) :
    divideontimesOp μG p p' hpq hp1 hp ν f h =
      ν (oplusOp μG p' (hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp))
        (hpq.symm.lt_top_iff_one_lt.mpr hp1).ne f h) := by rfl

/-- **Remark 4.4 (`reason`)**: When $\nu \in L^p(G \times \widehat{G}; A)$ is embedded into
$(L^{p'}(G \times \widehat{G}; A^*))^*$ via `lpToDualOfDualLp`, the $\divideontimes$ action
coincides with right twisted convolution: $\nu \divideontimes f = \nu \times f$. -/
theorem remark_4_4_reason [CompleteSpace A] (μG : Measure G) [μG.IsHaarMeasure]
    (p p' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ p')] (hpq : p.HolderConjugate p')
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (g : Lp A p (phaseMeasure μG)) (f : Lp A 1 (phaseMeasure μG)) :
    divideontimesOp μG p p' hpq hp1 hp (lpToDualOfDualLp μG p p' hpq hp g) f =
      lpToDualOfDualLp μG p p' hpq hp (twistedConvLpRight μG p g f) := by
  ext h
  rw [divideontimesOp_apply, lpToDualOfDualLp_apply, lpToDualOfDualLp_apply]
  exact (lpDualPairing_twistedConvLpRight μG p p' hpq hp1 hp g f h).symm

end OplusOp

/-! ### Section 4: Proposition 4.5 (`prop`) — Commutation with $\Lambda_a T^t_{(x, \chi)}$ -/

section CommutativeMultipliers

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedCommRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

private lemma leftMulLp_eq_rightMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) :
    leftMulLp μG q a = rightMulLp μG q a := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_leftMulLp μG q a f, coeFn_rightMulLp μG q a f] with z h1 h2
  rw [h1, h2, mul_comm]

private def elemTensorRightCLM (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (φ : Lp ℂ q (phaseMeasure μG)) :
    A →L[ℂ] Lp A q (phaseMeasure μG) :=
  LinearMap.mkContinuous
    ({ toFun := elemTensorLp μG q φ
       map_add' := fun a b ↦ by
         apply Lp.ext
         filter_upwards [coeFn_elemTensorLp μG q φ (a + b),
           Lp.coeFn_add (elemTensorLp μG q φ a) (elemTensorLp μG q φ b),
           coeFn_elemTensorLp μG q φ a, coeFn_elemTensorLp μG q φ b] with z h1 h2 h3 h4
         rw [h1, h2, Pi.add_apply, h3, h4, smul_add]
       map_smul' := fun c a ↦ by
         apply Lp.ext
         filter_upwards [coeFn_elemTensorLp μG q φ (c • a),
           Lp.coeFn_smul c (elemTensorLp μG q φ a), coeFn_elemTensorLp μG q φ a] with z h1 h2 h3
         rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_comm] } :
      A →ₗ[ℂ] Lp A q (phaseMeasure μG))
    ‖φ‖ (fun a ↦ (norm_elemTensorLp μG q φ a).le)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
private lemma elemTensorRightCLM_apply (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (φ : Lp ℂ q (phaseMeasure μG)) (a : A) :
    elemTensorRightCLM μG q φ a = elemTensorLp μG q φ a := rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
private lemma twistedRightTranslateLp_elemTensorLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (z : G × PontryaginDual G) (φ : Lp ℂ q (phaseMeasure μG)) (a : A) :
    twistedRightTranslateLp μG q z (elemTensorLp μG q φ a) =
      elemTensorLp μG q (twistedRightTranslateLp μG q z φ) a := by
  apply Lp.ext; have hmp := measurePreserving_mul_right (phaseMeasure μG) z⁻¹
  filter_upwards [coeFn_twistedRightTranslateLp μG q z (elemTensorLp μG q φ a),
    hmp.quasiMeasurePreserving.ae (coeFn_elemTensorLp μG q φ a),
    coeFn_elemTensorLp μG q (twistedRightTranslateLp μG q z φ) a,
    coeFn_twistedRightTranslateLp μG q z φ] with w h1 h2 h3 h4
  rw [h1, twistedRightTranslate_apply, h2, h3, h4, twistedRightTranslate_apply,
    smul_eq_mul, smul_smul]

/-- **Proposition 4.5 (`prop`)**: Let $A$ be a commutative complex Banach algebra with an
approximate identity and $1 \le p < \infty$. A continuous linear operator
$T : L^1(G \times \widehat{G}; A) \to L^p(G \times \widehat{G}; A)$ is a Weyl multiplier if and
only if it commutes with $\Lambda_a T^t_{(x, \chi)}$ for all $a \in A$ and
$(x, \chi) \in G \times \widehat{G}$. -/
theorem prop_4_5_weylMultiplier_iff (μG : Measure G) [μG.IsHaarMeasure]
    (hA : HasApproxIdentity A) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A p (phaseMeasure μG)) :
    IsWeylMultiplier μG p T ↔
      ∀ (a : A) (z : G × PontryaginDual G),
        T.comp ((leftMulLp μG 1 a).comp
          (twistedRightTranslateLp μG 1 z).toLinearIsometry.toContinuousLinearMap) =
        ((leftMulLp μG p a).comp
          (twistedRightTranslateLp μG p z).toLinearIsometry.toContinuousLinearMap).comp T := by
  constructor
  · intro hT a z
    rw [isWeylMultiplier_iff] at hT; ext f
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [leftMulLp_eq_rightMulLp μG 1 a, hT.2 a, hT.1 z, ← leftMulLp_eq_rightMulLp μG p a]
  · intro hcomm
    have hleft : ∀ (a : A) (f : Lp A 1 (phaseMeasure μG)),
        T (leftMulLp μG 1 a f) = leftMulLp μG p a (T f) := fun a f ↦ by
      simpa using DFunLike.congr_fun (hcomm a 1) f
    rw [isWeylMultiplier_iff]
    refine ⟨fun z ↦ ?_, fun a f ↦ by
      rw [← leftMulLp_eq_rightMulLp μG 1 a, ← leftMulLp_eq_rightMulLp μG p a]; exact hleft a f⟩
    suffices hclm : T.comp (twistedRightTranslateLp μG 1 z).toLinearIsometry.toContinuousLinearMap =
        (twistedRightTranslateLp μG p z).toLinearIsometry.toContinuousLinearMap.comp T from
      fun f ↦ DFunLike.congr_fun hclm f
    refine continuousLinearMap_ext_elemTensorLp μG (by simp : (1 : ℝ≥0∞) ≠ ∞) fun φ a ↦ ?_
    obtain ⟨l, hl, hL, _⟩ := (hasApproxIdentity_iff A).mp hA; have : l.NeBot := hl
    have hten1 : Tendsto
        (fun e ↦ T (leftMulLp μG 1 e (twistedRightTranslateLp μG 1 z (elemTensorLp μG 1 φ a))))
        l (𝓝 (T (twistedRightTranslateLp μG 1 z (elemTensorLp μG 1 φ a)))) := by
      refine (T.continuous.tendsto _).comp ?_
      rw [show (fun e ↦ leftMulLp μG 1 e (twistedRightTranslateLp μG 1 z (elemTensorLp μG 1 φ a))) =
          fun e ↦ elemTensorRightCLM μG 1 (twistedRightTranslateLp μG 1 z φ) (e * a) from
        funext fun e ↦ by
          rw [← leftMulTwistedTranslateLp_apply, leftMulTwistedTranslateLp_elemTensorLp]; rfl,
        twistedRightTranslateLp_elemTensorLp]
      exact ((elemTensorRightCLM μG 1 (twistedRightTranslateLp μG 1 z φ)).continuous.tendsto a).comp
        (hL a)
    have hten2 : Tendsto
        (fun e ↦ T (leftMulLp μG 1 e (twistedRightTranslateLp μG 1 z (elemTensorLp μG 1 φ a))))
        l (𝓝 (twistedRightTranslateLp μG p z (T (elemTensorLp μG 1 φ a)))) := by
      rw [show (fun e ↦ T (leftMulLp μG 1 e
            (twistedRightTranslateLp μG 1 z (elemTensorLp μG 1 φ a)))) =
          fun e ↦ twistedRightTranslateLp μG p z (T (elemTensorRightCLM μG 1 φ (e * a))) from
        funext fun e ↦ by
          have hce := DFunLike.congr_fun (hcomm e z) (elemTensorLp μG 1 φ a)
          simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry] at hce
          rw [hce, leftMulLp_twistedRightTranslateLp, ← hleft e (elemTensorLp μG 1 φ a),
            elemTensorRightCLM_apply]
          simpa using congrArg (fun x ↦ twistedRightTranslateLp μG p z (T x))
            (leftMulTwistedTranslateLp_elemTensorLp μG 1 e a 1 φ)]
      exact (((twistedRightTranslateLp μG p z).continuous.comp T.continuous).tendsto _).comp
        (((elemTensorRightCLM μG 1 φ).continuous.tendsto a).comp (hL a))
    exact tendsto_nhds_unique hten1 hten2

/-! ### Section 5: Theorem 4.6 (`main`, Main Theorem 2) and Non-Vacuity Witness -/

private lemma dualTwistedShiftLp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (s z : G × PontryaginDual G) (h : Lp E q (phaseMeasure μG)) :
    (z.2 s.1 : ℂ) • dualTwistedShiftLp μG q (s * z) h =
      dualTwistedShiftLp μG q s (dualTwistedShiftLp μG q z h) := by
  apply Lp.ext; have hmp := measurePreserving_mul_right (phaseMeasure μG) s
  filter_upwards [Lp.coeFn_smul (z.2 s.1 : ℂ) (dualTwistedShiftLp μG q (s * z) h),
    coeFn_dualTwistedShiftLp μG q (s * z) h,
    coeFn_dualTwistedShiftLp μG q s (dualTwistedShiftLp μG q z h),
    hmp.quasiMeasurePreserving.ae (coeFn_dualTwistedShiftLp μG q z h)] with p' h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h2, h3, dualTwistedShift_apply, dualTwistedShift_apply, h4,
    dualTwistedShift_apply, smul_smul, smul_smul, mul_assoc]
  congr 1
  simp only [Prod.snd_mul, Prod.fst_mul, PontryaginDual.mul_apply, map_mul, Circle.coe_mul]; ring

private lemma oplusOp_twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (z : G × PontryaginDual G) (f : Lp A 1 (phaseMeasure μG))
    (h : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    oplusOp μG q hq1 hq (twistedRightTranslateLp μG 1 z f) h =
      oplusOp μG q hq1 hq f (dualTwistedShiftLp μG q z h) := by
  rw [oplusOp_def, oplusOp_def, integral_congr_ae
    (by filter_upwards [coeFn_twistedRightTranslateLp μG 1 z f] with r hr; rw [hr])]
  have hmp : MeasurePreserving (MeasurableEquiv.mulRight z)
      (phaseMeasure μG) (phaseMeasure μG) := measurePreserving_mul_right (phaseMeasure μG) z
  rw [← hmp.integral_comp' (g := fun r ↦ dualLeftActionLp μG q (twistedRightTranslate z (⇑f) r)
    (dualTwistedShiftLp μG q r h))]
  congr 1; funext s
  change dualLeftActionLp μG q (twistedRightTranslate z (⇑f) (s * z))
      (dualTwistedShiftLp μG q (s * z) h) = _
  rw [twistedRightTranslate_apply, mul_inv_cancel_right, Prod.fst_mul, mul_inv_cancel_right,
    dualLeftActionLp_smul, smul_apply, ← map_smul, dualTwistedShiftLp_comp]

private lemma oplusOp_leftMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞)
    (a : A) (f : Lp A 1 (phaseMeasure μG))
    (h : Lp (StrongDual ℂ A) q (phaseMeasure μG)) :
    oplusOp μG q hq1 hq (leftMulLp μG 1 a f) h =
      oplusOp μG q hq1 hq f (dualLeftActionLp μG q a h) := by
  rw [oplusOp_def, oplusOp_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_leftMulLp μG 1 a f] with r hr
  rw [hr]; apply Lp.ext; have hmp := measurePreserving_mul_right (phaseMeasure μG) r
  filter_upwards [coeFn_dualLeftActionLp μG q (a * f r) (dualTwistedShiftLp μG q r h),
    coeFn_dualTwistedShiftLp μG q r h,
    coeFn_dualLeftActionLp μG q (f r) (dualTwistedShiftLp μG q r (dualLeftActionLp μG q a h)),
    coeFn_dualTwistedShiftLp μG q r (dualLeftActionLp μG q a h),
    hmp.quasiMeasurePreserving.ae (coeFn_dualLeftActionLp μG q a h)] with z h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, dualTwistedShift_apply, dualTwistedShift_apply, h5]
  ext b; simp only [BanachAlgebra.dualLeftAction_apply, FunLike.coe_smul, Pi.smul_apply]
  congr 2; rw [mul_assoc, mul_comm a (f r), ← mul_assoc]

/-- **Theorem 4.6 (`main`, Main Theorem 2)**: Let $A$ be a commutative complex Banach algebra
with a bounded approximate identity, $1 < p < \infty$ with conjugate exponent $p'$, and
$T : L^1(G \times \widehat{G}; A) \to L^p(G \times \widehat{G}; A)$ a continuous linear operator.
Then the following four statements are equivalent:

1. $T$ is a Weyl multiplier.
2. $T (\Lambda_a T^t_{(x, \chi)}) = (\Lambda_a T^t_{(x, \chi)}) T$ for all $a \in A$ and
   $(x, \chi) \in G \times \widehat{G}$.
3. $T(f \times g) = (T f) \times g$ for all $f, g \in L^1(G \times \widehat{G}; A)$.
4. There exists $\nu \in (L^{p'}(G \times \widehat{G}; A^*))^*$ such that
   $T f = \nu \divideontimes f$ (under the canonical embedding `lpToDualOfDualLp`) for all
   $f \in L^1(G \times \widehat{G}; A)$. -/
theorem theorem_4_6_main [CompleteSpace A] (μG : Measure G) [μG.IsHaarMeasure]
    (hA : HasBoundedApproxIdentity A)
    (p p' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ p')] (hpq : p.HolderConjugate p')
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A p (phaseMeasure μG)) :
    List.TFAE
      [ IsWeylMultiplier μG p T
      , ∀ (a : A) (z : G × PontryaginDual G),
          T.comp ((leftMulLp μG 1 a).comp
            (twistedRightTranslateLp μG 1 z).toLinearIsometry.toContinuousLinearMap) =
          ((leftMulLp μG p a).comp
            (twistedRightTranslateLp μG p z).toLinearIsometry.toContinuousLinearMap).comp T
      , ∀ f g : Lp A 1 (phaseMeasure μG),
          T (twistedConvLp μG f g) = twistedConvLpRight μG p (T f) g
      , ∃ ν : StrongDual ℂ (Lp (StrongDual ℂ A) p' (phaseMeasure μG)),
          ∀ f : Lp A 1 (phaseMeasure μG),
            lpToDualOfDualLp μG p p' hpq hp (T f) = divideontimesOp μG p p' hpq hp1 hp ν f ] := by
  have hp'1 : 1 < p' := hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp)
  have hp' : p' ≠ ∞ := (hpq.symm.lt_top_iff_one_lt.mpr hp1).ne
  tfae_have 1 ↔ 2 := prop_4_5_weylMultiplier_iff μG hA.hasApproxIdentity p T
  tfae_have 1 → 3 := fun hT f g ↦ isWeylMultiplier_map_twistedConv μG hT f g
  tfae_have 3 → 4 := by
    intro hconv
    obtain ⟨C, l, hC, hl, hbd, hL, _⟩ := exists_twistedBoundedApproxId μG hA
    have : l.NeBot := hl; set M : ℝ := ‖T‖ * C + 1; have hM_pos : 0 < M := by positivity
    let s : Set (Lp (StrongDual ℂ A) p' (phaseMeasure μG)) := Metric.closedBall 0 M⁻¹
    have hK_comp : IsCompact (WeakDual.polar ℂ s) :=
      WeakDual.isCompact_polar (𝕜 := ℂ) (Metric.closedBall_mem_nhds 0 (inv_pos.mpr hM_pos))
    let Ψ : Lp A 1 (phaseMeasure μG) → WeakDual ℂ (Lp (StrongDual ℂ A) p' (phaseMeasure μG)) :=
      fun g ↦ StrongDual.toWeakDual (lpToDualOfDualLp μG p p' hpq hp (T g))
    have hΨ_mem : ∀ᶠ g in l, Ψ g ∈ WeakDual.polar ℂ s := by
      filter_upwards [hbd] with g hg; rw [WeakDual.polar_def]; intro h hh
      have hh_norm : ‖h‖ ≤ M⁻¹ := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hh
      change ‖lpToDualOfDualLp μG p p' hpq hp (T g) h‖ ≤ 1
      calc ‖lpToDualOfDualLp μG p p' hpq hp (T g) h‖
          ≤ ‖T g‖ * ‖h‖ := by
            simpa only [LinearIsometry.norm_map] using
              ContinuousLinearMap.le_opNorm (lpToDualOfDualLp μG p p' hpq hp (T g)) h
        _ ≤ (‖T‖ * ‖g‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm T g) (norm_nonneg _)
        _ ≤ (‖T‖ * C) * M⁻¹ := mul_le_mul (mul_le_mul_of_nonneg_left hg (norm_nonneg T)) hh_norm
            (norm_nonneg _) (mul_nonneg (norm_nonneg T) hC)
        _ ≤ M * M⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hM_pos.le)
        _ = 1 := mul_inv_cancel₀ hM_pos.ne'
    have : (Filter.map Ψ l).NeBot := Filter.map_neBot
    obtain ⟨ν₀, _, hν₀_cl⟩ := hK_comp.exists_clusterPt (f := Filter.map Ψ l)
      (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr hΨ_mem))
    refine ⟨StrongDual.toWeakDual.symm ν₀, fun f ↦ ?_⟩
    ext h; rw [lpToDualOfDualLp_apply, divideontimesOp_apply]
    set u := oplusOp μG p' hp'1 hp' f h
    have hten_val : Tendsto (fun w : WeakDual ℂ (Lp (StrongDual ℂ A) p' (phaseMeasure μG)) ↦ w u)
        (Filter.map Ψ l) (𝓝 (lpDualPairing μG p p' hpq h (T f))) := by
      rw [tendsto_map'_iff]
      refine ((((lpDualPairing μG p p' hpq h).continuous.comp T.continuous).tendsto f).comp
        (hL 1 (by simp) f)).congr fun g ↦ ?_
      change lpDualPairing μG p p' hpq h (T (twistedConvLpLeft μG 1 g f)) =
        (StrongDual.toWeakDual (lpToDualOfDualLp μG p p' hpq hp (T g))) u
      rw [← twistedConvLp_def, hconv g f,
        lpDualPairing_twistedConvLpRight μG p p' hpq hp1 hp (T g) f h,
        StrongDual.toWeakDual_apply, lpToDualOfDualLp_apply]
    exact (eq_of_nhds_neBot
      ((hν₀_cl.map (WeakDual.eval_continuous u).continuousAt tendsto_map).mono hten_val).neBot).symm
  tfae_have 4 → 1 := by
    rintro ⟨ν, hν⟩; rw [isWeylMultiplier_iff]; refine ⟨fun z f ↦ ?_, fun a f ↦ ?_⟩
    · rw [← sub_eq_zero, ← lpDualPairing_eq_zero_iff μG p p' hpq hp]; intro h
      rw [map_sub, sub_eq_zero, lpDualPairing_twistedRightTranslateLp]
      have h1 : lpDualPairing μG p p' hpq h (T (twistedRightTranslateLp μG 1 z f)) =
          ν (oplusOp μG p' hp'1 hp' (twistedRightTranslateLp μG 1 z f) h) := by
        simpa using DFunLike.congr_fun (hν (twistedRightTranslateLp μG 1 z f)) h
      have h2 : lpDualPairing μG p p' hpq (dualTwistedShiftLp μG p' z h) (T f) =
          ν (oplusOp μG p' hp'1 hp' f (dualTwistedShiftLp μG p' z h)) := by
        simpa using DFunLike.congr_fun (hν f) (dualTwistedShiftLp μG p' z h)
      rw [h1, h2, oplusOp_twistedRightTranslateLp]
    · rw [← leftMulLp_eq_rightMulLp μG 1 a, ← leftMulLp_eq_rightMulLp μG p a,
        ← sub_eq_zero, ← lpDualPairing_eq_zero_iff μG p p' hpq hp]; intro h
      rw [map_sub, sub_eq_zero]
      have hact : lpDualPairing μG p p' hpq h (leftMulLp μG p a (T f)) =
          lpDualPairing μG p p' hpq (dualLeftActionLp μG p' a h) (T f) := by
        rw [lpDualPairing_apply, lpDualPairing_apply]; refine integral_congr_ae ?_
        filter_upwards [coeFn_leftMulLp μG p a (T f),
          coeFn_dualLeftActionLp μG p' a h] with z hz1 hz2
        rw [hz1, hz2, BanachAlgebra.dualLeftAction_apply, mul_comm]
      have h1 : lpDualPairing μG p p' hpq h (T (leftMulLp μG 1 a f)) =
          ν (oplusOp μG p' hp'1 hp' (leftMulLp μG 1 a f) h) := by
        simpa using DFunLike.congr_fun (hν (leftMulLp μG 1 a f)) h
      have h2 : lpDualPairing μG p p' hpq (dualLeftActionLp μG p' a h) (T f) =
          ν (oplusOp μG p' hp'1 hp' f (dualLeftActionLp μG p' a h)) := by
        simpa using DFunLike.congr_fun (hν f) (dualLeftActionLp μG p' a h)
      rw [hact, h1, h2, oplusOp_leftMulLp]
  tfae_finish

end CommutativeMultipliers

section NonVacuityWitness

/-- Non-vacuity witness for **Theorem 4.6** on the non-trivial locally compact abelian group
$G = \mathbb{T}$ (`Circle`), non-field commutative complex Banach algebra $A = \mathbb{C}^2$
(`Fin 2 → ℂ`, which has zero divisors and bounded approximate identity), and $p = p' = 2$: there
exists a nonzero Weyl multiplier $T : L^1(\mathbb{T} \times \widehat{\mathbb{T}}; \mathbb{C}^2) \to
L^2(\mathbb{T} \times \widehat{\mathbb{T}}; \mathbb{C}^2)$ (right twisted convolution with a
nonzero $L^2$ indicator function) satisfying all four equivalent conditions of
`theorem_4_6_main`. -/
theorem theorem_4_6_nonvacuous_witness :
    let _ : MeasurableSpace Circle := borel Circle
    have : BorelSpace Circle := ⟨rfl⟩
    let μG : Measure Circle := Measure.haar
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
    ∃ (T : Lp (Fin 2 → ℂ) 1 (phaseMeasure μG) →L[ℂ] Lp (Fin 2 → ℂ) 2 (phaseMeasure μG)),
      T ≠ 0 ∧
      IsWeylMultiplier μG 2 T ∧
      (∀ (a : Fin 2 → ℂ) (z : Circle × PontryaginDual Circle),
        T.comp ((leftMulLp μG 1 a).comp
          (twistedRightTranslateLp μG 1 z).toLinearIsometry.toContinuousLinearMap) =
        ((leftMulLp μG 2 a).comp
          (twistedRightTranslateLp μG 2 z).toLinearIsometry.toContinuousLinearMap).comp T) ∧
      (∀ f g : Lp (Fin 2 → ℂ) 1 (phaseMeasure μG),
        T (twistedConvLp μG f g) = twistedConvLpRight μG 2 (T f) g) ∧
      (∃ ν : StrongDual ℂ (Lp (StrongDual ℂ (Fin 2 → ℂ)) 2 (phaseMeasure μG)),
        ∀ f : Lp (Fin 2 → ℂ) 1 (phaseMeasure μG),
          lpToDualOfDualLp μG 2 2 hpq (by norm_num) (T f) =
            divideontimesOp μG 2 2 hpq (by norm_num) (by norm_num) ν f) := by
  intro _ _ μG _ hpq
  obtain ⟨K, hK_comp, h1K, _⟩ := exists_compact_subset isOpen_univ
    (Set.mem_univ (1 : Circle × PontryaginDual Circle))
  have hμK_pos : 0 < phaseMeasure μG K :=
    (isOpen_interior.measure_pos (phaseMeasure μG) ⟨1, h1K⟩).trans_le (measure_mono interior_subset)
  have hμK_lt : phaseMeasure μG K < ∞ := hK_comp.measure_lt_top
  set g₀ : Lp (Fin 2 → ℂ) 2 (phaseMeasure μG) :=
    indicatorConstLp 2 hK_comp.isClosed.measurableSet hμK_lt.ne (1 : Fin 2 → ℂ)
  have hg₀_ne : g₀ ≠ 0 := by
    have hnorm : ‖g₀‖ = (phaseMeasure μG K).toReal ^ (1 / (2 : ℝ≥0∞).toReal) := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, Measure.real]
    have hpos := ENNReal.toReal_pos hμK_pos.ne' hμK_lt.ne
    exact norm_pos_iff.mp (hnorm ▸ Real.rpow_pos_of_pos hpos _)
  let T : Lp (Fin 2 → ℂ) 1 (phaseMeasure μG) →L[ℂ] Lp (Fin 2 → ℂ) 2 (phaseMeasure μG) :=
    LinearMap.mkContinuous
      ({ toFun := twistedConvLpRight μG 2 g₀
         map_add' := twistedConvLpRight_add_right μG (by norm_num) g₀
         map_smul' := fun c f ↦ twistedConvLpRight_smul_right μG c g₀ f } :
        Lp (Fin 2 → ℂ) 1 (phaseMeasure μG) →ₗ[ℂ] Lp (Fin 2 → ℂ) 2 (phaseMeasure μG))
      ‖g₀‖ (norm_twistedConvLpRight_le μG g₀)
  have h4 : ∃ ν : StrongDual ℂ (Lp (StrongDual ℂ (Fin 2 → ℂ)) 2 (phaseMeasure μG)),
      ∀ f : Lp (Fin 2 → ℂ) 1 (phaseMeasure μG),
        lpToDualOfDualLp μG 2 2 hpq (by norm_num) (T f) =
          divideontimesOp μG 2 2 hpq (by norm_num) (by norm_num) ν f :=
    ⟨lpToDualOfDualLp μG 2 2 hpq (by norm_num) g₀, fun f ↦
      (remark_4_4_reason μG 2 2 hpq (by norm_num) (by norm_num) g₀ f).symm⟩
  have htfae := theorem_4_6_main μG (hasBoundedApproxIdentity_of_normedRing (Fin 2 → ℂ))
    2 2 hpq (by norm_num) (by norm_num) T
  have hT_ne : T ≠ 0 := by
    intro h0
    obtain ⟨_, l, _, hl, _, _, hR⟩ := exists_twistedBoundedApproxId μG
      (hasBoundedApproxIdentity_of_normedRing (Fin 2 → ℂ))
    have : l.NeBot := hl
    have heq : ∀ f, twistedConvLpRight μG 2 g₀ f = 0 := fun f ↦ by
      change T f = 0; rw [h0, zero_apply]
    exact hg₀_ne (tendsto_nhds_unique (hR 2 (by norm_num) g₀)
      (tendsto_const_nhds.congr fun f ↦ (heq f).symm))
  exact ⟨T, hT_ne, (htfae.out 4 1).mp h4, (htfae.out 4 2).mp h4, (htfae.out 4 3).mp h4, h4⟩

end NonVacuityWitness

end Papers.arxiv_2410_09462
