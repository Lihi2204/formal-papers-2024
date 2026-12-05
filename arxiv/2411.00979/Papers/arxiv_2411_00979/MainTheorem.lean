module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v1, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.MainTheoremSetup

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2411_00979.ConvergenceCaseOne
import Papers.arxiv_2411_00979.MainTheoremCaseTwo

/-!
# Main Theorem Case 2 and Random-Index Output (`arXiv:2411.00979`)

Re-exports `MainTheoremSetup` (`supGmviGap`, history helpers, ghost sequence) and
`MainTheoremCaseTwo` (`integral_gmviGap_remAvgX_random_le`, `integral_supGmviGap_remAvgX_le`),
and formalizes random-index output results (`remWeightedGap`, `supRemWeightedGap`,
`gmviGap_remAvgXDet_le_remWeightedGap`, `integral_remWeightedGap_le`,
`integral_gmviGap_randIndex_{eq,eq_indep,le}`, and `integral_supGmviGap_randIndex_le`).

## Main declarations

- `remWeightedGap`, `supRemWeightedGap`, `upperSemicontinuousOn_remWeightedGap`,
  `exists_isMaxOn_remWeightedGap`, `bddAbove_remWeightedGap_image`: weighted average gap and its
  compact supremum attainment.
- `gmviGap_remAvgXDet_le_remWeightedGap`, `integral_gmviGap_randIndex_eq`,
  `integral_gmviGap_randIndex_eq_indep`: deterministic convexity bound and random-index gap
  identities.
- `integral_remWeightedGap_le`, `integral_gmviGap_randIndex_le`,
  `integrable_supRemWeightedGap`, `integral_supGmviGap_randIndex_le`: Theorem 1 Case 1 and Case 2
  random-index output bounds.

## Source correspondence (`arXiv:2411.00979v1`)

- Random-index output (`main.tex:558–566`): `remWeightedGap`, `supRemWeightedGap`,
  `gmviGap_remAvgXDet_le_remWeightedGap`, `integral_remWeightedGap_le`,
  `integral_gmviGap_randIndex_{eq,eq_indep,le}`, `integral_supGmviGap_randIndex_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section RandomizedIndexOutput

private lemma sum_fin_succ_eq_Icc (K : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin K, f (j.1 + 1) = ∑ i ∈ Finset.Icc 1 K, f i :=
  Finset.sum_bij (fun j _ ↦ j.1 + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ_inj.mp h)) (fun i hi ↦ ⟨⟨i - 1, by
      have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _, by
        have := Finset.mem_Icc.mp hi; dsimp; omega⟩) (fun _ _ ↦ rfl)

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted average gap `(A_K)⁻¹ ∑_{i=1}^K a_i * gmviGap F g (xSeq i) x` (`main.tex:561–565`). -/
@[expose] noncomputable def remWeightedGap (F : E → E) (g : E → ℝ) (a : ℕ → ℝ)
    (xSeq : ℕ → E) (K : ℕ) (x : E) : ℝ :=
  (remA a K)⁻¹ * ∑ i ∈ Finset.Icc 1 K, a i * gmviGap F g (xSeq i) x

theorem remWeightedGap_apply (F : E → E) (g : E → ℝ) (a : ℕ → ℝ) (xSeq : ℕ → E) (K : ℕ) (x : E) :
    remWeightedGap F g a xSeq K x =
      (remA a K)⁻¹ * ∑ i ∈ Finset.Icc 1 K, a i * gmviGap F g (xSeq i) x := rfl

/-- Supremum of `remWeightedGap F g a xSeq K` over `x ∈ domG`. -/
@[expose] noncomputable def supRemWeightedGap (domG : Set E) (F : E → E) (g : E → ℝ)
    (a : ℕ → ℝ) (xSeq : ℕ → E) (K : ℕ) : ℝ := sSup ((remWeightedGap F g a xSeq K) '' domG)

@[grind =] theorem supRemWeightedGap_apply (domG : Set E) (F : E → E) (g : E → ℝ)
    (a : ℕ → ℝ) (xSeq : ℕ → E) (K : ℕ) :
    supRemWeightedGap domG F g a xSeq K = sSup ((remWeightedGap F g a xSeq K) '' domG) := rfl

/-- Upper semicontinuity of `x ↦ remWeightedGap F g a xSeq K x` on `domG`. -/
theorem upperSemicontinuousOn_remWeightedGap {domG : Set E} {F : E → E} {g : E → ℝ}
    (hF : ContinuousOn F domG) (hg : LowerSemicontinuousOn g domG)
    {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) {K : ℕ} (hAK : 0 < remA a K) (xSeq : ℕ → E) :
    UpperSemicontinuousOn (remWeightedGap F g a xSeq K) domG := by
  classical
  have husc (s : Finset ℕ) : UpperSemicontinuousOn (fun x ↦ ∑ i ∈ s, a i * gmviGap F g (xSeq i) x)
      domG := by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const.upperSemicontinuousOn
    | @insert i s hi ih => simpa only [Finset.sum_insert hi, Function.comp_apply, Pi.mul_apply,
        id_eq] using ((continuous_const.mul continuous_id).comp_upperSemicontinuousOn
        (upperSemicontinuousOn_gmviGap hF hg (xSeq i)) fun _ _ h ↦
        mul_le_mul_of_nonneg_left h (ha_nn i)).add ih
  exact (continuous_const.mul continuous_id).comp_upperSemicontinuousOn (husc (Finset.Icc 1 K))
    fun _ _ h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hAK.le)

/-- Boundedness above and attainment of `supRemWeightedGap` on nonempty compact `domG`. -/
theorem exists_isMaxOn_remWeightedGap {domG : Set E} {F : E → E} {g : E → ℝ} (hne : domG.Nonempty)
    (hcomp : IsCompact domG) (hF : ContinuousOn F domG) (hg : LowerSemicontinuousOn g domG)
    {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) {K : ℕ} (hAK : 0 < remA a K) (xSeq : ℕ → E) :
    ∃ xStar ∈ domG, IsMaxOn (remWeightedGap F g a xSeq K) domG xStar :=
  (upperSemicontinuousOn_remWeightedGap hF hg ha_nn hAK xSeq).exists_isMaxOn hne hcomp

theorem bddAbove_remWeightedGap_image {domG : Set E} {F : E → E} {g : E → ℝ}
    (hcomp : IsCompact domG) (hF : ContinuousOn F domG) (hg : LowerSemicontinuousOn g domG)
    {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) {K : ℕ} (hAK : 0 < remA a K) (xSeq : ℕ → E) :
    BddAbove ((remWeightedGap F g a xSeq K) '' domG) :=
  (upperSemicontinuousOn_remWeightedGap hF hg ha_nn hAK xSeq).bddAbove_of_isCompact hcomp

omit mΩ in private lemma remXDet_mem_and_min {domG : Set E} {m : ℕ} (Fcomp : Fin m → E → E)
    {g ψ : E → ℝ} {x₀ : E} (hx₀ : x₀ ∈ domG) (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    (jSeq j'Seq : ℕ → Fin m)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u) (K : ℕ) :
    (∀ i ≤ K, remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq i ∈ domG) ∧
    (∀ i ∈ Finset.Icc 1 K, IsMinOn (remProxObj g ψ x₀
      (∑ l ∈ Finset.Icc 1 i, a l • remFhatDet domG Fcomp g ψ x₀ p a jSeq j'Seq l)
      (remA a i)) domG (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq i)) :=
  ⟨fun i _ ↦ (remXDet_mem_and_isMinOn (Fcomp := Fcomp) (p := p) hx₀ jSeq j'Seq hex ha_nn i).1,
   fun i hi ↦ remZDet_eq_sum (Fcomp := Fcomp) (p := p) .. ▸ (remXDet_mem_and_isMinOn
    (Fcomp := Fcomp) (p := p) hx₀ jSeq j'Seq hex ha_nn i).2 (Finset.mem_Icc.mp hi).1⟩

/-- Convexity inequality relating `remAvgXDet` gap to `remWeightedGap` (`main.tex:560`). -/
theorem gmviGap_remAvgXDet_le_remWeightedGap {domG : Set E} {F : E → E} {m : ℕ}
    {Fcomp : Fin m → E → E} {g ψ : E → ℝ} (hg_conv : ConvexOn ℝ domG g) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (jSeq j'Seq : ℕ → Fin m)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {K : ℕ} (hAK : 0 < remA a K) (x : E) :
    gmviGap F g (remAvgXDet domG Fcomp g ψ x₀ p a jSeq j'Seq K) x ≤
      remWeightedGap F g a (remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq) K x := by
  let xSeq := remXDet domG Fcomp g ψ x₀ p a jSeq j'Seq
  have hsum_a : ∑ i ∈ Finset.Icc 1 K, a i = remA a K := by clear hAK; induction K with
    | zero => simp | succ K ih => rw [icc_one_succ, Finset.sum_insert (by
        simp only [Finset.mem_Icc]; omega), remA_succ, ih]; ring
  let w : ℕ → ℝ := fun i ↦ a i / remA a K
  have hw_sum : ∑ i ∈ Finset.Icc 1 K, w i = 1 := by simp [w, ← Finset.sum_div, hsum_a, hAK.ne']
  have havg_eq : remAvgXDet domG Fcomp g ψ x₀ p a jSeq j'Seq K =
      ∑ i ∈ Finset.Icc 1 K, w i • xSeq i := by
    rw [remAvgXDet_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [w, xSeq]; rw [smul_smul, div_eq_inv_mul]
  have hg_le : g (remAvgXDet domG Fcomp g ψ x₀ p a jSeq j'Seq K) ≤
      ∑ i ∈ Finset.Icc 1 K, w i * g (xSeq i) := by
    simpa only [havg_eq, smul_eq_mul] using hg_conv.map_sum_le (fun i _ ↦ div_nonneg (ha_nn i)
      hAK.le) hw_sum fun i hi ↦ (remXDet_mem_and_min Fcomp hx₀ p ha_nn jSeq j'Seq hex K).1 i
      (Finset.mem_Icc.mp hi).2
  have hinner : ⟪F x, remAvgXDet domG Fcomp g ψ x₀ p a jSeq j'Seq K - x⟫_ℝ =
      ∑ i ∈ Finset.Icc 1 K, w i * ⟪F x, xSeq i - x⟫_ℝ := by
    rw [show remAvgXDet domG Fcomp g ψ x₀ p a jSeq j'Seq K - x = ∑ i ∈ Finset.Icc 1 K, w i •
      (xSeq i - x) by simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum,
        one_smul, havg_eq], inner_sum]; exact Finset.sum_congr rfl fun i _ ↦
      real_inner_smul_right ..
  rw [show remWeightedGap F g a xSeq K x = ∑ i ∈ Finset.Icc 1 K, w i * gmviGap F g (xSeq i) x by
      rw [remWeightedGap_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [w]; rw [div_eq_inv_mul, mul_assoc], gmviGap_apply, hinner, show g x =
      ∑ i ∈ Finset.Icc 1 K, w i * g x by rw [← Finset.sum_mul, hw_sum, one_mul]]
  simp only [gmviGap_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-- Exact random-index gap identity (`main.tex:561`) for a fixed sequence `xSeq`. -/
theorem integral_gmviGap_randIndex_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {F : E → E}
    {g : E → ℝ} {a : ℕ → ℝ} {K : ℕ} (xSeq : ℕ → E) (x : E) {idx : Ω → Fin K}
    (hidx_m : Measurable idx)
    (hidx_law : ∀ j : Fin K, μ.real (idx ⁻¹' {j}) = a (j.1 + 1) / remA a K) :
    ∫ ω, gmviGap F g (xSeq (idx ω + 1)) x ∂μ = remWeightedGap F g a xSeq K x := by
  rw [integral_real_comp_indep_fin (bot_le : (⊥ : MeasurableSpace Ω) ≤ mΩ) hidx_m (indep_bot_right
    (MeasurableSpace.comap idx inferInstance)) hidx_law (g := fun (j : Fin K) (_ : Ω) ↦ gmviGap F g
    (xSeq (j.1 + 1)) x) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul, remWeightedGap_apply, Finset.mul_sum,
    ← sum_fin_succ_eq_Icc]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Random-index gap identity (`main.tex:561`) for stochastic iterates `remX` and `idx ⟂ ℱp K`. -/
theorem integral_gmviGap_randIndex_eq_indep {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (domG : Set E) (F : E → E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (K : ℕ) (x : E) {idx : Ω → Fin K} (hidx_m : Measurable idx)
    (hidx_indep : Indep (MeasurableSpace.comap idx inferInstance) (ℱp K) μ)
    (hidx_law : ∀ j : Fin K, μ.real (idx ⁻¹' {j}) = a (j.1 + 1) / remA a K) :
    ∫ ω, gmviGap F g (remX domG Fcomp g ψ x₀ p a J J' (idx ω + 1) ω) x ∂μ =
      ∫ ω, remWeightedGap F g a (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K x ∂μ := by
  have := hs.isProbabilityMeasure
  let G : Fin K → Ω → ℝ := fun j ω ↦ gmviGap F g (remX domG Fcomp g ψ x₀ p a J J' (j.1 + 1) ω) x
  let fg : Fin K → HistType m K → ℝ := fun j u ↦ gmviGap F g (padX domG Fcomp g ψ x₀ p a K u
    (j.1 + 1)) x
  have hfac (j : Fin K) (ω : Ω) : G j ω = fg j (histMid K J J' ω) := by
    dsimp only [G, fg]; rw [((remDet_padMid K ω).1 j.2).1]
  have hG_i (j : Fin K) : Integrable (G j) μ := int_of_histMid hs (k := K) (G j) (fg j) (hfac j)
  rw [integral_real_comp_indep_fin (ℱp.le K) hidx_m hidx_indep hidx_law
      (fun j ↦ sm_histMid hs (k := K) (fg j) (hfac j)) hG_i,
    show ∑ j : Fin K, (a (j.1 + 1) / remA a K) * ∫ ω, G j ω ∂μ = ∫ ω, ∑ j : Fin K,
      (a (j.1 + 1) / remA a K) * G j ω ∂μ from by
        rw [integral_finsetSum Finset.univ fun j _ ↦ (hG_i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm]
  congr 1; ext ω; rw [remWeightedGap_apply, Finset.mul_sum, ← sum_fin_succ_eq_Icc]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [G]; ring

/-- **Theorem 1 Case 1 for Weighted Average Gap** (`main.tex:558–566`): direct bound on
`E[remWeightedGap ...]` shared by random-index and subset-average outputs. -/
theorem integral_remWeightedGap_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} (hsum : IsFiniteSumDecomp domG F Fcomp)
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) {pNorm qNorm g ψ : E → ℝ} {γ Lval : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hγ : 0 ≤ γ)
    (hg_sc : TauCeti.IsStronglyConvexWrt domG pNorm γ g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hdiff_x₀ : DifferentiableAt ℝ ψ x₀) (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {K : ℕ} (hK : 1 ≤ K) (ha_pos : ∀ i ∈ Finset.Icc 1 K, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ K →
      a i ^ 2 / (remA a i * γ + 1) ≤ (1 + q j / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1)))
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 K,
      25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤ (remA a (i - 1) * γ + 1) / 4)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {x : E} (hx : x ∈ domG) :
    ∫ ω, remWeightedGap F g a (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K x ∂μ ≤
      (bregmanDivergence ψ x x₀ - ((remA a K * γ + 1) / 4) *
        ∫ ω, pNorm (x - remX domG Fcomp g ψ x₀ p a J J' K ω) ^ 2 ∂μ) / remA a K := by
  have := hs.isProbabilityMeasure; have hAK := remA_pos_of_Icc ha_nn hK ha_pos
  have hint_wg := int_of_histMid hs (k := K) (fun ω ↦ remWeightedGap F g a (fun i ↦ remX domG
    Fcomp g ψ x₀ p a J J' i ω) K x) (fun u ↦ remWeightedGap F g a (padX domG Fcomp g ψ x₀ p a K u)
    K x) fun ω ↦ by
      simp only [remWeightedGap_apply]; refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
      rw [((remDet_padMid K ω).1 (Finset.mem_Icc.mp hi).2).1]
  have herr_int : ∀ i ∈ Finset.Icc 1 K, Integrable (fun ω ↦ remErr domG F Fcomp pNorm g ψ γ x₀ p a
    J J' (fun _ ↦ x) i ω) μ := fun i _ ↦ int_remErr hs domG F Fcomp pNorm g ψ γ x₀ a
      (integrable_const x) i
  have hpSq_int := int_of_histMid hs (k := K) (fun ω ↦ pNorm (x - remX domG Fcomp g ψ x₀ p a J J'
    K ω) ^ 2) (fun u ↦ pNorm (x - padX domG Fcomp g ψ x₀ p a K u K) ^ 2) fun ω ↦ by
      rw [((remDet_padMid K ω).1 le_rfl).1]
  have hsum_err_int := integrable_finsetSum (Finset.Icc 1 K) herr_int
  have hadd_int := hsum_err_int.add (integrable_const (bregmanDivergence ψ x x₀))
  have hmono_int := integral_mono (hint_wg.const_mul (remA a K)) (hadd_int.sub (hpSq_int.const_mul
    ((remA a K * γ + 1) / 2))) fun ω ↦ by
      change remA a K * remWeightedGap F g a (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K x ≤ _
      rw [remWeightedGap_apply, mul_inv_cancel_left₀ hAK.ne']
      have hxm := remXDet_mem_and_min Fcomp hx₀ p ha_nn (fun r ↦ J r ω) (fun r ↦ J' r ω) hex K
      simpa only [Pi.sub_def, Pi.add_apply, remX_apply, remErr_apply, remErrDet_apply,
        remFhat_apply] using sum_mul_gmviGap_le_err_sum hd.neg_left hmono hg_sc hψ_sc hx₀ hdiff_x₀
          ha_nn (remXDet_zero domG Fcomp g ψ x₀ p a _ _) hxm.1 hxm.2 hx
  have hs1 := integral_sub hadd_int (hpSq_int.const_mul ((remA a K * γ + 1) / 2))
  have hs2 := integral_add hsum_err_int (integrable_const (bregmanDivergence ψ x x₀))
  simp only [Pi.sub_def, Pi.add_apply] at hs1 hs2 hmono_int
  rw [integral_const_mul, hs1, hs2, integral_finsetSum _ herr_int, integral_const, probReal_univ,
    one_smul, integral_const_mul] at hmono_int
  have hmart0 : ∑ i ∈ Finset.Icc 1 K, ∫ ω, ⟪remMartingaleInc domG F Fcomp g ψ x₀ p a J J' i ω,
      x⟫_ℝ ∂μ = 0 := Finset.sum_eq_zero fun i hi ↦ integral_inner_remMartingaleInc_eq_zero_loc hs
    hsum hx₀ hp_pos ha_nn hex (Finset.mem_Icc.mp hi).1 stronglyMeasurable_const
    (integrable_const x)
  have herr_le := sum_integral_remErr_le hs hsum hd hγ hx₀ hp_pos hq_pos ha0 ha_nn hex hK
    (fun i hi ↦ (ha_pos i hi).ne') (integrable_const x) hpSq_int
  rw [hmart0, add_zero] at herr_le
  have hvar := sum_step_decay_var_le hs hγ hx₀ hp_pos hq_pos hlpq ha_nn hex hstep_growth (C := 5)
    (by norm_num) fun i hi ↦ by
      have hden : 0 < remA a i * γ + 1 := by have := remA_nonneg ha_nn i; nlinarith
      have hnn : 0 ≤ Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden.le
      calc ((10 / 3 : ℝ) * 5) * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1)
          = (50 / 3 : ℝ) * (Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1)) := by ring
        _ ≤ 25 * (Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = 25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) := by ring
        _ ≤ (remA a (i - 1) * γ + 1) / 4 := hstep_Lpq i hi
  simp only [varDecayInner_apply, stepNormSqTerm_apply] at hvar
  rw [le_div_iff₀ hAK]; linarith

/-- **Theorem 1 Case 1 for Random-Index Output** (`main.tex:558–566`). -/
theorem integral_gmviGap_randIndex_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} (hsum : IsFiniteSumDecomp domG F Fcomp)
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) {pNorm qNorm g ψ : E → ℝ} {γ Lval : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hγ : 0 ≤ γ)
    (hg_sc : TauCeti.IsStronglyConvexWrt domG pNorm γ g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hdiff_x₀ : DifferentiableAt ℝ ψ x₀) (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {K : ℕ} (hK : 1 ≤ K) (ha_pos : ∀ i ∈ Finset.Icc 1 K, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ K →
      a i ^ 2 / (remA a i * γ + 1) ≤ (1 + q j / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1)))
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 K,
      25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤ (remA a (i - 1) * γ + 1) / 4)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {x : E} (hx : x ∈ domG) {idx : Ω → Fin K} (hidx_m : Measurable idx)
    (hidx_indep : Indep (MeasurableSpace.comap idx inferInstance) (ℱp K) μ)
    (hidx_law : ∀ j : Fin K, μ.real (idx ⁻¹' {j}) = a (j.1 + 1) / remA a K) :
    ∫ ω, gmviGap F g (remX domG Fcomp g ψ x₀ p a J J' (idx ω + 1) ω) x ∂μ ≤
      (bregmanDivergence ψ x x₀ - ((remA a K * γ + 1) / 4) *
        ∫ ω, pNorm (x - remX domG Fcomp g ψ x₀ p a J J' K ω) ^ 2 ∂μ) / remA a K :=
  (integral_gmviGap_randIndex_eq_indep hs domG F Fcomp g ψ x₀ a K x hidx_m hidx_indep hidx_law).symm
    ▸ integral_remWeightedGap_le hs hsum hmono hd hγ hg_sc hψ_sc hx₀ hdiff_x₀ hp_pos hq_pos hlpq
      ha0 ha_nn hK ha_pos hstep_growth hstep_Lpq hex hx

omit mΩ in private lemma remWeightedGap_fac {m : ℕ} [NeZero m] (domG : Set E) (F : E → E)
    (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ)
    (J J' : ℕ → Ω → Fin m) (K : ℕ) : ∃ f : HistType m K → E → ℝ, ∀ ω x,
      remWeightedGap F g a (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K x =
        f (histMid K J J' ω) x :=
  ⟨fun u x ↦ remWeightedGap F g a (padX domG Fcomp g ψ x₀ p a K u) K x, fun ω x ↦ by
    simp only [remWeightedGap_apply]; exact congrArg ((remA a K)⁻¹ * ·)
      (Finset.sum_congr rfl fun i hi ↦ by rw [((remDet_padMid K ω).1 (Finset.mem_Icc.mp hi).2).1])⟩

/-- Bochner integrability of `supRemWeightedGap` for stochastic iterates. -/
theorem integrable_supRemWeightedGap {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    (domG : Set E) (F : E → E) (Fcomp : Fin m → E → E) (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ)
    (K : ℕ) :
    Integrable (fun ω ↦ supRemWeightedGap domG F g a
      (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K) μ :=
  let ⟨f, hf⟩ := remWeightedGap_fac domG F Fcomp g ψ x₀ p a J J' K
  int_of_histMid hs (k := K) _ (fun u ↦ sSup ((f u) '' domG)) fun ω ↦ by
    simp only [supRemWeightedGap_apply]; exact congrArg sSup (congrArg (· '' domG) (funext (hf ω)))

omit mΩ in private lemma remWeightedGap_pw_le {m : ℕ} (domG : Set E) (F : E → E)
    (Fcomp : Fin m → E → E) {pNorm g ψ : E → ℝ} (hp_neg : ∀ v, pNorm (-v) = pNorm v)
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) (hg_conv : ConvexOn ℝ domG g)
    (hpsi_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hψ_diff0 : DifferentiableAt ℝ ψ x₀) (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    {K : ℕ} (hK : 1 ≤ K) (ha_pos : ∀ i ∈ Finset.Icc 1 K, 0 < a i)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    (J J' : ℕ → Ω → Fin m) (ω : Ω) {x : E} (hx : x ∈ domG) :
    remA a K * remWeightedGap F g a (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K x ≤
      (∑ i ∈ Finset.Icc 1 K, remErr domG F Fcomp pNorm g ψ 0 x₀ p a J J' (fun _ ↦ x) i ω) +
        bregmanDivergence ψ x x₀ -
        (1 / 2 : ℝ) * pNorm (x - remX domG Fcomp g ψ x₀ p a J J' K ω) ^ 2 := by
  rw [remWeightedGap_apply, mul_inv_cancel_left₀ (remA_pos_of_Icc ha_nn hK ha_pos).ne']
  have hxm := remXDet_mem_and_min Fcomp hx₀ p ha_nn (fun r ↦ J r ω) (fun r ↦ J' r ω) hex K
  simpa only [remX_apply, remErr_apply, remErrDet_apply, remFhat_apply, mul_zero, zero_add] using
    sum_mul_gmviGap_le_err_sum hp_neg hmono (TauCeti.isStronglyConvexWrt_zero_iff.mpr hg_conv)
      hpsi_sc hx₀ hψ_diff0 ha_nn (remXDet_zero ..) hxm.1 hxm.2 hx

/-- **Theorem 1 Case 2 for Random-Index Output (General Dual Norm; `main.tex:558–566`)**:
for arbitrary `IsDualNormPair pNorm qNorm`, when `γ = 0`, `(75 / 2) * Lval^2 * a_i^2 ≤ 1 / 4`,
`hdiff_x₀`, and `hdiff_prox`,
`E[sup_{x ∈ domG} remWeightedGap ...] ≤ 2 * sup_{y ∈ domG} D_ψ(y, x₀) / A_K`. -/
theorem integral_supGmviGap_randIndex_le [CompleteSpace E] {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) (hmono : GameTheory.IsMonotoneOperatorOn domG F)
    {pNorm qNorm g ψ : E → ℝ} {Lval : ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hcomp : IsCompact domG) (hF_cont : ContinuousOn F domG) (hg_conv : ConvexOn ℝ domG g)
    (hg_lsc : LowerSemicontinuousOn g domG) (hpsi_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hψ_cont : ContinuousOn ψ domG) {x₀ : E} (hx₀ : x₀ ∈ domG) (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    (hdiff_prox : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E, ∀ w ∈ domG,
      IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG w → DifferentiableAt ℝ ψ w)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {K : ℕ} (hK : 1 ≤ K) (ha_pos : ∀ i ∈ Finset.Icc 1 K, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ K → a i ^ 2 ≤ (1 + q j / 5) * a (i - 1) ^ 2)
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 K, (75 / 2 : ℝ) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0) :
    ∫ ω, supRemWeightedGap domG F g a (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K ∂μ ≤
      2 * sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) / remA a K := by
  obtain ⟨f, hf⟩ := remWeightedGap_fac domG F Fcomp g ψ x₀ p a J J' K
  simpa only [supRemWeightedGap_apply] using caseTwo_compact_dual_of hs hsum hcomp hg_lsc hψ_cont
    hx₀ hdiff_x₀ hdiff_prox hp_pos hq_pos ha0 ha_nn hK ha_pos hstep_growth hd hpsi_sc hlpq _ f hf
    (fun _ ↦ exists_isMaxOn_remWeightedGap ⟨x₀, hx₀⟩ hcomp hF_cont hg_lsc ha_nn
      (remA_pos_of_Icc ha_nn hK ha_pos) _) (fun hex ω _ hx ↦ remWeightedGap_pw_le domG F Fcomp
      hd.neg_left hmono hg_conv hpsi_sc hx₀ hdiff_x₀ p ha_nn hK ha_pos hex J J' ω hx) hstep_Lpq

end RandomizedIndexOutput

end Papers.arxiv_2411_00979
