module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.RandomizedSubsetCore
public import Papers.arxiv_2411_00979.StepSizeSchedules

/-!
# Uniform Subset Averaging Convergence (`arXiv:2411.00979`)

Establishes the concrete Case 2 convergence bounds on `unifSubsetMeasure K r` (`main.tex:540–543,
566`) under `remConstStep` and `r = min K (Nat.ceil ((K : ℝ) / m))`: both the outer-`sup` bound
with sharp constant `1` (`sSup_integral_gmviGap_unifSubset_le`) and the `S_K`-marginalized
inner-`sup` bound with constant `2` (`integral_sup_integral_gmviGap_unifSubset_le`).

## Main declarations

- `sSup_integral_gmviGap_unifSubset_le`: Case 2 outer-`sup` bound on
  `μ.prod (unifSubsetMeasure K r)` under `remConstStep` with sharp constant `1` for any
  `IsDualNormPair pNorm qNorm`.
- `integral_sup_integral_gmviGap_unifSubset_le`: Case 2 `S_K`-marginalized inner-`sup` bound
  on `unifSubsetMeasure K r` under `remConstStep` with constant `2`.

## Source correspondence & notes

Read against `main.tex` (lines 540–543, 558–566,
`arXiv:2411.00979v2`).

- Unlike `remAvgX` or the random-index `supRemWeightedGap`, if an adversary picks `xStar` after
  seeing BOTH `(J, J')` and the independent subset `S_K`, `xStar` correlates `S_K` with `(J, J')`;
  accordingly, the Case 2 bounds hold either for outer supremum
  `sup_{x ∈ domG} E_{(J, J'), S_K}[Gap(x̄_{S_K}, x)]` or for the `S_K`-marginalized supremum
  `E_{(J, J')}[sup_{x ∈ domG} E_{S_K}[Gap(x̄_{S_K}, x)]]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section UniformSubsetRealization

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 1 Case 2 Outer-`sup` on `μ.prod (unifSubsetMeasure K r)` (`remConstStep`, General
Dual Norm)** (`main.tex:540–543, 566`): achieves sharp constant `1` for any
`IsDualNormPair pNorm qNorm`. -/
theorem sSup_integral_gmviGap_unifSubset_le {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) (hmono : GameTheory.IsMonotoneOperatorOn domG F)
    {pNorm qNorm g ψ : E → ℝ} {Lval : ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hcomp : IsCompact domG) (hg_conv : ConvexOn ℝ domG g)
    (hg_lsc : LowerSemicontinuousOn g domG) (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hψ_cont : ContinuousOn ψ domG) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hdiff_x₀ : DifferentiableAt ℝ ψ x₀) (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) (hL : 0 < Lval)
    {K : ℕ} (hK : 1 ≤ K) :
    let a := remConstStep Lval
    let r := min K (Nat.ceil ((K : ℝ) / m))
    let μP := μ.prod (unifSubsetMeasure K r)
    sSup ((fun x ↦ ∫ ωs : Ω × Finset ℕ, gmviGap F g (remSubsetAvg
        (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ωs.1) ωs.2 K) x ∂μP) '' domG) ≤
      sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) / remA a K := by
  intro a r μP
  have hcond := (remConstStep_satisfies_conditions (γ := 0) (qj := q 0) hL le_rfl
    (hq_pos 0).le).2.1
  obtain ⟨hrK, hS_sub, hS_ne, hS_law⟩ := unifSubset_const_setup hs hK a
    (Real.sqrt (2 / 3) / (10 * Lval)) (by positivity) fun i hi ↦ by
      rcases i with _ | n
      · exact absurd (Finset.mem_Icc.mp hi).1 (by norm_num)
      · exact remConstStep_succ Lval n
  simpa only [remX_prod_fst] using sSup_integral_gmviGap_subsetAvg_le
    (isRemSampling_prod_unifSubset hs hrK) hsum hmono hd hg_conv hψ_sc hx₀ hdiff_x₀ hp_pos
    hq_pos hlpq (remConstStep_zero Lval) (remConstStep_nonneg hL) hK
    (fun _ hi ↦ remConstStep_pos hL (Finset.mem_Icc.mp hi).1)
    (fun j i hi _ ↦ by simpa only [mul_zero, zero_add, div_one] using
      (remConstStep_satisfies_conditions (γ := 0) (qj := q j) hL le_rfl (hq_pos j).le).1 i hi)
    (fun i hi ↦ sub_nonpos.mpr (by
      simpa only [mul_zero, zero_add, div_one] using hcond i (Finset.mem_Icc.mp hi).1))
    (fun _ _ hA ↦ exists_isMinOn_remProxObj_of_isCompact ⟨x₀, hx₀⟩ hcomp hg_lsc hψ_cont hA)
    (bddAbove_bregman_of_isCompact hcomp hψ_cont x₀) measurable_snd (by
      have := hs.isProbabilityMeasure; rw [comapFiltration_apply]
      exact indep_comap_snd_fst (μ := μ) hrK (ℱp K)) hS_sub hS_ne hS_law

private lemma inner_subset_integral_le_remWeightedGap {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K)
    {domG : Set E} {F : E → E} {g : E → ℝ} (hg_conv : ConvexOn ℝ domG g) {a : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (ha_eq : ∀ i, 1 ≤ i → a i = c) {xSeq : ℕ → E}
    (hx_mem : ∀ i, xSeq i ∈ domG) (x : E) :
    ∫ s, gmviGap F g (remSubsetAvg xSeq s K) x ∂(unifSubsetMeasure K r) ≤
      remWeightedGap F g a xSeq K x := by
  have := isProbabilityMeasure_unifSubsetMeasure hrK
  have hAK : remA a K = (K : ℝ) * c := remA_const_eq c a ha_eq K
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hpw : ∀ᵐ s ∂(unifSubsetMeasure K r),
      gmviGap F g (remSubsetAvg xSeq s K) x ≤
        ∑ i ∈ Finset.Icc 1 K, (if i ∈ s then (s.card : ℝ)⁻¹ else 0) *
          gmviGap F g (xSeq i) x := by
    filter_upwards [ae_mem_powersetCard_unifSubset] with s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hf : (Finset.Icc 1 K).filter (· ∈ s) = s := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
    have hne : s.Nonempty := Finset.card_pos.mp (hcard ▸ hr)
    have hne' : ((Finset.Icc 1 K).filter (· ∈ s)).Nonempty := hf.symm ▸ hne
    have hle := gmviGap_remSubsetAvg_le (F := F) hg_conv hne' (fun i _ ↦ hx_mem i) x
    rw [hf, Finset.mul_sum] at hle
    refine hle.trans_eq ?_
    rw [← Finset.sum_subset hsub fun i _ hi ↦ by simp [hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have hint1 : Integrable (fun s ↦ gmviGap F g (remSubsetAvg xSeq s K) x)
      (unifSubsetMeasure K r) := by
    let M : ℝ := ((Finset.Icc 1 K).powerset.sup'
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
      fun t ↦ ‖gmviGap F g (remSubsetAvg xSeq t K) x‖₊ : NNReal)
    have hff : ∀ s : Finset ℕ, (Finset.Icc 1 K).filter (· ∈ s) ∈ (Finset.Icc 1 K).powerset :=
      fun s ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable M
      (Eventually.of_forall fun s ↦ ?_)
    have heq : remSubsetAvg xSeq s K = remSubsetAvg xSeq ((Finset.Icc 1 K).filter (· ∈ s)) K := by
      rw [remSubsetAvg_apply, remSubsetAvg_apply]
      have hff2 : (Finset.Icc 1 K).filter (· ∈ (Finset.Icc 1 K).filter (· ∈ s)) =
          (Finset.Icc 1 K).filter (· ∈ s) := by
        ext i; simp only [Finset.mem_filter]; tauto
      rw [hff2]
    rw [heq, ← coe_nnNorm]
    exact_mod_cast Finset.le_sup' (fun t ↦ ‖gmviGap F g (remSubsetAvg xSeq t K) x‖₊) (hff s)
  have hint2 : ∀ i ∈ Finset.Icc 1 K,
      Integrable (fun s : Finset ℕ ↦ (if i ∈ s then (s.card : ℝ)⁻¹ else 0) *
        gmviGap F g (xSeq i) x) (unifSubsetMeasure K r) := fun i _ ↦
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (|gmviGap F g (xSeq i) x|) (Eventually.of_forall fun s ↦ by
        rw [norm_mul, Real.norm_of_nonneg (by split_ifs <;> positivity), Real.norm_eq_abs]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        split_ifs with his
        · rcases eq_or_ne s.card 0 with hc0 | hc0
          · rw [Finset.card_eq_zero.mp hc0] at his; simp at his
          · have h1 : 1 ≤ s.card := Nat.pos_of_ne_zero hc0
            exact inv_le_one_of_one_le₀ (by exact_mod_cast h1)
        · exact zero_le_one)
  have hmono := integral_mono_ae hint1 (integrable_finsetSum (Finset.Icc 1 K) hint2) hpw
  rw [integral_finsetSum (Finset.Icc 1 K) hint2] at hmono
  refine hmono.trans_eq ?_
  have hterm : ∀ i ∈ Finset.Icc 1 K,
      ∫ s : Finset ℕ, (if i ∈ s then (s.card : ℝ)⁻¹ else 0) * gmviGap F g (xSeq i) x
          ∂(unifSubsetMeasure K r) =
        (K : ℝ)⁻¹ * gmviGap F g (xSeq i) x := fun i hi ↦ by
    rw [integral_mul_const, integral_unifSubset_weight hr hrK hi]
  have hnum : ∑ i ∈ Finset.Icc 1 K, a i * gmviGap F g (xSeq i) x =
      c * ∑ i ∈ Finset.Icc 1 K, gmviGap F g (xSeq i) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ha_eq i (Finset.mem_Icc.mp hi).1]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, remWeightedGap_apply, hAK, hnum]
  field_simp [hc.ne', hK_pos.ne']

/-- **Theorem 1 Case 2 `S_K`-Marginalized Inner-`sup` (`remConstStep`, General Dual Norm)**:
`E_{(J, J')}[sup_{x ∈ domG} E_{S_K}[gmviGap F g (remSubsetAvg ... (S_K) K) x]] ≤ 2 * sup D_ψ / A_K`
(`main.tex:540–543, 566`). -/
theorem integral_sup_integral_gmviGap_unifSubset_le [CompleteSpace E] {μ : Measure Ω}
    {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    (hsum : IsFiniteSumDecomp domG F Fcomp) (hmono : GameTheory.IsMonotoneOperatorOn domG F)
    {pNorm qNorm g ψ : E → ℝ} {Lval : ℝ} (hd : TauCeti.IsDualNormPair pNorm qNorm)
    (hcomp : IsCompact domG) (hF_cont : ContinuousOn F domG) (hg_conv : ConvexOn ℝ domG g)
    (hg_lsc : LowerSemicontinuousOn g domG) (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ)
    (hψ_cont : ContinuousOn ψ domG) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hdiff_x₀ : DifferentiableAt ℝ ψ x₀)
    (hdiff_prox : ∀ y ∈ domG, DifferentiableAt ℝ ψ y → ∀ v : E, ∀ w ∈ domG,
      IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ v) 1 y) domG w → DifferentiableAt ℝ ψ w)
    (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) (hL : 0 < Lval)
    {K : ℕ} (hK : 1 ≤ K) :
    let a := remConstStep Lval
    let r := min K (Nat.ceil ((K : ℝ) / m))
    ∫ ω, sSup ((fun x ↦ ∫ s, gmviGap F g (remSubsetAvg
        (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) s K) x ∂(unifSubsetMeasure K r)) '' domG)
        ∂μ ≤
      2 * sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) / remA a K := by
  intro a r
  have := hs.isProbabilityMeasure
  have hr : 1 ≤ r := ceil_div_pos (m := m) hK
  have hrK : r ≤ K := min_le_left _ _
  have hcond := remConstStep_satisfies_conditions (γ := 0) (qj := q 0) hL le_rfl (hq_pos 0).le
  have hc_pos : 0 < Real.sqrt (2 / 3) / (10 * Lval) := by positivity
  have hAK : 0 < remA a K := remA_pos_of_Icc (remConstStep_nonneg hL) hK
    fun _ hi ↦ remConstStep_pos hL (Finset.mem_Icc.mp hi).1
  have hhex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u :=
    fun _ _ hA ↦ exists_isMinOn_remProxObj_of_isCompact ⟨x₀, hx₀⟩ hcomp hg_lsc hψ_cont hA
  let φ : (Fin (K + 1) → Fin m) × (Fin (K + 1) → Fin m) → ℝ := fun u ↦ sSup ((fun x ↦
    ∫ s, gmviGap F g (remSubsetAvg (fun i ↦ remXDet domG Fcomp g ψ x₀ p a (padSeqSub K u.1)
      (padSeqSub K u.2) i) s K) x ∂(unifSubsetMeasure K r)) '' domG)
  have hlhs_int : Integrable (fun ω ↦ sSup ((fun x ↦ ∫ s, gmviGap F g (remSubsetAvg
      (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) s K) x ∂(unifSubsetMeasure K r)) '' domG))
      μ := int_histMidSub hs K φ fun ω ↦ by
    have heq : ∀ s, remSubsetAvg (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) s K =
        remSubsetAvg (fun i ↦ remXDet domG Fcomp g ψ x₀ p a
          (padSeqSub K (histMidSub K J J' ω).1) (padSeqSub K (histMidSub K J J' ω).2) i)
          s K := fun s ↦ by
      rw [remSubsetAvg_apply, remSubsetAvg_apply]; congr 1
      exact Finset.sum_congr rfl fun i hi ↦ remX_eq_histMidSub domG Fcomp g ψ x₀ p a J J'
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2 ω
    simp only [φ, heq]
  have hrhs_int := integrable_supRemWeightedGap hs domG F Fcomp g ψ x₀ a K
  have hpw : ∀ ω, sSup ((fun x ↦ ∫ s, gmviGap F g (remSubsetAvg
        (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) s K) x ∂(unifSubsetMeasure K r)) '' domG) ≤
      supRemWeightedGap domG F g a (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K := fun ω ↦ by
    refine csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    have ha_eq : ∀ i, 1 ≤ i → a i = Real.sqrt (2 / 3) / (10 * Lval) := fun i hi ↦ by
      rcases i with _ | n
      · omega
      · dsimp only [a]; exact remConstStep_succ Lval n
    have h1 := inner_subset_integral_le_remWeightedGap (F := F) hr hrK hg_conv hc_pos ha_eq
      (fun i ↦ remX_mem_domG Fcomp hx₀ p (remConstStep_nonneg hL) hhex J J' i ω) x
    have hbdd := bddAbove_remWeightedGap_image hcomp hF_cont hg_lsc (remConstStep_nonneg hL) hAK
      (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω)
    exact h1.trans (le_csSup hbdd ⟨x, hx, rfl⟩)
  exact (integral_mono hlhs_int hrhs_int hpw).trans
    (integral_supGmviGap_randIndex_le hs hsum hmono hd hcomp hF_cont hg_conv hg_lsc hψ_sc
      hψ_cont hx₀ hdiff_x₀ hdiff_prox hp_pos hq_pos hlpq (remConstStep_zero Lval)
      (remConstStep_nonneg hL) hK (fun _ hi ↦ remConstStep_pos hL (Finset.mem_Icc.mp hi).1)
      (fun j i hi _ ↦ by simpa only [mul_zero, zero_add, div_one] using
        (remConstStep_satisfies_conditions (γ := 0) (qj := q j) hL le_rfl (hq_pos j).le).1 i hi)
      fun i hi ↦ hcond.2.2 i (Finset.mem_Icc.mp hi).1)

end UniformSubsetRealization

end Papers.arxiv_2411_00979
