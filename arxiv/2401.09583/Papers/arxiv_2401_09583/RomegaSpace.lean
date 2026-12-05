module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.SharpBurkholder.Inequality
public import Papers.arxiv_2401_09583.RomegaIso
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

import PaperLib.Probability.Martingale.SharpBurkholder.CondSquareBound
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Process.Basic

/-!
# The `R_ω^{p,0}` Unconditional Haar Basis, Diagonal Multipliers, and Orthogonal Projection

This module formalizes Section 4.3 (Remarks 4.10, 4.11, and 4.12) of `arXiv:2401.09583` under
standard Lean axioms:
- martingale-difference-sequence structure of `(h_I^n)_{(n, I) ∈ 𝒟_ω}`, construction of the
  unconditional Schauder basis `romegaBasis` on `R_ω^{p,0}` (`1 < p < ∞`), and sharp Burkholder
  bounds for diagonal multiplier operators (`exists_romegaDiag_op`),
- orthogonal complementation of `R_ω^{p,0}` (constant `romegaConst p = 2 * brsConst p`) in
  `L_p[0, 1]` deduced from that of `R_ω^p` (`isOrthogComplemented_romegaZeroSubspace_of_brs`),
- explicit unconditional and level-wise coordinate and projection series for every distributional
  copy `j(R_ω^{p,0})` and `R_ω^{p,0}` (`hasSum_orthogProjLp_distributionalEmbedding`,
  `orthogProjLp_distributionalEmbedding_eq_tsum`,
  `orthogProjLp_distributionalEmbedding_eq_tsum_level`,
  `orthogProjLp_romegaZeroSubspace_eq_tsum_level`).

## Source correspondence

Formalizes Remark 4.10, Remark 4.11,
and Remark 4.12 of `arXiv:2401.09583`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.unitInterval
open scoped BigOperators ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2401_09583.BRS

private lemma coeFn_haarConstLp_ae (p : ℝ≥0∞) :
    (haarConstLp p : unitInterval → ℝ) =ᵐ[volume] fun _ ↦ 1 :=
  ((memLp_haarFun p 0).coeFn_toLp).trans (ae_of_all _ fun _ ↦ by simp [haarFun_zero])

@[instance_reducible]
private def romegaCoordMeas (n : ℕ) : MeasurableSpace unitInterval :=
  MeasurableSpace.comap (fun t : unitInterval ↦ romegaSeqMap t n) inferInstance

private lemma romegaCoordMeas_le (n : ℕ) :
    romegaCoordMeas n ≤ (inferInstance : MeasurableSpace unitInterval) :=
  ((measurable_pi_apply n).comp measurable_romegaSeqMap).comap_le

private lemma iIndep_romegaCoordMeas :
    ProbabilityTheory.iIndep romegaCoordMeas (volume : Measure unitInterval) := by
  have h := iIndepFun_romegaCoord
  rwa [iIndepFun_iff_iIndep] at h

/-! ### Unconditional Haar Basis and Diagonal Multipliers on `R_ω^{p,0}` (Remark 4.10) -/

section Remark410

/-- The `(n, I)`-th coordinate functional `f ↦ |I|⁻¹ ⟨h_I^n, f⟩` on `R_ω^{p,0}` for `1 < p < ∞`. -/
def romegaCoordCLM (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : DOmegaIdx) : StrongDual ℝ (romegaZeroSubspace (ENNReal.ofReal p)) :=
  let q : ℝ := p / (p - 1)
  have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  LinearMap.mkContinuous
    { toFun := fun f ↦ x.interval.measure⁻¹ *
        lpDualPairing (romegaHaarLp (ENNReal.ofReal q) x.level x.interval) f.1
      map_add' := fun f g ↦ by rw [Submodule.coe_add, lpDualPairing_add_right, mul_add]
      map_smul' := fun c f ↦ by
        rw [Submodule.coe_smul, lpDualPairing_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    (x.interval.measure⁻¹ * ‖romegaHaarLp (ENNReal.ofReal q) x.level x.interval‖)
    (fun f ↦ by
      change |x.interval.measure⁻¹ *
        lpDualPairing (romegaHaarLp (ENNReal.ofReal q) x.level x.interval) f.1| ≤
        x.interval.measure⁻¹ * ‖romegaHaarLp (ENNReal.ofReal q) x.level x.interval‖ * ‖f‖
      rw [abs_mul, abs_of_pos (inv_pos.mpr x.interval.measure_pos), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (abs_lpDualPairing_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ f.1)
        (inv_nonneg.mpr x.interval.measure_pos.le))

@[simp]
theorem romegaCoordCLM_apply (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : DOmegaIdx) (f : romegaZeroSubspace (ENNReal.ofReal p)) :
    romegaCoordCLM p hp x f = x.interval.measure⁻¹ *
      lpDualPairing (romegaHaarLp (ENNReal.ofReal (p / (p - 1))) x.level x.interval) f.1 := (rfl)

/-- Biorthogonality of `romegaCoordCLM` and `romegaHaarZero`. -/
theorem romegaCoordCLM_romegaHaarZero (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x y : DOmegaIdx) :
    romegaCoordCLM p hp x (romegaHaarZero (ENNReal.ofReal p) y) =
      (Pi.single y (1 : ℝ) : DOmegaIdx → ℝ) x := by
  rw [romegaCoordCLM_apply, coe_romegaHaarZero, lpDualPairing_romegaHaarLp]
  by_cases hxy : x = y
  · subst hxy
    simp only [true_and, ↓reduceIte, Pi.single_eq_same]
    exact inv_mul_cancel₀ x.interval.measure_pos.ne'
  · have hne : ¬ (x.level = y.level ∧ x.interval = y.interval) := fun ⟨h1, h2⟩ ↦
      hxy (DOmegaIdx.ext h1 h2)
    simp only [hne, ↓reduceIte, mul_zero, Pi.single_eq_of_ne hxy]

private lemma dyadicIdx_level_le_of_lt {I J : DyadicIdx} (hIJ : I < J) : I.level ≤ J.level := by
  by_contra hgt; push Not at hgt
  have h1 := J.toBreadthFirst_lt_two_pow_succ
  have h2 : 2 ^ (J.level + 1) ≤ 2 ^ I.level := Nat.pow_le_pow_right two_pos hgt
  have h3 : 2 ^ I.level ≤ I.toBreadthFirst := Nat.le_add_right _ _
  have hlt : J < I := by change J.toBreadthFirst < I.toBreadthFirst; omega
  exact lt_irrefl I (hIJ.trans hlt)

private lemma haarFun_const_on_of_lt {I J : DyadicIdx} (hJI : J < I) :
    ∃ c : ℝ, ∀ u ∈ I.toSet, J.haarFun u = c := by
  rcases eq_or_lt_of_le (dyadicIdx_level_le_of_lt hJI) with heq | hlt
  · refine ⟨0, fun u hu ↦ J.haarFun_eq_zero_of_notMem ?_⟩
    exact Set.disjoint_right.mp (DyadicIdx.disjoint_toSet_of_level_eq heq hJI.ne) hu
  · exact DyadicIdx.haarFun_eq_const_on_strict_level hlt

/-- The `k`-th basis function `h_{I_k}^{n_k}` along the canonical order `DOmegaIdx.toNatEquiv`. -/
def romegaSeqFun (k : ℕ) (t : unitInterval) : ℝ :=
  let x := DOmegaIdx.toNatEquiv.symm k
  romegaHaarFun x.level x.interval t

theorem romegaSeqFun_def (k : ℕ) :
    romegaSeqFun k =
      fun t ↦ romegaHaarFun (DOmegaIdx.toNatEquiv.symm k).level
        (DOmegaIdx.toNatEquiv.symm k).interval t := by
  unfold romegaSeqFun; rfl

/-- The natural filtration `ℱ_k = σ(h_{x_0}, ..., h_{x_k})` of `(h_I^n)_{(n,I) ∈ 𝒟_ω}`. -/
def romegaFiltration : Filtration ℕ (inferInstance : MeasurableSpace unitInterval) where
  seq k := ⨆ i ∈ Finset.range (k + 1), MeasurableSpace.comap (romegaSeqFun i) inferInstance
  mono' _ _ h := iSup_le_iSup_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))
  le' _ := iSup₂_le fun _ _ ↦ (measurable_romegaHaarFun _ _).comap_le

private lemma romegaSeqFun_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[romegaFiltration k] (romegaSeqFun k) := by
  have hle : MeasurableSpace.comap (romegaSeqFun k) inferInstance ≤ romegaFiltration k :=
    le_iSup₂_of_le k (Finset.mem_range.mpr (Nat.lt_succ_self k)) le_rfl
  exact measurable_id.stronglyMeasurable.comp_measurable (Measurable.of_comap_le hle)

private lemma condExp_zero_of_indep_sup (m₁ m₂ mX : Unit → MeasurableSpace unitInterval)
    (hm₁ : m₁ () ≤ (inferInstance : MeasurableSpace unitInterval))
    (hm₂ : m₂ () ≤ (inferInstance : MeasurableSpace unitInterval))
    (hind : Indep (m₁ () ⊔ mX ()) (m₂ ()) (volume : Measure unitInterval))
    {X : unitInterval → ℝ} (hXm : StronglyMeasurable[mX ()] X) (hXint : Integrable X volume)
    (hce₁ : (volume : Measure unitInterval)[X | m₁ ()] =ᵐ[volume] 0) :
    (volume : Measure unitInterval)[X | m₁ () ⊔ m₂ ()] =ᵐ[volume] 0 := by
  have h12 : m₁ () ⊔ m₂ () ≤ (inferInstance : MeasurableSpace unitInterval) := sup_le hm₁ hm₂
  refine (ae_eq_condExp_of_forall_setIntegral_eq h12 hXint (fun _ _ _ ↦ integrableOn_zero) ?_
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hpi : IsPiSystem {S : Set unitInterval |
      ∃ A B, MeasurableSet[m₁ ()] A ∧ MeasurableSet[m₂ ()] B ∧ S = A ∩ B} := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext x; simp; tauto⟩
  have hgen : m₁ () ⊔ m₂ () = MeasurableSpace.generateFrom {S : Set unitInterval |
      ∃ A B, MeasurableSet[m₁ ()] A ∧ MeasurableSet[m₂ ()] B ∧ S = A ∩ B} := by
    refine le_antisymm (sup_le
      (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, (Set.inter_univ A).symm⟩)
      (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, (Set.univ_inter B).symm⟩))
      (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨A, B, hA, hB, rfl⟩
    exact ((le_sup_left : m₁ () ≤ m₁ () ⊔ m₂ ()) A hA).inter
      ((le_sup_right : m₂ () ≤ m₁ () ⊔ m₂ ()) B hB)
  intro S hS _
  rw [integral_zero]; symm
  induction S, hS using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic U hU =>
    rcases hU with ⟨A, B, hA, hB, rfl⟩
    have hprod : (fun t ↦ A.indicator X t * B.indicator (1 : unitInterval → ℝ) t) =
        (A ∩ B).indicator X := by
      ext t
      by_cases htA : t ∈ A <;> by_cases htB : t ∈ B
      · rw [Set.indicator_of_mem htA, Set.indicator_of_mem htB,
          Set.indicator_of_mem (s := A ∩ B) ⟨htA, htB⟩, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_mem htA, Set.indicator_of_notMem htB,
          Set.indicator_of_notMem (s := A ∩ B) (fun h ↦ htB h.2), mul_zero]
      · rw [Set.indicator_of_notMem htA, Set.indicator_of_mem htB,
          Set.indicator_of_notMem (s := A ∩ B) (fun h ↦ htA h.1), zero_mul]
      · rw [Set.indicator_of_notMem htA,
          Set.indicator_of_notMem (s := A ∩ B) (fun h ↦ htA h.1), zero_mul]
    have hA0 : ∫ t, A.indicator X t = 0 := by
      rw [integral_indicator (hm₁ A hA), ← setIntegral_condExp hm₁ hXint hA,
        setIntegral_congr_ae (hm₁ A hA) (hce₁.mono fun t ht _ ↦ ht)]
      simp only [Pi.zero_apply, integral_zero]
    have hY_meas : StronglyMeasurable[m₁ () ⊔ mX ()] (A.indicator X) :=
      (hXm.mono le_sup_right).indicator ((le_sup_left : m₁ () ≤ m₁ () ⊔ mX ()) A hA)
    have hZ_meas : StronglyMeasurable[m₂ ()] (B.indicator (1 : unitInterval → ℝ)) :=
      stronglyMeasurable_const.indicator hB
    have hind_YZ : IndepFun (A.indicator X) (B.indicator (1 : unitInterval → ℝ)) volume :=
      (IndepFun_iff_Indep (A.indicator X) (B.indicator (1 : unitInterval → ℝ)) volume).mpr
        (indep_of_indep_of_le hind hY_meas.measurable.comap_le hZ_meas.measurable.comap_le)
    rw [← integral_indicator (h12 _ (((le_sup_left : m₁ () ≤ m₁ () ⊔ m₂ ()) A hA).inter
        ((le_sup_right : m₂ () ≤ m₁ () ⊔ m₂ ()) B hB))), ← hprod]
    change ∫ t, (A.indicator X * B.indicator (1 : unitInterval → ℝ)) t = 0
    rw [hind_YZ.integral_mul_eq_mul_integral (hXint.indicator (hm₁ A hA)).aestronglyMeasurable
      ((integrable_const (1 : ℝ)).indicator (hm₂ B hB)).aestronglyMeasurable, hA0, zero_mul]
  | compl U hU ih =>
    have hX0 : ∫ t, X t = 0 := by
      have h0 := setIntegral_condExp hm₁ hXint MeasurableSet.univ
      rw [Measure.restrict_univ, integral_congr_ae hce₁] at h0
      simpa only [Pi.zero_apply, integral_zero] using h0.symm
    rw [setIntegral_compl (h12 U hU) hXint, hX0, ih (measure_lt_top volume U), sub_zero]
  | iUnion f hdisj hfm ih =>
    rw [integral_iUnion (fun i ↦ h12 _ (hfm i)) hdisj hXint.integrableOn]
    have ih' : ∀ i, ∫ t in f i, X t = 0 := fun i ↦ ih i (measure_lt_top volume _)
    simp [ih']

@[instance_reducible]
private def setAtomMeas (E : Set unitInterval) : MeasurableSpace unitInterval where
  MeasurableSet' A := A ∩ E = ∅ ∨ E ⊆ A
  measurableSet_empty := Or.inl (Set.empty_inter E)
  measurableSet_compl A hA := by
    rcases hA with hdisj | hsub
    · right; intro x hx hxA; exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxA, hx⟩
    · left; ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun hxA hxE ↦ hxA (hsub hxE)
  measurableSet_iUnion f hf := by
    by_cases hex : ∃ i, E ⊆ f i
    · obtain ⟨i, hi⟩ := hex; right; exact hi.trans (Set.subset_iUnion f i)
    · push Not at hex
      left; ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false,
        iff_false, not_and, forall_exists_index]
      exact fun i hxi hxE ↦ Set.eq_empty_iff_forall_notMem.mp ((hf i).resolve_right (hex i)) x
        ⟨hxi, hxE⟩

/-- **Remark 4.10 (`\label{MDS the sequence}`, Part 1)**: the basis sequence `(h_I^n)_{(n,I) ∈ 𝒟_ω}`
ordered by `DOmegaIdx.toNatEquiv` is a martingale difference sequence on `[0, 1]`. -/
theorem romegaSeq_martingaleDifference :
    (∀ k : ℕ, StronglyMeasurable[romegaFiltration k] (romegaSeqFun k)) ∧
      (∀ k : ℕ, 0 < k →
        (volume : Measure unitInterval)[romegaSeqFun k | romegaFiltration (k -
          1)] =ᵐ[volume] 0) := by
  refine ⟨romegaSeqFun_stronglyMeasurable, fun k hk0 ↦ ?_⟩
  rcases k with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    let y : DOmegaIdx := DOmegaIdx.toNatEquiv.symm (m + 1)
    let S_same := (Finset.range (m + 1)).filter fun i ↦
      (DOmegaIdx.toNatEquiv.symm i).level = y.level
    let S_other := (Finset.range (m + 1)).filter fun i ↦
      (DOmegaIdx.toNatEquiv.symm i).level ≠ y.level
    let m_same : Unit → MeasurableSpace unitInterval := fun _ ↦
      ⨆ i ∈ S_same, MeasurableSpace.comap (romegaSeqFun i) inferInstance
    let m_other : Unit → MeasurableSpace unitInterval := fun _ ↦
      ⨆ i ∈ S_other, MeasurableSpace.comap (romegaSeqFun i) inferInstance
    have hsplit : romegaFiltration m = m_same () ⊔ m_other () := by
      refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (sup_le
        (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_filter.mp hi).1 le_rfl)
        (iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_filter.mp hi).1 le_rfl))
      by_cases hlev : (DOmegaIdx.toNatEquiv.symm i).level = y.level
      · have hi_same : i ∈ S_same := Finset.mem_filter.mpr ⟨hi, hlev⟩
        exact le_trans (le_iSup₂_of_le i hi_same le_rfl) le_sup_left
      · have hi_other : i ∈ S_other := Finset.mem_filter.mpr ⟨hi, hlev⟩
        exact le_trans (le_iSup₂_of_le i hi_other le_rfl) le_sup_right
    rw [hsplit]
    let E_I : Set unitInterval :=
      (fun t : unitInterval ↦ romegaSeqMap t y.level) ⁻¹' y.interval.toSet
    have hE_meas : MeasurableSet E_I :=
      ((measurable_pi_apply y.level).comp measurable_romegaSeqMap) y.interval.measurableSet_toSet
    have hsame_le_atom : m_same () ≤ setAtomMeas E_I := by
      refine iSup₂_le fun i hi ↦ ?_
      obtain ⟨hi_lt, hlev⟩ := Finset.mem_filter.mp hi
      have hxy : DOmegaIdx.toNatEquiv.symm i < y :=
        DOmegaIdx.toNatEquiv.symm.strictMono (Finset.mem_range.mp hi_lt)
      have hJI : (DOmegaIdx.toNatEquiv.symm i).interval < y.interval := by
        rcases (DOmegaIdx.lt_iff_lex _ _).mp hxy with hlt | ⟨_, hJI⟩
        · omega
        · exact hJI
      obtain ⟨c, hc⟩ := haarFun_const_on_of_lt hJI
      rintro _ ⟨U, _, rfl⟩
      by_cases hcU : c ∈ U
      · right; intro t htE; change romegaSeqFun i t ∈ U
        dsimp only [romegaSeqFun]; rw [romegaHaarFun_apply, hlev, hc _ htE]; exact hcU
      · left; ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro htU htE; dsimp only [romegaSeqFun] at htU
        rw [romegaHaarFun_apply, hlev, hc _ htE] at htU; exact hcU htU
    have hm_same_le : m_same () ≤ (inferInstance : MeasurableSpace unitInterval) :=
      iSup₂_le fun i _ ↦ (measurable_romegaHaarFun (DOmegaIdx.toNatEquiv.symm i).level
        (DOmegaIdx.toNatEquiv.symm i).interval).comap_le
    have hXint : Integrable (romegaSeqFun (m + 1)) volume :=
      (memLp_romegaHaarFun 1 y.level y.interval).integrable le_rfl
    have hce_same : (volume : Measure unitInterval)[romegaSeqFun (m +
      1) | m_same ()] =ᵐ[volume] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm_same_le hXint
        (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      rw [integral_zero]; symm
      rcases hsame_le_atom A hA with hdisj | hsub
      · refine setIntegral_eq_zero_of_forall_eq_zero fun t htA ↦ ?_
        have htE : t ∉ E_I := fun htE ↦ Set.eq_empty_iff_forall_notMem.mp hdisj t ⟨htA, htE⟩
        change romegaHaarFun y.level y.interval t = 0
        rw [romegaHaarFun_apply]; exact y.interval.haarFun_eq_zero_of_notMem htE
      · have hcompl : ∫ t in A \ E_I, romegaSeqFun (m + 1) t = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
            change romegaHaarFun y.level y.interval t = 0
            rw [romegaHaarFun_apply]; exact y.interval.haarFun_eq_zero_of_notMem ht.2
        have hsplit_int := setIntegral_sdiff hE_meas hXint.integrableOn hsub
        have hE_int : ∫ t in E_I, romegaSeqFun (m + 1) t = 0 := by
          have hE_compl : ∫ t in E_Iᶜ, romegaSeqFun (m + 1) t = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
              change romegaHaarFun y.level y.interval t = 0
              rw [romegaHaarFun_apply]; exact y.interval.haarFun_eq_zero_of_notMem ht
          have htot := integral_add_compl hE_meas hXint
          rw [hE_compl,
            add_zero] at htot; exact htot.trans (integral_romegaHaarFun y.level y.interval)
        linarith
    have hsame_le_coord : m_same () ⊔ MeasurableSpace.comap (romegaSeqFun (m + 1)) inferInstance ≤
        romegaCoordMeas y.level := by
      refine sup_le (iSup₂_le fun i hi ↦ ?_) ?_
      · obtain ⟨_, hlev⟩ := Finset.mem_filter.mp hi
        rintro _ ⟨U, hU, rfl⟩
        refine ⟨(DOmegaIdx.toNatEquiv.symm i).interval.haarFun ⁻¹' U, (measurable_haarFun _) hU, ?_⟩
        ext t; simp [romegaSeqFun, romegaHaarFun_apply, hlev]
      · rintro _ ⟨U, hU, rfl⟩
        refine ⟨y.interval.haarFun ⁻¹' U, (measurable_haarFun _) hU, ?_⟩
        ext t; simp [romegaSeqFun, romegaHaarFun_apply, y]
    let L_other := S_other.image fun i ↦ (DOmegaIdx.toNatEquiv.symm i).level
    have hy_not_other : y.level ∉ L_other := by
      simp only [L_other, S_other, Finset.mem_image, Finset.mem_filter]
      rintro ⟨i, ⟨_, hne⟩, heq⟩; exact hne heq
    have hother_le : m_other () ≤ ⨆ n ∈ L_other, romegaCoordMeas n := by
      refine iSup₂_le fun i hi ↦ le_trans ?_
        (le_iSup₂_of_le (DOmegaIdx.toNatEquiv.symm i).level (Finset.mem_image.mpr ⟨i, hi,
          rfl⟩) le_rfl)
      rintro _ ⟨U, hU, rfl⟩
      refine ⟨(DOmegaIdx.toNatEquiv.symm i).interval.haarFun ⁻¹' U, (measurable_haarFun _) hU, ?_⟩
      ext t; simp [romegaSeqFun, romegaHaarFun_apply]
    have hind_all : Indep (romegaCoordMeas y.level) (⨆ n ∈ L_other, romegaCoordMeas n) volume := by
      have hd : Disjoint ({y.level} : Set ℕ) (L_other : Set ℕ) := by
        rw [Set.disjoint_singleton_left]; exact Finset.mem_coe.not.mpr hy_not_other
      exact indep_of_indep_of_le
        (indep_iSup_of_disjoint romegaCoordMeas_le iIndep_romegaCoordMeas hd)
        (le_biSup romegaCoordMeas (Set.mem_singleton y.level))
        (iSup₂_le fun n hn ↦ le_biSup romegaCoordMeas (Finset.mem_coe.mpr hn))
    exact condExp_zero_of_indep_sup m_same m_other
      (fun _ ↦ MeasurableSpace.comap (romegaSeqFun (m + 1)) inferInstance) hm_same_le
      (iSup₂_le fun i _ ↦ (measurable_romegaHaarFun (DOmegaIdx.toNatEquiv.symm i).level
        (DOmegaIdx.toNatEquiv.symm i).interval).comap_le)
      (indep_of_indep_of_le hind_all hsame_le_coord hother_le)
      (Measurable.of_comap_le le_rfl).stronglyMeasurable hXint hce_same

private lemma norm_romegaZero_range_sum {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (N : ℕ) (w : ℕ → ℝ) :
    ‖∑ k ∈ Finset.range N,
        w k • romegaHaarZero (ENNReal.ofReal p) (DOmegaIdx.toNatEquiv.symm k)‖ =
      (eLpNorm (fun t ↦ ∑ k ∈ Finset.range N, w k * romegaSeqFun k t)
        (ENNReal.ofReal p) volume).toReal := by
  let e := DOmegaIdx.toNatEquiv.symm
  have hsum : ((∑ k ∈ Finset.range N, w k • romegaHaarZero (ENNReal.ofReal p) (e k) :
        romegaZeroSubspace (ENNReal.ofReal p)) : Lp ℝ (ENNReal.ofReal p) volume) =
      ∑ k ∈ Finset.range N,
        w k • romegaHaarLp (ENNReal.ofReal p) (e k).level (e k).interval := by
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Submodule.coe_smul, coe_romegaHaarZero]
  have hterms : ∀ k ∈ Finset.range N,
      ((w k • romegaHaarLp (ENNReal.ofReal p) (e k).level (e k).interval :
        Lp ℝ (ENNReal.ofReal p) volume) : unitInterval → ℝ) =ᵐ[volume]
      fun t ↦ w k * romegaSeqFun k t := fun k _ ↦ by
    filter_upwards [Lp.coeFn_smul (w k)
        (romegaHaarLp (ENNReal.ofReal p) (e k).level (e k).interval),
      coeFn_romegaHaarLp (ENNReal.ofReal p) (e k).level (e k).interval] with t hsm hhaar
    rw [hsm, Pi.smul_apply, smul_eq_mul, hhaar]; rfl
  have hae : (((∑ k ∈ Finset.range N, w k • romegaHaarZero (ENNReal.ofReal p) (e k) :
        romegaZeroSubspace (ENNReal.ofReal p)) : Lp ℝ (ENNReal.ofReal p) volume) :
        unitInterval → ℝ) =ᵐ[volume] fun t ↦ ∑ k ∈ Finset.range N, w k * romegaSeqFun k t := by
    have hcoe1 : (((∑ k ∈ Finset.range N, w k • romegaHaarZero (ENNReal.ofReal p) (e k) :
          romegaZeroSubspace (ENNReal.ofReal p)) : Lp ℝ (ENNReal.ofReal p) volume) :
          unitInterval → ℝ) =ᵐ[volume]
        ((∑ k ∈ Finset.range N,
          w k • romegaHaarLp (ENNReal.ofReal p) (e k).level (e k).interval :
          Lp ℝ (ENNReal.ofReal p) volume) : unitInterval → ℝ) := by
      rw [hsum]
    filter_upwards [hcoe1, Lp.coeFn_fun_finsetSum (Finset.range N)
        (fun k ↦ w k • romegaHaarLp (ENNReal.ofReal p) (e k).level (e k).interval),
      (Finset.eventually_all (Finset.range N)).mpr hterms] with t h1 h2 h3
    rw [h1, h2]
    exact Finset.sum_congr rfl fun k hk ↦ h3 k hk
  rw [← Submodule.norm_coe, Lp.norm_def, eLpNorm_congr_ae hae]

private lemma norm_romegaZero_finset_mul_le_burkholder {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    [Fact (1 ≤ ENNReal.ofReal p)] (F : Finset DOmegaIdx) (a v : DOmegaIdx → ℝ)
    (hv : ∀ x ∈ F, |v x| ≤ c) :
    ‖∑ x ∈ F, (v x * a x) • romegaHaarZero (ENNReal.ofReal p) x‖ ≤
      (burkholderPStar p - 1) * c *
        ‖∑ x ∈ F, a x • romegaHaarZero (ENNReal.ofReal p) x‖ := by
  classical
  let e := DOmegaIdx.toNatEquiv.symm
  let N := (F.image DOmegaIdx.toNatEquiv).sup id + 1
  let a' : DOmegaIdx → ℝ := fun x ↦ if x ∈ F then a x else 0
  let v' : DOmegaIdx → ℝ := fun x ↦ if x ∈ F then v x else 0
  have hrew : ∀ w : DOmegaIdx → ℝ,
      ∑ x ∈ F, w x • romegaHaarZero (ENNReal.ofReal p) x =
        ∑ k ∈ Finset.range N, (if e k ∈ F then w (e k) else 0) •
          romegaHaarZero (ENNReal.ofReal p) (e k) := fun w ↦ by
    have hite : ∀ k, (if e k ∈ F then w (e k) else 0) •
        romegaHaarZero (ENNReal.ofReal p) (e k) =
        if e k ∈ F then w (e k) • romegaHaarZero (ENNReal.ofReal p) (e k) else 0 := fun k ↦ by
      split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ ↦ x.toNat) (fun x hxF ↦ ?_)
      (fun _ _ _ _ h ↦ DOmegaIdx.toNatEquiv.injective h)
      (fun k hk ↦ ⟨e k, (Finset.mem_filter.mp hk).2, DOmegaIdx.toNatEquiv.apply_symm_apply k⟩)
      (fun x hxF ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range]
      have hle : x.toNat ≤ (F.image DOmegaIdx.toNatEquiv).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨x, hxF, rfl⟩)
      have hx' : e x.toNat = x := DOmegaIdx.toNatEquiv.symm_apply_apply x
      rw [hx']
      exact ⟨Nat.lt_succ_of_le hle, hxF⟩
    · have hx' : e x.toNat = x := DOmegaIdx.toNatEquiv.symm_apply_apply x
      rw [hx']
  have h1 : ∑ x ∈ F, (v x * a x) • romegaHaarZero (ENNReal.ofReal p) x =
      ∑ k ∈ Finset.range N, (v' (e k) * a' (e k)) •
        romegaHaarZero (ENNReal.ofReal p) (e k) := by
    rw [hrew]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkF : e k ∈ F <;> simp [v', a', hkF]
  have h2 : ∑ x ∈ F, a x • romegaHaarZero (ENNReal.ofReal p) x =
      ∑ k ∈ Finset.range N, a' (e k) • romegaHaarZero (ENNReal.ofReal p) (e k) := hrew a
  rw [h1, h2]
  let d : ℕ → unitInterval → ℝ := fun k t ↦ a' (e k) * romegaSeqFun k t
  obtain ⟨hmeas, hdiff⟩ := romegaSeq_martingaleDifference
  have hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) volume := fun k _ ↦
    (memLp_romegaHaarFun (ENNReal.ofReal p) (e k).level (e k).interval).const_mul (a' (e k))
  have hburk := eLpNorm_sum_mul_le_burkholder (ℱ := romegaFiltration) hp hc (N := N) (d := d)
    (v := fun k ↦ v' (e k)) (fun k _ ↦ stronglyMeasurable_const.mul (hmeas k)) hd_lp
    (fun k hk0 _ ↦ by
      filter_upwards [condExp_smul (a' (e k)) (romegaSeqFun k) (romegaFiltration (k - 1)),
        hdiff k hk0] with t h1 h2
      change (volume : Measure unitInterval)[a' (e k) • romegaSeqFun k |
        romegaFiltration (k - 1)] t = 0
      rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_eq_mul, mul_zero])
    (fun k _ ↦ by
      dsimp only [v']
      by_cases hkF : e k ∈ F
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkF h)]; exact hv _ hkF
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkF), abs_zero]; exact hc)
  rw [norm_romegaZero_range_sum, norm_romegaZero_range_sum]
  have heq_d : (fun t ↦ ∑ k ∈ Finset.range N, (v' (e k) * a' (e k)) * romegaSeqFun k t) =
      fun t ↦ ∑ k ∈ Finset.range N, v' (e k) * d k t := by
    ext t; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [d]; ring
  rw [heq_d]
  have hconst_nn : 0 ≤ (burkholderPStar p - 1) * c :=
    mul_nonneg (by linarith [one_le_burkholderPStar_sub_one hp]) hc
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memLp_finsetSum (Finset.range N) (fun k hk ↦ hd_lp k (Finset.mem_range.mp hk))).eLpNorm_ne_top)
    hburk
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst_nn] at htoReal

private lemma dense_span_romegaHaarZero (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Dense ((Submodule.span ℝ (Set.range fun x : DOmegaIdx ↦
      romegaHaarZero (ENNReal.ofReal p) x) : Submodule ℝ
      (romegaZeroSubspace (ENNReal.ofReal p))) : Set (romegaZeroSubspace (ENNReal.ofReal p))) := by
  intro f
  have hf : f.1 ∈ closure (Submodule.span ℝ
      (Set.range fun x : DOmegaIdx ↦ romegaHaarLp (ENNReal.ofReal p) x.level x.interval) :
      Set (Lp ℝ (ENNReal.ofReal p) volume)) := by
    rw [← Submodule.topologicalClosure_coe, ← romegaZeroSubspace_def]; exact f.2
  rw [Metric.mem_closure_iff] at hf ⊢
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := hf ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  refine ⟨∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x,
    Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩), ?_⟩
  have hcoe : ((∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x :
      romegaZeroSubspace (ENNReal.ofReal p)) : Lp ℝ (ENNReal.ofReal p) volume) =
      c.sum fun x r ↦ r • romegaHaarLp (ENNReal.ofReal p) x.level x.interval := by
    rw [Finsupp.sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Submodule.coe_smul, coe_romegaHaarZero]
  rw [Subtype.dist_eq, hcoe]
  exact hfg

private def romegaFinProj (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (A : Finset DOmegaIdx) :
    romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p) :=
  ∑ x ∈ A, (romegaCoordCLM p hp x).smulRight (romegaHaarZero (ENNReal.ofReal p) x)

private lemma romegaFinProj_apply (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (A : Finset DOmegaIdx) (f : romegaZeroSubspace (ENNReal.ofReal p)) :
    romegaFinProj p hp A f =
      ∑ x ∈ A, romegaCoordCLM p hp x f • romegaHaarZero (ENNReal.ofReal p) x := by
  simp [romegaFinProj]

private lemma norm_romegaFinProj_le (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (A : Finset DOmegaIdx) :
    ‖romegaFinProj p hp A‖ ≤ burkholderPStar p - 1 := by
  have hC : 0 ≤ burkholderPStar p - 1 := by linarith [one_le_burkholderPStar_sub_one hp]
  have hspan : ∀ u ∈ Submodule.span ℝ
      (Set.range fun x : DOmegaIdx ↦ romegaHaarZero (ENNReal.ofReal p) x),
      ‖romegaFinProj p hp A u‖ ≤ (burkholderPStar p - 1) * ‖u‖ := by
    intro u hu
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
    dsimp only [Finsupp.sum]
    let F := c.support
    have hcoord_sum : ∀ x : DOmegaIdx,
        romegaCoordCLM p hp x (∑ y ∈ F, c y • romegaHaarZero (ENNReal.ofReal p) y) =
          if x ∈ F then c x else 0 := fun x ↦ by
      rw [map_sum]
      split_ifs with hxF
      · rw [Finset.sum_eq_single x
          (fun y _ hyx ↦ by
            rw [map_smul, romegaCoordCLM_romegaHaarZero, Pi.single_eq_of_ne hyx.symm, smul_zero])
          (fun h ↦ absurd hxF h), map_smul, romegaCoordCLM_romegaHaarZero,
          Pi.single_eq_same, smul_eq_mul, mul_one]
      · exact Finset.sum_eq_zero fun y hy ↦ by
          have hyx : y ≠ x := fun h ↦ hxF (h ▸ hy)
          rw [map_smul, romegaCoordCLM_romegaHaarZero, Pi.single_eq_of_ne hyx.symm, smul_zero]
    have hproj : romegaFinProj p hp A (∑ x ∈ F, c x • romegaHaarZero (ENNReal.ofReal p) x) =
        ∑ x ∈ F, ((if x ∈ A then (1 : ℝ) else 0) * c x) •
          romegaHaarZero (ENNReal.ofReal p) x := by
      rw [romegaFinProj_apply]
      have hL : ∑ x ∈ A,
          romegaCoordCLM p hp x (∑ y ∈ F, c y • romegaHaarZero (ENNReal.ofReal p) y) •
            romegaHaarZero (ENNReal.ofReal p) x =
          ∑ x ∈ A.filter (fun x ↦ x ∈ F), c x • romegaHaarZero (ENNReal.ofReal p) x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hcoord_sum x]
        split_ifs <;> simp
      have hR : ∑ x ∈ F, ((if x ∈ A then (1 : ℝ) else 0) * c x) •
          romegaHaarZero (ENNReal.ofReal p) x =
          ∑ x ∈ F.filter (fun x ↦ x ∈ A), c x • romegaHaarZero (ENNReal.ofReal p) x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
      have hfilt : A.filter (fun x ↦ x ∈ F) = F.filter (fun x ↦ x ∈ A) := by
        ext x; simp only [Finset.mem_filter]; exact and_comm
      rw [hL, hR, hfilt]
    rw [hproj]
    simpa only [mul_one] using norm_romegaZero_finset_mul_le_burkholder hp zero_le_one F c
      (fun x ↦ if x ∈ A then 1 else 0) (fun x _ ↦ by split_ifs <;> norm_num)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  have hcl : IsClosed {u : romegaZeroSubspace (ENNReal.ofReal p) |
      ‖romegaFinProj p hp A u‖ ≤ (burkholderPStar p - 1) * ‖u‖} :=
    isClosed_le (romegaFinProj p hp A).continuous.norm (continuous_const.mul continuous_norm)
  exact hcl.closure_subset_iff.mpr hspan (dense_span_romegaHaarZero p f)

/-- **Remark 4.10 (`\label{MDS the sequence}`, Part 2)**: `(h_I^n)_{(n,I) ∈ 𝒟_ω}` is an
unconditional Schauder basis of `R_ω^{p,0}` for every `1 < p < ∞`. -/
def romegaBasis (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    UnconditionalSchauderBasis DOmegaIdx ℝ (romegaZeroSubspace (ENNReal.ofReal p)) where
  basis := romegaHaarZero (ENNReal.ofReal p)
  coord := romegaCoordCLM p hp
  ortho i j := by convert romegaCoordCLM_romegaHaarZero p hp i j
  expansion f := by
    let C := burkholderPStar p - 1
    have hC0 : 0 ≤ C := by linarith [one_le_burkholderPStar_sub_one hp]
    rw [SummationFilter.unconditional, HasSum, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u, hu, hfu⟩ := Metric.mem_closure_iff.mp (dense_span_romegaHaarZero p f)
      (ε / (C + 2)) (div_pos hε (by linarith))
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
    dsimp only [Finsupp.sum] at hfu ⊢
    refine ⟨c.support, fun A hFA ↦ ?_⟩
    have hAu : romegaFinProj p hp A (∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x) =
        ∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x := by
      rw [romegaFinProj_apply, ← Finset.sum_subset hFA fun x _ hxF ↦ ?_]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [map_sum, Finset.sum_eq_single x
          (fun y _ hyx ↦ by
            rw [map_smul, romegaCoordCLM_romegaHaarZero, Pi.single_eq_of_ne hyx.symm, smul_zero])
          (fun h ↦ absurd hx h), map_smul, romegaCoordCLM_romegaHaarZero,
          Pi.single_eq_same, smul_eq_mul, mul_one]
      · rw [map_sum, Finset.sum_eq_zero fun y hy ↦ by
          have hyx : y ≠ x := fun h ↦ hxF (h ▸ hy)
          rw [map_smul, romegaCoordCLM_romegaHaarZero, Pi.single_eq_of_ne hyx.symm, smul_zero],
          zero_smul]
    rw [dist_eq_norm, ← romegaFinProj_apply p hp A f]
    have hdiff : romegaFinProj p hp A f - f =
        romegaFinProj p hp A (f - ∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x) +
          ((∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x) - f) := by
      rw [map_sub, hAu]; abel
    rw [dist_eq_norm] at hfu
    rw [hdiff]
    calc ‖romegaFinProj p hp A (f - ∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x) +
            ((∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x) - f)‖
        ≤ ‖romegaFinProj p hp A‖ * ‖f -
          ∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x‖ +
            ‖f - ∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x‖ :=
          (norm_add_le _ _).trans (add_le_add ((romegaFinProj p hp A).le_opNorm _)
            (norm_sub_rev _ _).le)
      _ ≤ C * ‖f - ∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x‖ +
            ‖f - ∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x‖ := by
          gcongr; exact norm_romegaFinProj_le p hp A
      _ = (C + 1) * ‖f - ∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x‖ := by
          ring
      _ < (C + 1) * (ε / (C + 2)) := mul_lt_mul_of_pos_left hfu (by linarith)
      _ < ε := by rw [mul_div_assoc']; exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

@[simp]
theorem romegaBasis_apply (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (x : DOmegaIdx) :
    romegaBasis p hp x = romegaHaarZero (ENNReal.ofReal p) x := (rfl)

@[simp]
theorem romegaBasis_coord (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (x : DOmegaIdx) :
    (romegaBasis p hp).coord x = romegaCoordCLM p hp x := (rfl)

theorem norm_romegaBasis_proj_le (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (A : Finset DOmegaIdx) : ‖(romegaBasis p hp).proj A‖ ≤ burkholderPStar p - 1 :=
  norm_romegaFinProj_le p hp A

/-- **Remark 4.10 (`\label{MDS the sequence}`, Part 3)**: sharp Burkholder bound
`‖D‖ ≤ (p^* - 1)^2 M` and unique existence for diagonal multiplier operators on `R_ω^{p,0}`
(`1 < p < ∞`). -/
theorem exists_romegaDiag_op {p M : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {d : DOmegaIdx → ℝ} (hd : ∀ x, |d x| ≤ M) :
    ∃! D : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p),
      (∀ x : DOmegaIdx, D (romegaHaarZero (ENNReal.ofReal p) x) =
        d x • romegaHaarZero (ENNReal.ofReal p) x) ∧
      ‖D‖ ≤ (burkholderPStar p - 1) ^ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg (d ⟨1, le_rfl, DyadicIdx.root,
    by rw [mem_dyadicUpTo]; exact Nat.zero_le _⟩)).trans (hd _)
  let a : ℓ^∞(DOmegaIdx, ℝ) := ⟨d, memℓp_infty ⟨M, by rintro _ ⟨x, rfl⟩; exact hd x⟩⟩
  let D := (romegaBasis p hp).multiplier a
  have hD_basis : ∀ x : DOmegaIdx, D (romegaHaarZero (ENNReal.ofReal p) x) =
      d x • romegaHaarZero (ENNReal.ofReal p) x := fun x ↦
    (romegaBasis p hp).multiplier_apply_basis a x
  have hD_norm1 : ‖D‖ ≤ (burkholderPStar p - 1) * M := by
    have hC : 0 ≤ (burkholderPStar p - 1) * M :=
      mul_nonneg (by linarith [one_le_burkholderPStar_sub_one hp]) hM
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
    have hspan : ∀ u ∈ Submodule.span ℝ
        (Set.range fun x : DOmegaIdx ↦ romegaHaarZero (ENNReal.ofReal p) x),
        ‖D u‖ ≤ (burkholderPStar p - 1) * M * ‖u‖ := by
      intro u hu
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
      dsimp only [Finsupp.sum]
      rw [map_sum]
      have hDu : ∑ x ∈ c.support, D (c x • romegaHaarZero (ENNReal.ofReal p) x) =
          ∑ x ∈ c.support, (d x * c x) • romegaHaarZero (ENNReal.ofReal p) x :=
        Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, hD_basis x, smul_smul, mul_comm]
      rw [hDu]
      exact norm_romegaZero_finset_mul_le_burkholder hp hM c.support c d (fun x _ ↦ hd x)
    have hcl : IsClosed {u : romegaZeroSubspace (ENNReal.ofReal p) |
        ‖D u‖ ≤ (burkholderPStar p - 1) * M * ‖u‖} :=
      isClosed_le D.continuous.norm (continuous_const.mul continuous_norm)
    exact hcl.closure_subset_iff.mpr hspan (dense_span_romegaHaarZero p f)
  have h1le : 1 ≤ burkholderPStar p - 1 := one_le_burkholderPStar_sub_one hp
  have hsq : burkholderPStar p - 1 ≤ (burkholderPStar p - 1) ^ 2 := by
    simpa only [sq, one_mul] using mul_le_mul_of_nonneg_right h1le (by linarith)
  have hD_norm : ‖D‖ ≤ (burkholderPStar p - 1) ^ 2 * M :=
    hD_norm1.trans (mul_le_mul_of_nonneg_right hsq hM)
  refine ⟨D, ⟨hD_basis, hD_norm⟩, fun D' ⟨hD'_basis, _⟩ ↦ ?_⟩
  exact ((romegaBasis p hp).multiplier_eq_iff.mpr hD'_basis).symm

end Remark410

/-! ### Orthogonal Complementation and Explicit Projection Series (Remarks 4.11–4.12) -/

section Remark411_412

/-- **Remark 4.11**: orthogonal complementation of `R_ω^{p,0}` in
`L_p[0, 1]` with constant `romegaConst p = 2 * brsConst p`, deduced from that of `R_ω^p`. -/
theorem isOrthogComplemented_romegaZeroSubspace_of_brs {p : ℝ} (_hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR : IsOrthogComplemented (ENNReal.ofReal p) (brsConst p)
      (brsSubmodule (ENNReal.ofReal p) Ordinal.omega0)) :
    IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)) := by
  have hR1 : IsOrthogComplemented (ENNReal.ofReal p) (brsConst p)
      (romegaSubspace (ENNReal.ofReal p)) :=
    hR.of_distributionalIso (brsSubmodule_omega0_distributionalIso (ENNReal.ofReal p))
  have h1 : (memLp_const (1 : ℝ)).toLp (fun _ : unitInterval ↦ (1 : ℝ)) ∈
      romegaSubspace (ENNReal.ofReal p) := by
    have heq : (memLp_const (1 : ℝ)).toLp (fun _ : unitInterval ↦ (1 : ℝ)) =
        haarConstLp (ENNReal.ofReal p) := by
      refine Lp.ext ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp,
        coeFn_haarConstLp_ae (ENNReal.ofReal p)] with t h1 h2
      rw [h1, h2]
    rw [heq]; exact haarConstLp_mem_romegaSubspace (ENNReal.ofReal p)
  obtain ⟨hR0, _⟩ := hR1.inf_lpMeanZero h1
  rwa [romegaSubspace_inf_lpMeanZero, ← romegaConst_def] at hR0

private lemma memLp_distributionalEmbedding_haar {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (x : DOmegaIdx) (r : ℝ≥0∞) :
    MemLp ((j (romegaHaarZero (ENNReal.ofReal p) x)).1 : unitInterval → ℝ) r volume := by
  have hae0 : (((romegaHaarZero (ENNReal.ofReal p) x : romegaZeroSubspace (ENNReal.ofReal p)) :
      Lp ℝ (ENNReal.ofReal p) volume) : unitInterval → ℝ) =ᵐ[volume]
      romegaHaarFun x.level x.interval := by
    rw [coe_romegaHaarZero]
    exact coeFn_romegaHaarLp (ENNReal.ofReal p) x.level x.interval
  have hid : IdentDistrib (romegaHaarFun x.level x.interval)
      ((j (romegaHaarZero (ENNReal.ofReal p) x)).1 : unitInterval → ℝ) volume volume :=
    (IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable _).aemeasurable hae0).symm.trans
      (j.identDistrib (romegaHaarZero (ENNReal.ofReal p) x))
  have hval := ae_mem_threeValued_of_identDistrib hid
    (Eventually.of_forall fun t ↦ romegaHaarFun_mem_threeValued x.level x.interval t)
  exact MemLp.of_bound (Lp.aestronglyMeasurable _) 1 (hval.mono fun t ht ↦ by
    rw [Real.norm_eq_abs]; rcases ht with h | h | h <;> rw [h] <;> norm_num)

/-- The `L_q` representative `b_I^n` of a distributional copy `j(h_I^n)`
(`1 < p < ∞`, `q = p/(p-1)`). -/
def romegaCopyLq (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (x : DOmegaIdx) : Lp ℝ (ENNReal.ofReal (p / (p - 1))) (volume : Measure unitInterval) :=
  (memLp_distributionalEmbedding_haar j x (ENNReal.ofReal (p / (p - 1)))).toLp _

private lemma coeFn_romegaCopyLq (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (x : DOmegaIdx) :
    (romegaCopyLq p j x : unitInterval → ℝ) =ᵐ[volume]
      ((j (romegaHaarZero (ENNReal.ofReal p) x)).1 : unitInterval → ℝ) :=
  (memLp_distributionalEmbedding_haar j x (ENNReal.ofReal (p / (p - 1)))).coeFn_toLp

private lemma lpDualPairing_romegaHaarLp_eq_romegaCopyLq {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (x : DOmegaIdx) (y : romegaZeroSubspace (ENNReal.ofReal p)) :
    lpDualPairing (romegaHaarLp (ENNReal.ofReal (p / (p - 1))) x.level x.interval) y.1 =
      lpDualPairing (romegaCopyLq p j x) (j y).1 := by
  rw [lpDualPairing_def, lpDualPairing_def]
  have h1 : (fun t ↦ (romegaHaarLp (ENNReal.ofReal (p / (p - 1))) x.level x.interval :
      unitInterval → ℝ) t * (y.1 : unitInterval → ℝ) t) =ᵐ[volume]
      fun t ↦ ((romegaHaarZero (ENNReal.ofReal p) x).1 : unitInterval → ℝ) t *
        (y.1 : unitInterval → ℝ) t := by
    filter_upwards [coeFn_romegaHaarLp (ENNReal.ofReal (p / (p - 1))) x.level x.interval,
      coeFn_romegaHaarLp (ENNReal.ofReal p) x.level x.interval] with t hq' hp'
    rw [hq', coe_romegaHaarZero, hp']
  have h2 : (fun t ↦ (romegaCopyLq p j x : unitInterval → ℝ) t *
      ((j y).1 : unitInterval → ℝ) t) =ᵐ[volume]
      fun t ↦ ((j (romegaHaarZero (ENNReal.ofReal p) x)).1 : unitInterval → ℝ) t *
        ((j y).1 : unitInterval → ℝ) t := by
    filter_upwards [coeFn_romegaCopyLq p j x] with t hq'
    rw [hq']
  rw [integral_congr_ae h1, integral_congr_ae h2]
  have hjoint := identDistrib_pi_of_isDistributional (Z.subtype.comp j.toLinearMap)
    j.isDistributionalMap ![romegaHaarZero (ENNReal.ofReal p) x, y]
  exact (hjoint.comp (u := fun v : Fin 2 → ℝ ↦ v 0 * v 1) (by fun_prop)).integral_eq

private lemma lpDualPairing_romegaCopyLq_orthogProjLp {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (x : DOmegaIdx) (f : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    lpDualPairing (romegaCopyLq p j x)
        ((hR0.of_distributionalIso j.isoRange).orthogProjLp f) =
      lpDualPairing (romegaCopyLq p j x) f := by
  have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  let hY := hR0.of_distributionalIso j.isoRange
  let bx := (j (romegaHaarZero (ENNReal.ofReal p) x)).1
  let b2 : Lp ℝ 2 volume :=
    (memLp_distributionalEmbedding_haar j x 2).toLp (bx : unitInterval → ℝ)
  have hb2_coe : (b2 : unitInterval → ℝ) =ᵐ[volume] (bx : unitInterval → ℝ) :=
    (memLp_distributionalEmbedding_haar j x 2).coeFn_toLp
  have hPb2 : hY.orthogProjL2 b2 = b2 := by
    have hbp_mem : MemLp (b2 : unitInterval → ℝ) (ENNReal.ofReal p) volume :=
      (memLp_distributionalEmbedding_haar j x (ENNReal.ofReal p)).ae_eq hb2_coe.symm
    have hbp_eq : hbp_mem.toLp (b2 : unitInterval → ℝ) = bx :=
      Lp.ext (hbp_mem.coeFn_toLp.trans hb2_coe)
    have h1 := hY.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hY.ne_top b2 hbp_mem
    rw [← hY.orthogProjLp_def, hbp_eq, hY.orthogProjLp_apply_of_mem
      (j.mem_range.mpr ⟨romegaHaarZero (ENNReal.ofReal p) x, rfl⟩)] at h1
    exact Lp.ext (h1.symm.trans hb2_coe.symm)
  let φ : Lp ℝ (ENNReal.ofReal p) volume →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun g ↦ lpDualPairing (romegaCopyLq p j x) g
      map_add' := fun g₁ g₂ ↦ lpDualPairing_add_right _ g₁ g₂
      map_smul' := fun c g ↦ lpDualPairing_smul_right c _ g }
    ‖romegaCopyLq p j x‖
    (fun g ↦ abs_lpDualPairing_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ g)
  have hφ_apply : ∀ g : Lp ℝ (ENNReal.ofReal p) volume,
      φ g = lpDualPairing (romegaCopyLq p j x) g := fun _ ↦ rfl
  have hdense : ∀ g ∈ lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal p) (μ := volume),
      φ (hY.orthogProjLp g) = φ g := by
    intro g hg
    let g₂ := lpTwoSubmodule.toL2 ⟨g, hg⟩
    have hgp : MemLp (g₂ : unitInterval → ℝ) (ENNReal.ofReal p) volume :=
      (Lp.memLp g).ae_eq (lpTwoSubmodule.toL2_ae ⟨g, hg⟩).symm
    have hg_eq : hgp.toLp (g₂ : unitInterval → ℝ) = g :=
      Lp.ext (hgp.coeFn_toLp.trans (lpTwoSubmodule.toL2_ae ⟨g, hg⟩))
    have hQg : (hY.orthogProjLp g : unitInterval → ℝ) =ᵐ[volume]
        (hY.orthogProjL2 g₂ : unitInterval → ℝ) := by
      rw [← hg_eq, hY.orthogProjLp_def]
      exact hY.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hY.ne_top g₂ hgp
    have hintL : φ (hY.orthogProjLp g) = ⟪b2, hY.orthogProjL2 g₂⟫_ℝ := by
      rw [hφ_apply, lpDualPairing_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_romegaCopyLq p j x, hb2_coe, hQg] with t hq' h2' hQg'
      rw [RCLike.inner_apply, conj_trivial, hq', h2', hQg', mul_comm]
    have hintR : φ g = ⟪b2, g₂⟫_ℝ := by
      rw [hφ_apply, lpDualPairing_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_romegaCopyLq p j x, hb2_coe,
        lpTwoSubmodule.toL2_ae ⟨g, hg⟩] with t hq' h2' hg'
      rw [RCLike.inner_apply, conj_trivial, hq', h2', hg', mul_comm]
    rw [hintL, hintR, ← hY.isLpBoundedOrthogProj_orthogProjL2.1.inner_eq b2 g₂, hPb2]
  have hcl_eq : closure (SetLike.coe (lpTwoSubmodule (α := unitInterval) (E := ℝ)
      (p := ENNReal.ofReal p) (μ := volume))) = Set.univ :=
    (dense_lpTwoSubmodule (α := unitInterval) (E := ℝ) (p := ENNReal.ofReal p)
      (μ := volume) ENNReal.ofReal_ne_top).closure_eq
  have hf_cl : f ∈ closure (SetLike.coe (lpTwoSubmodule (α := unitInterval) (E := ℝ)
      (p := ENNReal.ofReal p) (μ := volume))) := hcl_eq ▸ Set.mem_univ f
  exact (isClosed_eq (φ.comp hY.orthogProjLp).continuous φ.continuous).closure_subset_iff.mpr
    hdense hf_cl

/-- **Remark 4.12 (`\label{important for boundedness of E}`, unconditional series form)**:
for any distributional copy `j : R_ω^{p,0} → Z ≤ L_p[0, 1]`, the orthogonal projection onto
`j(R_ω^{p,0})` is given unconditionally by
`P_{j(R_ω^{p,0})}(f) = ∑_{(n,I) ∈ 𝒟_ω} |I|⁻¹ ⟨b_I^n, f⟩ b_I^n`. -/
theorem hasSum_orthogProjLp_distributionalEmbedding {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (f : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    HasSum
      (fun x : DOmegaIdx ↦
        (x.interval.measure⁻¹ * lpDualPairing (romegaCopyLq p j x) f) •
          (j (romegaHaarZero (ENNReal.ofReal p) x)).1)
      ((hR0.of_distributionalIso j.isoRange).orthogProjLp f)
      (SummationFilter.unconditional DOmegaIdx) := by
  let hY := hR0.of_distributionalIso j.isoRange
  let y : romegaZeroSubspace (ENNReal.ofReal p) :=
    j.symmRange ⟨hY.orthogProjLp f, hY.orthogProjLp_mem f⟩
  have hjy : (j y).1 = hY.orthogProjLp f := j.apply_symmRange _
  have hcoord : ∀ x : DOmegaIdx,
      (romegaBasis p hp).coord x y =
        x.interval.measure⁻¹ * lpDualPairing (romegaCopyLq p j x) f := fun x ↦ by
    rw [romegaBasis_coord, romegaCoordCLM_apply,
      lpDualPairing_romegaHaarLp_eq_romegaCopyLq j x y, hjy,
      lpDualPairing_romegaCopyLq_orthogProjLp hp hR0 j x f]
  let L' : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval) :=
    Z.subtypeL.comp j.toContinuousLinearMap
  have hL'y : L' y = hY.orthogProjLp f := hjy
  have hmap := ((romegaBasis p hp).expansion y).map L' L'.continuous
  rw [← hL'y]
  refine hmap.congr_fun fun x ↦ ?_
  dsimp only [Function.comp_def, L']
  rw [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
    DistributionalEmbedding.toContinuousLinearMap_apply, map_smul, hcoord x]
  rfl

/-- **Remark 4.12 (`\label{important for boundedness of E}`, `tsum` form)**:
`P_{j(R_ω^{p,0})}(f) = ∑' x : 𝒟_ω, |I|⁻¹ ⟨b_I^n, f⟩ b_I^n`. -/
theorem orthogProjLp_distributionalEmbedding_eq_tsum {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (f : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    (hR0.of_distributionalIso j.isoRange).orthogProjLp f =
      ∑' x : DOmegaIdx,
        (x.interval.measure⁻¹ * lpDualPairing (romegaCopyLq p j x) f) •
          (j (romegaHaarZero (ENNReal.ofReal p) x)).1 :=
  (hasSum_orthogProjLp_distributionalEmbedding hp hR0 j f).tsum_eq.symm

/-- **Remark 4.12 (`\label{important for boundedness of E}`, level-sum form)**:
`P_{j(R_ω^{p,0})}(f) = ∑_{n=1}^∞ ∑_{I ∈ 𝒟_{n-1}} |I|⁻¹ ⟨b_I^n, f⟩ b_I^n`. -/
theorem orthogProjLp_distributionalEmbedding_eq_tsum_level {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Z : Submodule ℝ (Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))}
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) Z)
    (f : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    (hR0.of_distributionalIso j.isoRange).orthogProjLp f =
      ∑' n : ℕ, ∑ x ∈ DOmegaIdx.levelFinset n,
        (x.interval.measure⁻¹ * lpDualPairing (romegaCopyLq p j x) f) •
          (j (romegaHaarZero (ENNReal.ofReal p) x)).1 :=
  (DOmegaIdx.hasSum_levelFinset_of_unconditional
    (hasSum_orthogProjLp_distributionalEmbedding hp hR0 j f)).tsum_eq.symm

/-- **Remark 4.12 (`\label{important for boundedness of E}`, canonical `R_ω^{p,0}` form)**:
`P_{R_ω^{p,0}}(f) = ∑_{n=1}^∞ ∑_{I ∈ 𝒟_{n-1}} |I|⁻¹ ⟨h_I^n, f⟩ h_I^n`. -/
theorem orthogProjLp_romegaZeroSubspace_eq_tsum_level {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    (f : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    hR0.orthogProjLp f =
      ∑' n : ℕ, ∑ x ∈ DOmegaIdx.levelFinset n,
        (x.interval.measure⁻¹ *
          lpDualPairing (romegaHaarLp (ENNReal.ofReal (p / (p - 1))) x.level x.interval) f) •
          romegaHaarLp (ENNReal.ofReal p) x.level x.interval := by
  let idE := DistributionalEmbedding.id (ENNReal.ofReal p)
    (romegaZeroSubspace (ENNReal.ofReal p))
  have h1 := orthogProjLp_distributionalEmbedding_eq_tsum_level hp hR0 idE f
  let hY1 := hR0.of_distributionalIso idE.isoRange
  have hrange : LinearMap.range
      (hY1.isLpBoundedOrthogProj_orthogProjL2.extendLp hR0.ne_top).toLinearMap =
      romegaZeroSubspace (ENNReal.ofReal p) := by
    change LinearMap.range
        (hY1.isLpBoundedOrthogProj_orthogProjL2.extendLp hY1.ne_top).toLinearMap =
      romegaZeroSubspace (ENNReal.ofReal p)
    rw [← hY1.orthogProjLp_def, hY1.range_orthogProjLp]
    ext z; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  have hproj_eq : hY1.orthogProjLp f = hR0.orthogProjLp f := by
    have heq : hR0.orthogProjLp =
        hY1.isLpBoundedOrthogProj_orthogProjL2.extendLp hR0.ne_top :=
      hR0.orthogProjLp_eq_extendLp hY1.isLpBoundedOrthogProj_orthogProjL2 hrange
    rw [heq, ← hY1.orthogProjLp_def]
  rw [hproj_eq] at h1
  refine h1.trans (tsum_congr fun n ↦ Finset.sum_congr rfl fun x _ ↦ ?_)
  have hid_x : (idE (romegaHaarZero (ENNReal.ofReal p) x)).1 =
      romegaHaarLp (ENNReal.ofReal p) x.level x.interval := by
    rw [DistributionalEmbedding.id_apply, coe_romegaHaarZero]
  have hcopy : romegaCopyLq p idE x =
      romegaHaarLp (ENNReal.ofReal (p / (p - 1))) x.level x.interval := by
    refine Lp.ext ?_
    filter_upwards [coeFn_romegaCopyLq p idE x,
      coeFn_romegaHaarLp (ENNReal.ofReal p) x.level x.interval,
      coeFn_romegaHaarLp (ENNReal.ofReal (p / (p - 1))) x.level x.interval] with t h1 h2 h3
    rw [h1, hid_x, h2, h3]
  rw [hcopy, hid_x]

end Remark411_412

end Papers.arxiv_2401_09583.BRS
