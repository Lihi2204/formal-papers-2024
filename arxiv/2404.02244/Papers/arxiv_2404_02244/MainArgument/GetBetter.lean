module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.Entropy.Defs
public import Papers.arxiv_2404_02244.Entropy.RuzsaCalculus
public import Papers.arxiv_2404_02244.Entropy.EntropicBSG

/-!
# Entropic Balog--Szemerédi--Gowers Improvement Step

Formalization of the entropic Balog--Szemerédi--Gowers improvement lemma
(`\label{lem:get-better}`, `\eqref{eq:get-better}`) from `arXiv:2404.02244`: given $G$-valued
random variables $(T_1, T_2, T_3)$ with $T_1 + T_2 + T_3 = 0$ on the support of $P$, further
$G$-valued random variables $Y_1, \dots, Y_n$, and $\alpha > 0$, there exists a conditioned
distribution $q_U$ supported inside $\mathrm{supp}(p_{T_2})$ such that
$$\mathrm{d}[q_U; q_U] + \alpha \sum_{i=1}^n \mathrm{d}[Y_i; q_U]
  \le \Bigl(2 + \frac{\alpha n}{2}\Bigr)\delta + \alpha \sum_{i=1}^n \mathrm{d}[Y_i; T_2],$$
where $\delta = \mathbf{I}[T_1 : T_2] + \mathbf{I}[T_1 : T_3] + \mathbf{I}[T_2 : T_3]$.

## Main declarations
- `Papers.arxiv_2404_02244.exists_improved_ruzsaDist`: entropic Balog--Szemerédi--Gowers
  improvement step.

## Source correspondence
- `main.tex`: `\label{lem:get-better}` (`\eqref{eq:get-better}`,
  lines 891–937).

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section GetBetter

variable {G Ω : Type*} [AddCommGroup G]

private lemma add_eq_neg_of_sum_eq_zero {a b c : G} (h : a + b + c = 0) : a + b = -c :=
  eq_neg_of_add_eq_zero_left h

private lemma third_eq_neg_add_of_sum_eq_zero {a b c : G} (h : a + b + c = 0) : c = -(a + b) :=
  eq_neg_of_add_eq_zero_right h

private lemma first_eq_neg_add_of_sum_eq_zero {a b c : G} (h : a + b + c = 0) : a = -(b + c) := by
  have h' : a + (b + c) = 0 := by
    rw [← add_assoc]
    exact h
  exact eq_neg_of_add_eq_zero_left h'

private lemma map_add_eq_map_neg_of_sum_eq_zero {P : PMF Ω} {T₁ T₂ T₃ : Ω → G}
    (hsum : ∀ ω ∈ P.support, T₁ ω + T₂ ω + T₃ ω = 0) :
    P.map (fun ω ↦ T₁ ω + T₂ ω) = P.map (fun ω ↦ -T₃ ω) := by
  classical
  refine PMF.ext fun z ↦ ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hω : ω ∈ P.support
  · rw [add_eq_neg_of_sum_eq_zero (hsum ω hω)]
  · simp [(P.apply_eq_zero_iff ω).mpr hω]

private lemma filter_add_neg_eq_filter {P : PMF Ω} {T₁ T₂ T₃ : Ω → G}
    (hsum : ∀ ω ∈ P.support, T₁ ω + T₂ ω + T₃ ω = 0) {z : G}
    (hz₁₂ : ∃ ω ∈ (fun ω ↦ T₁ ω + T₂ ω) ⁻¹' {-z}, ω ∈ P.support)
    (hz₃ : ∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) :
    P.filter ((fun ω ↦ T₁ ω + T₂ ω) ⁻¹' {-z}) hz₁₂ = P.filter (T₃ ⁻¹' {z}) hz₃ := by
  refine PMF.ext fun ω ↦ ?_
  simp only [PMF.filter_apply]
  have hind : ∀ a : Ω,
      ((fun ω ↦ T₁ ω + T₂ ω) ⁻¹' {-z}).indicator (⇑P) a = (T₃ ⁻¹' {z}).indicator (⇑P) a := by
    intro a
    by_cases ha : a ∈ P.support
    · have h12 : T₁ a + T₂ a = -T₃ a := add_eq_neg_of_sum_eq_zero (hsum a ha)
      have hiff : a ∈ (fun ω ↦ T₁ ω + T₂ ω) ⁻¹' {-z} ↔ a ∈ T₃ ⁻¹' {z} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, h12, neg_inj]
      by_cases hmem : a ∈ T₃ ⁻¹' {z}
      · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
    · have h0 : P a = 0 := (P.apply_eq_zero_iff a).mpr ha
      simp [Set.indicator, h0]
  rw [hind ω]
  congr 2
  exact tsum_congr hind

private lemma sum_fiber_ruzsaDist_third_le {P : PMF Ω} (hP : IsFinSupp P) {T₁ T₂ T₃ : Ω → G}
    (hsum : ∀ ω ∈ P.support, T₁ ω + T₂ ω + T₃ ω = 0) :
    ∑ z ∈ (hP.map T₃).toFinset,
      @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
        (fun hz ↦ ((P.map T₃) z).toReal *
          ruzsaDistPMF ((P.filter (T₃ ⁻¹' {z}) hz).map T₁)
            ((P.filter (T₃ ⁻¹' {z}) hz).map T₂))
        (fun _ ↦ 0) ≤
      3 * mutualInfoRV P T₁ T₂ + 2 * entropyRV P T₃ - entropyRV P T₁ - entropyRV P T₂ := by
  classical
  have hbsg := sum_fiber_ruzsaDist_le hP T₁ T₂
  have hmap12 : P.map (fun ω ↦ T₁ ω + T₂ ω) = P.map (fun ω ↦ -T₃ ω) :=
    map_add_eq_map_neg_of_sum_eq_zero hsum
  have hent12 : entropyRV P (fun ω ↦ T₁ ω + T₂ ω) = entropyRV P T₃ := by
    rw [entropyRV_eq_of_map_eq hmap12, entropyRV_neg]
  have hfin : (hP.map fun ω ↦ T₁ ω + T₂ ω).toFinset = (hP.map T₃).toFinset.image Neg.neg := by
    ext w
    simp only [Finite.mem_toFinset, Finset.mem_image, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨ω, hω, rfl⟩
      refine ⟨T₃ ω, ⟨ω, hω, rfl⟩, ?_⟩
      exact (add_eq_neg_of_sum_eq_zero (hsum ω hω)).symm
    · rintro ⟨z, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨ω, hω, add_eq_neg_of_sum_eq_zero (hsum ω hω)⟩
  have hsum_eq :
      (∑ w ∈ (hP.map fun ω ↦ T₁ ω + T₂ ω).toFinset,
        @dite ℝ (∃ ω ∈ (fun ω ↦ T₁ ω + T₂ ω) ⁻¹' {w}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hw ↦ ((P.map fun ω ↦ T₁ ω + T₂ ω) w).toReal *
            ruzsaDistPMF ((P.filter ((fun ω ↦ T₁ ω + T₂ ω) ⁻¹' {w}) hw).map T₁)
              ((P.filter ((fun ω ↦ T₁ ω + T₂ ω) ⁻¹' {w}) hw).map T₂))
          (fun _ ↦ 0)) =
      ∑ z ∈ (hP.map T₃).toFinset,
        @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hz ↦ ((P.map T₃) z).toReal *
            ruzsaDistPMF ((P.filter (T₃ ⁻¹' {z}) hz).map T₁)
              ((P.filter (T₃ ⁻¹' {z}) hz).map T₂))
          (fun _ ↦ 0) := by
    rw [hfin, Finset.sum_image neg_injective.injOn]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz0 : (P.map T₃) z ≠ 0 :=
      ((P.map T₃).mem_support_iff z).mp ((hP.map T₃).mem_toFinset.mp hz)
    obtain ⟨ω₀, hω₀, hT₃ω₀⟩ := (PMF.mem_support_map_iff T₃ P z).1
      (((P.map T₃).mem_support_iff z).2 hz0)
    have hne₃ : ∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support := ⟨ω₀, hT₃ω₀, hω₀⟩
    have h12ω₀ : T₁ ω₀ + T₂ ω₀ = -z := by
      rw [add_eq_neg_of_sum_eq_zero (hsum ω₀ hω₀), hT₃ω₀]
    have hne₁₂ : ∃ ω ∈ (fun ω ↦ T₁ ω + T₂ ω) ⁻¹' {-z}, ω ∈ P.support := ⟨ω₀, h12ω₀, hω₀⟩
    simp only [hne₁₂, hne₃, ↓reduceDIte]
    have hp_eq : (P.map fun ω ↦ T₁ ω + T₂ ω) (-z) = (P.map T₃) z := by
      rw [hmap12, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hT : z = T₃ ω
      · simp [hT]
      · have hneg : -z ≠ -T₃ ω := fun h ↦ hT (neg_injective h)
        simp [hT, hneg]
    rw [hp_eq, filter_add_neg_eq_filter hsum hne₁₂ hne₃]
  rw [hsum_eq, hent12] at hbsg
  exact hbsg

private lemma entropyRV_pair_eq_of_sum_eq_zero {P : PMF Ω} (hP : IsFinSupp P) {T₁ T₂ T₃ : Ω → G}
    (hsum : ∀ ω ∈ P.support, T₁ ω + T₂ ω + T₃ ω = 0) :
    3 * mutualInfoRV P T₁ T₂ + 2 * entropyRV P T₃ - entropyRV P T₁ - entropyRV P T₂ =
      mutualInfoRV P T₁ T₂ + mutualInfoRV P T₁ T₃ + mutualInfoRV P T₂ T₃ := by
  have h13 : entropyRV P (fun ω ↦ (T₁ ω, T₃ ω)) = entropyRV P (fun ω ↦ (T₁ ω, T₂ ω)) := by
    let φ : G × G → G × G := fun p ↦ (p.1, -(p.1 + p.2))
    have hinj : Function.Injective φ := by
      intro a b h
      have h1 : a.1 = b.1 := (Prod.mk.inj h).1
      have h2 : -(a.1 + a.2) = -(b.1 + b.2) := (Prod.mk.inj h).2
      rw [h1] at h2
      exact Prod.ext h1 (add_left_cancel (neg_injective h2))
    have hmap : P.map (fun ω ↦ (T₁ ω, T₃ ω)) = P.map (φ ∘ fun ω ↦ (T₁ ω, T₂ ω)) := by
      classical
      refine PMF.ext fun p ↦ ?_
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω : ω ∈ P.support
      · have hT₃ := third_eq_neg_add_of_sum_eq_zero (hsum ω hω)
        simp [φ, hT₃]
      · simp [(P.apply_eq_zero_iff ω).mpr hω]
    rw [entropyRV_eq_of_map_eq hmap]
    exact entropyRV_comp_of_injOn P hP hinj.injOn
  have h23 : entropyRV P (fun ω ↦ (T₂ ω, T₃ ω)) = entropyRV P (fun ω ↦ (T₁ ω, T₂ ω)) := by
    let φ : G × G → G × G := fun p ↦ (p.2, -(p.1 + p.2))
    have hinj : Function.Injective φ := by
      intro a b h
      have h2 : a.2 = b.2 := (Prod.mk.inj h).1
      have h1 : -(a.1 + a.2) = -(b.1 + b.2) := (Prod.mk.inj h).2
      rw [h2] at h1
      exact Prod.ext (add_right_cancel (neg_injective h1)) h2
    have hmap : P.map (fun ω ↦ (T₂ ω, T₃ ω)) = P.map (φ ∘ fun ω ↦ (T₁ ω, T₂ ω)) := by
      classical
      refine PMF.ext fun p ↦ ?_
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω : ω ∈ P.support
      · have hT₃ := third_eq_neg_add_of_sum_eq_zero (hsum ω hω)
        simp [φ, hT₃]
      · simp [(P.apply_eq_zero_iff ω).mpr hω]
    rw [entropyRV_eq_of_map_eq hmap]
    exact entropyRV_comp_of_injOn P hP hinj.injOn
  have hm12 : mutualInfoRV P T₁ T₂ =
      entropyRV P T₁ + entropyRV P T₂ - entropyRV P (fun ω ↦ (T₁ ω, T₂ ω)) := rfl
  have hm13 : mutualInfoRV P T₁ T₃ =
      entropyRV P T₁ + entropyRV P T₃ - entropyRV P (fun ω ↦ (T₁ ω, T₃ ω)) := rfl
  have hm23 : mutualInfoRV P T₂ T₃ =
      entropyRV P T₂ + entropyRV P T₃ - entropyRV P (fun ω ↦ (T₂ ω, T₃ ω)) := rfl
  rw [hm12, hm13, hm23, h13, h23]
  ring

private lemma sum_fiber_ruzsaDist_self_le_two_mul {P : PMF Ω} (hP : IsFinSupp P) {T₁ T₂ T₃ : Ω → G}
    (hsum : ∀ ω ∈ P.support, T₁ ω + T₂ ω + T₃ ω = 0) :
    let δ := mutualInfoRV P T₁ T₂ + mutualInfoRV P T₁ T₃ + mutualInfoRV P T₂ T₃
    ∑ z ∈ (hP.map T₃).toFinset,
      @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
        (fun hz ↦ ((P.map T₃) z).toReal *
          ruzsaDistPMF ((P.filter (T₃ ⁻¹' {z}) hz).map T₂)
            ((P.filter (T₃ ⁻¹' {z}) hz).map T₂))
        (fun _ ↦ 0) ≤ 2 * δ := by
  intro δ
  have h1 := sum_fiber_ruzsaDist_third_le hP hsum
  rw [entropyRV_pair_eq_of_sum_eq_zero hP hsum] at h1
  have h2 :
      (∑ z ∈ (hP.map T₃).toFinset,
        @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hz ↦ ((P.map T₃) z).toReal *
            ruzsaDistPMF ((P.filter (T₃ ⁻¹' {z}) hz).map T₂)
              ((P.filter (T₃ ⁻¹' {z}) hz).map T₂))
          (fun _ ↦ 0)) ≤
      2 * ∑ z ∈ (hP.map T₃).toFinset,
        @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hz ↦ ((P.map T₃) z).toReal *
            ruzsaDistPMF ((P.filter (T₃ ⁻¹' {z}) hz).map T₁)
              ((P.filter (T₃ ⁻¹' {z}) hz).map T₂))
          (fun _ ↦ 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    split_ifs with hz
    · have hq₁ : IsFinSupp ((P.filter (T₃ ⁻¹' {z}) hz).map T₁) := (hP.filter _ hz).map T₁
      have hq₂ : IsFinSupp ((P.filter (T₃ ⁻¹' {z}) hz).map T₂) := (hP.filter _ hz).map T₂
      have hself := ruzsaDistPMF_self_le_two_mul hq₁ hq₂
      have hw : 0 ≤ ((P.map T₃) z).toReal := ENNReal.toReal_nonneg
      have hmul := mul_le_mul_of_nonneg_left hself hw
      linarith only [hmul]
    · simp
  linarith only [h1, h2]

private lemma sum_fiber_ruzsaDist_Y_le {P : PMF Ω} (hP : IsFinSupp P) {T₁ T₂ T₃ : Ω → G}
    {n : ℕ} (Y : Fin n → Ω → G) {α : ℝ} (hα : 0 < α) :
    let δ := mutualInfoRV P T₁ T₂ + mutualInfoRV P T₁ T₃ + mutualInfoRV P T₂ T₃
    ∑ z ∈ (hP.map T₃).toFinset,
      @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
        (fun hz ↦ ((P.map T₃) z).toReal *
          (α * ∑ i : Fin n, ruzsaDistPMF (P.map (Y i)) ((P.filter (T₃ ⁻¹' {z}) hz).map T₂)))
        (fun _ ↦ 0) ≤
      α * ((∑ i : Fin n, ruzsaDistRV P (Y i) P T₂) + (n : ℝ) * (δ / 2)) := by
  intro δ
  have hmi12 : 0 ≤ mutualInfoRV P T₁ T₂ := mutualInfoRV_nonneg_of_isFinSupp hP T₁ T₂
  have hmi13 : 0 ≤ mutualInfoRV P T₁ T₃ := mutualInfoRV_nonneg_of_isFinSupp hP T₁ T₃
  have hswap :
      (∑ z ∈ (hP.map T₃).toFinset,
        @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hz ↦ ((P.map T₃) z).toReal *
            (α * ∑ i : Fin n, ruzsaDistPMF (P.map (Y i)) ((P.filter (T₃ ⁻¹' {z}) hz).map T₂)))
          (fun _ ↦ 0)) =
      α * ∑ i : Fin n, condRuzsaDistRV P (Y i) P hP T₂ T₃ := by
    have hlhs :
        (∑ z ∈ (hP.map T₃).toFinset,
          @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
            (fun hz ↦ ((P.map T₃) z).toReal *
              (α * ∑ i : Fin n, ruzsaDistPMF (P.map (Y i)) ((P.filter (T₃ ⁻¹' {z}) hz).map T₂)))
            (fun _ ↦ 0)) =
        ∑ z ∈ (hP.map T₃).toFinset, ∑ i : Fin n,
          @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
            (fun hz ↦ α * (((P.map T₃) z).toReal *
              ruzsaDistPMF (P.map (Y i)) ((P.filter (T₃ ⁻¹' {z}) hz).map T₂)))
            (fun _ ↦ 0) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hz
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · simp
    rw [hlhs, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcond_def :
        condRuzsaDistRV P (Y i) P hP T₂ T₃ =
        ∑ z ∈ (hP.map T₃).toFinset,
          @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
            (fun hz ↦ ((P.map T₃) z).toReal *
              ruzsaDistPMF (P.map (Y i)) ((P.filter (T₃ ⁻¹' {z}) hz).map T₂))
            (fun _ ↦ 0) := rfl
    rw [hcond_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> ring
  have hsum_i :
      (∑ i : Fin n, condRuzsaDistRV P (Y i) P hP T₂ T₃) ≤
      (∑ i : Fin n, ruzsaDistRV P (Y i) P T₂) + (n : ℝ) * (δ / 2) := by
    have hle :
        (∑ i : Fin n, condRuzsaDistRV P (Y i) P hP T₂ T₃) ≤
        ∑ i : Fin n, (ruzsaDistRV P (Y i) P T₂ + δ / 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcond := condRuzsaDistRV_le_add_half_mutualInfoRV hP (Y i) hP T₂ T₃
      dsimp only [δ]
      linarith only [hcond, hmi12, hmi13]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hle
    exact hle
  rw [hswap]
  exact mul_le_mul_of_nonneg_left hsum_i hα.le

private lemma exists_min_of_pmf_weighted_sum_le {γ : Type*} {P : PMF Ω} (hP : IsFinSupp P)
    (Z : Ω → γ) (g : γ → ℝ) {B : ℝ}
    (hsum : ∑ z ∈ (hP.map Z).toFinset, ((P.map Z) z).toReal * g z ≤ B) :
    ∃ z ∈ (hP.map Z).toFinset, g z ≤ B := by
  classical
  by_contra hnot
  push Not at hnot
  have hsum1 : ∑ z ∈ (hP.map Z).toFinset, ((P.map Z) z).toReal = 1 := by
    have h1 : ∑' z : γ, ((P.map Z) z).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun z ↦ (P.map Z).apply_ne_top z, (P.map Z).tsum_coe,
        ENNReal.toReal_one]
    rw [← h1, tsum_eq_sum (s := (hP.map Z).toFinset) (L := .unconditional _) (fun z hz ↦ by
      have hz0 : (P.map Z) z = 0 :=
        ((P.map Z).apply_eq_zero_iff z).mpr fun hm ↦ hz ((hP.map Z).mem_toFinset.mpr hm)
      simp [hz0])]
  have hne : (hP.map Z).toFinset.Nonempty := by
    obtain ⟨ω₀, hω₀⟩ := P.support_nonempty
    exact ⟨Z ω₀, (hP.map Z).mem_toFinset.mpr
      ((PMF.mem_support_map_iff Z P (Z ω₀)).2 ⟨ω₀, hω₀, rfl⟩)⟩
  have hlt :
      (∑ z ∈ (hP.map Z).toFinset, ((P.map Z) z).toReal * B) <
      ∑ z ∈ (hP.map Z).toFinset, ((P.map Z) z).toReal * g z := by
    refine Finset.sum_lt_sum_of_nonempty hne fun z hz ↦ ?_
    have hz0 : (P.map Z) z ≠ 0 :=
      ((P.map Z).mem_support_iff z).mp ((hP.map Z).mem_toFinset.mp hz)
    have hw_pos : 0 < ((P.map Z) z).toReal :=
      ENNReal.toReal_pos hz0 ((P.map Z).apply_ne_top z)
    exact mul_lt_mul_of_pos_left (hnot z hz) hw_pos
  rw [← Finset.sum_mul, hsum1, one_mul] at hlt
  linarith only [hsum, hlt]

/-- **Entropic Balog--Szemerédi--Gowers improvement step** (`\label{lem:get-better}`,
`\eqref{eq:get-better}`): given $G$-valued random variables $(T_1, T_2, T_3)$ with
$T_1 + T_2 + T_3 = 0$ on the support of $P$, further $G$-valued random variables
$Y_1, \dots, Y_n$, and $\alpha > 0$, there exists a finitely supported distribution $q_U$ with
support contained in that of $T_2$ such that
$$\mathrm{d}[q_U; q_U] + \alpha \sum_{i=1}^n \mathrm{d}[Y_i; q_U]
  \le \Bigl(2 + \frac{\alpha n}{2}\Bigr)\delta + \alpha \sum_{i=1}^n \mathrm{d}[Y_i; T_2],$$
where $\delta = \mathbf{I}[T_1 : T_2] + \mathbf{I}[T_1 : T_3] + \mathbf{I}[T_2 : T_3]$. -/
theorem exists_improved_ruzsaDist {P : PMF Ω} (hP : IsFinSupp P) {T₁ T₂ T₃ : Ω → G}
    (hsum : ∀ ω ∈ P.support, T₁ ω + T₂ ω + T₃ ω = 0)
    {n : ℕ} (Y : Fin n → Ω → G) {α : ℝ} (hα : 0 < α) :
    let δ := mutualInfoRV P T₁ T₂ + mutualInfoRV P T₁ T₃ + mutualInfoRV P T₂ T₃
    ∃ q_U : PMF G, IsFinSupp q_U ∧ (q_U.support : Set G) ⊆ (P.map T₂).support ∧
      ruzsaDistPMF q_U q_U + α * ∑ i : Fin n, ruzsaDistPMF (P.map (Y i)) q_U ≤
        (2 + α * (n : ℝ) / 2) * δ + α * ∑ i : Fin n, ruzsaDistRV P (Y i) P T₂ := by
  classical
  intro δ
  let B : ℝ := (2 + α * (n : ℝ) / 2) * δ + α * ∑ i : Fin n, ruzsaDistRV P (Y i) P T₂
  let f : G → ℝ := fun z ↦
    @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
      (fun hz ↦
        ruzsaDistPMF ((P.filter (T₃ ⁻¹' {z}) hz).map T₂)
          ((P.filter (T₃ ⁻¹' {z}) hz).map T₂) +
        α * ∑ i : Fin n, ruzsaDistPMF (P.map (Y i)) ((P.filter (T₃ ⁻¹' {z}) hz).map T₂))
      (fun _ ↦ 0)
  have h1 := sum_fiber_ruzsaDist_self_le_two_mul hP hsum
  have h2 := sum_fiber_ruzsaDist_Y_le (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) hP Y hα
  have hsum_wf :
      (∑ z ∈ (hP.map T₃).toFinset, ((P.map T₃) z).toReal * f z) =
      (∑ z ∈ (hP.map T₃).toFinset,
        @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hz ↦ ((P.map T₃) z).toReal *
            ruzsaDistPMF ((P.filter (T₃ ⁻¹' {z}) hz).map T₂)
              ((P.filter (T₃ ⁻¹' {z}) hz).map T₂))
          (fun _ ↦ 0)) +
      ∑ z ∈ (hP.map T₃).toFinset,
        @dite ℝ (∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hz ↦ ((P.map T₃) z).toReal *
            (α * ∑ i : Fin n, ruzsaDistPMF (P.map (Y i)) ((P.filter (T₃ ⁻¹' {z}) hz).map T₂)))
          (fun _ ↦ 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [f]
    split_ifs with hz
    · ring
    · simp
  have hbound :
      2 * δ + α * ((∑ i : Fin n, ruzsaDistRV P (Y i) P T₂) + (n : ℝ) * (δ / 2)) = B := by
    dsimp only [B]
    ring
  have havg : ∑ z ∈ (hP.map T₃).toFinset, ((P.map T₃) z).toReal * f z ≤ B := by
    dsimp only [δ, B] at h1 h2 hbound ⊢
    linarith only [hsum_wf, h1, h2, hbound]
  obtain ⟨z, hz_mem, hfz⟩ := exists_min_of_pmf_weighted_sum_le hP T₃ f havg
  have hz0 : (P.map T₃) z ≠ 0 :=
    ((P.map T₃).mem_support_iff z).mp ((hP.map T₃).mem_toFinset.mp hz_mem)
  obtain ⟨ω₀, hω₀, hT₃ω₀⟩ := (PMF.mem_support_map_iff T₃ P z).1
    (((P.map T₃).mem_support_iff z).2 hz0)
  have hz : ∃ ω ∈ T₃ ⁻¹' {z}, ω ∈ P.support := ⟨ω₀, hT₃ω₀, hω₀⟩
  refine ⟨(P.filter (T₃ ⁻¹' {z}) hz).map T₂, (hP.filter _ hz).map T₂, ?_, ?_⟩
  · rw [PMF.support_map, PMF.support_filter, PMF.support_map]
    exact Set.image_mono Set.inter_subset_right
  · simp only [f, hz, ↓reduceDIte] at hfz
    exact hfz

end GetBetter

end Papers.arxiv_2404_02244

end
