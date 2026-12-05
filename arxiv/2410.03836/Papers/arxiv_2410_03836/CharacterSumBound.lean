module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03836.CharacterIndicators
public import Papers.arxiv_2410_03836.DivisorSum
public import Papers.arxiv_2410_03836.Exceptional
public import Papers.arxiv_2410_03836.PairCharacterBound

/-!
# Character-Sum Expansion and Lower Bound on $\mathrm{Re}(\chi_{f, r}(\ell, R))$

This module formalizes the character-sum expansion and Weil/Stepanov lower bound in Section 3
(proof of Theorem 3.2, equations (6)–(8)) of Takshak, Kapetanakis, and Sharma
(`arXiv:2410.03836v1`).

## Main declarations

- `Papers.«arxiv-2410.03836».NoPrimMonomialPowerFactor`
- `Papers.«arxiv-2410.03836».noPrimMonomialPowerFactor_props`
- `Papers.«arxiv-2410.03836».charSumOnDenom_re_lower_bound`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 3):
- Proof of Theorem 3.2 (lines 194–224): `NoPrimMonomialPowerFactor`,
  `noPrimMonomialPowerFactor_props`, `charSumOnDenom_re_lower_bound`.
-/

@[expose] public section

open Polynomial Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section CharSumSection

variable {F : Type*} [Field F] [Fintype F]

/-- Non-monomial-power condition on a bivariate rational function
$f(x, y) \in \mathbb{F}_q(x, y)$: for every representation $f = f_1 / f_2$ with
$f_2(\alpha, y) \ne 0$, every primitive $\alpha \in \mathbb{F}_q$, and every divisor
$s \mid q - 1$ with $s > 1$, the specialized univariate rational function $f(\alpha, y)$ is not
of the form $c \, y^t \, G(y)^s$ ($c \in \mathbb{F}_q^*$, $t \in \mathbb{N}$,
$G \in \mathbb{F}_q(y)$). -/
def NoPrimMonomialPowerFactor (f : FractionRing (MvPolynomial (Fin 2) F)) : Prop :=
  ∀ (f₁ f₂ : MvPolynomial (Fin 2) F),
    f = algebraMap _ _ f₁ / algebraMap _ _ f₂ →
    (∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0) →
    ∀ α : F, IsPrimitive α →
      ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
        ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
          algebraMap F[X] (RatFunc F) (evalFirstBivar α f₁) /
            algebraMap F[X] (RatFunc F) (evalFirstBivar α f₂) ≠
            RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s

/-! ### 1. Structural properties and character-sum expansion -/

lemma noPrimMonomialPowerFactor_props (hq : 2 < Fintype.card F)
    {d : ℕ} {f₁ f₂ : MvPolynomial (Fin 2) F}
    (hdeg : f₁.totalDegree + f₂.totalDegree = d)
    (hdenom_ne : ∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0)
    (hnonmon : ∀ α : F, IsPrimitive α →
      ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
        ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
          algebraMap F[X] (RatFunc F) (evalFirstBivar α f₁) /
            algebraMap F[X] (RatFunc F) (evalFirstBivar α f₂) ≠
            RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s) :
    1 ≤ d ∧
    ∀ α : F, IsPrimitive α →
      evalFirstBivar α f₁ ≠ 0 ∧ evalFirstBivar α f₂ ≠ 0 ∧
      (evalFirstBivar α f₁).natDegree + (evalFirstBivar α f₂).natDegree ≤ d := by
  set q1 := Fintype.card F - 1
  have hq1_gt1 : 1 < q1 := by omega
  have hP1_ne : ∀ α : F, IsPrimitive α → evalFirstBivar α f₁ ≠ 0 := by
    intro α hα hP10
    apply hnonmon α hα q1 (dvd_refl q1) hq1_gt1 1 0 0
    simp [hP10, zero_pow (by omega : q1 ≠ 0)]
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq0 : d = 0 := by omega
    rw [hd_eq0] at hdeg
    have hf1_deg : f₁.totalDegree = 0 := by omega
    have hf2_deg : f₂.totalDegree = 0 := by omega
    obtain ⟨α, hα⟩ := exists_primitive_in_field (F := F)
    have hP1 := hP1_ne α hα
    have hP2 := hdenom_ne α hα
    have hdeg1 : (evalFirstBivar α f₁).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (hf1_deg ▸ natDegree_evalFirstBivar_le α f₁)
    have hdeg2 : (evalFirstBivar α f₂).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (hf2_deg ▸ natDegree_evalFirstBivar_le α f₂)
    obtain ⟨c₁, hc₁⟩ := Polynomial.natDegree_eq_zero.mp hdeg1
    obtain ⟨c₂, hc₂⟩ := Polynomial.natDegree_eq_zero.mp hdeg2
    have hc₁_ne : c₁ ≠ 0 := fun h ↦ hP1 (by rw [← hc₁, h, Polynomial.C_0])
    have hc₂_ne : c₂ ≠ 0 := fun h ↦ hP2 (by rw [← hc₂, h, Polynomial.C_0])
    let u : Fˣ := Units.mk0 (c₁ / c₂) (div_ne_zero hc₁_ne hc₂_ne)
    apply hnonmon α hα q1 (dvd_refl q1) hq1_gt1 u 0 1
    rw [← hc₁, ← hc₂, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
      pow_zero, one_pow, mul_one, mul_one]
    change RatFunc.C c₁ / RatFunc.C c₂ = RatFunc.C (c₁ / c₂)
    simp [div_eq_mul_inv]
  refine ⟨hd_pos, fun α hα ↦ ⟨hP1_ne α hα, hdenom_ne α hα, ?_⟩⟩
  have h1 := natDegree_evalFirstBivar_le α f₁
  have h2 := natDegree_evalFirstBivar_le α f₂
  omega

end CharSumSection

/-- The finite set of primitive elements of a finite field $F$. -/
noncomputable def primSet (F : Type*) [Field F] [Fintype F] : Finset F := by
  classical
  exact Finset.univ.filter IsPrimitive

section CharSumSection

variable {F : Type*} [Field F] [Fintype F]

lemma mem_primSet {α : F} : α ∈ primSet F ↔ IsPrimitive α := by
  classical
  simp [primSet]

lemma card_primSet : (primSet F).card = Nat.totient (Fintype.card F - 1) := by
  classical
  unfold primSet
  exact card_primitive_eq_totient

/-- The finite set of $\beta \in F^\times$ at which neither $f_1(\alpha, \beta)$ nor
$f_2(\alpha, \beta)$ vanishes. -/
noncomputable def nonZeroBivarSet (f₁ f₂ : MvPolynomial (Fin 2) F) (α : F) : Finset F := by
  classical
  exact Finset.univ.filter fun β : F ↦
    β ≠ 0 ∧ Polynomial.eval β (evalFirstBivar α f₁) ≠ 0 ∧
      Polynomial.eval β (evalFirstBivar α f₂) ≠ 0

lemma mem_nonZeroBivarSet {f₁ f₂ : MvPolynomial (Fin 2) F} {α β : F} :
    β ∈ nonZeroBivarSet f₁ f₂ α ↔
      β ≠ 0 ∧ Polynomial.eval β (evalFirstBivar α f₁) ≠ 0 ∧
        Polynomial.eval β (evalFirstBivar α f₂) ≠ 0 := by
  classical
  simp [nonZeroBivarSet]

/-- The finite set of $\beta \in F$ at which the denominator $f_2(\alpha, \beta)$ is nonzero. -/
noncomputable def denomNonZeroSet (f₂ : MvPolynomial (Fin 2) F) (α : F) : Finset F := by
  classical
  exact Finset.univ.filter fun β : F ↦ Polynomial.eval β (evalFirstBivar α f₂) ≠ 0

lemma mem_denomNonZeroSet {f₂ : MvPolynomial (Fin 2) F} {α β : F} :
    β ∈ denomNonZeroSet f₂ α ↔ Polynomial.eval β (evalFirstBivar α f₂) ≠ 0 := by
  classical
  simp [denomNonZeroSet]

lemma denomNonZeroSet_eq_filter (f₂ : MvPolynomial (Fin 2) F) (α : F) :
    denomNonZeroSet f₂ α =
      (by classical
          exact Finset.univ.filter fun β : F ↦ Polynomial.eval β (evalFirstBivar α f₂) ≠ 0) := by
  classical
  rfl

lemma tripleCount_eq_sum_card_nonZeroBivarSet (r : ℕ) (f₁ f₂ : MvPolynomial (Fin 2) F)
    (ℓ R : ℕ)
    [hdec : ∀ α : F, DecidablePred fun β : F ↦
      IsEFree ℓ β ∧ IsRFFree R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)] :
    tripleCount r f₁ f₂ ℓ R =
      ∑ α ∈ primSet F,
        ((nonZeroBivarSet f₁ f₂ α).filter fun β : F ↦
          IsEFree ℓ β ∧ IsRFFree R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).card := by
  classical
  have hcard_img : ∀ α : F,
      (@Finset.filter F (fun β : F ↦
        IsEFree ℓ β ∧ IsRFFree R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂))
        (hdec α) (nonZeroBivarSet f₁ f₂ α)).card =
      ((@Finset.filter F (fun β : F ↦
        IsEFree ℓ β ∧ IsRFFree R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂))
        (hdec α) (nonZeroBivarSet f₁ f₂ α)).image
          fun β : F ↦ (α, β)).card :=
    fun α ↦ (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
  rw [Finset.sum_congr rfl fun α _ ↦ hcard_img α, ← Finset.card_biUnion]
  · rw [tripleCount_def]
    refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
    rcases p with ⟨α, β⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, mem_primSet, mem_nonZeroBivarSet, eval_evalFirstBivar]
    constructor
    · rintro ⟨hα, hβ_free, hdenom, hval_free⟩
      refine ⟨α, hα, β, ⟨⟨hβ_free.1, ?_, hdenom⟩, hβ_free, hval_free⟩, rfl⟩
      intro hnum0
      obtain ⟨γ, hγ0, hγr⟩ := hval_free.2.2.2.1
      exact pow_ne_zero r hγ0 (hγr.trans (by rw [hnum0, zero_div]))
    · rintro ⟨α', hα', β', ⟨⟨_, _, hdenom⟩, hβ_free, hval_free⟩, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hα', hβ_free, hdenom, hval_free⟩
  · intro α₁ _ α₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨β₁, _, rfl⟩
    rcases hp2 with ⟨β₂, _, hpair⟩
    exact hne (Prod.mk.inj hpair).1.symm

lemma eFreeCharFun_re_bounds {e : ℕ} (he : 0 < e) (he_dvd : e ∣ Fintype.card F - 1) (x : F) :
    0 ≤ (eFreeCharFun e x).re ∧ (eFreeCharFun e x).re ≤ 1 := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [eFreeCharFun_zero he]
    exact ⟨by exact_mod_cast (totientRatio_pos he).le, by exact_mod_cast totientRatio_le_one e⟩
  · rw [eFreeCharFun_eq_indicator he_dvd hx0]
    split_ifs <;> simp

lemma rfFreeCharFun_re_bounds {R r : ℕ} (hR : 0 < R) (hr : 0 < r)
    (hr_dvd : r ∣ Fintype.card F - 1) (hR_dvd : R ∣ (Fintype.card F - 1) / r) (x : F) :
    0 ≤ (rfFreeCharFun R r x).re ∧ (rfFreeCharFun R r x).re ≤ 1 := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [rfFreeCharFun_zero hR hr]
    have hpos : 0 < (totientRatio R : ℝ) / (r : ℝ) :=
      div_pos (by exact_mod_cast totientRatio_pos hR) (Nat.cast_pos.mpr hr)
    have hle1 : (totientRatio R : ℝ) / (r : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hr)]
      have hR1 : (totientRatio R : ℝ) ≤ 1 := by exact_mod_cast totientRatio_le_one R
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hre : (((totientRatio R : ℂ) / (r : ℂ))).re = (totientRatio R : ℝ) / (r : ℝ) := by
      rw [show (totientRatio R : ℂ) = ((totientRatio R : ℝ) : ℂ) by norm_cast,
        show (r : ℂ) = ((r : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre]
    exact ⟨hpos.le, hle1⟩
  · rw [rfFreeCharFun_eq_indicator hr hr_dvd hR_dvd hx0]
    split_ifs <;> simp

lemma eFreeCharFun_im_eq_zero {e : ℕ} (he : 0 < e) (he_dvd : e ∣ Fintype.card F - 1) (x : F) :
    (eFreeCharFun e x).im = 0 := by
  by_cases hx0 : x = 0
  · subst hx0; rw [eFreeCharFun_zero he]; simp
  · rw [eFreeCharFun_eq_indicator he_dvd hx0]; split_ifs <;> simp

lemma rfFreeCharFun_im_eq_zero {R r : ℕ} (hR : 0 < R) (hr : 0 < r)
    (hr_dvd : r ∣ Fintype.card F - 1) (hR_dvd : R ∣ (Fintype.card F - 1) / r) (x : F) :
    (rfFreeCharFun R r x).im = 0 := by
  by_cases hx0 : x = 0
  · subst hx0; rw [rfFreeCharFun_zero hR hr]; simp
  · rw [rfFreeCharFun_eq_indicator hr hr_dvd hR_dvd hx0]; split_ifs <;> simp

lemma denomNonZeroSet_card_ge (f₂ : MvPolynomial (Fin 2) F) (α : F)
    (hP2 : evalFirstBivar α f₂ ≠ 0) :
    Fintype.card F ≤ (denomNonZeroSet f₂ α).card + (evalFirstBivar α f₂).natDegree := by
  classical
  let Z := Finset.univ.filter fun β : F ↦ Polynomial.eval β (evalFirstBivar α f₂) = 0
  have hpart : (denomNonZeroSet f₂ α).card + Z.card = Fintype.card F := by
    have hunion : denomNonZeroSet f₂ α ∪ Z = Finset.univ := by
      ext β
      simp only [denomNonZeroSet, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, ne_eq]
      tauto
    have hdisj : Disjoint (denomNonZeroSet f₂ α) Z := by
      rw [Finset.disjoint_left]
      intro β h1 h2
      simp only [denomNonZeroSet, Z, Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hZ_le : Z.card ≤ (evalFirstBivar α f₂).natDegree := by
    have hsub : Z.val ⊆ (evalFirstBivar α f₂).roots := by
      intro β hβ
      rw [Finset.mem_val, Finset.mem_filter] at hβ
      exact (Polynomial.mem_roots hP2).mpr hβ.2
    exact (Multiset.card_le_card ((Multiset.le_iff_subset Z.nodup).mpr hsub)).trans
      (Polynomial.card_roots' (evalFirstBivar α f₂))
  omega

lemma bdry_sum_le [DecidableEq F] {r ℓ R : ℕ} (hr : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    (hR : 0 < R) (hR_dvd : R ∣ (Fintype.card F - 1) / r)
    (f₁ f₂ : MvPolynomial (Fin 2) F) (α : F) (hP1 : evalFirstBivar α f₁ ≠ 0) :
    (∑ β ∈ denomNonZeroSet f₂ α \ nonZeroBivarSet f₁ f₂ α,
      eFreeCharFun ℓ β *
        rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re ≤
      (totientRatio ℓ : ℝ) +
        ((evalFirstBivar α f₁).natDegree : ℝ) * ((totientRatio R : ℝ) / (r : ℝ)) := by
  have hdec : ‹DecidableEq F› = Classical.decEq F := Subsingleton.elim _ _
  subst hdec
  classical
  let B := denomNonZeroSet f₂ α \ nonZeroBivarSet f₁ f₂ α
  let B0 := B.filter (· = (0 : F))
  let B1 := B.filter fun β : F ↦ β ≠ 0 ∧ Polynomial.eval β (evalFirstBivar α f₁) = 0
  have hB_eq : B = B0 ∪ B1 := by
    ext β
    simp only [B, B0, B1, denomNonZeroSet, nonZeroBivarSet, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union, not_and_or, not_not]
    constructor
    · rintro ⟨h2, h0 | h1 | h2'⟩
      · exact Or.inl ⟨⟨h2, Or.inl h0⟩, h0⟩
      · by_cases hβ0 : β = 0
        · exact Or.inl ⟨⟨h2, Or.inl hβ0⟩, hβ0⟩
        · exact Or.inr ⟨⟨h2, Or.inr (Or.inl h1)⟩, hβ0, h1⟩
      · exact absurd h2' h2
    · rintro (⟨hB, _⟩ | ⟨hB, _⟩) <;> exact hB
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro β h0 h1
    simp only [B0, B1, Finset.mem_filter] at h0 h1
    exact h1.2.1 h0.2
  change (∑ β ∈ B, eFreeCharFun ℓ β *
    rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re ≤ _
  rw [hB_eq, Finset.sum_union hdisj, Complex.add_re]
  refine add_le_add ?_ ?_
  · have hB0_sub : B0 ⊆ ({0} : Finset F) := fun β hβ ↦ by
      simp only [B0, Finset.mem_filter] at hβ
      simp [hβ.2]
    calc (∑ β ∈ B0, eFreeCharFun ℓ β *
            rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re
        ≤ ∑ β ∈ ({0} : Finset F), (eFreeCharFun ℓ β *
            rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re := by
          rw [Complex.re_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg hB0_sub fun β _ _ ↦ ?_
          rw [Complex.mul_re, eFreeCharFun_im_eq_zero hℓ hℓ_dvd,
            rfFreeCharFun_im_eq_zero hR hr hr_dvd hR_dvd, mul_zero, sub_zero]
          exact mul_nonneg (eFreeCharFun_re_bounds hℓ hℓ_dvd _).1
            (rfFreeCharFun_re_bounds hR hr hr_dvd hR_dvd _).1
      _ = (eFreeCharFun ℓ (0 : F) *
            rfFreeCharFun R r (evalBivarPoint α 0 f₁ / evalBivarPoint α 0 f₂)).re := by simp
      _ = (eFreeCharFun ℓ (0 : F)).re *
            (rfFreeCharFun R r (evalBivarPoint α 0 f₁ / evalBivarPoint α 0 f₂)).re := by
          rw [Complex.mul_re, eFreeCharFun_im_eq_zero hℓ hℓ_dvd,
            rfFreeCharFun_im_eq_zero hR hr hr_dvd hR_dvd, mul_zero, sub_zero]
      _ ≤ (totientRatio ℓ : ℝ) * 1 := by
          refine mul_le_mul ?_ (rfFreeCharFun_re_bounds hR hr hr_dvd hR_dvd _).2
            (rfFreeCharFun_re_bounds hR hr hr_dvd hR_dvd _).1
            (by exact_mod_cast (totientRatio_pos hℓ).le)
          rw [eFreeCharFun_zero hℓ]
          simp
      _ = (totientRatio ℓ : ℝ) := mul_one _
  · have hB1_card : B1.card ≤ (evalFirstBivar α f₁).natDegree := by
      have hsub : B1.val ⊆ (evalFirstBivar α f₁).roots := by
        intro β hβ
        rw [Finset.mem_val, Finset.mem_filter] at hβ
        exact (Polynomial.mem_roots hP1).mpr hβ.2.2
      exact (Multiset.card_le_card ((Multiset.le_iff_subset B1.nodup).mpr hsub)).trans
        (Polynomial.card_roots' (evalFirstBivar α f₁))
    have hterm_le : ∀ β ∈ B1,
        (eFreeCharFun ℓ β *
          rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re ≤
        (totientRatio R : ℝ) / (r : ℝ) := by
      intro β hβ
      simp only [B1, Finset.mem_filter, eval_evalFirstBivar] at hβ
      rw [Complex.mul_re, eFreeCharFun_im_eq_zero hℓ hℓ_dvd,
        rfFreeCharFun_im_eq_zero hR hr hr_dvd hR_dvd,
        mul_zero, sub_zero, hβ.2.2, zero_div, rfFreeCharFun_zero hR hr]
      have hre : (((totientRatio R : ℂ) / (r : ℂ))).re = (totientRatio R : ℝ) / (r : ℝ) := by
        rw [show (totientRatio R : ℂ) = ((totientRatio R : ℝ) : ℂ) by norm_cast,
          show (r : ℂ) = ((r : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hre]
      have hnonneg : 0 ≤ (totientRatio R : ℝ) / (r : ℝ) :=
        div_nonneg (by exact_mod_cast (totientRatio_pos hR).le) (Nat.cast_nonneg r)
      calc (eFreeCharFun ℓ β).re * ((totientRatio R : ℝ) / (r : ℝ))
          ≤ 1 * ((totientRatio R : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_right (eFreeCharFun_re_bounds hℓ hℓ_dvd β).2 hnonneg
        _ = (totientRatio R : ℝ) / (r : ℝ) := one_mul _
    rw [Complex.re_sum]
    calc ∑ β ∈ B1, (eFreeCharFun ℓ β *
            rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re
        ≤ ∑ _ ∈ B1, ((totientRatio R : ℝ) / (r : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (B1.card : ℝ) * ((totientRatio R : ℝ) / (r : ℝ)) := by simp
      _ ≤ ((evalFirstBivar α f₁).natDegree : ℝ) * ((totientRatio R : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB1_card)
            (div_nonneg (by exact_mod_cast (totientRatio_pos hR).le) (Nat.cast_nonneg r))

/-- The expanded character sum over primitive $\alpha \in F$ and non-pole $\beta \in F$ for the
product of indicator sums $\rho_\ell(\beta) \mathbb{I}_{R, r}(f(\alpha, \beta))$. -/
noncomputable def charSumOnDenom (r : ℕ) (f₁ f₂ : MvPolynomial (Fin 2) F) (ℓ R : ℕ) : ℂ :=
  ((totientRatio ℓ : ℂ) * (totientRatio R : ℂ) / (r : ℂ)) *
    ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
      ((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
      ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
        (Nat.totient (partCoprime d₂ r) : ℂ)) *
      ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
        ∑ α ∈ primSet F,
          ∑ β ∈ denomNonZeroSet f₂ α,
            extMulChar χ₁ β *
              extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)

lemma charSumOnDenom_def (r : ℕ) (f₁ f₂ : MvPolynomial (Fin 2) F) (ℓ R : ℕ) :
    charSumOnDenom r f₁ f₂ ℓ R =
      ((totientRatio ℓ : ℂ) * (totientRatio R : ℂ) / (r : ℂ)) *
        ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
          ((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
          ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
            (Nat.totient (partCoprime d₂ r) : ℂ)) *
          ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
            ∑ α ∈ primSet F,
              ∑ β ∈ denomNonZeroSet f₂ α,
                extMulChar χ₁ β *
                  extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) := rfl

lemma charSumOnDenom_eq_sum_indicator (r : ℕ) (f₁ f₂ : MvPolynomial (Fin 2) F) (ℓ R : ℕ) :
    charSumOnDenom r f₁ f₂ ℓ R =
      ∑ α ∈ primSet F,
        ∑ β ∈ denomNonZeroSet f₂ α,
          eFreeCharFun ℓ β *
            rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) := by
  classical
  unfold charSumOnDenom
  have hinner : ∀ α ∈ primSet F,
      (∑ β ∈ denomNonZeroSet f₂ α,
        eFreeCharFun ℓ β *
          rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)) =
      ((totientRatio ℓ : ℂ) * (totientRatio R : ℂ) / (r : ℂ)) *
        ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
          ((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
          ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
            (Nat.totient (partCoprime d₂ r) : ℂ)) *
          ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
            ∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₁ β *
                extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) := by
    intro α _
    simp only [eFreeCharFun_def, rfFreeCharFun_def]
    calc ∑ β ∈ denomNonZeroSet f₂ α,
          ((totientRatio ℓ : ℂ) *
            ∑ d₁ ∈ ℓ.divisors, ((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
              ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, extMulChar χ₁ β) *
          (((totientRatio R : ℂ) / (r : ℂ)) *
            ∑ d₂ ∈ (R * r).divisors,
              ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
                (Nat.totient (partCoprime d₂ r) : ℂ)) *
              ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
                extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂))
        = ((totientRatio ℓ : ℂ) * (totientRatio R : ℂ) / (r : ℂ)) *
            ∑ β ∈ denomNonZeroSet f₂ α,
              (∑ d₁ ∈ ℓ.divisors, ((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
                ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, extMulChar χ₁ β) *
              (∑ d₂ ∈ (R * r).divisors,
                ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
                  (Nat.totient (partCoprime d₂ r) : ℂ)) *
                ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
                  extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ by ring
      _ = _ := by
          congr 1
          simp_rw [Finset.sum_mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
          have hterm : ∀ β ∈ denomNonZeroSet f₂ α,
              (((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
                ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, extMulChar χ₁ β) *
              (((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
                (Nat.totient (partCoprime d₂ r) : ℂ)) *
                ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
                  extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)) =
              (((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
                ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
                  (Nat.totient (partCoprime d₂ r) : ℂ))) *
              ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
                extMulChar χ₁ β *
                  extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂) := by
            intro β _
            rw [mul_mul_mul_comm, Finset.sum_mul_sum]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
          rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := primSet F)]; refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Finset.sum_comm (s := primSet F)]; refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  rw [Finset.sum_comm (s := primSet F)]; refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
  rw [Finset.sum_comm (s := primSet F)]

lemma sum_abs_moebius_div_totient_mul_totient_eq (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ d₁ ∈ ℓ.divisors,
      (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) * (Nat.totient d₁ : ℝ) =
      (squarefreeDivisorCount ℓ : ℝ) := by
  have h2 := sum_abs_moebius_div_totient_mul_totient hℓ zero_lt_one
  rw [partCoprime_one_right, Nat.gcd_self] at h2
  simpa using h2

lemma sum_abs_moebius_div_totient_mul_totient_mul_eq (R r : ℕ) (hR : 0 < R) (hr : 0 < r) :
    ∑ d₂ ∈ (R * r).divisors,
      (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
        (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ) =
      (r : ℝ) * (squarefreeDivisorCount R : ℝ) := by
  have h1 := sum_abs_moebius_div_totient_mul_totient (Nat.mul_pos hR hr) hr
  have hgcd1 : Nat.gcd (R * r) r = r := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_mul_left_right R r
  have hpart : partCoprime (R * r) r = R := by
    rw [partCoprime_def, hgcd1, Nat.mul_div_cancel R hr]
  have hgcd2 : Nat.gcd (R * r) (partCoprime (R * r) r) = R := by
    rw [hpart, Nat.mul_comm R r]
    exact Nat.gcd_mul_left_left r R
  rw [hgcd1, hgcd2] at h1
  exact h1

lemma charSumOnDenom_re_lower_bound
    (hq : 2 < Fintype.card F) {r d ℓ R : ℕ}
    (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ_pos : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    (hR_pos : 0 < R) (hR_dvd : R ∣ (Fintype.card F - 1) / r)
    {f₁ f₂ : MvPolynomial (Fin 2) F}
    (hdeg : f₁.totalDegree + f₂.totalDegree = d)
    (hdenom_ne : ∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0)
    (hnonmon : ∀ α : F, IsPrimitive α →
      ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
        ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
          algebraMap F[X] (RatFunc F) (evalFirstBivar α f₁) /
            algebraMap F[X] (RatFunc F) (evalFirstBivar α f₂) ≠
            RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s) :
    (Nat.totient (Fintype.card F - 1) : ℝ) *
      (((totientRatio ℓ : ℝ) * (totientRatio R : ℝ) / (r : ℝ)) *
        ((Fintype.card F : ℝ) - (d : ℝ) -
          (d : ℝ) *
            ((r : ℝ) * (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount R : ℝ) - 1) *
            Real.sqrt (Fintype.card F))) ≤
      (charSumOnDenom r f₁ f₂ ℓ R).re := by
  classical
  set q := Fintype.card F
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  have hRr_dvd : R * r ∣ q1 := by
    obtain ⟨k, hk⟩ := hR_dvd
    have hmul : (q1 / r) * r = q1 := Nat.div_mul_cancel hr_dvd
    refine ⟨k, ?_⟩
    calc q1 = (q1 / r) * r := hmul.symm
      _ = (R * k) * r := by rw [hk]
      _ = R * r * k := by ring
  obtain ⟨_, hP_props⟩ := noPrimMonomialPowerFactor_props hq hdeg hdenom_ne hnonmon
  have hprimF_card : (primSet F).card = Nat.totient q1 := by
    unfold primSet
    convert card_primitive_eq_totient
  set pref : ℝ := (totientRatio ℓ : ℝ) * (totientRatio R : ℝ) / (r : ℝ)
  have hpref_pos : 0 < pref := by
    dsimp only [pref]
    exact div_pos (mul_pos (by exact_mod_cast totientRatio_pos hℓ_pos)
      (by exact_mod_cast totientRatio_pos hR_pos)) (Nat.cast_pos.mpr hr_pos)
  let term := fun (d₁ d₂ : ℕ) ↦
    ((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
    ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
      (Nat.totient (partCoprime d₂ r) : ℂ)) *
    ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
      ∑ α ∈ primSet F, ∑ β ∈ denomNonZeroSet f₂ α,
        extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)
  have h1_mem_ℓ : (1 : ℕ) ∈ ℓ.divisors := Nat.one_mem_divisors.mpr hℓ_pos.ne'
  have h1_mem_Rr : (1 : ℕ) ∈ (R * r).divisors :=
    Nat.one_mem_divisors.mpr (Nat.mul_pos hR_pos hr_pos).ne'
  have hsplit : (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors, term d₁ d₂) =
      term 1 1 +
        (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
          if d₁ = 1 ∧ d₂ = 1 then 0 else term d₁ d₂) := by
    rw [← Finset.sum_product']
    have hmem11 : ((1 : ℕ), (1 : ℕ)) ∈ ℓ.divisors ×ˢ (R * r).divisors :=
      Finset.mem_product.mpr ⟨h1_mem_ℓ, h1_mem_Rr⟩
    rw [← Finset.add_sum_erase _ _ hmem11]
    congr 1
    have herase : (∑ x ∈ (ℓ.divisors ×ˢ (R * r).divisors).erase (1, 1),
        if x.1 = 1 ∧ x.2 = 1 then 0 else term x.1 x.2) =
      ∑ x ∈ ℓ.divisors ×ˢ (R * r).divisors,
        if x.1 = 1 ∧ x.2 = 1 then 0 else term x.1 x.2 := by
      rw [Finset.sum_subset (Finset.erase_subset (1, 1) _)]
      intro x hx hnot
      have hx11 : x = (1, 1) := by
        by_contra hne
        exact hnot (Finset.mem_erase.mpr ⟨hne, hx⟩)
      subst hx11
      simp
    rw [← Finset.sum_product', ← herase]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : ¬ (x.1 = 1 ∧ x.2 = 1) := fun h ↦
      (Finset.mem_erase.mp hx).1 (Prod.ext h.1 h.2)
    simp [hne]
  have hmain_term : (term 1 1).re =
      ∑ α ∈ primSet F, ((denomNonZeroSet f₂ α).card : ℝ) := by
    dsimp only [term]
    have hpart1 : partCoprime 1 r = 1 := by simp [partCoprime_def]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one, Nat.cast_one,
      div_one, one_mul, hpart1, mulCharsOfOrder_one, Finset.sum_singleton, extMulChar_one, mul_one,
      Finset.sum_const, nsmul_eq_mul, Complex.re_sum, Complex.natCast_re]
  have herr_bound : ∀ d₁ ∈ ℓ.divisors, ∀ d₂ ∈ (R * r).divisors,
      ‖if d₁ = 1 ∧ d₂ = 1 then 0 else term d₁ d₂‖ ≤
        (if d₁ = 1 ∧ d₂ = 1 then 0 else
          (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
          (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
            (Nat.totient (partCoprime d₂ r) : ℝ)) *
          ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
            ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)))) := by
    intro d₁ hd₁ d₂ hd₂
    split_ifs with h11
    · simp
    · dsimp only [term]
      rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_intCast, Complex.norm_intCast,
        Complex.norm_natCast, Complex.norm_natCast]
      have hsingle : ∀ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∀ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
          ∀ α ∈ primSet F,
            ‖∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ ≤
              (d : ℝ) * Real.sqrt q := by
        intro χ₁ hχ₁ χ₂ hχ₂ α hα
        have hα_prim : IsPrimitive α := mem_primSet.mp hα
        obtain ⟨hP10, hP20, hdeg_le⟩ := hP_props α hα_prim
        have hne1 : ¬ (χ₁ = 1 ∧ χ₂ = 1) := by
          rintro ⟨rfl, rfl⟩
          simp only [mem_mulCharsOfOrder, orderOf_one] at hχ₁ hχ₂
          exact h11 ⟨hχ₁.symm, hχ₂.symm⟩
        have hsum_rw : (∑ β ∈ denomNonZeroSet f₂ α,
            extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)) =
            ∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
              extMulChar χ₁ β *
                extMulChar χ₂
                  (Polynomial.eval β (evalFirstBivar α f₁) /
                    Polynomial.eval β (evalFirstBivar α f₂)) := by
          dsimp only [denomNonZeroSet]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [eval_evalFirstBivar]
        rw [hsum_rw]
        calc ‖∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
              extMulChar χ₁ β *
                extMulChar χ₂
                  (Polynomial.eval β (evalFirstBivar α f₁) /
                    Polynomial.eval β (evalFirstBivar α f₂))‖
            ≤ (((evalFirstBivar α f₁).natDegree + (evalFirstBivar α f₂).natDegree : ℕ) : ℝ) *
                Real.sqrt q :=
              norm_sum_extMulChar_pair_le _ _ hP10 hP20 (hnonmon α hα_prim) χ₁ χ₂ hne1
          _ ≤ (d : ℝ) * Real.sqrt q :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_le) (Real.sqrt_nonneg _)
      have hsum_χ : ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
          ∑ α ∈ primSet F, ∑ β ∈ denomNonZeroSet f₂ α,
            extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ ≤
          (Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
            ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
        calc ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
              ∑ α ∈ primSet F, ∑ β ∈ denomNonZeroSet f₂ α,
                extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖
            ≤ ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁,
                ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
                  ∑ α ∈ primSet F, ‖∑ β ∈ denomNonZeroSet f₂ α,
                    extMulChar χ₁ β *
                      extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
          _ ≤ ∑ _ ∈ mulCharsOfOrder (F := F) d₁,
                ∑ _ ∈ mulCharsOfOrder (F := F) d₂,
                  ∑ _ ∈ primSet F, ((d : ℝ) * Real.sqrt q) :=
              Finset.sum_le_sum fun χ₁ hχ₁ ↦ Finset.sum_le_sum fun χ₂ hχ₂ ↦
                Finset.sum_le_sum fun α hα ↦ hsingle χ₁ hχ₁ χ₂ hχ₂ α hα
          _ = (Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
                ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hprimF_card,
                card_mulCharsOfOrder_eq_totient
                  ((Nat.dvd_of_mem_divisors hd₁).trans hℓ_dvd),
                card_mulCharsOfOrder_eq_totient
                  ((Nat.dvd_of_mem_divisors hd₂).trans hRr_dvd)]
              ring
      exact mul_le_mul_of_nonneg_left hsum_χ (by positivity)
  have herr_sum_le :
      ‖∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
        if d₁ = 1 ∧ d₂ = 1 then 0 else term d₁ d₂‖ ≤
      (Nat.totient q1 : ℝ) * ((d : ℝ) *
        ((r : ℝ) * (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount R : ℝ) - 1) *
        Real.sqrt q) := by
    have hnorm_le : ‖∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
        if d₁ = 1 ∧ d₂ = 1 then 0 else term d₁ d₂‖ ≤
        ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
          (if d₁ = 1 ∧ d₂ = 1 then 0 else
            (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
            (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) *
            ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
              ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)))) :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun d₁ hd₁ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₂ hd₂ ↦ herr_bound d₁ hd₁ d₂ hd₂))
    have hsum_eval :
        (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
          (if d₁ = 1 ∧ d₂ = 1 then 0 else
            (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
            (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) *
            ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
              ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q))))) ≤
        (Nat.totient q1 : ℝ) * ((d : ℝ) *
          ((r : ℝ) * (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount R : ℝ) - 1) *
          Real.sqrt q) := by
      have hfull :
          (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
            (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
            (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) *
            ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
              ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)))) =
          (squarefreeDivisorCount ℓ : ℝ) * ((r : ℝ) * (squarefreeDivisorCount R : ℝ)) *
            ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
        calc (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
              (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
              ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
                ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q))))
            = (∑ d₁ ∈ ℓ.divisors,
                (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
                  (Nat.totient d₁ : ℝ)) *
              (∑ d₂ ∈ (R * r).divisors,
                (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                  (Nat.totient (partCoprime d₂ r) : ℝ)) *
                  (Nat.totient d₂ : ℝ)) *
              ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
          _ = (squarefreeDivisorCount ℓ : ℝ) * ((r : ℝ) * (squarefreeDivisorCount R : ℝ)) *
                ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
              rw [sum_abs_moebius_div_totient_mul_totient_eq ℓ hℓ_pos,
                sum_abs_moebius_div_totient_mul_totient_mul_eq R r hR_pos hr_pos]
      have h11_term :
          (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
            if d₁ = 1 ∧ d₂ = 1 then
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
              (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
              ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
                ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)))
            else 0) =
          1 * ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
        rw [← Finset.sum_product']
        have hmem11 : ((1 : ℕ), (1 : ℕ)) ∈ ℓ.divisors ×ˢ (R * r).divisors :=
          Finset.mem_product.mpr ⟨h1_mem_ℓ, h1_mem_Rr⟩
        have hpart1 : partCoprime 1 r = 1 := by simp [partCoprime_def]
        rw [Finset.sum_eq_single (1, 1)]
        · simp [hpart1]
        · intro x _ hne
          have hnot : ¬ (x.1 = 1 ∧ x.2 = 1) := fun h ↦ hne (Prod.ext h.1 h.2)
          simp [hnot]
        · intro hnot; exact absurd hmem11 hnot
      have hdiff :
          (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
            (if d₁ = 1 ∧ d₂ = 1 then 0 else
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
              (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
              ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
                ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q))))) +
          (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
            if d₁ = 1 ∧ d₂ = 1 then
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
              (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
              ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
                ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)))
            else 0) =
          ∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
            (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
            (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) *
            ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
              ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        split_ifs <;> ring
      calc (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
            (if d₁ = 1 ∧ d₂ = 1 then 0 else
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
              (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
                (Nat.totient (partCoprime d₂ r) : ℝ)) *
              ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
                ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)))))
          = ((squarefreeDivisorCount ℓ : ℝ) * ((r : ℝ) * (squarefreeDivisorCount R : ℝ)) - 1) *
              ((Nat.totient q1 : ℝ) * ((d : ℝ) * Real.sqrt q)) := by
            linear_combination hdiff + hfull - h11_term
        _ ≤ (Nat.totient q1 : ℝ) * ((d : ℝ) *
              ((r : ℝ) * (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount R : ℝ) - 1) *
              Real.sqrt q) := by
            apply le_of_eq
            ring
    exact hnorm_le.trans (by simpa [q, q1] using hsum_eval)
  have hmain_lower : (Nat.totient q1 : ℝ) * ((q : ℝ) - (d : ℝ)) ≤ (term 1 1).re := by
    rw [hmain_term]
    have hcard_p : ((primSet F).card : ℝ) = (Nat.totient q1 : ℝ) := by exact_mod_cast hprimF_card
    have hsum_const : (∑ _ ∈ primSet F, ((q : ℝ) - (d : ℝ))) =
        (Nat.totient q1 : ℝ) * ((q : ℝ) - (d : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_p]
    rw [← hsum_const]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hα_prim : IsPrimitive α := by
      unfold primSet at hα
      exact (Finset.mem_filter.mp hα).2
    obtain ⟨_, hP20, hdeg_le⟩ := hP_props α hα_prim
    have hcard_ge := denomNonZeroSet_card_ge f₂ α hP20
    have hcard_ge_r : (q : ℝ) ≤ ((denomNonZeroSet f₂ α).card : ℝ) +
        ((evalFirstBivar α f₂).natDegree : ℝ) := by exact_mod_cast hcard_ge
    have hdeg2_le_r : ((evalFirstBivar α f₂).natDegree : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_left _ _) hdeg_le)
    linarith
  have hre_char : (charSumOnDenom r f₁ f₂ ℓ R).re =
      pref * (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors, term d₁ d₂).re := by
    unfold charSumOnDenom
    have hpref_c : ((totientRatio ℓ : ℂ) * (totientRatio R : ℂ) / (r : ℂ)) = (pref : ℂ) := by
      dsimp only [pref]; push_cast; ring
    rw [hpref_c]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  have herr_re_ge : -((Nat.totient q1 : ℝ) * ((d : ℝ) *
      ((r : ℝ) * (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount R : ℝ) - 1) *
      Real.sqrt q)) ≤
      (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors,
        if d₁ = 1 ∧ d₂ = 1 then 0 else term d₁ d₂).re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans herr_sum_le)
  rw [hre_char, hsplit, Complex.add_re]
  nlinarith


end CharSumSection

end Papers.arxiv_2410_03836
