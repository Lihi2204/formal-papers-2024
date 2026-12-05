module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. D. Fajardo, J. Vidal-Nunez, "Lagrange
   duality on DC evenly convex optimization problems via a generalized conjugation scheme",
   arXiv:2403.11248, https://arxiv.org/abs/2403.11248. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_11248/README.md.
-/

public import Papers.arxiv_2403_11248.ConjugateLagrangeDuality

/-!
# Zero Duality Gap, Strong Duality, and Comparison for the Standard Lagrange Dual

Geometric epigraphical characterizations of zero duality gap and strong duality for the DC evenly
convex optimization problem `(P)` and its standard Lagrange dual `(D_L)`, together with the
comparison theorem relating strong duality for `(P)–(D_L)` to strong duality for `(P)–(D̄_L)`:

* Auxiliary multiplier-level sets `standardLagrangeOmega` (`Ω`) and `standardLagrangeRaySet` (`Ω'`)
  and their characterization via `lagrangeDualInner`.
* Geometric criteria for `(P)–(D_L)` (Proposition 5.1): automatic inclusion
  `Ω' ⊆ epi (cConj (f - g + δ_A)) ∩ B`, zero duality gap
  `e'conv(Ω') = epi (cConj (f - g + δ_A)) ∩ B`, and strong duality
  `Ω' = epi (cConj (f - g + δ_A)) ∩ B`.
* Comparison between strong dualities for `(P)–(D_L)` and `(P)–(D̄_L)` (Theorem 5.2): under the
  regularity condition `epi (cConj (f - g + δ_A)) ∩ B = Λ ∩ B` and existence of a proper evenly
  convex minorant of `g`, strong duality for `(P)–(D_L)` is equivalent to strong duality for
  `(P)–(D̄_L)` together with `Ω' = K'`.

## Source correspondence

Read against `Lagrange_duality_DCproblems.tex`
(`\label{sec:Comp_DL1}`, lines 764–848):

* `\eqref{eq:Set Omegapp}`: `standardLagrangeOmega`, `standardLagrangeRaySet`.
* `\label{prop:Zero_DG2}`: `standardLagrangeRaySet_subset_epigraph`,
  `hasLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq`, `hasLagrangeStrongDuality_iff_eq`.
* `\label{thm:SD_mixed}` (`\eqref{eq:problemPe}`):
  `hasLagrangeStrongDuality_of_hasCConjLagrangeStrongDuality_of_raySet_eq`,
  `hasLagrangeStrongDuality_iff_hasCConjLagrangeStrongDuality_and_raySet_eq`.
-/

@[expose] public section

noncomputable section

open Set
open PaperLib
open scoped NNReal

namespace Papers.arxiv_2403_11248

/-! ### Private `EReal` helpers -/

section PrivateHelpers

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = r :=
  ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma primalObj_mono_right {X : Type*} {f g₁ g₂ : X → EReal} (hg : g₁ ≤ g₂) (x : X) :
    primalObj f g₂ x ≤ primalObj f g₁ x := by
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · simp [primalObj_eq_top_of_eq_top hfx]
  · rw [primalObj_of_ne_top hfx, primalObj_of_ne_top hfx]
    exact EReal.sub_le_sub le_rfl (hg x)

private lemma primalVal_mono_right {X T : Type*} {f g₁ g₂ : X → EReal} (h : T → X → EReal)
    (hg : g₁ ≤ g₂) : primalVal f g₂ h ≤ primalVal f g₁ h := by
  rw [primalVal_def, primalVal_def]
  exact iInf_mono fun x ↦ add_le_add (primalObj_mono_right hg x) le_rfl

end PrivateHelpers

/-! ### 1. Auxiliary sets `Ω` and `Ω'` -/

section StandardLagrangeSets

variable {X T : Type*}

/-- The multiplier value-level set
`Ω = {β : ℝ | ∃ lam : T →₀ NNReal, ∀ x ∈ dom g, -(β : EReal) ≤ (f + lam h - g)(x)}`
associated with the standard Lagrange dual `(D_L)`. -/
def standardLagrangeOmega (f g : X → EReal) (h : T → X → EReal) : Set ℝ :=
  {β : ℝ | ∃ lam : T →₀ NNReal,
    ∀ x ∈ {x | g x ≠ ⊤}, -(β : EReal) ≤ primalObj f g x + lagrangeTerm h lam x}

/-- Defining set-comprehension formula for `standardLagrangeOmega`. -/
theorem standardLagrangeOmega_def (f g : X → EReal) (h : T → X → EReal) :
    standardLagrangeOmega f g h =
      {β : ℝ | ∃ lam : T →₀ NNReal,
        ∀ x ∈ {x | g x ≠ ⊤}, -(β : EReal) ≤ primalObj f g x + lagrangeTerm h lam x} :=
  rfl

/-- Membership characterization of `standardLagrangeOmega`. -/
@[simp, grind =]
theorem mem_standardLagrangeOmega_iff {f g : X → EReal} {h : T → X → EReal} {β : ℝ} :
    β ∈ standardLagrangeOmega f g h ↔
      ∃ lam : T →₀ NNReal,
        ∀ x ∈ {x | g x ≠ ⊤}, -(β : EReal) ≤ primalObj f g x + lagrangeTerm h lam x :=
  Iff.rfl

/-- Under `dom f ⊆ dom g` and `∀ t x, h t x ≠ ⊥`, `β ∈ standardLagrangeOmega f g h` holds if and
only if some multiplier `lam : T →₀ NNReal` satisfies
`-(β : EReal) ≤ lagrangeDualInner f g h lam`. -/
theorem mem_standardLagrangeOmega_iff_exists_le_lagrangeDualInner {f g : X → EReal}
    {h : T → X → EReal} (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (β : ℝ) :
    β ∈ standardLagrangeOmega f g h ↔
      ∃ lam : T →₀ NNReal, -(β : EReal) ≤ lagrangeDualInner f g h lam := by
  rw [mem_standardLagrangeOmega_iff]
  refine exists_congr fun lam ↦ ⟨fun hle ↦ le_iInf fun x ↦ ?_, fun hle x _ ↦ hle.trans
    (lagrangeDualInner_le f g h lam x)⟩
  by_cases hgx : g x = ⊤
  · have hfx : f x = ⊤ := by_contra fun hne ↦ absurd hgx (hdom x hne)
    rw [primalObj_eq_top_of_eq_top hfx,
      EReal.top_add_of_ne_bot (lagrangeTerm_ne_bot hh_bot lam x)]
    exact le_top
  · exact hle x hgx

variable [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- The dual ray set
`Ω' = {(0, 0, δ, β) : δ > 0 ∧ β ∈ standardLagrangeOmega f g h}` in
`(StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ`. -/
def standardLagrangeRaySet (f g : X → EReal) (h : T → X → EReal) :
    Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
  {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ p.2 ∈ standardLagrangeOmega f g h}

/-- Defining set-comprehension formula for `standardLagrangeRaySet`. -/
theorem standardLagrangeRaySet_def (f g : X → EReal) (h : T → X → EReal) :
    standardLagrangeRaySet f g h =
      {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ p.2 ∈ standardLagrangeOmega f g h} :=
  rfl

/-- Membership characterization of `standardLagrangeRaySet`. -/
@[simp, grind =]
theorem mem_standardLagrangeRaySet_iff {f g : X → EReal} {h : T → X → EReal}
    {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ} :
    p ∈ standardLagrangeRaySet f g h ↔
      p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ p.2 ∈ standardLagrangeOmega f g h :=
  Iff.rfl

/-- Membership characterization of `standardLagrangeRaySet` via `lagrangeDualInner` under
`dom f ⊆ dom g` and `∀ t x, h t x ≠ ⊥`. -/
theorem mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner {f g : X → EReal}
    {h : T → X → EReal} (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hh_bot : ∀ t x, h t x ≠ ⊥)
    {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ} :
    p ∈ standardLagrangeRaySet f g h ↔
      p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧
        ∃ lam : T →₀ NNReal, -(p.2 : EReal) ≤ lagrangeDualInner f g h lam := by
  rw [mem_standardLagrangeRaySet_iff,
    mem_standardLagrangeOmega_iff_exists_le_lagrangeDualInner hdom hh_bot]

end StandardLagrangeSets

/-! ### 2. Geometric characterizations of zero duality gap and strong duality for `(P)–(D_L)` -/

section StandardLagrangeCharacterizations

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

private lemma standardLagrangeRaySet_between {f g : X → EReal} {h : T → X → EReal}
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hh_bot : ∀ t x, h t x ≠ ⊥)
    {v : ℝ} (hv : lagrangeDualVal f g h = (v : EReal)) :
    {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ |
        p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v < p.2} ⊆
      standardLagrangeRaySet f g h ∧
    standardLagrangeRaySet f g h ⊆
      {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ |
        p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v ≤ p.2} := by
  constructor
  · intro p hp
    rcases hp with ⟨hp1, hp21, hp22, hgt⟩
    rw [mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner hdom hh_bot]
    refine ⟨hp1, hp21, hp22, ?_⟩
    have hlt : ((-p.2 : ℝ) : EReal) < lagrangeDualVal f g h := by
      rw [hv, EReal.coe_lt_coe_iff]
      linarith
    rw [lagrangeDualVal_def] at hlt
    obtain ⟨lam, hlam⟩ := lt_iSup_iff.1 hlt
    exact ⟨lam, by rw [← EReal.coe_neg]; exact hlam.le⟩
  · intro p hp
    rw [mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner hdom hh_bot] at hp
    rcases hp with ⟨hp1, hp21, hp22, lam, hlam⟩
    refine ⟨hp1, hp21, hp22, ?_⟩
    have hle : ((-p.2 : ℝ) : EReal) ≤ (v : EReal) := by
      rw [EReal.coe_neg, ← hv]
      exact hlam.trans (le_lagrangeDualVal f g h lam)
    rw [EReal.coe_le_coe_iff] at hle
    linarith

private lemma standardLagrangeRaySet_eq_of_isLagrangeDualSolvable {f g : X → EReal}
    {h : T → X → EReal} (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hh_bot : ∀ t x, h t x ≠ ⊥)
    {v : ℝ} (hv : lagrangeDualVal f g h = (v : EReal))
    (hsolv : IsLagrangeDualSolvable f g h) :
    standardLagrangeRaySet f g h =
      {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ |
        p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v ≤ p.2} := by
  refine Subset.antisymm (standardLagrangeRaySet_between hdom hh_bot hv).2 fun p hp ↦ ?_
  rcases hp with ⟨hp1, hp21, hp22, hle⟩
  obtain ⟨lam₀, hlam₀⟩ := hsolv
  rw [mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner hdom hh_bot]
  refine ⟨hp1, hp21, hp22, lam₀, ?_⟩
  rw [hlam₀, hv, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

private lemma isEPrimeConvexSet_standardLagrangeRaySet_of_isLagrangeDualSolvable
    {f g : X → EReal} {h : T → X → EReal} (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤)
    (hh_bot : ∀ t x, h t x ≠ ⊥) {v : ℝ} (hv : lagrangeDualVal f g h = (v : EReal))
    (hsolv : IsLagrangeDualSolvable f g h) :
    EvenlyConvex.IsEPrimeConvexSet (standardLagrangeRaySet f g h) := by
  rw [standardLagrangeRaySet_eq_of_isLagrangeDualSolvable hdom hh_bot hv hsolv]
  exact EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge (-v)

/-- **Unconditional inclusion for the standard Lagrange dual** (Proposition 5.1 (i)): under
`dom f ⊆ dom g` and `∀ t x, h t x ≠ ⊥`,
`standardLagrangeRaySet f g h ⊆`
`epi (cConj (primalObj f g + erealIndicator (feasibleSet h))) ∩ rayHalfSpaceB X`. -/
theorem standardLagrangeRaySet_subset_epigraph {f g : X → EReal} {h : T → X → EReal}
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hh_bot : ∀ t x, h t x ≠ ⊥) :
    standardLagrangeRaySet f g h ⊆
      {p | EvenlyConvex.cConj
        (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
        p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X := by
  intro p hp
  rcases p with ⟨⟨xStar, yStar, δ⟩, β⟩
  rw [mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner hdom hh_bot] at hp
  rcases hp with ⟨rfl, rfl, hδ, lam, hlam⟩
  refine ⟨?_, rfl, rfl, hδ⟩
  refine (cConj_primal_zero_zero_pos_le_iff β hδ).2 ?_
  exact hlam.trans ((le_lagrangeDualVal f g h lam).trans (lagrangeDualVal_le_primalVal f g h))

/-- **Geometric characterization of zero duality gap for `(P)–(D_L)`** (Proposition 5.1 (ii)):
under `dom f ⊆ dom g`, `∀ t x, h t x ≠ ⊥`, and `primalVal f g h ≠ ⊤`, zero duality gap holds for
`(P)–(D_L)` if and only if
`ePrimeConvexSetHull (standardLagrangeRaySet f g h) =`
`epi (cConj (primalObj f g + erealIndicator (feasibleSet h))) ∩ rayHalfSpaceB X`. -/
theorem hasLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq {f g : X → EReal}
    {h : T → X → EReal} (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hP_top : primalVal f g h ≠ ⊤) :
    HasLagrangeZeroDualityGap f g h ↔
      EvenlyConvex.ePrimeConvexSetHull (standardLagrangeRaySet f g h) =
        {p | EvenlyConvex.cConj
          (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
          p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X := by
  let E_P : Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
    {p | EvenlyConvex.cConj
      (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
      p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X
  change HasLagrangeZeroDualityGap f g h ↔
    EvenlyConvex.ePrimeConvexSetHull (standardLagrangeRaySet f g h) = E_P
  rw [hasLagrangeZeroDualityGap_iff]
  constructor
  · intro hzg
    induction hvP : primalVal f g h with
    | top => exact absurd hvP hP_top
    | bot =>
      have hvD : lagrangeDualVal f g h = ⊥ := hzg.trans hvP
      have hOm_empty : standardLagrangeRaySet f g h = ∅ := by
        ext p
        simp only [mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner hdom hh_bot,
          mem_empty_iff_false, iff_false, not_and, not_exists]
        intro _ _ _ lam hle
        have hbot : ((-p.2 : ℝ) : EReal) ≤ ⊥ := by
          rw [EReal.coe_neg, ← hvD]
          exact hle.trans (le_lagrangeDualVal f g h lam)
        exact absurd (le_bot_iff.1 hbot) (EReal.coe_ne_bot _)
      have hE_empty : E_P = ∅ := by
        ext p
        rcases p with ⟨⟨xStar, yStar, δ⟩, β⟩
        simp only [E_P, mem_inter_iff, mem_ofPred_eq, mem_rayHalfSpaceB_iff,
          mem_empty_iff_false, iff_false, not_and]
        rintro hle rfl rfl hδ
        have hge := (cConj_primal_zero_zero_pos_le_iff β hδ).1 hle
        rw [hvP, ← EReal.coe_neg, le_bot_iff] at hge
        exact absurd hge (EReal.coe_ne_bot _)
      rw [hOm_empty, hE_empty, EvenlyConvex.ePrimeConvexSetHull_empty]
    | coe v =>
      have hvD : lagrangeDualVal f g h = (v : EReal) := hzg.trans hvP
      obtain ⟨hsub₁, hsub₂⟩ := standardLagrangeRaySet_between hdom hh_bot hvD
      have hE_eq : E_P = {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v ≤ p.2} :=
        epigraph_cConj_primal_inter_rayHalfSpaceB_eq hvP
      refine Subset.antisymm ?_ ?_
      · rw [hE_eq]
        exact EvenlyConvex.ePrimeConvexSetHull_min hsub₂
          (EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge (-v))
      · rw [hE_eq, ← EvenlyConvex.ePrimeConvexSetHull_zero_zero_pos_gt (-v)]
        exact EvenlyConvex.ePrimeConvexSetHull_mono hsub₁
  · intro heq
    have hwd : lagrangeDualVal f g h ≤ primalVal f g h := lagrangeDualVal_le_primalVal f g h
    induction hvP : primalVal f g h with
    | top => exact absurd hvP hP_top
    | bot =>
      rw [hvP] at hwd
      exact le_bot_iff.1 hwd
    | coe v =>
      rw [hvP] at hwd
      have hE_eq : E_P = {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v ≤ p.2} :=
        epigraph_cConj_primal_inter_rayHalfSpaceB_eq hvP
      have hp₀ : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), -v) ∈ E_P := by
        rw [hE_eq, mem_ofPred_eq]
        exact ⟨rfl, rfl, one_pos, le_rfl⟩
      induction hvD : lagrangeDualVal f g h with
      | top =>
        rw [hvD] at hwd
        exact absurd (top_le_iff.1 hwd) (EReal.coe_ne_top v)
      | bot =>
        have hOm_empty : standardLagrangeRaySet f g h = ∅ := by
          ext p
          simp only [mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner hdom hh_bot,
            mem_empty_iff_false, iff_false, not_and, not_exists]
          intro _ _ _ lam hle
          have hbot : ((-p.2 : ℝ) : EReal) ≤ ⊥ := by
            rw [EReal.coe_neg, ← hvD]
            exact hle.trans (le_lagrangeDualVal f g h lam)
          exact absurd (le_bot_iff.1 hbot) (EReal.coe_ne_bot _)
        rw [hOm_empty, EvenlyConvex.ePrimeConvexSetHull_empty] at heq
        rw [← heq] at hp₀
        exact hp₀.elim
      | coe w =>
        rw [hvD, EReal.coe_le_coe_iff] at hwd
        obtain ⟨_, hsub₂⟩ := standardLagrangeRaySet_between hdom hh_bot hvD
        have hp₀_mem : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), -v) ∈
            {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -w ≤ p.2} := by
          have hhull_sub := EvenlyConvex.ePrimeConvexSetHull_min hsub₂
            (EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge (-w))
          rw [heq] at hhull_sub
          exact hhull_sub hp₀
        rw [mem_ofPred_eq] at hp₀_mem
        rw [EReal.coe_eq_coe_iff]
        linarith [hp₀_mem.2.2.2]

/-- **Geometric characterization of strong duality for `(P)–(D_L)`** (Proposition 5.1 (iii)):
under `dom f ⊆ dom g`, `∀ t x, h t x ≠ ⊥`, and `primalVal f g h ≠ ⊤`, strong duality holds for
`(P)–(D_L)` if and only if
`standardLagrangeRaySet f g h =`
`epi (cConj (primalObj f g + erealIndicator (feasibleSet h))) ∩ rayHalfSpaceB X`. -/
theorem hasLagrangeStrongDuality_iff_eq {f g : X → EReal} {h : T → X → EReal}
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hP_top : primalVal f g h ≠ ⊤) :
    HasLagrangeStrongDuality f g h ↔
      standardLagrangeRaySet f g h =
        {p | EvenlyConvex.cConj
          (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
          p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X := by
  let E_P : Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
    {p | EvenlyConvex.cConj
      (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
      p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X
  change HasLagrangeStrongDuality f g h ↔ standardLagrangeRaySet f g h = E_P
  constructor
  · intro hsd
    obtain ⟨hzg, hsolv⟩ := hasLagrangeStrongDuality_iff_zeroDualityGap_and_dualSolvable.1 hsd
    have hhull_eq : EvenlyConvex.ePrimeConvexSetHull (standardLagrangeRaySet f g h) = E_P :=
      (hasLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq hdom hh_bot hP_top).1 hzg
    have hOm_ec : EvenlyConvex.IsEPrimeConvexSet (standardLagrangeRaySet f g h) := by
      induction hvP : primalVal f g h with
      | top => exact absurd hvP hP_top
      | bot =>
        have hvD : lagrangeDualVal f g h = ⊥ := hzg.trans hvP
        have hOm_empty : standardLagrangeRaySet f g h = ∅ := by
          ext p
          simp only [mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner hdom hh_bot,
            mem_empty_iff_false, iff_false, not_and, not_exists]
          intro _ _ _ lam hle
          have hbot : ((-p.2 : ℝ) : EReal) ≤ ⊥ := by
            rw [EReal.coe_neg, ← hvD]
            exact hle.trans (le_lagrangeDualVal f g h lam)
          exact absurd (le_bot_iff.1 hbot) (EReal.coe_ne_bot _)
        rw [hOm_empty]
        exact EvenlyConvex.isEPrimeConvexSet_empty
      | coe v =>
        exact isEPrimeConvexSet_standardLagrangeRaySet_of_isLagrangeDualSolvable
          hdom hh_bot (hzg.trans hvP) hsolv
    rw [← hOm_ec.ePrimeConvexSetHull_eq, hhull_eq]
  · intro heq
    have hE_ec : EvenlyConvex.IsEPrimeConvexSet E_P := by
      induction hvP : primalVal f g h with
      | top => exact absurd hvP hP_top
      | bot =>
        have hE_empty : E_P = ∅ := by
          ext p
          rcases p with ⟨⟨xStar, yStar, δ⟩, β⟩
          simp only [E_P, mem_inter_iff, mem_ofPred_eq, mem_rayHalfSpaceB_iff,
            mem_empty_iff_false, iff_false, not_and]
          rintro hle rfl rfl hδ
          have hge := (cConj_primal_zero_zero_pos_le_iff β hδ).1 hle
          rw [hvP, ← EReal.coe_neg, le_bot_iff] at hge
          exact absurd hge (EReal.coe_ne_bot _)
        rw [hE_empty]
        exact EvenlyConvex.isEPrimeConvexSet_empty
      | coe v => exact isEPrimeConvexSet_epigraph_cConj_primal_inter_rayHalfSpaceB hvP
    have hzg : lagrangeDualVal f g h = primalVal f g h := by
      refine (hasLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq hdom hh_bot hP_top).2 ?_
      rw [heq, hE_ec.ePrimeConvexSetHull_eq]
    refine hasLagrangeStrongDuality_iff.2 ⟨hzg, ?_⟩
    induction hvP : primalVal f g h with
    | top => exact absurd hvP hP_top
    | bot =>
      refine ⟨0, le_bot_iff.1 ?_⟩
      rw [← hvP, ← hzg]
      exact le_lagrangeDualVal f g h 0
    | coe v =>
      have hp₀ : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), -v) ∈ E_P := by
        dsimp only [E_P]
        rw [epigraph_cConj_primal_inter_rayHalfSpaceB_eq hvP, mem_ofPred_eq]
        exact ⟨rfl, rfl, one_pos, le_rfl⟩
      rw [← heq, mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner hdom hh_bot] at hp₀
      obtain ⟨_, _, _, lam₀, hlam₀⟩ := hp₀
      refine ⟨lam₀, le_antisymm ?_ ?_⟩
      · rw [← hvP, ← hzg]
        exact le_lagrangeDualVal f g h lam₀
      · rw [EReal.coe_neg, neg_neg] at hlam₀
        exact hlam₀

end StandardLagrangeCharacterizations

/-! ### 3. Comparison between strong dualities for `(P)–(D_L)` and `(P)–(D̄_L)` -/

section StrongDualityComparison

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- **Unconditional implication `(ii) ⇒ (i)` in Theorem 5.2**: strong duality for `(P)–(D̄_L)`
together with `standardLagrangeRaySet f g h = lagrangeConjRaySet f g h` implies strong duality for
`(P)–(D_L)` without requiring the epigraphical regularity hypothesis `\eqref{eq:problemPe}`. -/
theorem hasLagrangeStrongDuality_of_hasCConjLagrangeStrongDuality_of_raySet_eq
    {f g : X → EReal} {h : T → X → EReal} (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤)
    (hh_bot : ∀ t x, h t x ≠ ⊥) (hg_ex : ∃ x, g x ≠ ⊤) (hP_top : primalVal f g h ≠ ⊤)
    (hsd : HasCConjLagrangeStrongDuality f g h)
    (heq : standardLagrangeRaySet f g h = lagrangeConjRaySet f g h) :
    HasLagrangeStrongDuality f g h := by
  refine (hasLagrangeStrongDuality_iff_eq hdom hh_bot hP_top).2 ?_
  rw [heq]
  exact (hasCConjLagrangeStrongDuality_iff_eq hg_ex hP_top).1 hsd

/-- **Comparison of strong dualities** (Theorem 5.2): assuming `f` and `h` avoid `⊥`, `g` admits a
proper evenly convex minorant, `dom f ⊆ dom g`, `primalVal f g h ≠ ⊤`, and
`epi (cConj (f - g + δ_A)) ∩ B = Λ ∩ B`, strong duality holds for `(P)–(D_L)` if and only if
strong duality holds for `(P)–(D̄_L)` and
`standardLagrangeRaySet f g h = lagrangeConjRaySet f g h`. -/
theorem hasLagrangeStrongDuality_iff_hasCConjLagrangeStrongDuality_and_raySet_eq
    {f g : X → EReal} {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hminor : ∃ k, TauCeti.IsProper k ∧ EvenlyConvex.IsEvenlyConvexFun k ∧ k ≤ g)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤) (hP_top : primalVal f g h ≠ ⊤)
    (hPe : {p | EvenlyConvex.cConj
      (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
      p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X =
        lagrangeLambdaSet f g h ∩ rayHalfSpaceB X) :
    HasLagrangeStrongDuality f g h ↔
      HasCConjLagrangeStrongDuality f g h ∧
        standardLagrangeRaySet f g h = lagrangeConjRaySet f g h := by
  obtain ⟨k, hk_prop, hk_ec, hkg⟩ := hminor
  have hg_ex : ∃ x, g x ≠ ⊤ := by
    by_contra hnot
    push Not at hnot
    apply hP_top
    rw [primalVal_def]
    refine top_le_iff.1 (le_iInf fun x ↦ ?_)
    have hfx : f x = ⊤ := by_contra fun hne ↦ absurd (hnot x) (hdom x hne)
    rw [primalObj_eq_top_of_eq_top hfx,
      EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot _ _)]
  refine ⟨fun hsd ↦ ?_, fun ⟨hsd, heq⟩ ↦
    hasLagrangeStrongDuality_of_hasCConjLagrangeStrongDuality_of_raySet_eq
      hdom hh_bot hg_ex hP_top hsd heq⟩
  let E_P : Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
    {p | EvenlyConvex.cConj
      (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
      p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X
  have hOm_eq_EP : standardLagrangeRaySet f g h = E_P :=
    (hasLagrangeStrongDuality_iff_eq hdom hh_bot hP_top).1 hsd
  let ge : X → EReal := EvenlyConvex.evenlyConvexFunHull g
  have hge_le_g : ge ≤ g := EvenlyConvex.evenlyConvexFunHull_le g
  have hge_bot : ∀ x, ge x ≠ ⊥ := fun x ↦
    ne_bot_of_le_ne_bot (hk_prop.ne_bot x) (EvenlyConvex.le_evenlyConvexFunHull hk_ec hkg x)
  have hge_dom : ∀ x, f x ≠ ⊤ → ge x ≠ ⊤ := fun x hfx htop ↦
    hdom x hfx (top_le_iff.1 (htop ▸ hge_le_g x))
  have hge_prop : TauCeti.IsProper ge := by
    obtain ⟨x₀, hx₀⟩ := hg_ex
    exact TauCeti.isProper_iff.2 ⟨hge_bot, x₀, ne_top_of_le_ne_top hx₀ (hge_le_g x₀)⟩
  have hge_ec : EvenlyConvex.IsEvenlyConvexFun ge :=
    EvenlyConvex.isEvenlyConvexFun_evenlyConvexFunHull g
  have hP_le_Pe : primalVal f g h ≤ primalVal f ge h := primalVal_mono_right h hge_le_g
  have hPe_le_P : primalVal f ge h ≤ primalVal f g h := by
    by_contra hlt
    rw [not_le] at hlt
    have hex_beta : ∃ β : ℝ,
        primalVal f g h < ((-β : ℝ) : EReal) ∧ ((-β : ℝ) : EReal) ≤ primalVal f ge h := by
      induction hvP : primalVal f g h with
      | top => exact absurd hvP hP_top
      | bot =>
        induction hvPe : primalVal f ge h with
        | bot => rw [hvP, hvPe] at hlt; exact (lt_irrefl ⊥ hlt).elim
        | top => exact ⟨0, EReal.bot_lt_coe _, le_top⟩
        | coe r => exact ⟨-r, EReal.bot_lt_coe _, by simp⟩
      | coe v =>
        induction hvPe : primalVal f ge h with
        | bot =>
          rw [hvP, hvPe] at hlt
          exact absurd hlt (not_lt_of_ge bot_le)
        | top =>
          refine ⟨-v - 1, ?_, le_top⟩
          rw [EReal.coe_lt_coe_iff]
          linarith
        | coe r =>
          rw [hvP, hvPe, EReal.coe_lt_coe_iff] at hlt
          refine ⟨-(v + r) / 2, ?_, ?_⟩
          · rw [EReal.coe_lt_coe_iff]; linarith
          · rw [EReal.coe_le_coe_iff]; linarith
    obtain ⟨β, hlt_beta, hle_beta⟩ := hex_beta
    have hc_le : EvenlyConvex.cConj
        (fun x ↦ primalObj f ge x + TauCeti.erealIndicator (feasibleSet h) x)
        (0, 0, 1) ≤ (β : EReal) :=
      (cConj_primal_zero_zero_pos_le_iff β one_pos).2 (by rwa [EReal.coe_neg] at hle_beta)
    have hlam_mem : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), β) ∈
        lagrangeLambdaSet f g h ∩ rayHalfSpaceB X := by
      refine ⟨?_, rfl, rfl, one_pos⟩
      rw [lagrangeLambdaSet_eq_epigraph hf_bot ⟨k, hk_prop, hk_ec, hkg⟩ hge_dom]
      exact hc_le
    rw [← hPe] at hlam_mem
    have hge_beta := (cConj_primal_zero_zero_pos_le_iff β one_pos).1 hlam_mem.1
    rw [← EReal.coe_neg] at hge_beta
    exact hlt_beta.not_ge hge_beta
  have hP_eq_Pe : primalVal f g h = primalVal f ge h := le_antisymm hP_le_Pe hPe_le_P
  have hwd_cc : HasCConjLagrangeWeakDuality f g h := by
    rw [hasCConjLagrangeWeakDuality_iff, hP_eq_Pe]
    have hc_eq : cConjLagrangeDualVal f g h = cConjLagrangeDualVal f ge h := by
      rw [cConjLagrangeDualVal_def, cConjLagrangeDualVal_def]
      refine iSup_congr fun lam ↦ iInf_congr fun w ↦ ?_
      rw [EvenlyConvex.cConj_evenlyConvexFunHull ⟨k, hk_prop, hk_ec, hkg⟩]
    rw [hc_eq]
    exact cConjLagrangeDualVal_le_primalVal_of_isEvenlyConvexFun
      hf_bot hge_prop hh_bot hge_dom hge_ec
  have hK_sub_EP : lagrangeConjRaySet f g h ⊆ E_P :=
    (hasCConjLagrangeWeakDuality_iff_subset hg_ex).1 hwd_cc
  have hOm_sub_K : standardLagrangeRaySet f g h ⊆ lagrangeConjRaySet f g h := by
    intro p hp
    rw [mem_standardLagrangeRaySet_iff_exists_le_lagrangeDualInner hdom hh_bot] at hp
    rcases hp with ⟨hp1, hp21, hp22, lam, hlam⟩
    rw [mem_lagrangeConjRaySet_iff, mem_lagrangeConjSet_iff]
    refine ⟨hp1, hp21, hp22, lam, fun w hw ↦ ?_⟩
    simp only [zero_add]
    obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hw
      (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex w)
    rw [ha, ← EReal.coe_add]
    refine EvenlyConvex.cConj_le fun x ↦ ?_
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx, EReal.top_add_of_ne_bot (lagrangeTerm_ne_bot hh_bot lam x), EReal.sub_top]
      exact bot_le
    · have hgx : g x ≠ ⊤ := hdom x hfx
      obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hfx (hf_bot x)
      obtain ⟨s, hs⟩ := eq_coe_of_ne_top_ne_bot hgx
        (ne_bot_of_le_ne_bot (hge_bot x) (hge_le_g x))
      have hsub_g : EvenlyConvex.cCoupling x w - (s : EReal) ≤ (a : EReal) := by
        rw [← hs, ← ha]
        exact EvenlyConvex.sub_le_cConj g x w
      have hinner_x : ((-p.2 : ℝ) : EReal) ≤
          primalObj f g x + lagrangeTerm h lam x :=
        (by rwa [EReal.coe_neg] : ((-p.2 : ℝ) : EReal) ≤ lagrangeDualInner f g h lam).trans
          (lagrangeDualInner_le f g h lam x)
      rw [primalObj_of_ne_top hfx, hr, hs, ← EReal.coe_sub] at hinner_x
      rcases eq_or_ne (lagrangeTerm h lam x) ⊤ with hL | hL
      · rw [hr, hL, EReal.coe_add_top, EReal.sub_top]
        exact bot_le
      · obtain ⟨l, hl⟩ := eq_coe_of_ne_top_ne_bot hL (lagrangeTerm_ne_bot hh_bot lam x)
        rw [hl, ← EReal.coe_add, EReal.coe_le_coe_iff] at hinner_x
        rcases eq_or_ne (EvenlyConvex.cCoupling x w) ⊤ with hcw | hcw
        · rw [hcw, EReal.top_sub_coe, top_le_iff] at hsub_g
          exact absurd hsub_g (EReal.coe_ne_top a)
        · obtain ⟨c, hc⟩ := eq_coe_of_ne_top_ne_bot hcw (EvenlyConvex.cCoupling_ne_bot x w)
          rw [hc, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub_g
          rw [hc, hr, hl, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
  have hK_eq_EP : lagrangeConjRaySet f g h = E_P :=
    Subset.antisymm hK_sub_EP (hOm_eq_EP ▸ hOm_sub_K)
  exact ⟨(hasCConjLagrangeStrongDuality_iff_eq hg_ex hP_top).2 hK_eq_EP,
    hOm_eq_EP.trans hK_eq_EP.symm⟩

end StrongDualityComparison

end Papers.arxiv_2403_11248

end

end
