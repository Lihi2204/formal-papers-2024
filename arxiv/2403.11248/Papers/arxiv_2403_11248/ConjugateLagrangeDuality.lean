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

public import Papers.arxiv_2403_11248.Defs

/-!
# Duality Results for the $c$-Conjugate Lagrange Dual Problem

Weak duality, epigraphical dual-set representations, zero duality gap, and strong duality for the
DC evenly convex optimization problem `(P)` and its generalized `c`-conjugate Lagrange dual
`(D̄_L)`:

* Weak duality when `g` admits a proper evenly convex minorant and coincides with its evenly
  convex hull at a primal optimal solution
  (`cConjLagrangeDualVal_le_primalVal_of_hasPrimalSolution`), and in particular when the
  generalized `c`-subdifferential `∂_c g(x₀)` is nonempty at a primal solution `x₀`
  (`cConjLagrangeDualVal_le_primalVal_of_nonempty_cSubdiff`).
* Auxiliary conjugate sets `lagrangeConjSet` (`K`), `lagrangeLambdaSet` (`Λ`),
  `lagrangeConjRaySet` (`K'`), and `rayHalfSpaceB` (`B`), together with their membership
  characterizations and epigraphical inclusions (`lagrangeLambdaSet_eq_epigraph`,
  `union_epigraph_subset_lagrangeConjSet`).
* Ray-slice characterizations of the primal objective conjugate and of `K` at the origin
  (`cConj_primal_zero_zero_pos_le_iff`, `mem_lagrangeConjSet_zero_iff`,
  `epigraph_cConj_primal_inter_rayHalfSpaceB_eq`, `lagrangeConjRaySet_between`).
* Exact `e'`-convex geometric criteria for weak duality
  (`hasCConjLagrangeWeakDuality_iff_subset`), zero duality gap
  (`hasCConjLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq`), and strong duality
  (`hasCConjLagrangeStrongDuality_iff_eq`).
-/

public section

noncomputable section

open Set
open PaperLib
open scoped NNReal

namespace Papers.arxiv_2403_11248

/-! ### Private `EReal` and `c`-conjugation helpers -/

section PrivateHelpers

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = r :=
  ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma coe_add_iSup {α : Sort*} (r : ℝ) (φ : α → EReal) :
    (r : EReal) + (⨆ a, φ a) = ⨆ a, ((r : EReal) + φ a) := by
  have h1 (u : EReal) : (r : EReal) + u = u - ((-r : ℝ) : EReal) := by
    rw [sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm]
  rw [h1, ← EReal.iSup_sub_coe]
  exact iSup_congr fun a ↦ (h1 (φ a)).symm

private lemma neg_le_coe_iff {a : EReal} {r : ℝ} :
    -a ≤ (r : EReal) ↔ ((-r : ℝ) : EReal) ≤ a := by
  induction a with
  | bot => simp
  | top => simp
  | coe s =>
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact neg_le

private lemma coe_le_sub_coe_iff {r a : ℝ} {z : EReal} :
    (r : EReal) ≤ (a : EReal) - z ↔ z ≤ ((-r : ℝ) : EReal) + (a : EReal) := by
  induction z with
  | bot => simp
  | top => simp
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sub_coe_le_coe_iff {z : EReal} {a r : ℝ} :
    z - (a : EReal) ≤ (r : EReal) ↔ z ≤ (r : EReal) + (a : EReal) := by
  induction z with
  | bot => simp
  | top => simp [EReal.coe_ne_top]
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end PrivateHelpers

/-! ### 1. Weak duality under local even convexity at a primal solution -/

section WeakDualityAtSolution

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- **Weak duality under local even convexity at an optimal solution**: if `f` and `h` avoid `⊥`,
`g` admits a proper evenly convex minorant, `evenlyConvexFunHull g` is finite on `dom f`, and
some primal optimal solution `x₀` satisfies `g x₀ = evenlyConvexFunHull g x₀`, then weak duality
holds for `(P)–(D̄_L)`. -/
theorem cConjLagrangeDualVal_le_primalVal_of_hasPrimalSolution {f g : X → EReal}
    {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hminor : ∃ k, TauCeti.IsProper k ∧ EvenlyConvex.IsEvenlyConvexFun k ∧ k ≤ g)
    (hdom : ∀ x, f x ≠ ⊤ → EvenlyConvex.evenlyConvexFunHull g x ≠ ⊤)
    (hsol : ∃ x₀, IsPrimalSolvable f g h x₀ ∧ g x₀ = EvenlyConvex.evenlyConvexFunHull g x₀) :
    HasCConjLagrangeWeakDuality f g h := by
  rw [hasCConjLagrangeWeakDuality_iff]
  obtain ⟨k, hk_prop, hk_ec, hkg⟩ := hminor
  obtain ⟨x₀, ⟨hx₀_feas, hx₀_opt⟩, hg_eq⟩ := hsol
  rcases eq_or_ne (f x₀) ⊤ with hfx₀ | hfx₀
  · have htop : primalVal f g h = ⊤ := hx₀_opt.symm.trans (primalObj_eq_top_of_eq_top hfx₀)
    rw [htop]
    exact le_top
  · let ge : X → EReal := EvenlyConvex.evenlyConvexFunHull g
    have hge_prop : TauCeti.IsProper ge := TauCeti.isProper_iff.2
      ⟨fun x ↦ ne_bot_of_le_ne_bot (hk_prop.ne_bot x)
        (EvenlyConvex.le_evenlyConvexFunHull hk_ec hkg x), ⟨x₀, hdom x₀ hfx₀⟩⟩
    have hge_ec : EvenlyConvex.IsEvenlyConvexFun ge :=
      EvenlyConvex.isEvenlyConvexFun_evenlyConvexFunHull g
    have hc_eq : EvenlyConvex.cConj ge = EvenlyConvex.cConj g :=
      EvenlyConvex.cConj_evenlyConvexFunHull ⟨k, hk_prop, hk_ec, hkg⟩
    have hdual_eq : cConjLagrangeDualVal f g h = cConjLagrangeDualVal f ge h := by
      refine iSup_congr fun lam ↦ ?_
      simp only [cConjLagrangeInner_def, hc_eq]
    calc cConjLagrangeDualVal f g h
        = cConjLagrangeDualVal f ge h := hdual_eq
      _ ≤ primalVal f ge h :=
        cConjLagrangeDualVal_le_primalVal_of_isEvenlyConvexFun hf_bot hge_prop hh_bot hdom hge_ec
      _ ≤ primalObj f ge x₀ := primalVal_le f ge h hx₀_feas
      _ = primalObj f g x₀ := by simp only [primalObj_def, ge, hg_eq]
      _ = primalVal f g h := hx₀_opt

/-- **Weak duality under nonemptiness of `∂_c g(x₀)`**: if `f` and `h` avoid `⊥`, `dom f ⊆ dom g`,
and `(P)` admits a solution `x₀` with `(EvenlyConvex.cSubdiff g x₀).Nonempty`, then weak duality
holds for `(P)–(D̄_L)`. -/
theorem cConjLagrangeDualVal_le_primalVal_of_nonempty_cSubdiff {f g : X → EReal}
    {h : T → X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hdom : ∀ x, f x ≠ ⊤ → g x ≠ ⊤)
    (hsol : ∃ x₀, IsPrimalSolvable f g h x₀ ∧ (EvenlyConvex.cSubdiff g x₀).Nonempty) :
    HasCConjLagrangeWeakDuality f g h := by
  obtain ⟨x₀, hx₀, w, hw⟩ := hsol
  have hminor := EvenlyConvex.exists_proper_isEvenlyConvexFun_le_of_mem_cSubdiff hw
  have hg_eq := EvenlyConvex.eq_evenlyConvexFunHull_of_nonempty_cSubdiff ⟨w, hw⟩
  have hdom_hull : ∀ x, f x ≠ ⊤ → EvenlyConvex.evenlyConvexFunHull g x ≠ ⊤ := fun x hx ↦
    ne_top_of_le_ne_top (hdom x hx) (EvenlyConvex.evenlyConvexFunHull_le g x)
  exact cConjLagrangeDualVal_le_primalVal_of_hasPrimalSolution hf_bot hh_bot hminor hdom_hull
    ⟨x₀, hx₀, hg_eq⟩

end WeakDualityAtSolution

/-! ### 2. Auxiliary conjugate sets and epigraphical inclusions -/

section AuxiliarySets

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- The multiplier-indexed union of shifted epigraphs
`K = ⋃ lam, ⋂ w ∈ dom (cConj g), (epi (cConj (f + lagrangeTerm h lam)) - (w, cConj g w))`. -/
@[expose] def lagrangeConjSet (f g : X → EReal) (h : T → X → EReal) :
    Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
  {p | ∃ lam : T →₀ NNReal, ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
    EvenlyConvex.cConj (fun x ↦ f x + lagrangeTerm h lam x)
      (p.1.1 + w.1, p.1.2.1 + w.2.1, p.1.2.2 + w.2.2) ≤
      (p.2 : EReal) + EvenlyConvex.cConj g w}

/-- Defining set-comprehension formula of `lagrangeConjSet`. -/
theorem lagrangeConjSet_def (f g : X → EReal) (h : T → X → EReal) :
    lagrangeConjSet f g h =
      {p | ∃ lam : T →₀ NNReal, ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
        EvenlyConvex.cConj (fun x ↦ f x + lagrangeTerm h lam x)
          (p.1.1 + w.1, p.1.2.1 + w.2.1, p.1.2.2 + w.2.2) ≤
          (p.2 : EReal) + EvenlyConvex.cConj g w} :=
  rfl

/-- Membership characterization of `lagrangeConjSet`. -/
@[simp, grind =]
theorem mem_lagrangeConjSet_iff {f g : X → EReal} {h : T → X → EReal}
    {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ} :
    p ∈ lagrangeConjSet f g h ↔
      ∃ lam : T →₀ NNReal, ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
        EvenlyConvex.cConj (fun x ↦ f x + lagrangeTerm h lam x)
          (p.1.1 + w.1, p.1.2.1 + w.2.1, p.1.2.2 + w.2.2) ≤
          (p.2 : EReal) + EvenlyConvex.cConj g w :=
  Iff.rfl

/-- The intersection of shifted epigraphs
`Λ = ⋂ w ∈ dom (cConj g), (epi (cConj (f + erealIndicator (feasibleSet h))) -`
`(w.1, 0, 0, cConj g w))` in `(StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ`. -/
@[expose] def lagrangeLambdaSet (f g : X → EReal) (h : T → X → EReal) :
    Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
  {p | ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
    EvenlyConvex.cConj (fun x ↦ f x + TauCeti.erealIndicator (feasibleSet h) x)
      (p.1.1 + w.1, p.1.2.1, p.1.2.2) ≤ (p.2 : EReal) + EvenlyConvex.cConj g w}

/-- Defining set-comprehension formula of `lagrangeLambdaSet`. -/
theorem lagrangeLambdaSet_def (f g : X → EReal) (h : T → X → EReal) :
    lagrangeLambdaSet f g h =
      {p | ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
        EvenlyConvex.cConj (fun x ↦ f x + TauCeti.erealIndicator (feasibleSet h) x)
          (p.1.1 + w.1, p.1.2.1, p.1.2.2) ≤ (p.2 : EReal) + EvenlyConvex.cConj g w} :=
  rfl

/-- Membership characterization of `lagrangeLambdaSet`. -/
@[simp, grind =]
theorem mem_lagrangeLambdaSet_iff {f g : X → EReal} {h : T → X → EReal}
    {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ} :
    p ∈ lagrangeLambdaSet f g h ↔
      ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
        EvenlyConvex.cConj (fun x ↦ f x + TauCeti.erealIndicator (feasibleSet h) x)
          (p.1.1 + w.1, p.1.2.1, p.1.2.2) ≤ (p.2 : EReal) + EvenlyConvex.cConj g w :=
  Iff.rfl

/-- The vertical ray lift `K' = {(0, 0, δ, β) | 0 < δ ∧ ((0, 0, 0), β) ∈ lagrangeConjSet f g h}`. -/
@[expose] def lagrangeConjRaySet (f g : X → EReal) (h : T → X → EReal) :
    Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
  {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ ((0, 0, 0), p.2) ∈ lagrangeConjSet f g h}

/-- Defining set-comprehension formula of `lagrangeConjRaySet`. -/
theorem lagrangeConjRaySet_def (f g : X → EReal) (h : T → X → EReal) :
    lagrangeConjRaySet f g h =
      {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ ((0, 0, 0), p.2) ∈ lagrangeConjSet f g h} :=
  rfl

/-- Membership characterization of `lagrangeConjRaySet`. -/
@[simp, grind =]
theorem mem_lagrangeConjRaySet_iff {f g : X → EReal} {h : T → X → EReal}
    {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ} :
    p ∈ lagrangeConjRaySet f g h ↔
      p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ ((0, 0, 0), p.2) ∈ lagrangeConjSet f g h :=
  Iff.rfl

end AuxiliarySets

section RayHalfSpace

variable (X : Type*) [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- The open half-ray cylinder `B = {(0, 0, δ, β) | 0 < δ}` in
`(StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ`. -/
@[expose] def rayHalfSpaceB :
    Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
  {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2}

/-- Defining set-comprehension formula of `rayHalfSpaceB`. -/
theorem rayHalfSpaceB_def :
    rayHalfSpaceB X = {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2} :=
  rfl

/-- Membership characterization of `rayHalfSpaceB`. -/
@[simp, grind =]
theorem mem_rayHalfSpaceB_iff {p : (StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ} :
    p ∈ rayHalfSpaceB X ↔ p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 :=
  Iff.rfl

end RayHalfSpace

section AuxiliarySets

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

private lemma exists_ne_top_of_evenlyConvexFunHull_ne_top {g : X → EReal} {x₀ : X}
    (hx₀ : EvenlyConvex.evenlyConvexFunHull g x₀ ≠ ⊤) : ∃ z, g z ≠ ⊤ := by
  by_contra hnot
  push Not at hnot
  have hg_top : g = ⊤ := funext hnot
  apply hx₀
  rw [hg_top, EvenlyConvex.evenlyConvexFunHull_top, Pi.top_apply]

private lemma cConj_dom_nonempty_of_evenlyConvexFunHull_ne_top {g : X → EReal} {x₀ : X}
    (hminor : ∃ k, TauCeti.IsProper k ∧ EvenlyConvex.IsEvenlyConvexFun k ∧ k ≤ g)
    (hx₀ : EvenlyConvex.evenlyConvexFunHull g x₀ ≠ ⊤) :
    {w | EvenlyConvex.cConj g w ≠ ⊤}.Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  obtain ⟨k, hk_prop, hk_ec, hkg⟩ := hminor
  have hg_ex : ∃ x, g x ≠ ⊤ := exists_ne_top_of_evenlyConvexFunHull_ne_top hx₀
  have heq := EvenlyConvex.evenlyConvexFunHull_eq_cPrimeConj_cConj ⟨k, hk_prop, hk_ec, hkg⟩
  have hbot : EvenlyConvex.evenlyConvexFunHull g x₀ = ⊥ := by
    rw [heq, EvenlyConvex.cPrimeConj_cConj_eq_iSup_dom hg_ex x₀, hempty, iSup_emptyset]
  exact ne_bot_of_le_ne_bot (hk_prop.ne_bot x₀)
    (EvenlyConvex.le_evenlyConvexFunHull hk_ec hkg x₀) hbot

private lemma cCoupling_primal_hull_pointwise {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hminor : ∃ k, TauCeti.IsProper k ∧ EvenlyConvex.IsEvenlyConvexFun k ∧ k ≤ g)
    (hdom : ∀ x, f x ≠ ⊤ → EvenlyConvex.evenlyConvexFunHull g x ≠ ⊤)
    {x₀ : X} (hx₀ : f x₀ ≠ ⊤) (x : X) (xStar yStar : StrongDual ℝ X) (α : ℝ) :
    EvenlyConvex.cCoupling x (xStar, yStar, α) -
      (primalObj f (EvenlyConvex.evenlyConvexFunHull g) x +
        TauCeti.erealIndicator (feasibleSet h) x) =
    ⨆ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
      ((EvenlyConvex.cCoupling x (xStar + w.1, yStar, α) -
        (f x + TauCeti.erealIndicator (feasibleSet h) x)) - EvenlyConvex.cConj g w) := by
  let ge : X → EReal := EvenlyConvex.evenlyConvexFunHull g
  obtain ⟨k, hk_prop, hk_ec, hkg⟩ := hminor
  have hge_x₀ : ge x₀ ≠ ⊤ := hdom x₀ hx₀
  have hg_ex : ∃ z, g z ≠ ⊤ := exists_ne_top_of_evenlyConvexFunHull_ne_top hge_x₀
  have hdom_ne : {w | EvenlyConvex.cConj g w ≠ ⊤}.Nonempty :=
    cConj_dom_nonempty_of_evenlyConvexFunHull_ne_top ⟨k, hk_prop, hk_ec, hkg⟩ hge_x₀
  have hge_eq : ge x = ⨆ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
      (EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w) := by
    rw [show ge = EvenlyConvex.evenlyConvexFunHull g from rfl,
      EvenlyConvex.evenlyConvexFunHull_eq_cPrimeConj_cConj ⟨k, hk_prop, hk_ec, hkg⟩,
      EvenlyConvex.cPrimeConj_cConj_eq_iSup_dom hg_ex x]
  by_cases hfeas : x ∈ feasibleSet h
  · rw [TauCeti.erealIndicator_of_mem hfeas, add_zero, add_zero]
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [primalObj_eq_top_of_eq_top hfx, hfx, EReal.sub_top]
      symm
      refine le_antisymm (iSup₂_le fun w _ ↦ ?_) bot_le
      rw [EReal.sub_top, EReal.bot_sub]
    · obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hfx (hf_bot x)
      obtain ⟨s, hs⟩ := eq_coe_of_ne_top_ne_bot (hdom x hfx)
        (ne_bot_of_le_ne_bot (hk_prop.ne_bot x) (EvenlyConvex.le_evenlyConvexFunHull hk_ec hkg x))
      have hge_s : ge x = (s : EReal) := hs
      rw [primalObj_of_ne_top hfx, hr, show EvenlyConvex.evenlyConvexFunHull g x = ge x from rfl]
      by_cases hy : yStar x < α
      · rw [EvenlyConvex.cCoupling_of_lt hy]
        have hsub : ((xStar x : ℝ) : EReal) - ((r : EReal) - ge x) =
            ((xStar x - r : ℝ) : EReal) + ge x := by
          rw [hge_s, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
          ring
        rw [hsub, hge_eq, coe_add_iSup]
        refine iSup_congr fun w ↦ ?_
        by_cases hw : EvenlyConvex.cConj g w ≠ ⊤
        · have hw' : w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤} := hw
          rw [ciSup_pos hw', ciSup_pos hw']
          obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hw
            (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex w)
          have hcw_le : EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w ≤ (s : EReal) := by
            rw [← hge_s, hge_eq]
            exact le_iSup_of_le w (le_iSup (fun _ : EvenlyConvex.cConj g w ≠ ⊤ ↦ _) hw)
          have hcw_ne_top : EvenlyConvex.cCoupling x w ≠ ⊤ := by
            intro htop
            rw [htop, ha, EReal.top_sub_coe, top_le_iff] at hcw_le
            exact EReal.coe_ne_top s hcw_le
          have hwy : w.2.1 x < w.2.2 := by
            by_contra hnot
            exact hcw_ne_top (EvenlyConvex.cCoupling_of_le (not_lt.1 hnot))
          rw [EvenlyConvex.cCoupling_of_lt hwy,
            EvenlyConvex.cCoupling_of_lt (w := (xStar + w.1, yStar, α)) hy,
            ha, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
            EReal.coe_eq_coe_iff]
          simp only [add_apply]
          ring
        · simp [hw]
      · rw [EvenlyConvex.cCoupling_of_le (not_lt.1 hy), hge_s, ← EReal.coe_sub, EReal.top_sub_coe]
        symm
        refine top_le_iff.1 ?_
        obtain ⟨w₁, hw₁⟩ := hdom_ne
        obtain ⟨a₁, ha₁⟩ := eq_coe_of_ne_top_ne_bot hw₁
          (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex w₁)
        refine le_trans ?_
          (le_iSup_of_le w₁ (le_iSup (fun _ : EvenlyConvex.cConj g w₁ ≠ ⊤ ↦ _) hw₁))
        rw [EvenlyConvex.cCoupling_of_le (w := (xStar + w₁.1, yStar, α)) (not_lt.1 hy),
          ha₁, EReal.top_sub_coe, EReal.top_sub_coe]
  · rw [TauCeti.erealIndicator_of_notMem hfeas,
      EReal.add_top_of_ne_bot (primalObj_ne_bot (hf_bot x) (hdom x)),
      EReal.add_top_of_ne_bot (hf_bot x), EReal.sub_top]
    symm
    refine le_antisymm (iSup₂_le fun w _ ↦ ?_) bot_le
    rw [EReal.sub_top, EReal.bot_sub]

/-- **Epigraphical identity for `Λ`**: when `f` avoids `⊥`, `g` admits a proper evenly convex
minorant, and `evenlyConvexFunHull g` is finite on `dom f`, `lagrangeLambdaSet f g h` equals the
real epigraph of `cConj (primalObj f (evenlyConvexFunHull g) + erealIndicator (feasibleSet h))`. -/
theorem lagrangeLambdaSet_eq_epigraph {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hminor : ∃ k, TauCeti.IsProper k ∧ EvenlyConvex.IsEvenlyConvexFun k ∧ k ≤ g)
    (hdom : ∀ x, f x ≠ ⊤ → EvenlyConvex.evenlyConvexFunHull g x ≠ ⊤) :
    lagrangeLambdaSet f g h =
      {p | EvenlyConvex.cConj
        (fun x ↦ primalObj f (EvenlyConvex.evenlyConvexFunHull g) x +
          TauCeti.erealIndicator (feasibleSet h) x) p.1 ≤ (p.2 : EReal)} := by
  by_cases hf_top : ∀ x, f x = ⊤
  · ext p
    rw [mem_lagrangeLambdaSet_iff, mem_ofPred_eq]
    have hF_top : (fun x ↦ f x + TauCeti.erealIndicator (feasibleSet h) x) = ⊤ := by
      ext x; simp [hf_top x]
    have hG_top : (fun x ↦ primalObj f (EvenlyConvex.evenlyConvexFunHull g) x +
        TauCeti.erealIndicator (feasibleSet h) x) = ⊤ := by
      ext x; simp [primalObj_eq_top_of_eq_top (hf_top x)]
    simp [hF_top, hG_top]
  · push Not at hf_top
    obtain ⟨x₀, hx₀⟩ := hf_top
    obtain ⟨k, hk_prop, hk_ec, hkg⟩ := hminor
    have hg_ex : ∃ z, g z ≠ ⊤ := exists_ne_top_of_evenlyConvexFunHull_ne_top (hdom x₀ hx₀)
    ext p
    rcases p with ⟨⟨xStar, yStar, α⟩, β⟩
    rw [mem_lagrangeLambdaSet_iff, mem_ofPred_eq, EvenlyConvex.cConj_le_iff]
    refine ⟨fun hlam x ↦ ?_, fun hconj w hw ↦ ?_⟩
    · rw [cCoupling_primal_hull_pointwise hf_bot ⟨k, hk_prop, hk_ec, hkg⟩ hdom hx₀ x xStar yStar α]
      refine iSup₂_le fun w hw ↦ ?_
      obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hw
        (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex w)
      rw [ha, sub_coe_le_coe_iff, ← ha]
      exact (EvenlyConvex.sub_le_cConj _ x (xStar + w.1, yStar, α)).trans (hlam w hw)
    · refine EvenlyConvex.cConj_le fun x ↦ ?_
      obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hw
        (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex w)
      rw [ha, ← sub_coe_le_coe_iff, ← ha]
      have hle := hconj x
      rw [cCoupling_primal_hull_pointwise hf_bot ⟨k, hk_prop, hk_ec, hkg⟩ hdom hx₀ x xStar yStar α]
        at hle
      dsimp only
      exact (le_iSup_of_le w (le_iSup (fun _ : EvenlyConvex.cConj g w ≠ ⊤ ↦ _) hw)).trans hle

/-- **Epigraphical inclusion for `K`**: when `f` and `h` avoid `⊥`, `g` admits a proper evenly
convex minorant, and `evenlyConvexFunHull g` is finite on `dom f`, the union over multipliers
`lam` of the real epigraphs of `cConj (primalObj f (evenlyConvexFunHull g) + lagrangeTerm h lam)`
is contained in `lagrangeConjSet f g h`. -/
theorem union_epigraph_subset_lagrangeConjSet {f g : X → EReal} {h : T → X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hh_bot : ∀ t x, h t x ≠ ⊥)
    (hminor : ∃ k, TauCeti.IsProper k ∧ EvenlyConvex.IsEvenlyConvexFun k ∧ k ≤ g)
    (hdom : ∀ x, f x ≠ ⊤ → EvenlyConvex.evenlyConvexFunHull g x ≠ ⊤) :
    (⋃ lam : T →₀ NNReal,
      {p | EvenlyConvex.cConj
        (fun x ↦ primalObj f (EvenlyConvex.evenlyConvexFunHull g) x + lagrangeTerm h lam x)
        p.1 ≤ (p.2 : EReal)}) ⊆ lagrangeConjSet f g h := by
  intro p hp
  obtain ⟨lam, hp_lam⟩ := mem_iUnion.1 hp
  rw [mem_ofPred_eq] at hp_lam
  rw [mem_lagrangeConjSet_iff]
  refine ⟨lam, fun w hw ↦ ?_⟩
  by_cases hf_top : ∀ x, f x = ⊤
  · have hF_top : (fun x ↦ f x + lagrangeTerm h lam x) = ⊤ := by
      ext x
      simp [hf_top x, EReal.top_add_of_ne_bot (lagrangeTerm_ne_bot hh_bot lam x)]
    rw [hF_top, EvenlyConvex.cConj_top]
    exact bot_le
  · push Not at hf_top
    obtain ⟨x₀, hx₀⟩ := hf_top
    obtain ⟨k, hk_prop, hk_ec, hkg⟩ := hminor
    have hg_ex : ∃ z, g z ≠ ⊤ := exists_ne_top_of_evenlyConvexFunHull_ne_top (hdom x₀ hx₀)
    obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hw
      (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex w)
    have hge_eq : EvenlyConvex.evenlyConvexFunHull g =
        EvenlyConvex.cPrimeConj (EvenlyConvex.cConj g) :=
      EvenlyConvex.evenlyConvexFunHull_eq_cPrimeConj_cConj ⟨k, hk_prop, hk_ec, hkg⟩
    refine EvenlyConvex.cConj_le fun x ↦ ?_
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx, EReal.top_add_of_ne_bot (lagrangeTerm_ne_bot hh_bot lam x), EReal.sub_top]
      exact bot_le
    · rcases eq_or_ne (lagrangeTerm h lam x) ⊤ with hLx | hLx
      · rw [hLx, EReal.add_top_of_ne_bot (hf_bot x), EReal.sub_top]
        exact bot_le
      · obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hfx (hf_bot x)
        obtain ⟨l, hl⟩ := eq_coe_of_ne_top_ne_bot hLx (lagrangeTerm_ne_bot hh_bot lam x)
        obtain ⟨s, hs⟩ := eq_coe_of_ne_top_ne_bot (hdom x hfx)
          (ne_bot_of_le_ne_bot (hk_prop.ne_bot x) (EvenlyConvex.le_evenlyConvexFunHull hk_ec hkg x))
        have hcw_le : EvenlyConvex.cCoupling x w - EvenlyConvex.cConj g w ≤ (s : EReal) := by
          rw [← hs, hge_eq, ← EvenlyConvex.cPrimeCoupling_eq w x]
          exact EvenlyConvex.sub_le_cPrimeConj (EvenlyConvex.cConj g) w x
        have hcw_ne_top : EvenlyConvex.cCoupling x w ≠ ⊤ := by
          intro htop
          rw [htop, ha, EReal.top_sub_coe, top_le_iff] at hcw_le
          exact EReal.coe_ne_top s hcw_le
        have hwy : w.2.1 x < w.2.2 := by
          by_contra hnot
          exact hcw_ne_top (EvenlyConvex.cCoupling_of_le (not_lt.1 hnot))
        have hp_x : EvenlyConvex.cCoupling x p.1 -
            (primalObj f (EvenlyConvex.evenlyConvexFunHull g) x + lagrangeTerm h lam x) ≤
            (p.2 : EReal) :=
          (EvenlyConvex.sub_le_cConj _ x p.1).trans hp_lam
        rw [primalObj_of_ne_top hfx, hr, hs, hl, ← EReal.coe_sub, ← EReal.coe_add] at hp_x
        have hcp_ne_top : EvenlyConvex.cCoupling x p.1 ≠ ⊤ := by
          intro htop
          rw [htop, EReal.top_sub_coe, top_le_iff] at hp_x
          exact EReal.coe_ne_top p.2 hp_x
        have hpy : p.1.2.1 x < p.1.2.2 := by
          by_contra hnot
          exact hcp_ne_top (EvenlyConvex.cCoupling_of_le (not_lt.1 hnot))
        have hsum_y : (p.1.2.1 + w.2.1) x < p.1.2.2 + w.2.2 := by
          simpa only [add_apply] using add_lt_add hpy hwy
        rw [EvenlyConvex.cCoupling_of_lt (w := (p.1.1 + w.1, p.1.2.1 + w.2.1, p.1.2.2 + w.2.2))
          hsum_y, hr, hl, ha, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        rw [EvenlyConvex.cCoupling_of_lt hpy, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hp_x
        rw [EvenlyConvex.cCoupling_of_lt hwy, ha, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hcw_le
        simp only [add_apply]
        linarith

end AuxiliarySets

/-! ### 3. Ray-slice characterizations of primal and dual epigraphs -/

section RaySlices

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- **Ray-slice evaluation of the primal conjugate**: for any `β : ℝ` and `δ > 0`,
`cConj (primalObj f g + erealIndicator (feasibleSet h)) (0, 0, δ) ≤ β` if and only if
`-β ≤ primalVal f g h`. -/
theorem cConj_primal_zero_zero_pos_le_iff {f g : X → EReal} {h : T → X → EReal}
    (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    EvenlyConvex.cConj (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
      (0, 0, δ) ≤ (β : EReal) ↔ -(β : EReal) ≤ primalVal f g h := by
  rw [EvenlyConvex.cConj_le_iff, primalVal_def, le_iInf_iff]
  refine forall_congr' fun x ↦ ?_
  rw [EvenlyConvex.cCoupling_zero_dual x hδ, zero_sub, neg_le_coe_iff, EReal.coe_neg]

/-- Existence of `δ > 0` placing `(0, 0, δ, β)` in the epigraph of
`cConj (primalObj f g + erealIndicator (feasibleSet h))` is equivalent to `-β ≤ primalVal f g h`. -/
theorem exists_pos_cConj_primal_le_iff {f g : X → EReal} {h : T → X → EReal} (β : ℝ) :
    (∃ δ : ℝ, 0 < δ ∧
      EvenlyConvex.cConj (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
        (0, 0, δ) ≤ (β : EReal)) ↔ -(β : EReal) ≤ primalVal f g h :=
  ⟨fun ⟨_, hδ, hle⟩ ↦ (cConj_primal_zero_zero_pos_le_iff β hδ).1 hle,
   fun hle ↦ ⟨1, one_pos, (cConj_primal_zero_zero_pos_le_iff β one_pos).2 hle⟩⟩

/-- Invariance across `δ > 0`: `(0, 0, δ, β)` lies in the epigraph of
`cConj (primalObj f g + erealIndicator (feasibleSet h))` for some `δ > 0` if and only if it lies
there for every `δ > 0`. -/
theorem exists_pos_cConj_primal_le_iff_forall_pos {f g : X → EReal} {h : T → X → EReal}
    (β : ℝ) :
    (∃ δ : ℝ, 0 < δ ∧
      EvenlyConvex.cConj (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
        (0, 0, δ) ≤ (β : EReal)) ↔
    ∀ δ : ℝ, 0 < δ →
      EvenlyConvex.cConj (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
        (0, 0, δ) ≤ (β : EReal) := by
  rw [exists_pos_cConj_primal_le_iff]
  exact ⟨fun h _ hδ ↦ (cConj_primal_zero_zero_pos_le_iff β hδ).2 h,
   fun h ↦ (cConj_primal_zero_zero_pos_le_iff β one_pos).1 (h 1 one_pos)⟩

/-- **Origin-fiber characterization of `lagrangeConjSet`**: when `g` is not identically `⊤`,
`((0, 0, 0), β) ∈ lagrangeConjSet f g h` if and only if there exists `lam : T →₀ NNReal` such
that `-β ≤ cConj g w - cConj (f + lagrangeTerm h lam) w` for every `w` with `cConj g w ≠ ⊤`. -/
theorem mem_lagrangeConjSet_zero_iff {f g : X → EReal} {h : T → X → EReal}
    (hg_ex : ∃ x, g x ≠ ⊤) (β : ℝ) :
    ((0, 0, 0), β) ∈ lagrangeConjSet f g h ↔
      ∃ lam : T →₀ NNReal, ∀ w ∈ {w | EvenlyConvex.cConj g w ≠ ⊤},
        -(β : EReal) ≤
          EvenlyConvex.cConj g w - EvenlyConvex.cConj (fun x ↦ f x + lagrangeTerm h lam x) w := by
  rw [mem_lagrangeConjSet_iff]
  refine exists_congr fun lam ↦ forall₂_congr fun w hw ↦ ?_
  obtain ⟨a, ha⟩ := eq_coe_of_ne_top_ne_bot hw
    (EvenlyConvex.cConj_ne_bot_of_exists_ne_top hg_ex w)
  have hw_eq : ((0 : StrongDual ℝ X) + w.1, (0 : StrongDual ℝ X) + w.2.1, (0 : ℝ) + w.2.2) = w := by
    simp
  dsimp only
  rw [hw_eq, ha, ← EReal.coe_neg, coe_le_sub_coe_iff, neg_neg, add_comm]

private lemma mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner {f g : X → EReal}
    {h : T → X → EReal} (hg_ex : ∃ x, g x ≠ ⊤) (β : ℝ) :
    ((0, 0, 0), β) ∈ lagrangeConjSet f g h ↔
      ∃ lam : T →₀ NNReal, -(β : EReal) ≤ cConjLagrangeInner f g h lam := by
  rw [mem_lagrangeConjSet_zero_iff hg_ex β]
  refine exists_congr fun lam ↦ ?_
  rw [cConjLagrangeInner_eq_iInf_dom]
  simp only [le_iInf_iff]

/-- **Vertical ray intersection of the primal conjugate epigraph**: when `primalVal f g h = v`
is finite, `epi (cConj (primalObj f g + erealIndicator (feasibleSet h))) ∩ rayHalfSpaceB X` equals
`{(0, 0, δ, β) | 0 < δ ∧ -v ≤ β}`. -/
theorem epigraph_cConj_primal_inter_rayHalfSpaceB_eq {f g : X → EReal} {h : T → X → EReal}
    {v : ℝ} (hv : primalVal f g h = (v : EReal)) :
    {p | EvenlyConvex.cConj (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
      p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X =
      {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v ≤ p.2} := by
  ext p
  rcases p with ⟨⟨xStar, yStar, δ⟩, β⟩
  simp only [mem_inter_iff, mem_ofPred_eq, mem_rayHalfSpaceB_iff]
  constructor
  · rintro ⟨hle, rfl, rfl, hδ⟩
    refine ⟨rfl, rfl, hδ, ?_⟩
    have hge := (cConj_primal_zero_zero_pos_le_iff β hδ).1 hle
    rw [hv, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hge
    linarith
  · rintro ⟨rfl, rfl, hδ, hvβ⟩
    refine ⟨(cConj_primal_zero_zero_pos_le_iff β hδ).2 ?_, rfl, rfl, hδ⟩
    rw [hv, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    linarith

/-- When `primalVal f g h = v` is finite,
`epi (cConj (primalObj f g + erealIndicator (feasibleSet h))) ∩ rayHalfSpaceB X` is an `e'`-convex
set. -/
theorem isEPrimeConvexSet_epigraph_cConj_primal_inter_rayHalfSpaceB {f g : X → EReal}
    {h : T → X → EReal} {v : ℝ} (hv : primalVal f g h = (v : EReal)) :
    EvenlyConvex.IsEPrimeConvexSet
      ({p | EvenlyConvex.cConj (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
        p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X) := by
  rw [epigraph_cConj_primal_inter_rayHalfSpaceB_eq hv]
  exact EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge (-v)

/-- **Sandwich inclusion for `lagrangeConjRaySet`**: when `g` is not identically `⊤` and
`cConjLagrangeDualVal f g h = v` is finite, `lagrangeConjRaySet f g h` lies between the strict
ray halfspace `{(0, 0, δ, β) | 0 < δ ∧ -v < β}` and its closure
`{(0, 0, δ, β) | 0 < δ ∧ -v ≤ β}`. -/
theorem lagrangeConjRaySet_between {f g : X → EReal} {h : T → X → EReal}
    (hg_ex : ∃ x, g x ≠ ⊤) {v : ℝ} (hv : cConjLagrangeDualVal f g h = (v : EReal)) :
    {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v < p.2} ⊆ lagrangeConjRaySet f g h ∧
      lagrangeConjRaySet f g h ⊆ {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v ≤ p.2} := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [mem_ofPred_eq] at hp
    rw [mem_lagrangeConjRaySet_iff, mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner hg_ex]
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
    have hlt : ((-p.2 : ℝ) : EReal) < cConjLagrangeDualVal f g h := by
      rw [hv, EReal.coe_lt_coe_iff]
      linarith [hp.2.2.2]
    obtain ⟨lam, hlam⟩ := lt_iSup_iff.1 hlt
    exact ⟨lam, by rw [← EReal.coe_neg]; exact hlam.le⟩
  · rw [mem_lagrangeConjRaySet_iff,
      mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner hg_ex] at hp
    obtain ⟨hp1, hp21, hp22, lam, hlam⟩ := hp
    rw [mem_ofPred_eq]
    refine ⟨hp1, hp21, hp22, ?_⟩
    have hle : ((-p.2 : ℝ) : EReal) ≤ (v : EReal) := by
      rw [EReal.coe_neg, ← hv]
      exact hlam.trans (le_cConjLagrangeDualVal f g h lam)
    rw [EReal.coe_le_coe_iff] at hle
    linarith

/-- **Closed ray representation under dual solvability**: when `g` is not identically `⊤`,
`cConjLagrangeDualVal f g h = v` is finite, and `(D̄_L)` is solvable, `lagrangeConjRaySet f g h`
equals `{(0, 0, δ, β) | 0 < δ ∧ -v ≤ β}`. -/
theorem lagrangeConjRaySet_eq_of_isCConjLagrangeDualSolvable {f g : X → EReal}
    {h : T → X → EReal} (hg_ex : ∃ x, g x ≠ ⊤) {v : ℝ}
    (hv : cConjLagrangeDualVal f g h = (v : EReal))
    (hsolv : IsCConjLagrangeDualSolvable f g h) :
    lagrangeConjRaySet f g h = {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v ≤ p.2} := by
  refine Subset.antisymm (lagrangeConjRaySet_between hg_ex hv).2 fun p hp ↦ ?_
  rw [mem_ofPred_eq] at hp
  rw [mem_lagrangeConjRaySet_iff, mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner hg_ex]
  obtain ⟨lam₀, hlam₀⟩ := hsolv
  refine ⟨hp.1, hp.2.1, hp.2.2.1, lam₀, ?_⟩
  rw [hlam₀, hv, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith [hp.2.2.2]

/-- When `g` is not identically `⊤`, `cConjLagrangeDualVal f g h = v` is finite, and `(D̄_L)` is
solvable, `lagrangeConjRaySet f g h` is an `e'`-convex set. -/
theorem isEPrimeConvexSet_lagrangeConjRaySet_of_isCConjLagrangeDualSolvable {f g : X → EReal}
    {h : T → X → EReal} (hg_ex : ∃ x, g x ≠ ⊤) {v : ℝ}
    (hv : cConjLagrangeDualVal f g h = (v : EReal))
    (hsolv : IsCConjLagrangeDualSolvable f g h) :
    EvenlyConvex.IsEPrimeConvexSet (lagrangeConjRaySet f g h) := by
  rw [lagrangeConjRaySet_eq_of_isCConjLagrangeDualSolvable hg_ex hv hsolv]
  exact EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge (-v)

end RaySlices

/-! ### 4. Geometric characterizations of weak duality, zero duality gap, and strong duality -/

section DualityCharacterizations

variable {X T : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

private lemma exists_coe_between_of_lt {a b : EReal} (h : b < a) :
    ∃ γ : ℝ, b < (γ : EReal) ∧ (γ : EReal) < a := by
  induction a with
  | bot => exact absurd h (not_lt_of_ge bot_le)
  | top =>
    induction b with
    | bot => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
    | coe s => exact ⟨s + 1, EReal.coe_lt_coe_iff.2 (lt_add_one s), EReal.coe_lt_top _⟩
    | top => exact absurd h (lt_irrefl _)
  | coe r =>
    induction b with
    | bot => exact ⟨r - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 (sub_one_lt r)⟩
    | coe s =>
      rw [EReal.coe_lt_coe_iff] at h
      obtain ⟨γ, hsγ, hγr⟩ := exists_between h
      exact ⟨γ, EReal.coe_lt_coe_iff.2 hsγ, EReal.coe_lt_coe_iff.2 hγr⟩
    | top => exact absurd h (not_lt_of_ge le_top)

/-- **Geometric characterization of weak duality**: when `g` is not identically `⊤`, weak duality
holds for `(P)–(D̄_L)` if and only if
`lagrangeConjRaySet f g h ⊆`
`epi (cConj (primalObj f g + erealIndicator (feasibleSet h))) ∩ rayHalfSpaceB X`. -/
theorem hasCConjLagrangeWeakDuality_iff_subset {f g : X → EReal} {h : T → X → EReal}
    (hg_ex : ∃ x, g x ≠ ⊤) :
    HasCConjLagrangeWeakDuality f g h ↔
      lagrangeConjRaySet f g h ⊆
        {p | EvenlyConvex.cConj
          (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
          p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X := by
  rw [hasCConjLagrangeWeakDuality_iff]
  constructor
  · intro hwd p hp
    rw [mem_lagrangeConjRaySet_iff,
      mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner hg_ex] at hp
    obtain ⟨hp1, hp21, hp22, lam, hlam⟩ := hp
    have hp_eq : p.1 = (0, 0, p.1.2.2) := by
      ext <;> simp [hp1, hp21]
    refine ⟨?_, ⟨hp1, hp21, hp22⟩⟩
    rw [mem_ofPred_eq, hp_eq, cConj_primal_zero_zero_pos_le_iff p.2 hp22]
    exact hlam.trans ((le_cConjLagrangeDualVal f g h lam).trans hwd)
  · intro hsub
    by_contra hnot
    rw [not_le] at hnot
    obtain ⟨γ, hPγ, hγD⟩ := exists_coe_between_of_lt hnot
    obtain ⟨lam, hlam⟩ := lt_iSup_iff.1 hγD
    have hmemK : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), -γ) ∈
        lagrangeConjRaySet f g h := by
      rw [mem_lagrangeConjRaySet_iff,
        mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner hg_ex]
      refine ⟨rfl, rfl, one_pos, lam, ?_⟩
      rw [EReal.coe_neg, neg_neg]
      exact hlam.le
    obtain ⟨hmemE, _⟩ := hsub hmemK
    rw [mem_ofPred_eq, cConj_primal_zero_zero_pos_le_iff (-γ) one_pos, EReal.coe_neg, neg_neg]
      at hmemE
    exact (hPγ.trans_le hmemE).false

/-- **Geometric characterization of zero duality gap**: when `g` is not identically `⊤` and
`primalVal f g h ≠ ⊤`, zero duality gap holds for `(P)–(D̄_L)` if and only if
`EvenlyConvex.ePrimeConvexSetHull (lagrangeConjRaySet f g h) =`
`epi (cConj (primalObj f g + erealIndicator (feasibleSet h))) ∩ rayHalfSpaceB X`. -/
theorem hasCConjLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq {f g : X → EReal}
    {h : T → X → EReal} (hg_ex : ∃ x, g x ≠ ⊤) (hP_top : primalVal f g h ≠ ⊤) :
    HasCConjLagrangeZeroDualityGap f g h ↔
      EvenlyConvex.ePrimeConvexSetHull (lagrangeConjRaySet f g h) =
        {p | EvenlyConvex.cConj
          (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
          p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X := by
  let E_P : Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
    {p | EvenlyConvex.cConj
      (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
      p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X
  change cConjLagrangeDualVal f g h = primalVal f g h ↔
    EvenlyConvex.ePrimeConvexSetHull (lagrangeConjRaySet f g h) = E_P
  constructor
  · intro hzg
    induction hvP : primalVal f g h with
    | top => exact absurd hvP hP_top
    | bot =>
      have hvD : cConjLagrangeDualVal f g h = ⊥ := hzg.trans hvP
      have hK_empty : lagrangeConjRaySet f g h = ∅ := by
        ext p
        simp only [mem_lagrangeConjRaySet_iff,
          mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner hg_ex,
          mem_empty_iff_false, iff_false, not_and, not_exists]
        intro _ _ _ lam hle
        have hbot : ((-p.2 : ℝ) : EReal) ≤ ⊥ := by
          rw [EReal.coe_neg, ← hvD]
          exact hle.trans (le_cConjLagrangeDualVal f g h lam)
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
      rw [hK_empty, hE_empty, EvenlyConvex.ePrimeConvexSetHull_empty]
    | coe v =>
      have hvD : cConjLagrangeDualVal f g h = (v : EReal) := hzg.trans hvP
      obtain ⟨hsub₁, hsub₂⟩ := lagrangeConjRaySet_between hg_ex hvD
      have hE_eq : E_P = {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -v ≤ p.2} :=
        epigraph_cConj_primal_inter_rayHalfSpaceB_eq hvP
      refine Subset.antisymm ?_ ?_
      · rw [hE_eq]
        exact EvenlyConvex.ePrimeConvexSetHull_min hsub₂
          (EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge (-v))
      · rw [hE_eq, ← EvenlyConvex.ePrimeConvexSetHull_zero_zero_pos_gt (-v)]
        exact EvenlyConvex.ePrimeConvexSetHull_mono hsub₁
  · intro heq
    have hwd : cConjLagrangeDualVal f g h ≤ primalVal f g h :=
      (hasCConjLagrangeWeakDuality_iff_subset hg_ex).2
        ((EvenlyConvex.subset_ePrimeConvexSetHull (lagrangeConjRaySet f g h)).trans_eq heq)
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
      induction hvD : cConjLagrangeDualVal f g h with
      | top =>
        rw [hvD] at hwd
        exact absurd (top_le_iff.1 hwd) (EReal.coe_ne_top v)
      | bot =>
        have hK_empty : lagrangeConjRaySet f g h = ∅ := by
          ext p
          simp only [mem_lagrangeConjRaySet_iff,
            mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner hg_ex,
            mem_empty_iff_false, iff_false, not_and, not_exists]
          intro _ _ _ lam hle
          have hbot : ((-p.2 : ℝ) : EReal) ≤ ⊥ := by
            rw [EReal.coe_neg, ← hvD]
            exact hle.trans (le_cConjLagrangeDualVal f g h lam)
          exact absurd (le_bot_iff.1 hbot) (EReal.coe_ne_bot _)
        rw [hK_empty, EvenlyConvex.ePrimeConvexSetHull_empty] at heq
        rw [← heq] at hp₀
        exact hp₀.elim
      | coe w =>
        rw [hvD, EReal.coe_le_coe_iff] at hwd
        obtain ⟨_, hsub₂⟩ := lagrangeConjRaySet_between hg_ex hvD
        have hp₀_mem : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), -v) ∈
            {p | p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ 0 < p.1.2.2 ∧ -w ≤ p.2} := by
          have hhull_sub := EvenlyConvex.ePrimeConvexSetHull_min hsub₂
            (EvenlyConvex.isEPrimeConvexSet_zero_zero_pos_ge (-w))
          rw [heq] at hhull_sub
          exact hhull_sub hp₀
        rw [mem_ofPred_eq] at hp₀_mem
        rw [EReal.coe_eq_coe_iff]
        linarith [hp₀_mem.2.2.2]

/-- **Geometric characterization of strong duality**: when `g` is not identically `⊤` and
`primalVal f g h ≠ ⊤`, strong duality holds for `(P)–(D̄_L)` if and only if
`lagrangeConjRaySet f g h =`
`epi (cConj (primalObj f g + erealIndicator (feasibleSet h))) ∩ rayHalfSpaceB X`. -/
theorem hasCConjLagrangeStrongDuality_iff_eq {f g : X → EReal} {h : T → X → EReal}
    (hg_ex : ∃ x, g x ≠ ⊤) (hP_top : primalVal f g h ≠ ⊤) :
    HasCConjLagrangeStrongDuality f g h ↔
      lagrangeConjRaySet f g h =
        {p | EvenlyConvex.cConj
          (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
          p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X := by
  let E_P : Set ((StrongDual ℝ X × StrongDual ℝ X × ℝ) × ℝ) :=
    {p | EvenlyConvex.cConj
      (fun x ↦ primalObj f g x + TauCeti.erealIndicator (feasibleSet h) x)
      p.1 ≤ (p.2 : EReal)} ∩ rayHalfSpaceB X
  change HasCConjLagrangeStrongDuality f g h ↔ lagrangeConjRaySet f g h = E_P
  constructor
  · intro hsd
    obtain ⟨hzg, hsolv⟩ := hasCConjLagrangeStrongDuality_iff_zeroDualityGap_and_dualSolvable.1 hsd
    have hhull_eq : EvenlyConvex.ePrimeConvexSetHull (lagrangeConjRaySet f g h) = E_P :=
      (hasCConjLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq hg_ex hP_top).1 hzg
    have hK_ec : EvenlyConvex.IsEPrimeConvexSet (lagrangeConjRaySet f g h) := by
      induction hvP : primalVal f g h with
      | top => exact absurd hvP hP_top
      | bot =>
        have hvD : cConjLagrangeDualVal f g h = ⊥ := hzg.trans hvP
        have hK_empty : lagrangeConjRaySet f g h = ∅ := by
          ext p
          simp only [mem_lagrangeConjRaySet_iff,
            mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner hg_ex,
            mem_empty_iff_false, iff_false, not_and, not_exists]
          intro _ _ _ lam hle
          have hbot : ((-p.2 : ℝ) : EReal) ≤ ⊥ := by
            rw [EReal.coe_neg, ← hvD]
            exact hle.trans (le_cConjLagrangeDualVal f g h lam)
          exact absurd (le_bot_iff.1 hbot) (EReal.coe_ne_bot _)
        rw [hK_empty]
        exact EvenlyConvex.isEPrimeConvexSet_empty
      | coe v =>
        exact isEPrimeConvexSet_lagrangeConjRaySet_of_isCConjLagrangeDualSolvable
          hg_ex (hzg.trans hvP) hsolv
    rw [← hK_ec.ePrimeConvexSetHull_eq, hhull_eq]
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
    have hzg : cConjLagrangeDualVal f g h = primalVal f g h := by
      refine (hasCConjLagrangeZeroDualityGap_iff_ePrimeConvexSetHull_eq hg_ex hP_top).2 ?_
      rw [heq, hE_ec.ePrimeConvexSetHull_eq]
    refine hasCConjLagrangeStrongDuality_iff.2 ⟨hzg, ?_⟩
    induction hvP : primalVal f g h with
    | top => exact absurd hvP hP_top
    | bot =>
      refine ⟨0, le_bot_iff.1 ?_⟩
      rw [← hvP, ← hzg]
      exact le_cConjLagrangeDualVal f g h 0
    | coe v =>
      have hp₀ : (((0 : StrongDual ℝ X), (0 : StrongDual ℝ X), (1 : ℝ)), -v) ∈ E_P := by
        dsimp only [E_P]
        rw [epigraph_cConj_primal_inter_rayHalfSpaceB_eq hvP, mem_ofPred_eq]
        exact ⟨rfl, rfl, one_pos, le_rfl⟩
      rw [← heq, mem_lagrangeConjRaySet_iff,
        mem_lagrangeConjSet_zero_iff_exists_le_cConjLagrangeInner hg_ex] at hp₀
      obtain ⟨_, _, _, lam₀, hlam₀⟩ := hp₀
      refine ⟨lam₀, le_antisymm ?_ ?_⟩
      · rw [← hvP, ← hzg]
        exact le_cConjLagrangeDualVal f g h lam₀
      · rw [EReal.coe_neg, neg_neg] at hlam₀
        exact hlam₀

end DualityCharacterizations

end Papers.arxiv_2403_11248

end

end
