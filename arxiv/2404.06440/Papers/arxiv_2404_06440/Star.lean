module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Papers.arxiv_2404_06440.Degree
public import Papers.arxiv_2404_06440.StarGeometry

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2404_06440.MonomialCounting

/-!
# Greedy Peeling Recursion and Tropical Box Degree of a Star

Formalizes the greedy peeling construction, Corollary 4.4, Lemma 4.5, Theorem 4.2, and the
non-additivity remark of Dima Grigoriev, "Degree of 1-dimensional tropical prevariety",
`arXiv:2404.06440`.

## Main declarations

* `starPeelFinalC`, `starPeelSteps`, `starPeelPoints`, `starPeel_halting_bounds`,
  `card_starPeelPoints_ge`: greedy peeling construction and lower bound `|W| ≥ k * B - D`.
* `starPeelPoints_indep`: tropical independence of the peeled monomials on the 2D star.
* `star_tropDegreeBox`, `tropDegreeBoxReal_starPrevariety`:
  `degTBox V = lim_{k → ∞} TH_V^{(□)}(k) / k = starBound dirs` for 2D stars.
* `starBound_not_additive`, `star_tropDegreeBox_not_additive`: failure of additivity under unions.

## Source correspondence

References to `min-plus_Hilbert-2.tex`:
* Cor 4.4 (`\label{set}`, lines 1215–1226): `starPeel_halting_bounds`, `card_starPeelPoints_ge`.
* Lemma 4.5 (`\label{monomials}`, lines 1231–1263): `starPeelPoints_indep`.
* Theorem 4.2 (`\label{leading}`, lines 1142–1146): `star_tropDegreeBox`,
  `tropDegreeBoxReal_starPrevariety`.
* Remark (lines 1278–1280): `starBound_not_additive`, `star_tropDegreeBox_not_additive`.

-/

@[expose] public section

namespace Papers.arxiv_2404_06440

open scoped BigOperators Topology

/-! ### Greedy peeling recursion and Corollary 4.4 -/

/-- Integer dot product of a 2D direction vector and a lattice exponent pair. -/
def starDot2 (d : Fin 2 → ℤ) (w : Fin 2 → ℕ) : ℤ := d 0 * w 0 + d 1 * w 1

/-- Initial peeling constant `c_init l = C_star * min u_l v_l`. -/
noncomputable def starCInit {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (l : Fin r) : ℤ :=
  (starConst dirs : ℤ) * min (dirs l 0) (dirs l 1)

/-- Definitional unfolding of `starCInit`. -/
theorem starCInit_def {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (l : Fin r) :
    starCInit dirs l = (starConst dirs : ℤ) * min (dirs l 0) (dirs l 1) := rfl

/-- Lower threshold bound below which ray `l` cannot support a dynamic edge in `[0, k]^2`. -/
def starCMin {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (l : Fin r) : ℤ :=
  -(((dirs l 0).natAbs + (dirs l 1).natAbs : ℕ) : ℤ) * (k : ℤ) - 1

private lemma not_isDynamicEdge_of_le_starCMin {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {l : Fin r} (hc : c l ≤ starCMin dirs k l) : ¬ IsDynamicEdge dirs k c l := by
  rintro ⟨_, _, _, _, _, r_pt, hr, hr0, _, hr1, _⟩
  have heq := hr.2
  have hbnd : ∀ (d : ℤ) (t : ℝ), 0 < t → t < (k : ℝ) →
      -((d.natAbs : ℝ)) * k ≤ (d : ℝ) * t := fun d t ht htk ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rcases le_total 0 d with h | h
    · have h1 : -((d.natAbs : ℝ)) * k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hk0
      have h2 : 0 ≤ (d : ℝ) * t := mul_nonneg (by exact_mod_cast h) ht.le
      linarith
    · have hnat : (d.natAbs : ℝ) = -(d : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h, Int.cast_neg]
      rw [hnat]; nlinarith [show (d : ℝ) ≤ 0 by exact_mod_cast h]
  have hb0 := hbnd (dirs l 0) (r_pt 0) hr0 ‹_›
  have hb1 := hbnd (dirs l 1) (r_pt 1) hr1 ‹_›
  have hcm : (c l : ℝ) ≤ -(((dirs l 0).natAbs : ℝ) + ((dirs l 1).natAbs : ℝ)) * k - 1 := by
    exact_mod_cast hc
  linarith

private lemma int_coprime_proportional_eq_or_neg {u₀ v₀ u v : ℤ}
    (h0 : Int.gcd u₀ v₀ = 1) (h1 : Int.gcd u v = 1) (hdet : u₀ * v = v₀ * u) :
    (u = u₀ ∧ v = v₀) ∨ (u = -u₀ ∧ v = -v₀) := by
  have hdvd : ∀ a b x y : ℤ, Int.gcd a b = 1 → a * y = b * x → a ∣ x := fun a b x y hg heq ↦ by
    have hbez : a * a.gcdA b + b * a.gcdB b = 1 := by
      have := Int.gcd_eq_gcd_ab a b; rw [hg] at this; exact_mod_cast this.symm
    exact ⟨a.gcdA b * x + a.gcdB b * y, by linear_combination (-x) * hbez - a.gcdB b * heq⟩
  have hu_abs : u.natAbs = u₀.natAbs := Nat.dvd_antisymm
    (Int.natAbs_dvd_natAbs.mpr (hdvd u v u₀ v₀ h1 (by linarith)))
    (Int.natAbs_dvd_natAbs.mpr (hdvd u₀ v₀ u v h0 hdet))
  have hv_abs : v.natAbs = v₀.natAbs := Nat.dvd_antisymm
    (Int.natAbs_dvd_natAbs.mpr (hdvd v u v₀ u₀ (by rw [Int.gcd_comm]; exact h1) (by linarith)))
    (Int.natAbs_dvd_natAbs.mpr (hdvd v₀ u₀ v u (by rw [Int.gcd_comm]; exact h0) (by linarith)))
  rcases Int.natAbs_eq_natAbs_iff.mp hu_abs with rfl | hneg
  · by_cases hu0 : u = 0
    · rcases Int.natAbs_eq_natAbs_iff.mp hv_abs with h | h <;>
        [exact Or.inl ⟨rfl, h⟩; exact Or.inr ⟨by simp [hu0], h⟩]
    · exact Or.inl ⟨rfl, mul_left_cancel₀ hu0 (by linarith : u * v = u * v₀)⟩
  · by_cases hu0 : u₀ = 0
    · rcases Int.natAbs_eq_natAbs_iff.mp hv_abs with h | h <;>
        [exact Or.inl ⟨by simp [hu0, hneg], h⟩; exact Or.inr ⟨hneg, h⟩]
    · exact Or.inr ⟨hneg, mul_left_cancel₀ hu0 (by rw [hdet, hneg]; ring)⟩

private lemma innerInt_strict_ineq {r : ℕ} {dirs : Fin r → Fin 2 → ℤ}
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    {k : ℕ} {c : Fin r → ℤ} (hc_neg : ∀ l, c l < 0) {l₀ : Fin r}
    {p q : Fin 2 → ℝ} {θ : ℝ} {w : Fin 2 → ℕ}
    (hp : p ∈ edgeSeg dirs k c l₀) (hq : q ∈ edgeSeg dirs k c l₀) (hpq : p ≠ q)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hw : (fun j ↦ (w j : ℝ)) = fun j ↦ (1 - θ) * p j + θ * q j) :
    w ∈ monomialBoxDecls 2 k ∧ starDot2 (dirs l₀) w = c l₀ ∧
      ∀ l, l ≠ l₀ → c l < starDot2 (dirs l) w := by
  have hw_eval : ∀ j, (w j : ℝ) = (1 - θ) * p j + θ * q j := congrFun hw
  have hbox : w ∈ monomialBoxDecls 2 k := mem_monomialBoxDecls.mpr fun j ↦ by
    have hpj : p j ≤ k := by fin_cases j <;> [exact hp.1.2.1; exact hp.1.2.2.2.1]
    have hqj : q j ≤ k := by fin_cases j <;> [exact hq.1.2.1; exact hq.1.2.2.2.1]
    exact_mod_cast (by rw [hw_eval j]; nlinarith : (w j : ℝ) ≤ k)
  have hdotR : ∀ l, (starDot2 (dirs l) w : ℝ) =
      (1 - θ) * ((dirs l 0 : ℝ) * p 0 + (dirs l 1 : ℝ) * p 1) +
      θ * ((dirs l 0 : ℝ) * q 0 + (dirs l 1 : ℝ) * q 1) := fun l ↦ by
    simp only [starDot2, Int.cast_add, Int.cast_mul, Int.cast_natCast, hw_eval 0, hw_eval 1]; ring
  have hdot0 : starDot2 (dirs l₀) w = c l₀ := by
    exact_mod_cast (by rw [hdotR l₀, hp.2, hq.2]; ring : (starDot2 (dirs l₀) w : ℝ) = c l₀)
  refine ⟨hbox, hdot0, fun l hll₀ ↦ ?_⟩
  by_contra hle; push Not at hle
  have hp_ge := hp.1.2.2.2.2 l; have hq_ge := hq.1.2.2.2.2 l
  have hleR : (starDot2 (dirs l) w : ℝ) ≤ c l := by exact_mod_cast hle
  rw [hdotR l] at hleR
  have hp_eq : (dirs l 0 : ℝ) * p 0 + (dirs l 1 : ℝ) * p 1 = c l := by nlinarith
  have hq_eq : (dirs l 0 : ℝ) * q 0 + (dirs l 1 : ℝ) * q 1 = c l := by nlinarith
  have hdet : ((dirs l₀ 0 * dirs l 1 - dirs l₀ 1 * dirs l 0 : ℤ) : ℝ) * (p 0 - q 0) = 0 ∧
      ((dirs l₀ 0 * dirs l 1 - dirs l₀ 1 * dirs l 0 : ℤ) : ℝ) * (p 1 - q 1) = 0 := by
    push_cast
    exact ⟨by linear_combination (dirs l 1 : ℝ) * (hp.2 - hq.2) - (dirs l₀ 1 : ℝ) * (hp_eq - hq_eq),
      by linear_combination -(dirs l 0 : ℝ) * (hp.2 - hq.2) + (dirs l₀ 0 : ℝ) * (hp_eq - hq_eq)⟩
  have hdz : dirs l₀ 0 * dirs l 1 = dirs l₀ 1 * dirs l 0 := by
    have hne : p 0 - q 0 ≠ 0 ∨ p 1 - q 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hpq (funext fun j ↦ by
        fin_cases j <;> simp [sub_eq_zero.mp hall.1, sub_eq_zero.mp hall.2])
    have h0 : ((dirs l₀ 0 * dirs l 1 - dirs l₀ 1 * dirs l 0 : ℤ) : ℝ) = 0 := by
      rcases hne with h | h <;> [exact (mul_eq_zero.mp hdet.1).resolve_right h;
        exact (mul_eq_zero.mp hdet.2).resolve_right h]
    exact sub_eq_zero.mp (by exact_mod_cast h0)
  rcases int_coprime_proportional_eq_or_neg (hgcd l₀) (hgcd l) hdz with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hll₀ (hinj (funext fun j ↦ by fin_cases j <;> assumption))
  · have hwl : starDot2 (dirs l) w = -starDot2 (dirs l₀) w := by simp [starDot2, hu, hv]; ring
    have hweq : starDot2 (dirs l) w = c l := le_antisymm hle
      (by exact_mod_cast (by rw [hdotR l]; nlinarith : (c l : ℝ) ≤ starDot2 (dirs l) w))
    have := hc_neg l; have := hc_neg l₀; omega

/-- Termination measure for greedy peeling: sum of distances above the non-dynamic threshold. -/
noncomputable def starPeelMeasure {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ)
    (c : Fin r → ℤ) : ℕ :=
  ∑ l : Fin r, (c l - starCMin dirs k l).toNat

private lemma starPeelMeasure_update_lt {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {l : Fin r} (hdyn : IsDynamicEdge dirs k c l) :
    starPeelMeasure dirs k (Function.update c l (c l - 1)) < starPeelMeasure dirs k c := by
  have hlt : starCMin dirs k l < c l := not_le.mp fun h ↦ not_isDynamicEdge_of_le_starCMin h hdyn
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨l, Finset.mem_univ _, ?_⟩
  · by_cases hjl : j = l
    · subst hjl; simp only [Function.update_self]; omega
    · simp [Function.update_of_ne hjl]
  · simp only [Function.update_self]; omega

/-- Single greedy peeling choice: selects a ray index `l` with a dynamic edge containing an inner
integer point `w`, or returns `none` at halting. -/
noncomputable def starPeelStep {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ)
    (c : Fin r → ℤ) : Option (Fin r × (Fin 2 → ℕ)) := by
  classical
  exact if h : ∃ l, IsDynamicEdge dirs k c l ∧ HasInnerIntPoint (edgeSeg dirs k c l) then
    let l := Classical.choose h
    let w := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec h).2)))
    some (l, w)
  else none

private lemma starPeelStep_eq_some_dyn {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {l : Fin r} {w : Fin 2 → ℕ} (hs : starPeelStep dirs k c = some (l, w)) :
    IsDynamicEdge dirs k c l := by
  classical
  unfold starPeelStep at hs; split_ifs at hs with h; cases hs; exact (Classical.choose_spec h).1

private lemma starPeelStep_eq_some_prop {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    {c : Fin r → ℤ} (hc_neg : ∀ l, c l < 0) {l : Fin r} {w : Fin 2 → ℕ}
    (hs : starPeelStep dirs k c = some (l, w)) :
    w ∈ monomialBoxDecls 2 k ∧ starDot2 (dirs l) w = c l ∧
      ∀ l', l' ≠ l → c l' < starDot2 (dirs l') w := by
  classical
  unfold starPeelStep at hs; split_ifs at hs with h; cases hs
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec h).2)))
  exact innerInt_strict_ineq hinj hgcd hc_neg hsp.1 hsp.2.1 hsp.2.2.1
    hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2

private lemma starPeelStep_eq_none {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} (hs : starPeelStep dirs k c = none) :
    ∀ l, IsDynamicEdge dirs k c l → ¬ HasInnerIntPoint (edgeSeg dirs k c l) := by
  classical
  by_cases h : ∃ l, IsDynamicEdge dirs k c l ∧ HasInnerIntPoint (edgeSeg dirs k c l)
  · simp [starPeelStep, h] at hs
  · push Not at h; exact h

/-- Recursive greedy peeling loop returning `(c_final, steps)` from initial thresholds `c`. -/
noncomputable def starPeelAux {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ)
    (c : Fin r → ℤ) : (Fin r → ℤ) × List (Fin r × (Fin 2 → ℕ) × ℤ) :=
  match hs : starPeelStep dirs k c with
  | none => (c, [])
  | some (l, w) =>
    let res := starPeelAux dirs k (Function.update c l (c l - 1))
    (res.1, (l, w, c l) :: res.2)
termination_by starPeelMeasure dirs k c
decreasing_by exact starPeelMeasure_update_lt (starPeelStep_eq_some_dyn hs)

private lemma starPeelAux_none {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} (h : starPeelStep dirs k c = none) :
    starPeelAux dirs k c = (c, []) := by
  rw [starPeelAux.eq_1]; split <;> simp_all

private lemma starPeelAux_some {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {l : Fin r} {w : Fin 2 → ℕ} (h : starPeelStep dirs k c = some (l, w)) :
    starPeelAux dirs k c =
      let res := starPeelAux dirs k (Function.update c l (c l - 1))
      (res.1, (l, w, c l) :: res.2) := by
  rw [starPeelAux.eq_1]; split <;> simp_all

/-- Final threshold vector `c_final` produced by the greedy peeling recursion. -/
noncomputable def starPeelFinalC {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) : Fin r → ℤ :=
  (starPeelAux dirs k (starCInit dirs)).1

private lemma starPeelAux_fst_ge_of_not_dyn {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {l : Fin r} {m : ℤ} (hnd : ∀ c : Fin r → ℤ, c l = m → ¬ IsDynamicEdge dirs k c l) :
    ∀ c : Fin r → ℤ, m ≤ c l → m ≤ (starPeelAux dirs k c).1 l := by
  intro c hmc
  rcases hopt : starPeelStep dirs k c with _ | ⟨l₀, w⟩
  · rw [starPeelAux_none hopt]; exact hmc
  · have hdyn := starPeelStep_eq_some_dyn hopt
    have _ := starPeelMeasure_update_lt hdyn
    rw [starPeelAux_some hopt]
    refine starPeelAux_fst_ge_of_not_dyn hnd (Function.update c l₀ (c l₀ - 1)) ?_
    by_cases hl : l = l₀
    · subst hl
      have hne : c l ≠ m := fun heq ↦ hnd c heq hdyn
      simp only [Function.update_self]; omega
    · simpa [Function.update_of_ne hl] using hmc
termination_by c => starPeelMeasure dirs k c

/-- If threshold level `m` on ray `l` can never support a dynamic edge and `m ≤ starCInit dirs l`,
then `m ≤ starPeelFinalC dirs k l`. -/
theorem starPeelFinalC_ge_of_not_dyn {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {l : Fin r} {m : ℤ} (hnd : ∀ c : Fin r → ℤ, c l = m → ¬ IsDynamicEdge dirs k c l)
    (hinit : m ≤ starCInit dirs l) :
    m ≤ starPeelFinalC dirs k l :=
  starPeelAux_fst_ge_of_not_dyn hnd (starCInit dirs) hinit

/-- Ordered list of peeling steps `(rayIndex, point, level)` produced by greedy peeling. -/
noncomputable def starPeelSteps {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) :
    List (Fin r × (Fin 2 → ℕ) × ℤ) :=
  (starPeelAux dirs k (starCInit dirs)).2

/-- The finite set `W ⊆ monomialBoxDecls 2 k` of lattice points peeled from `P_k`. -/
noncomputable def starPeelPoints {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) :
    Finset (Fin 2 → ℕ) :=
  ((starPeelSteps dirs k).map (·.2.1)).toFinset

private lemma mem_starPeelPoints {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ} {w : Fin 2 → ℕ} :
    w ∈ starPeelPoints dirs k ↔ w ∈ (starPeelSteps dirs k).map (·.2.1) := by
  simp [starPeelPoints]

private lemma starPeelAux_spec {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ)
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    (c : Fin r → ℤ) (hc_neg : ∀ l, c l < 0) :
    let (cf, steps) := starPeelAux dirs k c
    (∀ l, cf l ≤ c l ∧ cf l < 0) ∧
    (∀ l, IsDynamicEdge dirs k cf l → ¬ HasInnerIntPoint (edgeSeg dirs k cf l)) ∧
    steps.length = ∑ l : Fin r, (c l - cf l).toNat ∧
    (∀ (i : ℕ) (hi : i < steps.length),
      (steps[i]).2.1 ∈ monomialBoxDecls 2 k ∧
      starDot2 (dirs (steps[i]).1) (steps[i]).2.1 = (steps[i]).2.2 ∧
      cf (steps[i]).1 < (steps[i]).2.2 ∧ (steps[i]).2.2 ≤ c (steps[i]).1 ∧
      (∀ l', cf l' < starDot2 (dirs l') (steps[i]).2.1) ∧
      (∀ (j : ℕ) (hj : j < steps.length), i < j →
        (steps[j]).2.2 < starDot2 (dirs (steps[j]).1) (steps[i]).2.1)) ∧
    (∀ (i j : ℕ) (hi : i < steps.length) (hj : j < steps.length), i < j →
      (steps[i]).1 = (steps[j]).1 → (steps[j]).2.2 < (steps[i]).2.2) ∧
    (∀ l cv, cf l < cv → cv ≤ c l →
      ∃ (i : ℕ) (_ : i < steps.length), (steps[i]).1 = l ∧ (steps[i]).2.2 = cv) := by
  rcases hopt : starPeelStep dirs k c with _ | ⟨l₀, w⟩
  · rw [starPeelAux_none hopt]
    exact ⟨fun l ↦ ⟨le_rfl, hc_neg l⟩, starPeelStep_eq_none hopt, by simp,
      fun _ h ↦ by simp at h, fun _ _ h ↦ by simp at h, fun l cv h1 h2 ↦ by omega⟩
  · have hdyn := starPeelStep_eq_some_dyn hopt
    obtain ⟨hbox, hdot0, hdot_gt⟩ := starPeelStep_eq_some_prop hinj hgcd hc_neg hopt
    let c' := Function.update c l₀ (c l₀ - 1)
    have hc'_neg : ∀ l, c' l < 0 := fun l ↦ by
      by_cases hl : l = l₀
      · subst hl; simp [c']; have := hc_neg l; omega
      · simp [c', hl, hc_neg l]
    have _ := starPeelMeasure_update_lt hdyn
    obtain ⟨h1, h2, hlen, hstep, hdec, hcov⟩ := starPeelAux_spec dirs k hinj hgcd c' hc'_neg
    rw [starPeelAux_some hopt]; dsimp only
    have hc'_le : ∀ l, c' l ≤ c l := fun l ↦ by
      by_cases hl : l = l₀
      · subst hl; simp [c']
      · simp [c', hl]
    have hcf_le : ∀ l, (starPeelAux dirs k c').1 l ≤ c l ∧ (starPeelAux dirs k c').1 l < 0 :=
      fun l ↦ ⟨(h1 l).1.trans (hc'_le l), (h1 l).2⟩
    have hlen' : ((l₀, w, c l₀) :: (starPeelAux dirs k c').2).length =
        ∑ l : Fin r, (c l - (starPeelAux dirs k c').1 l).toNat := by
      rw [List.length_cons, hlen, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀),
        ← Finset.add_sum_erase Finset.univ
          (fun l ↦ (c l - (starPeelAux dirs k c').1 l).toNat) (Finset.mem_univ l₀)]
      have hterm₀ : (c' l₀ - (starPeelAux dirs k c').1 l₀).toNat + 1 =
          (c l₀ - (starPeelAux dirs k c').1 l₀).toNat := by
        have := (h1 l₀).1; simp only [c', Function.update_self] at this ⊢; omega
      have hsum_eq : ∑ l ∈ Finset.univ.erase l₀, (c' l - (starPeelAux dirs k c').1 l).toNat =
          ∑ l ∈ Finset.univ.erase l₀, (c l - (starPeelAux dirs k c').1 l).toNat :=
        Finset.sum_congr rfl fun l hl ↦ by simp [c', (Finset.mem_erase.mp hl).1]
      omega
    refine ⟨hcf_le, h2, hlen', ?_, ?_, ?_⟩
    · intro i hi; rcases i with _ | i'
      · simp only [List.getElem_cons_zero]
        refine ⟨hbox, hdot0,
          by have := (h1 l₀).1; simp only [c', Function.update_self] at this; omega,
          le_rfl, fun l' ↦ ?_, fun j hj hij ↦ ?_⟩
        · by_cases hl' : l' = l₀
          · subst hl'; have := (h1 l').1; simp only [c', Function.update_self] at this; omega
          · exact lt_of_le_of_lt (hcf_le l').1 (hdot_gt l' hl')
        · rcases j with _ | j'; · omega
          simp only [List.getElem_cons_succ]
          have hj' : j' < (starPeelAux dirs k c').2.length := Nat.succ_lt_succ_iff.mp hj
          obtain ⟨_, _, _, hcle, _, _⟩ := hstep j' hj'
          by_cases hl' : ((starPeelAux dirs k c').2[j']'hj').1 = l₀
          · rw [hl']; simp only [c', hl', Function.update_self] at hcle; rw [hdot0]; omega
          · have h_gt := hdot_gt ((starPeelAux dirs k c').2[j']'hj').1 hl'
            change ((starPeelAux dirs k c').2[j']'hj').2.2 ≤
              Function.update c l₀ (c l₀ - 1) ((starPeelAux dirs k c').2[j']'hj').1 at hcle
            rw [Function.update_of_ne hl'] at hcle
            dsimp only [c'] at hcle h_gt ⊢; omega
      · obtain ⟨hb, hd, hc1, hc2, hg, hj⟩ := hstep i' (Nat.succ_lt_succ_iff.mp hi)
        simp only [List.getElem_cons_succ]
        refine ⟨hb, hd, hc1, hc2.trans (hc'_le _), hg, fun j hj_lt hij ↦ ?_⟩
        rcases j with _ | j'; · omega
        exact hj j' (Nat.succ_lt_succ_iff.mp hj_lt) (Nat.succ_lt_succ_iff.mp hij)
    · intro i j hi hj hij heq
      rcases j with _ | j'; · omega
      rcases i with _ | i'
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
        obtain ⟨_, _, _, hcle, _, _⟩ := hstep j' (Nat.succ_lt_succ_iff.mp hj)
        rw [← heq] at hcle; simp only [c', Function.update_self] at hcle; omega
      · exact hdec i' j' (Nat.succ_lt_succ_iff.mp hi) (Nat.succ_lt_succ_iff.mp hj)
          (Nat.succ_lt_succ_iff.mp hij) heq
    · intro l cv hcv1 hcv2
      by_cases hhit : l = l₀ ∧ cv = c l₀
      · exact ⟨0, Nat.zero_lt_succ _, hhit.1.symm, hhit.2.symm⟩
      · have hcv2' : cv ≤ c' l := by
          by_cases hl : l = l₀
          · subst hl; simp only [c', Function.update_self]; simp at hhit; omega
          · simp [c', hl, hcv2]
        obtain ⟨i', hi', hi1, hi2⟩ := hcov l cv hcv1 hcv2'
        exact ⟨i' + 1, Nat.succ_lt_succ hi', hi1, hi2⟩
termination_by starPeelMeasure dirs k c

private lemma starPeel_spec {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ)
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    (hneg : ∀ l, dirs l 0 < 0 ∨ dirs l 1 < 0) :
    let cf := starPeelFinalC dirs k
    let steps := starPeelSteps dirs k
    (∀ l, cf l ≤ starCInit dirs l ∧ cf l < 0) ∧
    (∀ l, IsDynamicEdge dirs k cf l → ¬ HasInnerIntPoint (edgeSeg dirs k cf l)) ∧
    steps.length = ∑ l : Fin r, (starCInit dirs l - cf l).toNat ∧
    (∀ (i : ℕ) (hi : i < steps.length),
      (steps[i]'hi).2.1 ∈ monomialBoxDecls 2 k ∧
      starDot2 (dirs (steps[i]'hi).1) (steps[i]'hi).2.1 = (steps[i]'hi).2.2 ∧
      cf (steps[i]'hi).1 < (steps[i]'hi).2.2 ∧
      (steps[i]'hi).2.2 ≤ starCInit dirs (steps[i]'hi).1 ∧
      (∀ l', cf l' < starDot2 (dirs l') (steps[i]'hi).2.1) ∧
      (∀ (j : ℕ) (hj : j < steps.length), i < j →
        (steps[j]'hj).2.2 < starDot2 (dirs (steps[j]'hj).1) (steps[i]'hi).2.1)) ∧
    (∀ (i j : ℕ) (hi : i < steps.length) (hj : j < steps.length), i < j →
      (steps[i]'hi).1 = (steps[j]'hj).1 → (steps[j]'hj).2.2 < (steps[i]'hi).2.2) ∧
    (∀ l cv, cf l < cv → cv ≤ starCInit dirs l →
      ∃ (i : ℕ) (hi : i < steps.length), (steps[i]'hi).1 = l ∧ (steps[i]'hi).2.2 = cv) := by
  have hc_init_neg : ∀ l, starCInit dirs l < 0 := fun l ↦ by
    have h1 : (0 : ℤ) < starConst dirs := by exact_mod_cast starConst_pos dirs
    have h2 : min (dirs l 0) (dirs l 1) < 0 := by rcases hneg l with h | h <;> omega
    exact mul_neg_of_pos_of_neg h1 h2
  exact starPeelAux_spec dirs k hinj hgcd (starCInit dirs) hc_init_neg

/-- Every recorded step `(l, w, cv)` in `starPeelSteps dirs k` satisfies `w ∈ [0, k]^2`,
`⟨dirs l, w⟩ = cv`, and `starPeelFinalC dirs k l < cv ≤ starCInit dirs l`. -/
theorem mem_starPeelSteps_spec {r : ℕ} {dirs : Fin r → Fin 2 → ℤ}
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    (hneg : ∀ l, dirs l 0 < 0 ∨ dirs l 1 < 0) (k : ℕ)
    {step : Fin r × (Fin 2 → ℕ) × ℤ} (hstep_mem : step ∈ starPeelSteps dirs k) :
    step.2.1 ∈ monomialBoxDecls 2 k ∧
    starDot2 (dirs step.1) step.2.1 = step.2.2 ∧
    starPeelFinalC dirs k step.1 < step.2.2 ∧
    step.2.2 ≤ starCInit dirs step.1 := by
  obtain ⟨_, _, _, hstep, _, _⟩ := starPeel_spec dirs k hinj hgcd hneg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hstep_mem
  obtain ⟨h1, h2, h3, h4, _, _⟩ := hstep i hi
  exact ⟨h1, h2, h3, h4⟩

/-- Halting threshold bounds on `starPeelFinalC dirs k` for `k ≥ starConst dirs`. -/
theorem starPeel_halting_bounds {r : ℕ} {dirs : Fin r → Fin 2 → ℤ}
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    (hneg : ∀ l, dirs l 0 < 0 ∨ dirs l 1 < 0) {k : ℕ} (hk : starConst dirs ≤ k) :
    let cf := starPeelFinalC dirs k
    (∀ l, cf l ≤ starCInit dirs l) ∧
    (∀ l, 0 ≤ dirs l 0 → dirs l 1 < 0 →
      cf l ≤ dirs l 0 * (starConst dirs : ℤ) + dirs l 1 * (k : ℤ)) ∧
    (∀ l, dirs l 0 < 0 → dirs l 1 < 0 →
      cf l ≤ (dirs l 0 + dirs l 1) * ((k : ℤ) - (starConst dirs : ℤ))) ∧
    (∀ l, dirs l 0 < 0 → 0 ≤ dirs l 1 →
      cf l ≤ dirs l 0 * (k : ℤ) + dirs l 1 * (starConst dirs : ℤ)) := by
  obtain ⟨hcf_le, hno, _⟩ := starPeel_spec dirs k hinj hgcd hneg
  have hpC0 : ![(starConst dirs : ℝ), 0] ∈ starPolyhedron dirs k (starPeelFinalC dirs k) := by
    refine starPolyhedron_mono (fun l ↦ (hcf_le l).1) ?_
    refine mem_starPolyhedron.mpr ⟨by simp, by simp [hk],
      by simp, by simp [Nat.cast_nonneg k], fun l ↦ ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, starCInit]
    have hle : (starConst dirs : ℤ) * min (dirs l 0) (dirs l 1) ≤ (starConst dirs : ℤ) * dirs l 0 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    exact_mod_cast hle.trans_eq (mul_comm _ _)
  rcases starPolyhedron_cases hgcd hneg hk (fun l ↦ (hcf_le l).2) hno with hcase1 | hcase2
  · exfalso; have := (hcase1 _ hpC0).1; simp at this
  · obtain ⟨xTL, xTR, _, yRB, _, _, hxTLC, hxTRL, _, _, _, _, hyRBC, _, _,
      hpTL, hpTR, hpRB, _, _, _⟩ := hcase2
    have hCpos : (0 : ℝ) < (starConst dirs : ℝ) := by exact_mod_cast starConst_pos dirs
    refine ⟨fun l ↦ (hcf_le l).1, fun l hu _ ↦ ?_, fun l hu hv ↦ ?_, fun l _ hv ↦ ?_⟩
    · have hc := (mem_starPolyhedron.mp hpTL).2.2.2.2 l
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      exact_mod_cast (by nlinarith [show (0 : ℝ) ≤ dirs l 0 by exact_mod_cast hu] :
        (starPeelFinalC dirs k l : ℝ) ≤
          (dirs l 0 : ℝ) * (starConst dirs : ℝ) + (dirs l 1 : ℝ) * (k : ℝ))
    · have hc := (mem_starPolyhedron.mp hpTR).2.2.2.2 l
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      exact_mod_cast (by nlinarith [show (dirs l 0 : ℝ) < 0 by exact_mod_cast hu,
          show (dirs l 1 : ℝ) < 0 by exact_mod_cast hv] :
        (starPeelFinalC dirs k l : ℝ) ≤
          ((dirs l 0 : ℝ) + (dirs l 1 : ℝ)) * ((k : ℝ) - (starConst dirs : ℝ)))
    · have hc := (mem_starPolyhedron.mp hpRB).2.2.2.2 l
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      exact_mod_cast (by nlinarith [show (0 : ℝ) ≤ dirs l 1 by exact_mod_cast hv] :
        (starPeelFinalC dirs k l : ℝ) ≤
          (dirs l 0 : ℝ) * (k : ℝ) + (dirs l 1 : ℝ) * (starConst dirs : ℝ))

/-- Lower bound `|W| ≥ k * B_neg - D` on `(starPeelPoints dirs k).card` for a peeling constant `D`
independent of `k`. -/
theorem card_starPeelPoints_ge {r : ℕ} (dirs : Fin r → Fin 2 → ℤ)
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    (hneg : ∀ l, dirs l 0 < 0 ∨ dirs l 1 < 0) :
    ∃ D : ℕ, ∀ k, starConst dirs ≤ k →
      k * ((∑ l with dirs l 0 < 0, (dirs l 0).natAbs) +
          (∑ l with dirs l 1 < 0, (dirs l 1).natAbs)) ≤
        (starPeelPoints dirs k).card + D := by
  let D := (starConst dirs) * ∑ l : Fin r, 2 * ((dirs l 0).natAbs + (dirs l 1).natAbs)
  refine ⟨D, fun k hk ↦ ?_⟩
  obtain ⟨hcf_le, _, hlen, hstep, _⟩ := starPeel_spec dirs k hinj hgcd hneg
  have hnodup : ((starPeelSteps dirs k).map (·.2.1)).Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj_lt hget
    rw [List.length_map] at hj_lt
    have hi_lt := hij.trans hj_lt
    change ((starPeelSteps dirs k).map (·.2.1))[i]? =
      ((starPeelSteps dirs k).map (·.2.1))[j]? at hget
    rw [List.getElem?_eq_getElem (by simpa using hi_lt),
      List.getElem?_eq_getElem (by simpa using hj_lt), List.getElem_map, List.getElem_map,
      Option.some.injEq] at hget
    have h1 := (hstep j hj_lt).2.1
    have h2 := (hstep i hi_lt).2.2.2.2.2 j hj_lt hij
    rw [hget] at h2; omega
  have hcard_eq : (starPeelPoints dirs k).card =
      ∑ l : Fin r, (starCInit dirs l - starPeelFinalC dirs k l).toNat := by
    rw [starPeelPoints, List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  obtain ⟨_, hbd1, hbd2, hbd3⟩ := starPeel_halting_bounds hinj hgcd hneg hk
  have hsum_neg : ∀ f : Fin r → ℤ, (∑ l with f l < 0, |f l|) =
      ∑ l : Fin r, if f l < 0 then -f l else 0 := fun f ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun l hl ↦ abs_of_neg (Finset.mem_filter.mp hl).2
  have hcard_z : ((starPeelPoints dirs k).card : ℤ) =
      ∑ l : Fin r, (starCInit dirs l - starPeelFinalC dirs k l) := by
    rw [hcard_eq]; push_cast
    exact Finset.sum_congr rfl fun l _ ↦ Int.toNat_of_nonneg (sub_nonneg.mpr (hcf_le l).1)
  rw [← Int.ofNat_le]; push_cast; rw [hcard_z, hsum_neg (fun l ↦ dirs l 0),
    hsum_neg (fun l ↦ dirs l 1)]
  have hterm : ∀ l : Fin r,
      (k : ℤ) * ((if dirs l 0 < 0 then -dirs l 0 else 0) +
          (if dirs l 1 < 0 then -dirs l 1 else 0)) ≤
        (starCInit dirs l - starPeelFinalC dirs k l) +
          (starConst dirs : ℤ) * (2 * ((dirs l 0).natAbs + (dirs l 1).natAbs)) := fun l ↦ by
    have ha0 : -(dirs l 0) ≤ ((dirs l 0).natAbs : ℤ) := by
      have := neg_le_abs (dirs l 0); exact_mod_cast this
    have ha1 : -(dirs l 1) ≤ ((dirs l 1).natAbs : ℤ) := by
      have := neg_le_abs (dirs l 1); exact_mod_cast this
    have habs0 : dirs l 0 ≤ ((dirs l 0).natAbs : ℤ) := by
      have := le_abs_self (dirs l 0); exact_mod_cast this
    have habs1 : dirs l 1 ≤ ((dirs l 1).natAbs : ℤ) := by
      have := le_abs_self (dirs l 1); exact_mod_cast this
    have hc_ge : -(starConst dirs : ℤ) * ((dirs l 0).natAbs + (dirs l 1).natAbs) ≤
        starCInit dirs l := by
      dsimp only [starCInit]
      have hmin : -((dirs l 0).natAbs + (dirs l 1).natAbs : ℤ) ≤ min (dirs l 0) (dirs l 1) := by
        rcases le_total (dirs l 0) (dirs l 1) with hle | hle
        · rw [min_eq_left hle]; omega
        · rw [min_eq_right hle]; omega
      nlinarith [starConst_pos dirs]
    by_cases hu : dirs l 0 < 0 <;> by_cases hv : dirs l 1 < 0
    · have h := hbd2 l hu hv; simp only [hu, hv, ↓reduceIte]; nlinarith [starConst_pos dirs]
    · have h := hbd3 l hu (not_lt.mp hv); simp only [hu, hv, ↓reduceIte]
      nlinarith [starConst_pos dirs]
    · have h := hbd1 l (not_lt.mp hu) hv; simp only [hu, hv, ↓reduceIte]
      nlinarith [starConst_pos dirs]
    · exact False.elim ((hneg l).elim hu hv)
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hterm l
  simp_rw [mul_add] at hsum_le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hsum_le
  have hD : ((D : ℕ) : ℤ) =
      ∑ l : Fin r, ((starConst dirs : ℤ) * (2 * ((dirs l 0).natAbs : ℤ)) +
        (starConst dirs : ℤ) * (2 * ((dirs l 1).natAbs : ℤ))) := by
    dsimp only [D]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [mul_add]
  linarith

/-! ### Tropical independence (Lemma 4.5), Theorem 4.2, and non-additivity -/

/-- Every lattice point produced by greedy peeling lies in `monomialBoxDecls 2 k`. -/
theorem starPeelPoints_subset_monomialBoxDecls {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ)
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    (hneg : ∀ l, dirs l 0 < 0 ∨ dirs l 1 < 0) :
    starPeelPoints dirs k ⊆ monomialBoxDecls 2 k := by
  obtain ⟨_, _, _, hstep, _⟩ := starPeel_spec dirs k hinj hgcd hneg
  intro α hα
  rw [mem_starPeelPoints, List.mem_map] at hα
  obtain ⟨s, hs, rfl⟩ := hα
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  exact (hstep i hi).1

/-- The peeled lattice points `starPeelPoints dirs k` are tropically independent on
`starPrevariety 0 dirs`. -/
theorem starPeelPoints_indep {r : ℕ} (dirs : Fin r → Fin 2 → ℤ)
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    (hneg : ∀ l, dirs l 0 < 0 ∨ dirs l 1 < 0) (k : ℕ) :
    TropMonomialsIndepOn (starPrevariety 0 dirs) (starPeelPoints dirs k) := by
  classical
  obtain ⟨hcf_le, _, _, hstep, hdec, hcov⟩ := starPeel_spec dirs k hinj hgcd hneg
  let steps := starPeelSteps dirs k
  let cf := starPeelFinalC dirs k
  have hex_idx : ∀ α : starPeelPoints dirs k,
      ∃ (i : ℕ) (hi : i < steps.length), (steps[i]'hi).2.1 = α.1 := fun α ↦ by
    have hmem := mem_starPeelPoints.mp α.2
    rw [List.mem_map] at hmem
    obtain ⟨s, hs, hseq⟩ := hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    exact ⟨i, hi, hseq⟩
  let idxOf : starPeelPoints dirs k → ℕ := fun α ↦ Classical.choose (hex_idx α)
  have hidx_lt : ∀ α, idxOf α < steps.length :=
    fun α ↦ (Classical.choose_spec (hex_idx α)).1
  have hidx_eq : ∀ α, (steps[idxOf α]'(hidx_lt α)).2.1 = α.1 :=
    fun α ↦ (Classical.choose_spec (hex_idx α)).2
  have hsteps_inj : ∀ {i j : ℕ} (hi : i < steps.length) (hj : j < steps.length),
      (steps[i]'hi).2.1 = (steps[j]'hj).2.1 → i = j := by
    intro i j hi hj hweq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have h1 := (hstep j hj).2.1
      have h2 := (hstep i hi).2.2.2.2.2 j hj hij
      dsimp only [steps] at hweq; rw [← hweq] at h1; omega
    · have h1 := (hstep i hi).2.1
      have h2 := (hstep j hj).2.2.2.2.2 i hi hji
      dsimp only [steps] at hweq; rw [hweq] at h1; omega
  let b : starPeelPoints dirs k → ℝ := fun α ↦ (2 : ℝ) ^ (idxOf α)
  have hpt : ∀ α₀ : starPeelPoints dirs k, ∃ v₀ ∈ starPrevariety 0 dirs,
      ∀ α : starPeelPoints dirs k, α ≠ α₀ →
        ((b α₀ : WithTop ℝ) + tropEval v₀ (tropMonomial α₀.1)) <
          ((b α : WithTop ℝ) + tropEval v₀ (tropMonomial α.1)) := by
    intro α₀
    let i₀ := idxOf α₀
    have hi₀ := hidx_lt α₀
    let l := (steps[i₀]'hi₀).1
    let cv₀ := (steps[i₀]'hi₀).2.2
    have hsp₀ := hstep i₀ hi₀
    have hdot₀ : starDot2 (dirs l) α₀.1 = cv₀ := by
      have h := hsp₀.2.1; rwa [hidx_eq α₀] at h
    have hcv₀_gt : cf l < cv₀ := hsp₀.2.2.1
    have hcv₀_le : cv₀ ≤ starCInit dirs l := hsp₀.2.2.2.1
    let cmin : ℤ := cf l + 1
    have hmin_le : ∀ α : starPeelPoints dirs k, cmin ≤ starDot2 (dirs l) α.1 := fun α ↦ by
      have hg := (hstep (idxOf α) (hidx_lt α)).2.2.2.2.1 l
      rw [hidx_eq α] at hg; dsimp only [cmin, cf]; omega
    let mOf : starPeelPoints dirs k → ℕ := fun α ↦ (starDot2 (dirs l) α.1 - cmin).toNat
    have hmOf_eq : ∀ α : starPeelPoints dirs k,
        (starDot2 (dirs l) α.1 : ℝ) = (cmin : ℝ) + (mOf α : ℝ) := fun α ↦ by
      have h1 : ((mOf α : ℕ) : ℤ) = starDot2 (dirs l) α.1 - cmin :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (hmin_le α))
      exact_mod_cast (by linarith : (starDot2 (dirs l) α.1 : ℤ) = cmin + (mOf α : ℕ))
    let t : ℕ := mOf α₀
    have ht_eq : (cmin : ℤ) + t = cv₀ := by
      dsimp only [t, mOf]
      have h1 : (((starDot2 (dirs l) α₀.1 - cmin).toNat : ℕ) : ℤ) =
          starDot2 (dirs l) α₀.1 - cmin := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin_le α₀))
      linarith [hdot₀]
    let N := (starPeelPoints dirs k).attach.sup mOf
    have hm_le_N : ∀ α : starPeelPoints dirs k, mOf α ≤ N := fun α ↦
      Finset.le_sup (f := mOf) (Finset.mem_attach _ α)
    have htN : t ≤ N := hm_le_N α₀
    let a : Fin (N + 1) → WithTop ℝ := fun m ↦
      (Finset.univ.filter fun α : starPeelPoints dirs k ↦ mOf α = m.1).inf
        fun α ↦ (b α : WithTop ℝ)
    have hlevel : ∀ (m : ℕ) (hm_le : m ≤ t), ∃ (i_m : ℕ) (hm : i_m < steps.length)
        (α_m : starPeelPoints dirs k),
        idxOf α_m = i_m ∧ (steps[i_m]'hm).1 = l ∧
        (steps[i_m]'hm).2.2 = cmin + m ∧ mOf α_m = m ∧
        a ⟨m, Nat.lt_succ_of_le (hm_le.trans htN)⟩ = (b α_m : WithTop ℝ) ∧
        (∀ α : starPeelPoints dirs k, mOf α = m → i_m ≤ idxOf α) := by
      intro m hm_le
      have hcov1 : cf l < cmin + (m : ℤ) := by dsimp only [cmin]; omega
      have hcov2 : cmin + (m : ℤ) ≤ starCInit dirs l := by linarith [ht_eq, hcv₀_le]
      obtain ⟨i_m, hi_m, hml, hmcv⟩ := hcov l (cmin + m) hcov1 hcov2
      have hmem_pt : (steps[i_m]'hi_m).2.1 ∈ starPeelPoints dirs k :=
        mem_starPeelPoints.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hi_m, rfl⟩)
      let α_m : starPeelPoints dirs k := ⟨_, hmem_pt⟩
      have hidx_m : idxOf α_m = i_m := hsteps_inj (hidx_lt α_m) hi_m (hidx_eq α_m)
      have hmOf_m : mOf α_m = m := by
        have hdot_m := (hstep i_m hi_m).2.1
        change starDot2 (dirs (steps[i_m]'hi_m).1) α_m.1 = (steps[i_m]'hi_m).2.2 at hdot_m
        rw [hml, hmcv] at hdot_m; dsimp only [mOf]; omega
      have hmin_idx : ∀ α : starPeelPoints dirs k, mOf α = m → i_m ≤ idxOf α := fun α hαm ↦ by
        by_contra hlt; push Not at hlt
        have hlt_dot := (hstep (idxOf α) (hidx_lt α)).2.2.2.2.2 i_m hi_m hlt
        rw [hml, hmcv, hidx_eq α] at hlt_dot
        have hdot_α : starDot2 (dirs l) α.1 = cmin + m := by
          dsimp only [mOf] at hαm
          have := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin_le α)); omega
        dsimp only [cmin] at *; omega
      have ha_eq : a ⟨m, Nat.lt_succ_of_le (hm_le.trans htN)⟩ = (b α_m : WithTop ℝ) := by
        refine le_antisymm (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmOf_m⟩))
          (Finset.le_inf fun α hα ↦ ?_)
        rw [WithTop.coe_le_coe]
        have hle_i := hmin_idx α (Finset.mem_filter.mp hα).2
        rw [← hidx_m] at hle_i
        exact pow_le_pow_right₀ (by norm_num) hle_i
      exact ⟨i_m, hi_m, α_m, hidx_m, hml, hmcv, hmOf_m, ha_eq, hmin_idx⟩
    have hpos : ∀ j : Fin (N + 1), t + 1 ≤ j.1 → 0 < a j := fun j _ ↦ by
      dsimp only [a]
      rcases (Finset.univ.filter fun α : starPeelPoints dirs k ↦ mOf α = j.1).eq_empty_or_nonempty
        with he | hne
      · rw [he, Finset.inf_empty]; exact WithTop.coe_lt_top 0
      · rw [← Finset.inf'_eq_inf hne]
        exact (Finset.lt_inf'_iff hne).mpr fun α _ ↦
          WithTop.coe_pos.mpr (by dsimp only [b]; positivity)
    have hfin : ∀ i : Fin (N + 1), i.1 ≤ t → ∃ r : ℝ, 0 < r ∧ a i = (r : WithTop ℝ) := by
      intro i hit
      obtain ⟨_, _, α_m, _, _, _, _, ha_eq, _⟩ := hlevel i.1 hit
      exact ⟨b α_m, by dsimp only [b]; positivity, by convert ha_eq⟩
    have hhalv : ∀ (i : ℕ) (_hi1 : 1 ≤ i) (_hit : i ≤ t),
        a ⟨i, by omega⟩ + a ⟨i, by omega⟩ ≤ a ⟨i - 1, by omega⟩ := fun i hi1 hit ↦ by
      obtain ⟨i₁, hi₁, α₁, hidx₁, hl₁, hcv₁, _, ha₁, _⟩ := hlevel i hit
      obtain ⟨i₂, hi₂, α₂, hidx₂, hl₂, hcv₂, _, ha₂, _⟩ := hlevel (i - 1) (by omega)
      have hlt_idx : i₁ < i₂ := by
        by_contra hge; push Not at hge
        dsimp only [steps] at hcv₁ hcv₂
        rcases eq_or_lt_of_le hge with rfl | hgt
        · omega
        · have := hdec i₂ i₁ hi₂ hi₁ hgt (hl₂.trans hl₁.symm); omega
      rw [ha₁, ha₂, ← WithTop.coe_add, WithTop.coe_le_coe]
      dsimp only [b]; rw [hidx₁, hidx₂, ← two_mul, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hlt_idx
    obtain ⟨z, hz_nn, hstrict⟩ := concave_tail_halving_strict_min htN a hpos hfin hhalv
      ⟨t, by omega⟩ le_rfl
    refine ⟨fun j ↦ z * (dirs l j : ℝ), Set.mem_iUnion.mpr ⟨l, z, hz_nn, funext fun j ↦ by
        fin_cases j <;> simp⟩, fun α hαne ↦ ?_⟩
    have hv_dot : ∀ β : starPeelPoints dirs k,
        tropEval (fun j ↦ z * (dirs l j : ℝ)) (tropMonomial β.1) =
          (((cmin : ℝ) + (mOf β : ℝ)) * z : WithTop ℝ) := fun β ↦ by
      have hsum : ∑ j : Fin 2, (β.1 j : ℝ) * (z * (dirs l j : ℝ)) =
          (starDot2 (dirs l) β.1 : ℝ) * z := by
        simp only [starDot2, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring
      rw [tropEval_tropMonomial, hsum, hmOf_eq β]; rfl
    rw [hv_dot α₀, hv_dot α]
    obtain ⟨i_t, hi_t, α_t, hidx_t, hl_t, hcv_t, _, ha_t, hmin_t⟩ := hlevel t le_rfl
    have hi_t_eq : i_t = i₀ := by
      have hl_eq : (steps[i_t]'hi_t).1 = (steps[i₀]'hi₀).1 := hl_t
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hdec i_t i₀ hi_t hi₀ hlt hl_eq
        dsimp only [steps] at hcv_t; dsimp only [cv₀, steps] at ht_eq; omega
      · have := hdec i₀ i_t hi₀ hi_t hgt hl_eq.symm
        dsimp only [steps] at hcv_t; dsimp only [cv₀, steps] at ht_eq; omega
    have hb_t : a ⟨t, by omega⟩ = (b α₀ : WithTop ℝ) := by
      rw [ha_t]; congr 1; simp only [b, hidx_t, hi_t_eq]; rfl
    by_cases hmt : mOf α = t
    · have hlt_idx : i₀ < idxOf α := by
        have hle := hi_t_eq ▸ hmin_t α hmt
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso; dsimp only [i₀] at heq
          have hpt_eq : steps[idxOf α₀]? = steps[idxOf α]? :=
            congrArg (fun idx ↦ steps[idx]?) heq
          rw [List.getElem?_eq_getElem (hidx_lt α₀), List.getElem?_eq_getElem (hidx_lt α),
            Option.some.injEq] at hpt_eq
          have h21 := congrArg (·.2.1) hpt_eq
          rw [hidx_eq α₀, hidx_eq α] at h21
          exact hαne (Subtype.ext h21.symm)
        · exact hlt
      have hb_lt : b α₀ < b α := by
        dsimp only [b]; exact pow_lt_pow_right₀ (by norm_num) hlt_idx
      rw [hmt]
      simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_lt_coe]
      linarith
    · have hne_fin : (⟨mOf α, Nat.lt_succ_of_le (hm_le_N α)⟩ : Fin (N + 1)) ≠ ⟨t, by omega⟩ :=
        fun h ↦ hmt (congrArg Fin.val h)
      have hst : ((t : ℝ) * z : WithTop ℝ) + a ⟨t, by omega⟩ <
          ((mOf α : ℝ) * z : WithTop ℝ) + a ⟨mOf α, Nat.lt_succ_of_le (hm_le_N α)⟩ :=
        hstrict ⟨mOf α, Nat.lt_succ_of_le (hm_le_N α)⟩ hne_fin
      have ha_le_b : a ⟨mOf α, Nat.lt_succ_of_le (hm_le_N α)⟩ ≤ (b α : WithTop ℝ) := by
        dsimp only [a]; exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ α, rfl⟩)
      have ha_le : ((mOf α : ℝ) * z : WithTop ℝ) + a ⟨mOf α, Nat.lt_succ_of_le (hm_le_N α)⟩ ≤
          ((mOf α : ℝ) * z : WithTop ℝ) + (b α : WithTop ℝ) :=
        add_le_add_right ha_le_b ((mOf α : ℝ) * z : WithTop ℝ)
      have hlt_a := hst.trans_le ha_le
      rw [hb_t] at hlt_a
      simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt_a ⊢
      dsimp only [t] at hlt_a
      linarith
  choose v hv_mem hv_strict using hpt
  exact ⟨b, v, hv_mem, fun α ↦ tropEval_tropMonomial_ne_top _ _, fun α₀ α hne ↦
    hv_strict α₀ α hne⟩

/-- The box tropical degree of a 2D star `starPrevariety a dirs` exists and equals
`starBound dirs`. -/
theorem star_tropDegreeBox {m : ℕ} (a : Fin 2 → ℝ) (dirs : Fin m → Fin 2 → ℤ)
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1) :
    Filter.Tendsto (fun k : ℕ ↦ (tropHilbertBox (starPrevariety a dirs) k : ℝ) / k)
      Filter.atTop (𝓝 (starBound dirs : ℝ)) := by
  classical
  have hup := tropHilbertBox_starPrevariety_le a dirs
  let flip : Fin 2 → Bool := fun j ↦
    decide (∑ l with dirs l j < 0, (dirs l j).natAbs <
      ∑ l with 0 < dirs l j, (dirs l j).natAbs)
  let dirs' : Fin m → Fin 2 → ℤ := fun l j ↦ if flip j then -dirs l j else dirs l j
  have hinj' : Function.Injective dirs' := fun l₁ l₂ heq ↦ hinj <| funext fun j ↦ by
    have h := congrFun heq j; dsimp only [dirs'] at h
    cases hf : flip j <;> simp only [hf, ↓reduceIte, Bool.false_eq_true] at h <;> linarith
  have hgcd' : ∀ l, Int.gcd (dirs' l 0) (dirs' l 1) = 1 := fun l ↦ by
    have h0 : (dirs' l 0).natAbs = (dirs l 0).natAbs := by
      dsimp only [dirs']; cases flip 0 <;> simp
    have h1 : (dirs' l 1).natAbs = (dirs l 1).natAbs := by
      dsimp only [dirs']; cases flip 1 <;> simp
    simpa [Int.gcd, h0, h1] using hgcd l
  have hmax_j : ∀ j : Fin 2,
      max (∑ l with 0 < dirs' l j, (dirs' l j).natAbs)
          (∑ l with dirs' l j < 0, (dirs' l j).natAbs) =
        ∑ l with dirs' l j < 0, (dirs' l j).natAbs ∧
      ∑ l with dirs' l j < 0, (dirs' l j).natAbs =
        max (∑ l with 0 < dirs l j, (dirs l j).natAbs)
            (∑ l with dirs l j < 0, (dirs l j).natAbs) := fun j ↦ by
    dsimp only [dirs']
    by_cases hfl : flip j = true
    · have hlt : (∑ l with dirs l j < 0, (dirs l j).natAbs) <
          (∑ l with 0 < dirs l j, (dirs l j).natAbs) := by simpa [flip] using hfl
      have hs1 : (∑ l with 0 < -dirs l j, (-dirs l j).natAbs) =
          ∑ l with dirs l j < 0, (dirs l j).natAbs :=
        Finset.sum_congr (by ext l; simp) fun l _ ↦ by simp
      have hs2 : (∑ l with -dirs l j < 0, (-dirs l j).natAbs) =
          ∑ l with 0 < dirs l j, (dirs l j).natAbs :=
        Finset.sum_congr (by ext l; simp) fun l _ ↦ by simp
      simp only [hfl, ↓reduceIte, hs1, hs2]
      exact ⟨max_eq_right hlt.le, (max_eq_left hlt.le).symm⟩
    · have hle : (∑ l with 0 < dirs l j, (dirs l j).natAbs) ≤
          (∑ l with dirs l j < 0, (dirs l j).natAbs) := by simpa [flip] using hfl
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨max_eq_right hle, (max_eq_right hle).symm⟩
  have hB_eq : (∑ l with dirs' l 0 < 0, (dirs' l 0).natAbs) +
      (∑ l with dirs' l 1 < 0, (dirs' l 1).natAbs) = starBound dirs := by
    rw [(hmax_j 0).2, (hmax_j 1).2, starBound_def, Fin.sum_univ_two]
  let Sneg : Finset (Fin m) := Finset.univ.filter fun l ↦ dirs' l 0 < 0 ∨ dirs' l 1 < 0
  let r := Fintype.card Sneg
  let e : Fin r ≃ Sneg := (Fintype.equivFin Sneg).symm
  let dirs'' : Fin r → Fin 2 → ℤ := fun l ↦ dirs' (e l).1
  have hinj'' : Function.Injective dirs'' :=
    fun l₁ l₂ h ↦ e.injective (Subtype.ext (hinj' h))
  have hgcd'' : ∀ l, Int.gcd (dirs'' l 0) (dirs'' l 1) = 1 := fun l ↦ hgcd' (e l).1
  have hneg'' : ∀ l, dirs'' l 0 < 0 ∨ dirs'' l 1 < 0 :=
    fun l ↦ (Finset.mem_filter.mp (e l).2).2
  have hB_sub : (∑ l with dirs'' l 0 < 0, (dirs'' l 0).natAbs) +
      (∑ l with dirs'' l 1 < 0, (dirs'' l 1).natAbs) = starBound dirs := by
    have hpart : ∀ j : Fin 2, (∑ l with dirs'' l j < 0, (dirs'' l j).natAbs) =
        ∑ l with dirs' l j < 0, (dirs' l j).natAbs := fun j ↦ by
      have hS : (∑ l with dirs' l j < 0, (dirs' l j).natAbs) =
          ∑ l ∈ Sneg, if dirs' l j < 0 then (dirs' l j).natAbs else 0 := by
        rw [Finset.sum_filter]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hlS ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlS ⊢
          split_ifs with h
          · exact False.elim (hlS (by fin_cases j <;> [exact Or.inl h; exact Or.inr h]))
          · rfl).symm
      rw [hS, ← Finset.sum_coe_sort Sneg, Finset.sum_filter]
      exact Fintype.sum_equiv e
        (fun l : Fin r ↦ if dirs'' l j < 0 then (dirs'' l j).natAbs else 0)
        (fun l : Sneg ↦ if dirs' l.1 j < 0 then (dirs' l.1 j).natAbs else 0)
        (fun _ ↦ rfl)
    rw [hpart 0, hpart 1, hB_eq]
  have hpre_sub : starPrevariety 0 dirs'' ⊆ starPrevariety 0 dirs' := by
    intro x hx; rcases Set.mem_iUnion.mp hx with ⟨l, hl⟩
    exact Set.mem_iUnion.mpr ⟨(e l).1, hl⟩
  obtain ⟨D, hD⟩ := card_starPeelPoints_ge dirs'' hinj'' hgcd'' hneg''
  have hlow : ∀ k, starConst dirs'' ≤ k →
      k * starBound dirs ≤ tropHilbertBox (starPrevariety a dirs) k + D := by
    intro k hk
    have h1 := hD k hk; rw [hB_sub] at h1
    have h2 : (starPeelPoints dirs'' k).card ≤ tropHilbertBox (starPrevariety 0 dirs'') k :=
      card_le_tropHilbertBox (starPeelPoints_subset_monomialBoxDecls dirs'' k hinj'' hgcd'' hneg'')
        (starPeelPoints_indep dirs'' hinj'' hgcd'' hneg'' k)
    have h3 : tropHilbertBox (starPrevariety 0 dirs'') k ≤
        tropHilbertBox (starPrevariety a dirs) k := by
      have hle := tropHilbertBox_mono_left hpre_sub k
      change tropHilbertBox (starPrevariety 0 dirs'') k ≤
        tropHilbertBox (starPrevariety 0 (fun l j ↦ if flip j then -dirs l j else dirs l j))
          k at hle
      rwa [← coordReflect_image_starPrevariety flip dirs, tropHilbertBox_coordReflect,
        ← tropHilbertBox_translate (starPrevariety 0 dirs) a k,
        ← starPrevariety_eq_translate] at hle
    omega
  have hlo_t : Filter.Tendsto (fun k : ℕ ↦ (starBound dirs : ℝ) - (D : ℝ) / k)
      Filter.atTop (𝓝 (starBound dirs : ℝ)) := by
    have hdiv := tendsto_const_nhds (x := (D : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (starBound dirs : ℝ))).sub hdiv
  have hhi_t : Filter.Tendsto (fun k : ℕ ↦ (starBound dirs : ℝ) + (1 : ℝ) / k)
      Filter.atTop (𝓝 (starBound dirs : ℝ)) := by
    have hdiv := tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (starBound dirs : ℝ))).add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (starConst dirs''))] with k hk
    have hk1 : (0 : ℝ) < k :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hk))
    have hk_low : ((k * starBound dirs : ℕ) : ℝ) ≤
        (tropHilbertBox (starPrevariety a dirs) k : ℝ) + D := by
      exact_mod_cast hlow k ((le_max_right _ _).trans hk)
    rw [Nat.cast_mul] at hk_low
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk1]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk1 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk_up : (tropHilbertBox (starPrevariety a dirs) k : ℝ) ≤
        (k : ℝ) * (starBound dirs : ℝ) + 1 := by exact_mod_cast hup k
    rw [div_le_iff₀ hk1, add_mul, div_mul_cancel₀ _ hk1.ne']
    linarith

/-- For a 2D star `V = starPrevariety a dirs`, `V` has box tropical degree `starBound dirs` and
`tropDegreeBoxReal V = starBound dirs`. -/
theorem tropDegreeBoxReal_starPrevariety {m : ℕ} (a : Fin 2 → ℝ) (dirs : Fin m → Fin 2 → ℤ)
    (hinj : Function.Injective dirs) (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1) :
    HasTropDegreeBox (starPrevariety a dirs) (starBound dirs : ℝ) ∧
      tropDegreeBoxReal (starPrevariety a dirs) = (starBound dirs : ℝ) := by
  have h : HasTropDegreeBox (starPrevariety a dirs) (starBound dirs : ℝ) := by
    rw [hasTropDegreeBox_def]
    exact star_tropDegreeBox a dirs hinj hgcd
  exact ⟨h, tropDegreeBoxReal_eq_of_tendsto h⟩

/-- Two 1D stars meeting only at the origin can satisfy
`starBound (V₁ ∪ V₂) < starBound V₁ + starBound V₂`. -/
theorem starBound_not_additive :
    ∃ (dirs₁ : Fin 2 → Fin 2 → ℤ) (dirs₂ : Fin 2 → Fin 2 → ℤ) (dirs₁₂ : Fin 4 → Fin 2 → ℤ),
      Function.Injective dirs₁ ∧ Function.Injective dirs₂ ∧ Function.Injective dirs₁₂ ∧
      (∀ l, Int.gcd (dirs₁ l 0) (dirs₁ l 1) = 1) ∧
      (∀ l, Int.gcd (dirs₂ l 0) (dirs₂ l 1) = 1) ∧
      (∀ l, Int.gcd (dirs₁₂ l 0) (dirs₁₂ l 1) = 1) ∧
      starPrevariety 0 dirs₁ ∪ starPrevariety 0 dirs₂ = starPrevariety 0 dirs₁₂ ∧
      starPrevariety 0 dirs₁ ∩ starPrevariety 0 dirs₂ = {0} ∧
      starBound dirs₁₂ < starBound dirs₁ + starBound dirs₂ := by
  let dirs₁ : Fin 2 → Fin 2 → ℤ := ![ ![1, 0], ![0, 1] ]
  let dirs₂ : Fin 2 → Fin 2 → ℤ := ![ ![-1, 0], ![0, -1] ]
  let dirs₁₂ : Fin 4 → Fin 2 → ℤ := ![ ![1, 0], ![0, 1], ![-1, 0], ![0, -1] ]
  refine ⟨dirs₁, dirs₂, dirs₁₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; fin_cases a <;> fin_cases b <;>
      first | rfl | exact False.elim (by simp [dirs₁] at h)
  · intro a b h; fin_cases a <;> fin_cases b <;>
      first | rfl | exact False.elim (by simp [dirs₂] at h)
  · intro a b h; fin_cases a <;> fin_cases b <;>
      first | rfl | exact False.elim (by simp [dirs₁₂] at h)
  · intro l; fin_cases l <;> decide
  · intro l; fin_cases l <;> decide
  · intro l; fin_cases l <;> decide
  · ext x; simp only [Set.mem_union, mem_starPrevariety, mem_starRay]
    constructor
    · rintro (⟨l, t, ht, rfl⟩ | ⟨l, t, ht, rfl⟩)
      · fin_cases l <;> [exact ⟨0, t, ht, rfl⟩; exact ⟨1, t, ht, rfl⟩]
      · fin_cases l <;> [exact ⟨2, t, ht, rfl⟩; exact ⟨3, t, ht, rfl⟩]
    · rintro ⟨l, t, ht, rfl⟩
      fin_cases l <;> [exact Or.inl ⟨0, t, ht, rfl⟩; exact Or.inl ⟨1, t, ht, rfl⟩;
        exact Or.inr ⟨0, t, ht, rfl⟩; exact Or.inr ⟨1, t, ht, rfl⟩]
  · ext x; simp only [Set.mem_inter_iff, mem_starPrevariety, mem_starRay, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨l₁, t₁, ht₁, hx₁⟩, ⟨l₂, t₂, ht₂, hx₂⟩⟩
      have h0 := congrFun (hx₁.symm.trans hx₂) 0
      have h1 := congrFun (hx₁.symm.trans hx₂) 1
      fin_cases l₁ <;> fin_cases l₂ <;> simp [dirs₁, dirs₂] at h0 h1 <;>
        (have ht10 : t₁ = 0 := by linarith
         rw [hx₁]; ext j; fin_cases j <;> simp [ht10])
    · rintro rfl; exact ⟨⟨0, 0, le_rfl, by ext j; simp⟩, ⟨0, 0, le_rfl, by ext j; simp⟩⟩
  · rw [starBound_def, starBound_def, starBound_def]
    dsimp only [dirs₁, dirs₂, dirs₁₂]; decide

/-- There exist two 1D stars `V₁, V₂ ⊆ ℝ²` meeting only at `{0}` whose box tropical degrees
satisfy `tropDegreeBoxReal (V₁ ∪ V₂) < tropDegreeBoxReal V₁ + tropDegreeBoxReal V₂`. -/
theorem star_tropDegreeBox_not_additive :
    ∃ (V₁ V₂ : Set (Fin 2 → ℝ)) (d₁ d₂ d₁₂ : ℝ),
      V₁ ∩ V₂ = {0} ∧
      HasTropDegreeBox V₁ d₁ ∧ HasTropDegreeBox V₂ d₂ ∧ HasTropDegreeBox (V₁ ∪ V₂) d₁₂ ∧
      tropDegreeBoxReal (V₁ ∪ V₂) < tropDegreeBoxReal V₁ + tropDegreeBoxReal V₂ ∧
      d₁₂ < d₁ + d₂ := by
  obtain ⟨dirs₁, dirs₂, dirs₁₂, hi1, hi2, hi12, hg1, hg2, hg12, hunion, hinter, hlt⟩ :=
    starBound_not_additive
  obtain ⟨hd1, heq1⟩ := tropDegreeBoxReal_starPrevariety 0 dirs₁ hi1 hg1
  obtain ⟨hd2, heq2⟩ := tropDegreeBoxReal_starPrevariety 0 dirs₂ hi2 hg2
  obtain ⟨hd12, heq12⟩ := tropDegreeBoxReal_starPrevariety 0 dirs₁₂ hi12 hg12
  refine ⟨starPrevariety 0 dirs₁, starPrevariety 0 dirs₂,
    (starBound dirs₁ : ℝ), (starBound dirs₂ : ℝ), (starBound dirs₁₂ : ℝ), hinter,
    hd1, hd2, ?_, ?_, by exact_mod_cast hlt⟩
  · rwa [hunion]
  · rw [hunion, heq12, heq1, heq2]; exact_mod_cast hlt

end Papers.arxiv_2404_06440

