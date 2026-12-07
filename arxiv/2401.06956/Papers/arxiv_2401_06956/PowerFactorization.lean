module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wei, Yingyi Wu, Bin Xu, "A note on
   Rational Maps with three branching points on the Riemann sphere", arXiv:2401.06956,
   https://arxiv.org/abs/2401.06956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06956.Defs
public import TauCeti.Analysis.Complex.RiemannSurface.PowerMap

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

/-!
# Power Factorization of Rational Maps with Three Branching Points

Formalizes Section 2 and the main structural theorems of Section 1 of `arXiv:2401.06956`:
Lemma 2.1 (with the $r \neq 0$ hypothesis and $r = 0$ counterexample), sphere power-map
composition helpers, rational-function $r$-th root factorization, Theorem 1.1 (`Main-th1`),
Corollaries 1.1–1.3 (`Co-1`–`Co-3`) and `CanSplitInto` lemmas, and Theorem 2.1 (`Main-th5`).

## Main declarations

- `Papers.«arxiv-2401.06956».localMultiplicity_zpow_eq`,
  `Papers.«arxiv-2401.06956».localMultiplicity_pow_eq`,
  `Papers.«arxiv-2401.06956».localMultiplicity_pow_zero_counterexample`: Lemma 2.1.
- `Papers.«arxiv-2401.06956».localMultiplicity_spherePow_comp`,
  `Papers.«arxiv-2401.06956».fiberPartition_spherePow_comp_zero`,
  `Papers.«arxiv-2401.06956».fiberPartition_spherePow_comp_infty`,
  `Papers.«arxiv-2401.06956».fiberPartition_spherePow_comp_coe`,
  `Papers.«arxiv-2401.06956».branchValues_spherePow_comp_eq`: `spherePow ∘ g` formulas.
- `Papers.«arxiv-2401.06956».exists_spherePow_comp_of_dvd_localMultiplicity`: $r$-th root
  factorization of sphere rational maps.
- `Papers.«arxiv-2401.06956».exists_pow_factorization_of_three_branchValues`: Theorem 1.1.
- `Papers.«arxiv-2401.06956».canSplitInto_of_three_branchValues`,
  `Papers.«arxiv-2401.06956».part_le_of_three_branchValues`,
  `Papers.«arxiv-2401.06956».eq_two_and_pair_of_card_two`,
  `Papers.«arxiv-2401.06956».eq_replicate_of_card_eq`: Corollaries 1.1–1.3.
- `Papers.«arxiv-2401.06956».exists_mobius_pow_branchingDatum`: Theorem 2.1.

## Source correspondence

Corresponds to `arXiv:2401.06956v9` (`main.tex`, lines 233–259,
328–356). Lemma 1 (lines 328–337) omits $r \neq 0$; for $r = 0$, $g^0$ is constant,
witnessed by `localMultiplicity_pow_zero_counterexample` for $g(z) = z + 1$ at $z_0 = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2401_06956

open Filter Function Matrix Multiset OnePoint Polynomial Set Topology TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

/-! ### Lemma 2.1: Local Multiplicity of Integer Powers -/

/-- For a nonconstant entire function $g : \mathbb{C} \to \mathbb{C}$, a point
$z_0 \in \mathbb{C}$ with $g(z_0) \neq 0$, and any nonzero integer $r \neq 0$, the local
multiplicity of $g^r$ at $z_0$ equals that of $g$ at $z_0$. -/
theorem localMultiplicity_zpow_eq {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hnc : ∃ z₁ z₂, g z₁ ≠ g z₂) {z₀ : ℂ} (hg0 : g z₀ ≠ 0) {r : ℤ} (hr : r ≠ 0) :
    localMultiplicity (fun z ↦ (g z) ^ r) z₀ = localMultiplicity g z₀ := by
  obtain ⟨z₁, z₂, hne⟩ := hnc
  have hnc_g : ¬ EventuallyConst g (𝓝 z₀) :=
    not_eventuallyConst_of_ne (fun z ↦ mdifferentiableAt_iff_differentiableAt.mpr (hg z)) hne z₀
  have hpow_a : AnalyticAt ℂ (fun w : ℂ ↦ w ^ r) (g z₀) :=
    (show DifferentiableOn ℂ (fun w : ℂ ↦ w ^ r) ({0}ᶜ : Set ℂ) from fun w hw ↦
      (hasDerivAt_zpow r w (Or.inl hw)).differentiableAt.differentiableWithinAt).analyticAt
      (isOpen_compl_singleton.mem_nhds hg0)
  have hderiv : deriv (fun w : ℂ ↦ w ^ r) (g z₀) ≠ 0 := by
    rw [(hasDerivAt_zpow r (g z₀) (Or.inl hg0)).deriv]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hr) (zpow_ne_zero _ hg0)
  have hg_a : AnalyticAt ℂ g z₀ := hg.analyticAt z₀
  have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w ^ r - (g z₀) ^ r) (g z₀) := hpow_a.sub analyticAt_const
  have hord : analyticOrderAt (fun z ↦ (g z) ^ r - (g z₀) ^ r) z₀ =
      analyticOrderAt (fun z ↦ g z - g z₀) z₀ := by
    change analyticOrderAt ((fun w : ℂ ↦ w ^ r - (g z₀) ^ r) ∘ g) z₀ = _
    rw [hsub.analyticOrderAt_comp hg_a,
      hpow_a.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hderiv, one_mul]
  have hnc_gr : ¬ EventuallyConst (fun z ↦ (g z) ^ r) (𝓝 z₀) := by
    rwa [eventuallyConst_iff_analyticOrderAt_sub_eq_top, hord,
      ← eventuallyConst_iff_analyticOrderAt_sub_eq_top]
  have hcont_gr : ContinuousAt (fun z ↦ (g z) ^ r) z₀ := hpow_a.continuousAt.comp hg_a.continuousAt
  apply ENat.natCast_inj.mp
  rw [natCast_localMultiplicity hcont_gr hnc_gr, natCast_localMultiplicity hg_a.continuousAt hnc_g]
  simpa [chartAt_self_eq] using hord

/-- For a nonconstant entire function $g : \mathbb{C} \to \mathbb{C}$, $z_0 \in \mathbb{C}$ with
$g(z_0) \neq 0$, and $r \neq 0$, $g^r$ and $g$ have the same local multiplicity at $z_0$. -/
theorem localMultiplicity_pow_eq {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hnc : ∃ z₁ z₂, g z₁ ≠ g z₂) {z₀ : ℂ} (hg0 : g z₀ ≠ 0) {r : ℕ} (hr : r ≠ 0) :
    localMultiplicity (fun z ↦ (g z) ^ r) z₀ = localMultiplicity g z₀ := by
  simpa only [zpow_natCast] using
    localMultiplicity_zpow_eq hg hnc hg0 (r := (r : ℤ)) (Int.natCast_ne_zero.mpr hr)

/-- Counterexample showing that $r \neq 0$ cannot be omitted for the local multiplicity of $g^r$:
for $g(z) = z + 1$ and $r = 0$, $g(0) = 1 \neq 0$, while
`localMultiplicity (fun z ↦ (g z) ^ (0 : ℤ)) 0 = 0 ≠ 1 = localMultiplicity g 0`. -/
theorem localMultiplicity_pow_zero_counterexample :
    let g : ℂ → ℂ := fun z ↦ z + 1
    Differentiable ℂ g ∧ (∃ z₁ z₂, g z₁ ≠ g z₂) ∧ g 0 ≠ 0 ∧
      localMultiplicity (fun z ↦ (g z) ^ (0 : ℤ)) 0 ≠ localMultiplicity g 0 := by
  refine ⟨differentiable_id.add (differentiable_const 1), ⟨0, 1, by norm_num⟩, by norm_num, ?_⟩
  have h0 : localMultiplicity (fun z : ℂ ↦ (z + 1) ^ (0 : ℤ)) 0 = 0 := by
    simp only [zpow_zero]; exact localMultiplicity_const (1 : ℂ) (0 : ℂ)
  have h1 : localMultiplicity (fun z : ℂ ↦ z + 1) 0 = 1 :=
    (localMultiplicity_eq_one_iff (Eventually.of_forall fun w ↦
      mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_id.add (differentiableAt_const 1)))).mpr
      ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ hab ↦ add_right_cancel hab⟩
  rw [h0, h1]; exact zero_ne_one

/-! ### Complex $r$-th Roots and Sphere Power-Map Helpers -/

/-- The canonical enumeration of the $r$ distinct complex $r$-th roots of a nonzero complex
number $w$. -/
noncomputable def nthRoot (r : ℕ) (w : ℂ) (i : Fin r) : ℂ :=
  Complex.exp ((Complex.log w + 2 * Real.pi * Complex.I * (i : ℂ)) / (r : ℂ))

private lemma nthRoot_pow {r : ℕ} (hr : r ≠ 0) {w : ℂ} (hw : w ≠ 0) (i : Fin r) :
    (nthRoot r w i) ^ r = w := by
  rw [nthRoot, ← Complex.exp_nat_mul]
  have harg : (r : ℂ) * ((Complex.log w + 2 * ↑Real.pi * Complex.I * (i : ℂ)) / (r : ℂ)) =
      Complex.log w + (i : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr)]; ring
  rw [harg, Complex.exp_add, Complex.exp_log hw, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma nthRoot_zero_one {r : ℕ} (hr : 0 < r) : nthRoot r 1 ⟨0, hr⟩ = 1 := by
  simp [nthRoot, Complex.log_one]

private lemma nthRoot_injective {r : ℕ} (hr : r ≠ 0) (w : ℂ) :
    Function.Injective (nthRoot r w) := by
  intro i j hij
  rw [nthRoot, nthRoot, Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨m, hm⟩ := hij
  have hmul := congrArg ((r : ℂ) * ·) hm
  simp only [mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℂ).mpr hr)] at hmul
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hint : (i : ℤ) = (j : ℤ) + m * (r : ℤ) := Int.cast_injective (α := ℂ) <| by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    apply mul_left_cancel₀ hpi; linear_combination hmul
  have hi : (0 : ℤ) ≤ i ∧ (i : ℤ) < r := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt⟩
  have hj : (0 : ℤ) ≤ j ∧ (j : ℤ) < r := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr j.isLt⟩
  have hm0 : m = 0 := by nlinarith
  exact Fin.ext (Int.ofNat.inj (by simpa [hm0] using hint))

private lemma nthRoot_surjective_pow {r : ℕ} (hr : r ≠ 0) {w : ℂ} (hw : w ≠ 0)
    {ζ : ℂ} (hζ : ζ ^ r = w) : ∃ i : Fin r, nthRoot r w i = ζ := by
  classical
  let p : ℂ[X] := X ^ r - C w
  have hp_deg : p.natDegree = r := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [Nat.pos_iff_ne_zero.mpr hr]),
      natDegree_X_pow]
  have hp_ne : p ≠ 0 := fun h0 ↦ hr (by simpa [hp_deg] using congrArg Polynomial.natDegree h0)
  let img : Finset ℂ := Finset.univ.image (nthRoot r w)
  have himg_sub : img ⊆ p.roots.toFinset := fun z hz ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    simp [p, Polynomial.mem_roots hp_ne, nthRoot_pow hr hw i]
  have hcard_le : p.roots.toFinset.card ≤ img.card := by
    rw [Finset.card_image_of_injective _ (nthRoot_injective hr w), Finset.card_fin]
    exact (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans_eq hp_deg)
  have hmem : ζ ∈ img := by
    rw [Finset.eq_of_subset_of_card_le himg_sub hcard_le]; simp [p, Polynomial.mem_roots hp_ne, hζ]
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hi⟩

private lemma spherePow_apply_eq_zero_iff {r : ℕ} (hr : r ≠ 0) (y : OnePoint ℂ) :
    FiniteHolomorphicMap.spherePow hr y = ((0 : ℂ) : OnePoint ℂ) ↔
      y = ((0 : ℂ) : OnePoint ℂ) := by
  rw [FiniteHolomorphicMap.coe_spherePow]
  cases y with | infty => simp | coe z => simp [pow_eq_zero_iff hr]

private lemma spherePow_apply_eq_infty_iff {r : ℕ} (hr : r ≠ 0) (y : OnePoint ℂ) :
    FiniteHolomorphicMap.spherePow hr y = ∞ ↔ y = ∞ := by
  rw [FiniteHolomorphicMap.coe_spherePow]; cases y <;> simp

private lemma spherePow_apply_eq_coe_iff {r : ℕ} (hr : r ≠ 0) (y : OnePoint ℂ) (w : ℂ) :
    FiniteHolomorphicMap.spherePow hr y = (w : OnePoint ℂ) ↔
      ∃ ζ : ℂ, y = (ζ : OnePoint ℂ) ∧ ζ ^ r = w := by
  rw [FiniteHolomorphicMap.coe_spherePow]
  cases y with
  | infty => simp
  | coe z => exact ⟨fun h ↦ ⟨z, rfl, by simpa using h⟩, fun ⟨_, hζ, h⟩ ↦ by simpa [hζ] using h⟩

/-- Local multiplicity of `spherePow hr ∘ g` at a point `x`: it multiplies the local multiplicity
of `g` by `r` when `g x ∈ {0, ∞}`, and leaves it unchanged otherwise. -/
theorem localMultiplicity_spherePow_comp
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {r : ℕ} (hr : r ≠ 0) (x : OnePoint ℂ) :
    ((g x = ((0 : ℂ) : OnePoint ℂ) ∨ g x = ∞) →
      localMultiplicity ((FiniteHolomorphicMap.spherePow hr).comp g) x =
        r * localMultiplicity g x) ∧
    (g x ≠ ((0 : ℂ) : OnePoint ℂ) → g x ≠ ∞ →
      localMultiplicity ((FiniteHolomorphicMap.spherePow hr).comp g) x =
        localMultiplicity g x) := by
  rw [localMultiplicity_comp, FiniteHolomorphicMap.coe_spherePow]
  generalize g x = y
  cases y with
  | infty =>
    exact ⟨fun _ ↦ by simp [localMultiplicity_onePointMap_pow_infty], fun _ h ↦ absurd rfl h⟩
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      exact ⟨fun _ ↦ by simp [localMultiplicity_onePointMap_pow_zero], fun h _ ↦ absurd rfl h⟩
    · refine ⟨fun h ↦ ?_, fun _ _ ↦ by
          simp [localMultiplicity_onePointMap_pow_coe_of_ne_zero hr hz]⟩
      rcases h with h0 | hi
      · exact absurd (OnePoint.coe_injective h0) hz
      · exact absurd hi (OnePoint.coe_ne_infty z)

/-- Local multiplicity of `spherePow hr ∘ g` when `g x = 0` or `g x = ∞`. -/
theorem localMultiplicity_spherePow_comp_of_eq_zero_or_infty
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {r : ℕ} (hr : r ≠ 0) {x : OnePoint ℂ}
    (hx : g x = ((0 : ℂ) : OnePoint ℂ) ∨ g x = ∞) :
    localMultiplicity ((FiniteHolomorphicMap.spherePow hr).comp g) x =
      r * localMultiplicity g x :=
  (localMultiplicity_spherePow_comp g hr x).1 hx

/-- Local multiplicity of `spherePow hr ∘ g` when `g x ∉ {0, ∞}`. -/
theorem localMultiplicity_spherePow_comp_of_ne
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {r : ℕ} (hr : r ≠ 0) {x : OnePoint ℂ}
    (hx0 : g x ≠ ((0 : ℂ) : OnePoint ℂ)) (hxi : g x ≠ ∞) :
    localMultiplicity ((FiniteHolomorphicMap.spherePow hr).comp g) x =
      localMultiplicity g x :=
  (localMultiplicity_spherePow_comp g hr x).2 hx0 hxi

/-- The fiber partition of `spherePow hr ∘ g` over `0` is obtained by scaling every part of the
fiber partition of `g` over `0` by `r`. -/
theorem fiberPartition_spherePow_comp_zero
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {r : ℕ} (hr : r ≠ 0) :
    fiberPartition ((FiniteHolomorphicMap.spherePow hr).comp g) ((0 : ℂ) : OnePoint ℂ) =
      (fiberPartition g ((0 : ℂ) : OnePoint ℂ)).map (r * ·) := by
  rw [fiberPartition_def, fiberPartition_def, Multiset.map_map]
  have hfib : (((FiniteHolomorphicMap.spherePow hr).comp g).finite_fiber
      ((0 : ℂ) : OnePoint ℂ)).toFinset = (g.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset := by
    ext x; simpa [FiniteHolomorphicMap.coe_comp] using spherePow_apply_eq_zero_iff hr (g x)
  rw [hfib]
  exact Multiset.map_congr rfl fun x hx ↦
    localMultiplicity_spherePow_comp_of_eq_zero_or_infty g hr (Or.inl (by simpa using hx))

/-- The fiber partition of `spherePow hr ∘ g` over `∞` is obtained by scaling every part of the
fiber partition of `g` over `∞` by `r`. -/
theorem fiberPartition_spherePow_comp_infty
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {r : ℕ} (hr : r ≠ 0) :
    fiberPartition ((FiniteHolomorphicMap.spherePow hr).comp g) ∞ =
      (fiberPartition g ∞).map (r * ·) := by
  rw [fiberPartition_def, fiberPartition_def, Multiset.map_map]
  have hfib : (((FiniteHolomorphicMap.spherePow hr).comp g).finite_fiber ∞).toFinset =
      (g.finite_fiber ∞).toFinset := by
    ext x; simpa [FiniteHolomorphicMap.coe_comp] using spherePow_apply_eq_infty_iff hr (g x)
  rw [hfib]
  exact Multiset.map_congr rfl fun x hx ↦
    localMultiplicity_spherePow_comp_of_eq_zero_or_infty g hr (Or.inr (by simpa using hx))

private lemma multiset_map_biUnion_val {α β γ : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (h : β → γ)
    (hdisj : (s : Set α).PairwiseDisjoint f) :
    ((s.biUnion f).val).map h = ∑ a ∈ s, (f a).val.map h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hd : Disjoint (f a) (t.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb ↦ hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
        (fun hab ↦ ha (hab ▸ hb))
    rw [Finset.biUnion_insert, ← Finset.disjUnion_eq_union _ _ hd, Finset.disjUnion_val,
      Multiset.map_add, ih (hdisj.subset (Finset.subset_insert a t)), Finset.sum_insert ha]

/-- For a nonzero finite value `w : ℂ` and the `Finset` `S` of its `r`-th roots, the fiber
partition of `spherePow hr ∘ g` over `w` is the sum of the fiber partitions of `g` over `S`. -/
theorem fiberPartition_spherePow_comp_coe
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    {r : ℕ} (hr : r ≠ 0) {w : ℂ} (hw : w ≠ 0) {S : Finset ℂ}
    (hS : ∀ ζ : ℂ, ζ ∈ S ↔ ζ ^ r = w) :
    fiberPartition ((FiniteHolomorphicMap.spherePow hr).comp g) (w : OnePoint ℂ) =
      ∑ ζ ∈ S, fiberPartition g (ζ : OnePoint ℂ) := by
  classical
  have hfib : (((FiniteHolomorphicMap.spherePow hr).comp g).finite_fiber
      (w : OnePoint ℂ)).toFinset =
      S.biUnion fun ζ ↦ (g.finite_fiber (ζ : OnePoint ℂ)).toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      FiniteHolomorphicMap.coe_comp, Function.comp_apply, Finset.mem_biUnion,
      spherePow_apply_eq_coe_iff hr (g x) w]
    exact ⟨fun ⟨ζ, hgx, hp⟩ ↦ ⟨ζ, (hS ζ).mpr hp, hgx⟩, fun ⟨ζ, hζ, hgx⟩ ↦ ⟨ζ, hgx, (hS ζ).mp hζ⟩⟩
  have hdisj : (S : Set ℂ).PairwiseDisjoint fun ζ ↦ (g.finite_fiber (ζ : OnePoint ℂ)).toFinset :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne (OnePoint.coe_injective ((by simpa using hx₁ : g x = _).symm.trans (by simpa using hx₂)))
  rw [fiberPartition_def, hfib, multiset_map_biUnion_val S _ _ hdisj]
  refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
  rw [fiberPartition_def]
  have hζ0 : ζ ≠ 0 := fun h0 ↦ hw (by simpa [h0, zero_pow hr] using ((hS ζ).mp hζ).symm)
  refine Multiset.map_congr rfl fun x hx ↦ ?_
  have hgx : g x = (ζ : OnePoint ℂ) := by simpa using hx
  exact localMultiplicity_spherePow_comp_of_ne g hr
    (by rw [hgx]; exact fun h ↦ hζ0 (OnePoint.coe_injective h)) (hgx ▸ OnePoint.coe_ne_infty ζ)

/-- `Fin r`-indexed form of `fiberPartition_spherePow_comp_coe` using `nthRoot`. -/
theorem fiberPartition_spherePow_comp_coe_fin
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    {r : ℕ} (hr : r ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    fiberPartition ((FiniteHolomorphicMap.spherePow hr).comp g) (w : OnePoint ℂ) =
      ∑ i : Fin r, fiberPartition g ((nthRoot r w i : ℂ) : OnePoint ℂ) := by
  classical
  have hS : ∀ ζ : ℂ, ζ ∈ Finset.univ.image (nthRoot r w) ↔ ζ ^ r = w := fun ζ ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ nthRoot_pow hr hw i, nthRoot_surjective_pow hr hw⟩
  rw [fiberPartition_spherePow_comp_coe g hr hw hS,
    Finset.sum_image (fun _ _ _ _ hab ↦ nthRoot_injective hr w hab)]

/-- When `2 ≤ r`, the branch values of `spherePow hr ∘ g` are precisely `0`, `∞`, and the images
of the branch values of `g` under `spherePow hr`. -/
theorem branchValues_spherePow_comp_eq
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {r : ℕ} (hr : 2 ≤ r) :
    ((FiniteHolomorphicMap.spherePow (by omega : r ≠ 0)).comp g).branchValues =
      insert ((0 : ℂ) : OnePoint ℂ)
        (insert ∞ ((FiniteHolomorphicMap.spherePow (by omega : r ≠ 0)) '' g.branchValues)) := by
  have hr0 : r ≠ 0 := by omega
  have hbv : (FiniteHolomorphicMap.spherePow hr0).branchValues = {((0 : ℂ) : OnePoint ℂ), ∞} := by
    refine Set.Subset.antisymm (FiniteHolomorphicMap.branchValues_spherePow_subset hr0) ?_
    rintro y (rfl | rfl)
    · exact (FiniteHolomorphicMap.mem_branchValues_iff _ _).mpr ⟨((0 : ℂ) : OnePoint ℂ),
        by simp [FiniteHolomorphicMap.coe_spherePow, zero_pow hr0],
        by rw [FiniteHolomorphicMap.coe_spherePow, localMultiplicity_onePointMap_pow_zero]; omega⟩
    · exact (FiniteHolomorphicMap.mem_branchValues_iff _ _).mpr ⟨∞,
        by simp [FiniteHolomorphicMap.coe_spherePow],
        by rw [FiniteHolomorphicMap.coe_spherePow, localMultiplicity_onePointMap_pow_infty]
           omega⟩
  rw [FiniteHolomorphicMap.branchValues_comp, hbv]; ext y; simp

/-! ### Rational-Function $r$-th Root Factorization -/

private lemma multiset_prod_map_finset_sum {ι α β : Type*} [CommMonoid β]
    (s : Finset ι) (f : ι → Multiset α) (g : α → β) :
    ((∑ i ∈ s, f i).map g).prod = ∏ i ∈ s, ((f i).map g).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert hi]

private lemma polynomial_eq_leadingCoeff_mul_prod_pow (p : ℂ[X]) :
    p = C p.leadingCoeff * ∏ a ∈ p.roots.toFinset, (X - C a) ^ p.rootMultiplicity a := by
  classical
  have hprod : C p.leadingCoeff * (p.roots.map fun a ↦ X - C a).prod = p :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hroots : p.roots = ∑ a ∈ p.roots.toFinset, Multiset.replicate (p.rootMultiplicity a) a := by
    ext a; rw [Multiset.count_sum']
    by_cases ha : a ∈ p.roots.toFinset
    · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Multiset.count_replicate, hba])
        (fun h ↦ absurd ha h)]
      simp [Polynomial.count_roots]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        simp [Multiset.count_replicate, show b ≠ a from fun h ↦ ha (h ▸ hb)]]
      exact Multiset.count_eq_zero.mpr (by simpa using ha)
  conv_lhs => rw [← hprod, hroots]
  rw [multiset_prod_map_finset_sum]
  congr 1; exact Finset.prod_congr rfl fun a _ ↦ by simp

private lemma analyticOrderNatAt_div_eval {P Q : ℂ[X]} (hP : P ≠ 0) {z₀ : ℂ}
    (hQ : Q.eval z₀ ≠ 0) :
    analyticOrderNatAt (fun z ↦ P.eval z / Q.eval z) z₀ = P.rootMultiplicity z₀ := by
  have hPa : AnalyticAt ℂ (fun z ↦ P.eval z) z₀ := (AnalyticOnNhd.eval_polynomial P) z₀ (mem_univ _)
  have hQa : AnalyticAt ℂ (fun z ↦ (Q.eval z)⁻¹) z₀ :=
    ((AnalyticOnNhd.eval_polynomial Q) z₀ (mem_univ _)).inv hQ
  have hdiv : (fun z ↦ P.eval z / Q.eval z) = (fun z ↦ P.eval z) * (fun z ↦ (Q.eval z)⁻¹) :=
    funext fun z ↦ div_eq_mul_inv _ _
  rw [analyticOrderNatAt, hdiv, analyticOrderAt_mul hPa hQa, Polynomial.analyticOrderAt_eval hP z₀,
    hQa.analyticOrderAt_eq_zero.mpr (inv_ne_zero hQ), add_zero, ENat.toNat_natCast]

private lemma localMultiplicity_of_ratFunc_root_num
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {q : RatFunc ℂ}
    (hq : ∀ x, MeromorphicFunction.ratFuncEquiv q x = f x)
    (hq0 : q ≠ 0) {z₀ : ℂ} (hz₀ : q.num.eval z₀ = 0) :
    f (z₀ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
      localMultiplicity f (z₀ : OnePoint ℂ) = q.num.rootMultiplicity z₀ := by
  have hQz₀ : q.denom.eval z₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom q
    have := congrArg (Polynomial.eval z₀) hab; simp [hz₀, h0] at this
  have hf_val : ∀ᶠ z : ℂ in 𝓝 z₀,
      f (z : OnePoint ℂ) = ((q.num.eval z / q.denom.eval z : ℂ) : OnePoint ℂ) := by
    filter_upwards [q.denom.continuous.continuousAt.eventually_ne hQz₀] with z hz
    rw [← hq, MeromorphicFunction.ratFuncEquiv_apply_coe q hz,
      RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]
  have hf0 : f (z₀ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    simpa [hz₀] using hf_val.self_of_nhds
  refine ⟨hf0, ?_⟩
  rw [localMultiplicity_eq_analyticOrderNatAt (e := affineChart) (e' := affineChart)
    (IsManifold.subset_maximalAtlas (Or.inl rfl)) (IsManifold.subset_maximalAtlas (Or.inl rfl))
    (by simp) (by simp [hf0]) (Eventually.of_forall f.holomorphic)]
  have heq : (fun z ↦ affineChart (f (affineChart.symm z)) -
        affineChart (f (z₀ : OnePoint ℂ))) =ᶠ[𝓝 z₀] (fun z ↦ q.num.eval z / q.denom.eval z) := by
    filter_upwards [hf_val] with z hz; simp [hz, hf0]
  simpa [affineChart_coe] using
    (TauCeti.analyticOrderNatAt_congr heq).trans
      (analyticOrderNatAt_div_eval (RatFunc.num_ne_zero hq0) hQz₀)

private lemma localMultiplicity_of_ratFunc_root_denom
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {q : RatFunc ℂ}
    (hq : ∀ x, MeromorphicFunction.ratFuncEquiv q x = f x)
    {z₀ : ℂ} (hz₀ : q.denom.eval z₀ = 0) :
    f (z₀ : OnePoint ℂ) = ∞ ∧
      localMultiplicity f (z₀ : OnePoint ℂ) = q.denom.rootMultiplicity z₀ := by
  have hQne : q.denom ≠ 0 := RatFunc.denom_ne_zero q
  have hPz₀ : q.num.eval z₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom q
    have := congrArg (Polynomial.eval z₀) hab; simp [hz₀, h0] at this
  have hQ_ev_ne : ∀ᶠ z : ℂ in 𝓝[≠] z₀, q.denom.eval z ≠ 0 := by
    have hfin : {z : ℂ | q.denom.eval z = 0}.Finite :=
      (q.denom.roots.toFinset.finite_toSet).subset fun z hz ↦ by
        simpa [Polynomial.mem_roots hQne, Polynomial.IsRoot.def] using hz
    filter_upwards [(hfin.sdiff (t := {z₀})).isClosed.compl_mem_nhds
      (fun h ↦ h.2 rfl) |> nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzz₀ h0
    exact hz ⟨h0, hzz₀⟩
  have hinv_ev : ∀ᶠ z : ℂ in 𝓝[≠] z₀,
      invChart (f (z : OnePoint ℂ)) = q.denom.eval z / q.num.eval z := by
    filter_upwards [hQ_ev_ne] with z hz
    rw [← hq, MeromorphicFunction.ratFuncEquiv_apply_coe q hz,
      RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, invChart_coe, inv_div]
  have hf_inf : f (z₀ : OnePoint ℂ) = ∞ := by
    have htend_inv : Tendsto (fun z : ℂ ↦ q.denom.eval z / q.num.eval z) (𝓝[≠] z₀) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ ↦ q.denom.eval z / q.num.eval z) z₀ :=
        q.denom.continuous.continuousAt.div q.num.continuous.continuousAt hPz₀
      simpa [hz₀] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have htend_f : Tendsto (fun z : ℂ ↦ f (z : OnePoint ℂ)) (𝓝[≠] z₀) (𝓝 ∞) := by
      have hsym := (invChart.continuousAt_symm
        (by simp : (0 : ℂ) ∈ (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).target)).tendsto
      have h1 : Tendsto (fun z : ℂ ↦ invChart.symm (q.denom.eval z / q.num.eval z))
          (𝓝[≠] z₀) (𝓝 ∞) := by simpa [Function.comp_def] using hsym.comp htend_inv
      refine h1.congr' ?_
      have hP_ev : ∀ᶠ z : ℂ in 𝓝[≠] z₀, q.num.eval z ≠ 0 :=
        (q.num.continuous.continuousAt.eventually_ne hPz₀).filter_mono nhdsWithin_le_nhds
      filter_upwards [hQ_ev_ne, hP_ev] with z hzQ hzP
      rw [← hq, MeromorphicFunction.ratFuncEquiv_apply_coe q hzQ, RatFunc.eval, Polynomial.eval₂_id,
        Polynomial.eval₂_id, invChart_symm_of_ne_zero (div_ne_zero hzQ hzP), inv_div]
    exact tendsto_nhds_unique ((f.holomorphic.continuous.continuousAt.comp
      OnePoint.continuous_coe.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) htend_f
  refine ⟨hf_inf, ?_⟩
  rw [localMultiplicity_eq_analyticOrderNatAt (e := affineChart) (e' := invChart)
    (IsManifold.subset_maximalAtlas (Or.inl rfl)) (IsManifold.subset_maximalAtlas (Or.inr rfl))
    (by simp) (by simp [hf_inf]) (Eventually.of_forall f.holomorphic)]
  have heq : (fun z ↦ invChart (f (affineChart.symm z)) -
        invChart (f (z₀ : OnePoint ℂ))) =ᶠ[𝓝 z₀] (fun z ↦ q.denom.eval z / q.num.eval z) := by
    rw [eventually_nhdsWithin_iff] at hinv_ev
    filter_upwards [hinv_ev] with z hz
    by_cases hzz₀ : z = z₀
    · subst hzz₀; simp [hf_inf, hz₀]
    · simp [hz hzz₀, hf_inf]
  simpa [affineChart_coe] using
    (TauCeti.analyticOrderNatAt_congr heq).trans (analyticOrderNatAt_div_eval hQne hPz₀)

private lemma prod_X_sub_C_div_pow (p : ℂ[X]) {r : ℕ}
    (hdiv : ∀ a ∈ p.roots.toFinset, r ∣ p.rootMultiplicity a) :
    (∏ a ∈ p.roots.toFinset, (X - C a) ^ (p.rootMultiplicity a / r)) ^ r =
      ∏ a ∈ p.roots.toFinset, (X - C a) ^ p.rootMultiplicity a := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun a ha ↦ by rw [← pow_mul, Nat.div_mul_cancel (hdiv a ha)]

private lemma finiteHolomorphicMap_ne_const_infty
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) : ⇑f ≠ fun _ ↦ ∞ := fun h ↦ by
  obtain ⟨x₁, x₂, hne⟩ := f.nonconstant
  exact hne ((congrFun h x₁).trans (congrFun h x₂).symm)

/-- **Rational-function $r$-th root factorization**: if every zero and every pole of a finite
holomorphic map $f : \overline{\mathbb{C}} \to \overline{\mathbb{C}}$ has local multiplicity
divisible by $r \neq 0$, then $f = g^r$ for some finite holomorphic map
$g : \overline{\mathbb{C}} \to \overline{\mathbb{C}}$. -/
theorem exists_spherePow_comp_of_dvd_localMultiplicity
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {r : ℕ} (hr : r ≠ 0)
    (hdiv0 : ∀ x, f x = ((0 : ℂ) : OnePoint ℂ) → r ∣ localMultiplicity f x)
    (hdiv_inf : ∀ x, f x = ∞ → r ∣ localMultiplicity f x) :
    ∃ g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ),
      f = (FiniteHolomorphicMap.spherePow hr).comp g := by
  classical
  let m : MeromorphicFunction (OnePoint ℂ) :=
    ⟨f, f.holomorphic, finiteHolomorphicMap_ne_const_infty f⟩
  have hm_ne0 : m ≠ 0 := fun h0 ↦ by
    obtain ⟨x₁, x₂, hne⟩ := f.nonconstant
    have hval : ∀ x, f x = ((0 : ℂ) : OnePoint ℂ) := fun x ↦ by
      change m x = _; rw [h0]; simp
    exact hne ((hval x₁).trans (hval x₂).symm)
  let q : RatFunc ℂ := MeromorphicFunction.ratFuncEquiv.symm m
  have hq_eq : MeromorphicFunction.ratFuncEquiv q = m :=
    MeromorphicFunction.ratFuncEquiv.apply_symm_apply m
  have hq_ne0 : q ≠ 0 := fun h0 ↦ hm_ne0 (by rw [← hq_eq, h0, _root_.map_zero])
  have hPne : q.num ≠ 0 := RatFunc.num_ne_zero hq_ne0
  have hQne : q.denom ≠ 0 := RatFunc.denom_ne_zero q
  have hP_div : ∀ a ∈ q.num.roots.toFinset, r ∣ q.num.rootMultiplicity a := fun a ha ↦ by
    obtain ⟨hf0, hmul⟩ := localMultiplicity_of_ratFunc_root_num f
      (fun x ↦ congrFun (congrArg DFunLike.coe hq_eq) x) hq_ne0
      ((Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp ha))
    exact hmul ▸ hdiv0 (a : OnePoint ℂ) hf0
  have hQ_div : ∀ b ∈ q.denom.roots.toFinset, r ∣ q.denom.rootMultiplicity b := fun b hb ↦ by
    obtain ⟨hfinf, hmul⟩ := localMultiplicity_of_ratFunc_root_denom f
      (fun x ↦ congrFun (congrArg DFunLike.coe hq_eq) x)
      ((Polynomial.mem_roots hQne).mp (Multiset.mem_toFinset.mp hb))
    exact hmul ▸ hdiv_inf (b : OnePoint ℂ) hfinf
  have hc_ne0 : q.num.leadingCoeff / q.denom.leadingCoeff ≠ 0 :=
    div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hPne)
      (Polynomial.leadingCoeff_ne_zero.mpr hQne)
  let c₀ : ℂ := Complex.exp (Complex.log (q.num.leadingCoeff / q.denom.leadingCoeff) / (r : ℂ))
  have hc₀_pow : c₀ ^ r = q.num.leadingCoeff / q.denom.leadingCoeff := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr), Complex.exp_log hc_ne0]
  let P₁ : ℂ[X] := C c₀ * ∏ a ∈ q.num.roots.toFinset, (X - C a) ^ (q.num.rootMultiplicity a / r)
  let Q₁ : ℂ[X] := ∏ b ∈ q.denom.roots.toFinset, (X - C b) ^ (q.denom.rootMultiplicity b / r)
  have hP₁_pow : P₁ ^ r = C q.denom.leadingCoeff⁻¹ * q.num := by
    rw [mul_pow, ← C_pow, hc₀_pow, prod_X_sub_C_div_pow q.num hP_div, div_eq_inv_mul, map_mul,
      mul_assoc, ← polynomial_eq_leadingCoeff_mul_prod_pow q.num]
  have hQ₁_pow : Q₁ ^ r = C q.denom.leadingCoeff⁻¹ * q.denom := by
    rw [prod_X_sub_C_div_pow q.denom hQ_div]
    conv_rhs => arg 2; rw [polynomial_eq_leadingCoeff_mul_prod_pow q.denom]
    rw [← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQne), map_one, one_mul]
  let q₁ : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P₁ / algebraMap ℂ[X] (RatFunc ℂ) Q₁
  have hq₁_pow : q₁ ^ r = q := by
    have hCne : algebraMap ℂ[X] (RatFunc ℂ) (C q.denom.leadingCoeff⁻¹) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ)),
        Polynomial.C_eq_zero, inv_eq_zero]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQne
    rw [div_pow, ← map_pow, ← map_pow, hP₁_pow, hQ₁_pow, map_mul, map_mul,
      mul_div_mul_left _ _ hCne, RatFunc.num_div_denom]
  let m₁ : MeromorphicFunction (OnePoint ℂ) := MeromorphicFunction.ratFuncEquiv q₁
  have hm₁_pow : m₁ ^ r = m := by rw [← map_pow, hq₁_pow, hq_eq]
  have hm₁_nc : ∃ x₁ x₂, m₁ x₁ ≠ m₁ x₂ := by
    by_contra h; push Not at h
    rcases eq_or_ne (m₁ (0 : ℂ)) ∞ with hinf | hfin
    · exact m₁.coe_ne_infty (funext fun x ↦ (h x (0 : ℂ)).trans hinf)
    · obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp hfin
      have hm₁c : m₁ = algebraMap ℂ _ c := MeromorphicFunction.ext fun x ↦ by
        rw [MeromorphicFunction.coe_algebraMap, h x (0 : ℂ), ← hc]
      obtain ⟨x₁, x₂, hne⟩ := f.nonconstant
      have hval : ∀ x, f x = ((c ^ r : ℂ) : OnePoint ℂ) := fun x ↦ by
        change m x = _; rw [← hm₁_pow, hm₁c, ← map_pow, MeromorphicFunction.coe_algebraMap]
      exact hne ((hval x₁).trans (hval x₂).symm)
  let g := FiniteHolomorphicMap.ofMDifferentiable m₁.mdifferentiable hm₁_nc
  let fg := (FiniteHolomorphicMap.spherePow hr).comp g
  let m' : MeromorphicFunction (OnePoint ℂ) :=
    ⟨fg, fg.holomorphic, finiteHolomorphicMap_ne_const_infty fg⟩
  have hm_eq : m = m' := MeromorphicFunction.eq_of_eventually_apply_eq fun x ↦ by
    filter_upwards [m₁.eventually_ne_infty x] with y hy
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hy
    have hgy : g y = (z : OnePoint ℂ) := by
      rw [show ⇑g = ⇑m₁ from FiniteHolomorphicMap.coe_ofMDifferentiable _ _]; exact hz.symm
    change m y = fg y
    rw [← hm₁_pow, MeromorphicFunction.pow_apply_of_eq_coe hz.symm r,
      FiniteHolomorphicMap.coe_comp, Function.comp_apply, hgy,
      FiniteHolomorphicMap.coe_spherePow, OnePoint.map_some]
  exact ⟨g, FiniteHolomorphicMap.ext fun x ↦ congrFun (congrArg DFunLike.coe hm_eq) x⟩

/-! ### Multiset and Normalization Helpers for Three Branch Values -/

private lemma exists_erase_of_map_eq_cons {α β : Type*} [DecidableEq α]
    {s : Finset α} {φ : α → β} {a : β} {t : Multiset β} (h : s.val.map φ = a ::ₘ t) :
    ∃ x ∈ s, φ x = a ∧ (s.erase x).val.map φ = t := by
  have ha : a ∈ s.val.map φ := h ▸ Multiset.mem_cons_self a t
  obtain ⟨x, hx, hφx⟩ := Multiset.mem_map.mp ha
  refine ⟨x, hx, hφx, ?_⟩
  have hins : x ::ₘ (s.erase x).val = s.val := by
    simpa [Finset.insert_erase hx] using
      (Finset.insert_val_of_notMem (Finset.notMem_erase x s)).symm
  have hmap : a ::ₘ (s.erase x).val.map φ = a ::ₘ t := by
    rw [← h, ← hins, Multiset.map_cons, hφx]
  simpa using hmap

private lemma exists_three_of_map_eq_triple {α β : Type*} [DecidableEq α]
    {s : Finset α} {φ : α → β} {a b c : β} (h : s.val.map φ = {a, b, c}) :
    ∃ x₁ x₂ x₃ : α, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ s = {x₁, x₂, x₃} ∧
      φ x₁ = a ∧ φ x₂ = b ∧ φ x₃ = c := by
  obtain ⟨x₁, hx₁, hφ₁, h1⟩ := exists_erase_of_map_eq_cons h
  obtain ⟨x₂, hx₂, hφ₂, h2⟩ := exists_erase_of_map_eq_cons h1
  have hcard : ((s.erase x₁).erase x₂).card = 1 := by
    simpa only [Finset.card_def, Multiset.card_map, Multiset.card_singleton] using
      congrArg Multiset.card h2
  obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hcard
  have hx₃_mem : x₃ ∈ (s.erase x₁).erase x₂ := hx₃_eq ▸ Finset.mem_singleton_self x₃
  have hφ₃ : φ x₃ = c := by simpa [hx₃_eq] using h2
  have hx₂_ne₁ : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂).1
  have hx₃_ne₂ : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃_mem).1
  have hx₃_ne₁ : x₃ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_mem).2).1
  have hs : s = {x₁, x₂, x₃} := by
    rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, hx₃_eq]
  exact ⟨x₁, x₂, x₃, hx₂_ne₁.symm, hx₃_ne₁.symm, hx₃_ne₂.symm, hs, hφ₁, hφ₂, hφ₃⟩

private lemma exists_mobius_normalize_three
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {μ₁ μ₂ μ₃ : Multiset ℕ}
    (hD : branchingDatum f = {μ₁, μ₂, μ₃}) :
    ∃ φ : GL (Fin 2) ℂ,
      ((mobiusHom φ).comp f).branchValues = {((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞} ∧
      fiberPartition ((mobiusHom φ).comp f) ((1 : ℂ) : OnePoint ℂ) = μ₁ ∧
      fiberPartition ((mobiusHom φ).comp f) ((0 : ℂ) : OnePoint ℂ) = μ₂ ∧
      fiberPartition ((mobiusHom φ).comp f) ∞ = μ₃ := by
  classical
  obtain ⟨y₁, y₂, y₃, hy₁₂, hy₁₃, hy₂₃, hbv_fin, hμ₁, hμ₂, hμ₃⟩ :=
    exists_three_of_map_eq_triple (by rwa [branchingDatum_def] at hD)
  obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ := exists_mobiusHom_map_three hy₁₂ hy₁₃ hy₂₃
    (fun h ↦ one_ne_zero (OnePoint.coe_injective h))
    (OnePoint.coe_ne_infty 1) (OnePoint.coe_ne_infty 0)
  have hbv : f.branchValues = {y₁, y₂, y₃} := by
    ext y; simpa [hbv_fin] using (f.finite_branchValues.mem_toFinset (a := y)).symm
  refine ⟨φ, by simp [hbv, hφ₁, hφ₂, hφ₃],
    by rw [← hφ₁, fiberPartition_mobiusHom_comp, hμ₁],
    by rw [← hφ₂, fiberPartition_mobiusHom_comp, hμ₂],
    by rw [← hφ₃, fiberPartition_mobiusHom_comp, hμ₃]⟩

private lemma multiset_card_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.card_add, ih]

private lemma nsmul_replicate_eq {α : Type*} (n d : ℕ) (a : α) :
    n • Multiset.replicate d a = Multiset.replicate (n * d) a := by
  induction n with
  | zero => simp
  | succ m ih => rw [succ_nsmul, ih, Nat.succ_mul, Multiset.replicate_add]

/-! ### Theorem 1.1: Power Factorization for Three Branching Points -/

/-- Decidability of whether a multiset of natural numbers contains an element greater than `1`. -/
local instance instDecidableExistsGtOne :
    DecidablePred (fun μ : Multiset ℕ ↦ ∃ a ∈ μ, 1 < a) :=
  fun _ ↦ Multiset.decidableExistsMultiset

/-- If a degree-$rk$ rational map $f : \overline{\mathbb{C}} \to \overline{\mathbb{C}}$
($r \ge 2$) has 3 branch values with branching datum $\{\mu_1, r\mu_2, r\mu_3\}$, then after
composing with Möbius transformations $\varphi, \psi$, $f$ factors as $g^r$ for a degree-$k$
rational map $g$ whose branching datum is obtained from $\mu_2, \mu_3$ and a splitting of $\mu_1$
into $r$ partitions of $k$ by expunging any trivial $[1, \ldots, 1]$ partitions. -/
theorem exists_pow_factorization_of_three_branchValues
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    {r k : ℕ} (hr : 2 ≤ r) (hdeg : degree f = r * k)
    {μ₁ μ₂ μ₃ : Multiset ℕ}
    (hD : branchingDatum f = {μ₁, μ₂.map (r * ·), μ₃.map (r * ·)}) :
    ∃ (φ ψ : GL (Fin 2) ℂ) (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
      (ν : Fin r → Multiset ℕ),
      degree g = k ∧
      (mobiusHom φ).comp (f.comp (mobiusHom ψ)) =
        (FiniteHolomorphicMap.spherePow (by omega : r ≠ 0)).comp g ∧
      (∀ i, (ν i).sum = k ∧ ∀ a ∈ ν i, 0 < a) ∧
      (∑ i : Fin r, ν i) = μ₁ ∧
      branchingDatum g =
        (({μ₂, μ₃} + Finset.univ.val.map ν).filter fun μ ↦ ∃ a ∈ μ, 1 < a) := by
  classical
  have hr0 : r ≠ 0 := by omega
  obtain ⟨φ, hf'_bv, hf'_part1, hf'_part0, hf'_partinf⟩ := exists_mobius_normalize_three f hD
  let f' := (mobiusHom φ).comp f
  have hf'_eq : (mobiusHom φ).comp (f.comp (mobiusHom 1)) = f' :=
    FiniteHolomorphicMap.ext fun x ↦ by simp [f', FiniteHolomorphicMap.coe_comp, mobiusHom_apply]
  have hdvd : ∀ {y : OnePoint ℂ} {μ : Multiset ℕ}, fiberPartition f' y = μ.map (r * ·) →
      ∀ x, f' x = y → r ∣ localMultiplicity f' x := fun {y _} hy x hx ↦ by
    have hmem : localMultiplicity f' x ∈ fiberPartition f' y := by
      rw [fiberPartition_def, Multiset.mem_map]; exact ⟨x, by simpa using hx, rfl⟩
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp (hy ▸ hmem); exact ⟨b, hb.symm⟩
  obtain ⟨g, hfg⟩ := exists_spherePow_comp_of_dvd_localMultiplicity f' hr0
    (hdvd hf'_part0) (hdvd hf'_partinf)
  have hg_deg : degree g = k := by
    have h1 := congrArg (fun h : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) ↦ degree h) hfg
    rw [degree_mobiusHom_comp, hdeg, TauCeti.RiemannSurface.degree_comp,
      FiniteHolomorphicMap.coe_spherePow, degree_onePointMap_pow] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) h1.symm
  have hg_part0 : fiberPartition g ((0 : ℂ) : OnePoint ℂ) = μ₂ :=
    Multiset.map_injective (mul_right_injective₀ hr0)
      (by rw [← fiberPartition_spherePow_comp_zero g hr0, ← hfg, hf'_part0])
  have hg_partinf : fiberPartition g ∞ = μ₃ :=
    Multiset.map_injective (mul_right_injective₀ hr0)
      (by rw [← fiberPartition_spherePow_comp_infty g hr0, ← hfg, hf'_partinf])
  let ν : Fin r → Multiset ℕ := fun i ↦ fiberPartition g ((nthRoot r 1 i : ℂ) : OnePoint ℂ)
  have hν_props : ∀ i, (ν i).sum = k ∧ ∀ a ∈ ν i, 0 < a := fun i ↦
    ⟨(sum_fiberPartition g _).trans hg_deg, fun _ ha ↦ pos_of_mem_fiberPartition g ha⟩
  have hν_sum : (∑ i : Fin r, ν i) = μ₁ := by
    rw [← fiberPartition_spherePow_comp_coe_fin g hr0 (one_ne_zero : (1 : ℂ) ≠ 0), ← hfg, hf'_part1]
  let S : Finset (OnePoint ℂ) :=
    {((0 : ℂ) : OnePoint ℂ), ∞} ∪
      Finset.univ.image (fun i : Fin r ↦ ((nthRoot r 1 i : ℂ) : OnePoint ℂ))
  have hgbv_sub : g.finite_branchValues.toFinset ⊆ S := fun y hy ↦ by
    have himg : FiniteHolomorphicMap.spherePow hr0 y ∈ f'.branchValues := by
      rw [hfg, branchValues_spherePow_comp_eq g hr]
      exact Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ ⟨y, (g.finite_branchValues.mem_toFinset).mp hy, rfl⟩)
    rcases hf'_bv ▸ himg with h1 | h0 | hinf
    · obtain ⟨ζ, rfl, hpow⟩ := (spherePow_apply_eq_coe_iff hr0 y 1).mp h1
      obtain ⟨i, rfl⟩ := nthRoot_surjective_pow hr0 one_ne_zero hpow
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rw [(spherePow_apply_eq_zero_iff hr0 y).mp h0]; exact Finset.mem_union_left _ (by simp)
    · rw [(spherePow_apply_eq_infty_iff hr0 y).mp hinf]; exact Finset.mem_union_left _ (by simp)
  have hgbv_filter : g.finite_branchValues.toFinset =
      S.filter (fun y ↦ ∃ a ∈ fiberPartition g y, 1 < a) := by
    ext y
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset,
      ← mem_branchValues_iff_exists_one_lt_fiberPartition]
    exact ⟨fun hy ↦ ⟨hgbv_sub (g.finite_branchValues.mem_toFinset.mpr hy), hy⟩, And.right⟩
  have hdisj : Disjoint ({((0 : ℂ) : OnePoint ℂ), ∞} : Finset (OnePoint ℂ))
      (Finset.univ.image (fun i : Fin r ↦ ((nthRoot r 1 i : ℂ) : OnePoint ℂ))) :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
      rcases hy1 with h0 | hinf
      · exact (zero_ne_one : (0 : ℂ) ≠ 1)
          (by simpa [OnePoint.coe_injective h0, zero_pow hr0] using nthRoot_pow hr0 one_ne_zero i)
      · exact OnePoint.coe_ne_infty _ hinf
  have hS_val : S.val = {((0 : ℂ) : OnePoint ℂ), ∞} +
      Finset.univ.val.map (fun i : Fin r ↦ ((nthRoot r 1 i : ℂ) : OnePoint ℂ)) := by
    have hinj : Function.Injective (fun i : Fin r ↦ ((nthRoot r 1 i : ℂ) : OnePoint ℂ)) :=
      OnePoint.coe_injective.comp (nthRoot_injective hr0 1)
    rw [show S = ({((0 : ℂ) : OnePoint ℂ), ∞} : Finset (OnePoint ℂ)).disjUnion _ hdisj from
        (Finset.disjUnion_eq_union _ _ hdisj).symm,
      Finset.disjUnion_val, Finset.insert_val_of_notMem (by simp), Finset.singleton_val,
      Finset.image_val_of_injOn hinj.injOn]; rfl
  have hS_map : S.val.map (fiberPartition g) = {μ₂, μ₃} + Finset.univ.val.map ν := by
    rw [hS_val, Multiset.map_add, Multiset.map_map]; congr 1; simp [hg_part0, hg_partinf]
  have hDg : branchingDatum g =
      (({μ₂, μ₃} + Finset.univ.val.map ν).filter fun μ ↦ ∃ a ∈ μ, 1 < a) := by
    rw [branchingDatum_def, hgbv_filter, Finset.filter_val, ← hS_map,
      Multiset.filter_map (p := fun μ : Multiset ℕ ↦ ∃ a ∈ μ, 1 < a)]
    congr 1
  exact ⟨φ, 1, g, ν, hg_deg, hf'_eq.trans hfg, hν_props, hν_sum, hDg⟩

/-! ### Pure `CanSplitInto` Lemmas and Corollaries 1.1–1.3 -/

private lemma card_pos_of_sum_pos {μ : Multiset ℕ} (h : 0 < μ.sum) : 1 ≤ μ.card := by
  by_contra hlt
  have h0 : μ.card = 0 := by omega
  rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at h; omega

/-- If a partition `μ` can be split into `r` partitions of `k`, then every part of `μ` is at
most `k`. -/
theorem CanSplitInto.le_of_mem {r k : ℕ} {μ : Multiset ℕ} (h : CanSplitInto r k μ)
    {a : ℕ} (ha : a ∈ μ) : a ≤ k := by
  obtain ⟨ν, hν, rfl⟩ := h
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin r)), a ∈ ν i := by
    simpa [Multiset.mem_sum] using ha
  exact (Multiset.le_sum_of_mem hi).trans_eq (hν i).1

/-- If a partition `μ` can be split into `r` partitions of `k > 0`, then `μ` has at least `r`
parts. -/
theorem CanSplitInto.card_ge {r k : ℕ} {μ : Multiset ℕ} (h : CanSplitInto r k μ) (hk : 0 < k) :
    r ≤ μ.card := by
  obtain ⟨ν, hν, rfl⟩ := h
  calc r = ∑ _ : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, (ν i).card :=
        Finset.sum_le_sum fun i _ ↦ card_pos_of_sum_pos ((hν i).1.symm ▸ hk)
    _ = (∑ i : Fin r, ν i).card := (multiset_card_finset_sum Finset.univ ν).symm

/-- If a partition `μ` of cardinality `r` can be split into `r` partitions of `k > 0`, then
`μ = [k, ..., k]` (`r` times). -/
theorem CanSplitInto.eq_replicate_of_card_eq {r k : ℕ} {μ : Multiset ℕ} (h : CanSplitInto r k μ)
    (hk : 0 < k) (hcard : μ.card = r) : μ = Multiset.replicate r k := by
  obtain ⟨ν, hν, rfl⟩ := h
  have h1 : ∀ i : Fin r, 1 ≤ (ν i).card := fun i ↦ card_pos_of_sum_pos ((hν i).1.symm ▸ hk)
  have hsum_card : ∑ i : Fin r, (ν i).card = ∑ _ : Fin r, 1 := by
    rw [← multiset_card_finset_sum Finset.univ ν, hcard]; simp
  have hallk : ∀ i : Fin r, ν i = {k} := fun i ↦ by
    have hci : (ν i).card = 1 :=
      ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ h1 j)).mp hsum_card.symm i (Finset.mem_univ i)).symm
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hci
    have hsum := (hν i).1
    rw [ha, Multiset.sum_singleton] at hsum; rw [ha, hsum]
  calc ∑ i : Fin r, ν i = ∑ _ : Fin r, ({k} : Multiset ℕ) :=
        Finset.sum_congr rfl fun i _ ↦ hallk i
    _ = r • Multiset.replicate 1 k := by simp
    _ = Multiset.replicate r k := by simpa using nsmul_replicate_eq r 1 k

/-- If a partition `μ` of cardinality `2` can be split into `r ≥ 2` partitions of `k > 0`, then
`r = 2` and `μ = {k, k}`. -/
theorem CanSplitInto.eq_two_and_pair_of_card_two {r k : ℕ} {μ : Multiset ℕ}
    (h : CanSplitInto r k μ) (hr : 2 ≤ r) (hk : 0 < k) (hcard : μ.card = 2) :
    r = 2 ∧ μ = {k, k} := by
  have hle : r ≤ 2 := hcard ▸ h.card_ge hk
  have hr2 : r = 2 := by omega
  subst hr2
  exact ⟨rfl, by rw [h.eq_replicate_of_card_eq hk hcard]; rfl⟩

/-- If a degree-$rk$ rational map ($r \ge 2$) has branching datum $\{\mu_1, r\mu_2, r\mu_3\}$,
then `μ₁` can be split into `r` partitions of `k`. -/
theorem canSplitInto_of_three_branchValues
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    {r k : ℕ} (hr : 2 ≤ r) (hdeg : degree f = r * k)
    {μ₁ μ₂ μ₃ : Multiset ℕ}
    (hD : branchingDatum f = {μ₁, μ₂.map (r * ·), μ₃.map (r * ·)}) :
    CanSplitInto r k μ₁ := by
  obtain ⟨_, _, _, ν, _, _, hν, hsum, _⟩ :=
    exists_pow_factorization_of_three_branchValues f hr hdeg hD
  exact ⟨ν, hν, hsum⟩

/-- If a degree-$rk$ rational map ($r \ge 2$) has branching datum $\{\mu_1, r\mu_2, r\mu_3\}$,
then every part of `μ₁` is at most `k`. -/
theorem part_le_of_three_branchValues
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    {r k : ℕ} (hr : 2 ≤ r) (hdeg : degree f = r * k)
    {μ₁ μ₂ μ₃ : Multiset ℕ}
    (hD : branchingDatum f = {μ₁, μ₂.map (r * ·), μ₃.map (r * ·)}) :
    ∀ α ∈ μ₁, α ≤ k := fun _ hα ↦
  (canSplitInto_of_three_branchValues f hr hdeg hD).le_of_mem hα

/-- If a degree-$rk$ rational map ($r, k \ge 2$) has branching datum $\{\mu_1, r\mu_2, r\mu_3\}$
with $|\mu_1| = 2$, then `r = 2` and `μ₁ = {k, k}`. -/
theorem eq_two_and_pair_of_card_two
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hdeg : degree f = r * k)
    {μ₁ μ₂ μ₃ : Multiset ℕ}
    (hD : branchingDatum f = {μ₁, μ₂.map (r * ·), μ₃.map (r * ·)})
    (hcard : μ₁.card = 2) :
    r = 2 ∧ μ₁ = {k, k} :=
  (canSplitInto_of_three_branchValues f hr hdeg hD).eq_two_and_pair_of_card_two hr
    (by omega) hcard

/-- If a degree-$rk$ rational map ($r, k \ge 2$) has branching datum $\{\mu_1, r\mu_2, r\mu_3\}$
with $|\mu_1| = r$, then `μ₁ = [k, ..., k]` (`r` times). -/
theorem eq_replicate_of_card_eq
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hdeg : degree f = r * k)
    {μ₁ μ₂ μ₃ : Multiset ℕ}
    (hD : branchingDatum f = {μ₁, μ₂.map (r * ·), μ₃.map (r * ·)})
    (hcard : μ₁.card = r) :
    μ₁ = Multiset.replicate r k :=
  (canSplitInto_of_three_branchValues f hr hdeg hD).eq_replicate_of_card_eq (by omega) hcard

/-! ### Theorem 2.1: Power Construction of Three-Branch-Point Rational Maps -/

/-- Given a rational map $g : \overline{\mathbb{C}} \to \overline{\mathbb{C}}$ of degree $d$ with
branching datum $\{\alpha, \beta, \gamma\}$ and any $k \ge 2$, there exists a Möbius
transformation $\varphi$ such that $f = (\varphi \circ g)^k$ has degree $kd$ and branching datum
$\{\alpha + [1, \ldots, 1]_{(k-1)d},\; k\beta,\; k\gamma\}$. -/
theorem exists_mobius_pow_branchingDatum
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    {d k : ℕ} (hk : 2 ≤ k) (hdeg : degree g = d)
    {α β γ : Multiset ℕ} (hD : branchingDatum g = {α, β, γ}) :
    ∃ (φ : GL (Fin 2) ℂ),
      let f := (FiniteHolomorphicMap.spherePow (by omega : k ≠ 0)).comp ((mobiusHom φ).comp g)
      degree f = k * d ∧
      branchingDatum f =
        {α + Multiset.replicate ((k - 1) * d) 1, β.map (k * ·), γ.map (k * ·)} := by
  classical
  have hk0 : k ≠ 0 := by omega
  obtain ⟨φ, hg'_bv, hg'_part1, hg'_part0, hg'_partinf⟩ := exists_mobius_normalize_three g hD
  refine ⟨φ, ?_, ?_⟩
  · rw [TauCeti.RiemannSurface.degree_comp, FiniteHolomorphicMap.coe_spherePow,
      degree_onePointMap_pow, degree_mobiusHom_comp, hdeg]
  · let g' := (mobiusHom φ).comp g
    let f := (FiniteHolomorphicMap.spherePow hk0).comp g'
    change branchingDatum f = _
    have hf_bv : f.branchValues = {((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞} := by
      rw [branchValues_spherePow_comp_eq g' hk, hg'_bv]
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
        FiniteHolomorphicMap.coe_spherePow]
      exact ⟨by rintro (rfl | rfl | ⟨_, rfl | rfl | rfl, rfl⟩) <;> simp [zero_pow hk0],
        by rintro (rfl | rfl | rfl)
           · exact Or.inr (Or.inr ⟨((1 : ℂ) : OnePoint ℂ), Or.inl rfl, by simp⟩)
           · exact Or.inl rfl
           · exact Or.inr (Or.inl rfl)⟩
    have hf_part1 : fiberPartition f ((1 : ℂ) : OnePoint ℂ) =
        α + Multiset.replicate ((k - 1) * d) 1 := by
      rw [fiberPartition_spherePow_comp_coe_fin g' hk0 (one_ne_zero : (1 : ℂ) ≠ 0)]
      let i₀ : Fin k := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        nthRoot_zero_one (by omega : 0 < k), hg'_part1]
      have hrest : ∀ i ∈ Finset.univ.erase i₀,
          fiberPartition g' ((nthRoot k 1 i : ℂ) : OnePoint ℂ) = Multiset.replicate d 1 :=
        fun i hi ↦ by
          have hnotbv : ((nthRoot k 1 i : ℂ) : OnePoint ℂ) ∉ g'.branchValues := by
            rw [hg'_bv]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            refine ⟨fun h1 ↦ Finset.ne_of_mem_erase hi (nthRoot_injective hk0 1 ?_),
              fun h0 ↦ (zero_ne_one : (0 : ℂ) ≠ 1) ?_, OnePoint.coe_ne_infty _⟩
            · rw [nthRoot_zero_one (by omega : 0 < k)]; exact OnePoint.coe_injective h1
            · simpa [OnePoint.coe_injective h0, zero_pow hk0] using
                nthRoot_pow hk0 (one_ne_zero : (1 : ℂ) ≠ 0) i
          rw [fiberPartition_eq_replicate_one_of_notMem_branchValues g' hnotbv,
            degree_mobiusHom_comp, hdeg]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, nsmul_replicate_eq]
    have h10 : ((1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) :=
      fun h ↦ one_ne_zero (OnePoint.coe_injective h)
    have hf_bv_fin : f.finite_branchValues.toFinset =
        {((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞} := by ext y; simp [hf_bv]
    rw [branchingDatum_def, hf_bv_fin, Finset.insert_val_of_notMem (by simp [h10]),
      Finset.insert_val_of_notMem (by simp), Finset.singleton_val, Multiset.map_cons,
      Multiset.map_cons, Multiset.map_singleton, hf_part1]
    simp only [f, Multiset.insert_eq_cons, fiberPartition_spherePow_comp_zero g' hk0,
      fiberPartition_spherePow_comp_infty g' hk0, g', hg'_part0, hg'_partinf]

end Papers.arxiv_2401_06956
