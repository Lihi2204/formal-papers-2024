module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Borisov, "Locally Integer Polynomial Functions", arXiv:2401.17955,
https://arxiv.org/abs/2401.17955v1. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2401_17955/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2401_17955.NewtonSeries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Locally Integer Polynomial Functions on `ℤ` and Growth Thresholds

This module formalizes Section 3 of Alexander Borisov, *Locally Integer Polynomial Functions*
(`arXiv:2401.17955`, lines 224–311): closure of `LIP Set.univ` under composition and the left
discrete derivative, construction of non-polynomial LIP functions with arbitrarily slow
super-polynomial growth on infinite subsets of `ℤ` (and on arbitrary infinite `U ⊆ ℤ`), the
factorial lower bound on `{0, ..., d}` for degree-`d` integer polynomials, the sharp global growth
threshold `(2|x| - 1)! / 2^{2|x| - 1}` forcing a function in `LIP Set.univ` to be an integer
polynomial, and the alternating central-product series demonstrating sharpness of the factorial
growth rate.

## Main declarations

* `Papers.arxiv_2401_17955.IsLIPZ`, `Papers.arxiv_2401_17955.toLIPUniv`,
  `Papers.arxiv_2401_17955.isLIPZ_comp`, `Papers.arxiv_2401_17955.LIP.compUniv`: locally
  integer polynomial functions on `ℤ` and closure under function composition.
* `Papers.arxiv_2401_17955.leftDiff`, `Papers.arxiv_2401_17955.isLIPZ_leftDiff`,
  `Papers.arxiv_2401_17955.LIP.leftDiff`: the left discrete derivative `f(x) - f(x - 1)` on `ℤ`
  and closure of `LIP Set.univ` under it.
* `Papers.arxiv_2401_17955.exists_not_mem_range_toLIPRingHom_univ_abs_lt_rpow`,
  `Papers.arxiv_2401_17955.exists_not_mem_range_toLIPRingHom_abs_lt_rpow`: existence of
  non-polynomial LIP functions satisfying `|f(x)| < |x| ^ τ(|x|)` on an infinite subset for any
  `τ(n) → +∞`.
* `Papers.arxiv_2401_17955.exists_mem_Icc_factorial_le_two_pow_mul_natAbs_eval`,
  `Papers.arxiv_2401_17955.exists_mem_Icc_factorial_div_two_pow_le_abs_eval`: lower bound
  `d! / 2^d` on `{0, ..., d}` for any integer polynomial of degree `d`.
* `Papers.arxiv_2401_17955.mem_range_toLIPRingHom_univ_of_cofinite_abs_lt`: any `f : LIP Set.univ`
  with `|f(x)| < (2|x| - 1)! / 2^{2|x| - 1}` for all but finitely many `x : ℤ` is an integer
  polynomial.
* `Papers.arxiv_2401_17955.altCentralSeries`,
  `Papers.arxiv_2401_17955.altCentralSeries_not_mem_range_toLIPRingHom`,
  `Papers.arxiv_2401_17955.natAbs_altCentralSeries_le_factorial`: the non-polynomial LIP function
  `∑_{i=0}^∞ (-1)^i ∏_{|j| ≤ i} (x - j)` satisfying `|f(x)| ≤ (2|x| - 1)!` for all `x : ℤ`.

## Source correspondence

All references are to Section 3 of `main.tex` (lines 224–311):

* Theorem 5 (lines 231–241) -> `IsLIPZ`, `isLIPZ_def`, `isLIPZ_iff`, `isLIPZ_of_isLIP`,
  `toLIPUniv`, `coe_toLIPUniv`, `isLIPZ_comp`, `LIP.compUniv`, `leftDiff`, `isLIPZ_leftDiff`,
  `LIP.leftDiff`.
* Theorem 6 (lines 256–267) -> `exists_not_mem_range_toLIPRingHom_univ_abs_lt_rpow`.
* Remark 4 (lines 269–270) -> `exists_not_mem_range_toLIPRingHom_abs_lt_rpow`.
* Lemma 5 (lines 274–278) -> `exists_mem_Icc_factorial_le_two_pow_mul_natAbs_eval`,
  `exists_mem_Icc_factorial_div_two_pow_le_abs_eval`.
* Theorem 7 (lines 284–299) -> `mem_range_toLIPRingHom_univ_of_cofinite_abs_lt`.
* Example 1 (lines 303–310) -> `altCentralSeries`,
  `altCentralSeries_not_mem_range_toLIPRingHom`, `natAbs_altCentralSeries_le_factorial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_17955

open Polynomial

private abbrev UnivZ : Set ℤ := Set.univ

/-! ### Closure of `LIP Set.univ` under composition and left discrete derivative -/

/-- A function `f : ℤ → ℤ` is locally integer polynomial on `ℤ` if its restriction to
`Set.univ : Set ℤ` satisfies `IsLIP`. -/
def IsLIPZ (f : ℤ → ℤ) : Prop :=
  IsLIP (fun x : (Set.univ : Set ℤ) ↦ f x)

/-- Definitional unfolding of `IsLIPZ`. -/
theorem isLIPZ_def (f : ℤ → ℤ) :
    IsLIPZ f = IsLIP (fun x : (Set.univ : Set ℤ) ↦ f x) :=
  rfl

/-- Characterization of `IsLIPZ f` by agreement with an integer polynomial on every finite subset
of `ℤ`. -/
@[simp, grind =]
theorem isLIPZ_iff {f : ℤ → ℤ} :
    IsLIPZ f ↔ ∀ X : Finset ℤ, ∃ p : Polynomial ℤ, ∀ x ∈ X, f x = p.eval x := by
  rw [isLIPZ_def, isLIP_iff]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · obtain ⟨p, hp⟩ := h (X.image fun x : ℤ ↦ (⟨x, trivial⟩ : (Set.univ : Set ℤ)))
    exact ⟨p, fun x hx ↦ hp ⟨x, trivial⟩ (Finset.mem_image_of_mem _ hx)⟩
  · obtain ⟨p, hp⟩ := h (X.image Subtype.val)
    exact ⟨p, fun x hx ↦ hp (x : ℤ) (Finset.mem_image_of_mem _ hx)⟩

/-- Viewing a function on `Set.univ : Set ℤ` satisfying `IsLIP` as a function `ℤ → ℤ` preserves
the locally integer polynomial property. -/
theorem isLIPZ_of_isLIP {f : ↥(Set.univ : Set ℤ) → ℤ} (hf : IsLIP f) :
    IsLIPZ (fun x : ℤ ↦ f ⟨x, trivial⟩) :=
  hf

/-- Bundles a function `f : ℤ → ℤ` satisfying `IsLIPZ f` into an element of
`LIP (Set.univ : Set ℤ)`. -/
def toLIPUniv (f : ℤ → ℤ) (hf : IsLIPZ f) : LIP (Set.univ : Set ℤ) :=
  ⟨fun x : (Set.univ : Set ℤ) ↦ f x, mem_LIP_iff.mpr hf⟩

/-- Definitional unfolding of `toLIPUniv`. -/
theorem toLIPUniv_def (f : ℤ → ℤ) (hf : IsLIPZ f) :
    toLIPUniv f hf = ⟨fun x : (Set.univ : Set ℤ) ↦ f x, mem_LIP_iff.mpr hf⟩ :=
  rfl

@[simp, grind =]
theorem coe_toLIPUniv (f : ℤ → ℤ) (hf : IsLIPZ f) (x : (Set.univ : Set ℤ)) :
    (toLIPUniv f hf : ↥(Set.univ : Set ℤ) → ℤ) x = f x :=
  rfl

/-- The composition of two locally integer polynomial functions on `ℤ` is locally integer
polynomial. -/
theorem isLIPZ_comp {f g : ℤ → ℤ} (hf : IsLIPZ f) (hg : IsLIPZ g) : IsLIPZ (f ∘ g) := by
  classical
  rw [isLIPZ_iff] at hf hg ⊢
  intro X
  obtain ⟨q, hq⟩ := hg X
  obtain ⟨p, hp⟩ := hf (X.image g)
  refine ⟨p.comp q, fun x hx ↦ ?_⟩
  rw [Function.comp_apply, hp (g x) (Finset.mem_image_of_mem g hx), hq x hx, Polynomial.eval_comp]

/-- Composition of two elements of `LIP (Set.univ : Set ℤ)`. -/
def LIP.compUniv (f g : LIP (Set.univ : Set ℤ)) : LIP (Set.univ : Set ℤ) :=
  toLIPUniv
    ((fun x : ℤ ↦ (f : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, trivial⟩) ∘
      (fun x : ℤ ↦ (g : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, trivial⟩))
    (isLIPZ_comp (isLIPZ_of_isLIP f.2) (isLIPZ_of_isLIP g.2))

@[simp, grind =]
theorem LIP.coe_compUniv (f g : LIP (Set.univ : Set ℤ)) (x : (Set.univ : Set ℤ)) :
    (LIP.compUniv f g : ↥(Set.univ : Set ℤ) → ℤ) x =
      (f : ↥(Set.univ : Set ℤ) → ℤ) ⟨(g : ↥(Set.univ : Set ℤ) → ℤ) x, trivial⟩ :=
  rfl

/-- The left discrete derivative `(leftDiff f)(x) = f(x) - f(x - 1)` of a function `f : ℤ → ℤ`. -/
def leftDiff (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  f x - f (x - 1)

/-- Definitional unfolding of `leftDiff`. -/
theorem leftDiff_def (f : ℤ → ℤ) (x : ℤ) : leftDiff f x = f x - f (x - 1) :=
  rfl

private lemma isLIPZ_sub_one : IsLIPZ (fun x : ℤ ↦ x - 1) := by
  rw [isLIPZ_iff]
  intro X
  exact ⟨Polynomial.X - Polynomial.C 1, fun x _ ↦ by simp⟩

/-- If `f : ℤ → ℤ` is locally integer polynomial, then so is its left discrete derivative
`leftDiff f`. -/
theorem isLIPZ_leftDiff {f : ℤ → ℤ} (hf : IsLIPZ f) : IsLIPZ (leftDiff f) := by
  have hshift : IsLIPZ (fun x : ℤ ↦ f (x - 1)) := isLIPZ_comp hf isLIPZ_sub_one
  have hsub := (toLIPUniv f hf - toLIPUniv (fun x : ℤ ↦ f (x - 1)) hshift).2
  exact isLIPZ_of_isLIP hsub

/-- The left discrete derivative operator on `LIP (Set.univ : Set ℤ)`. -/
def LIP.leftDiff (f : LIP (Set.univ : Set ℤ)) : LIP (Set.univ : Set ℤ) :=
  toLIPUniv
    (Papers.arxiv_2401_17955.leftDiff (fun x : ℤ ↦ (f : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, trivial⟩))
    (isLIPZ_leftDiff (isLIPZ_of_isLIP f.2))

@[simp, grind =]
theorem LIP.coe_leftDiff (f : LIP (Set.univ : Set ℤ)) (x : (Set.univ : Set ℤ)) :
    (LIP.leftDiff f : ↥(Set.univ : Set ℤ) → ℤ) x =
      (f : ↥(Set.univ : Set ℤ) → ℤ) x - (f : ↥(Set.univ : Set ℤ) → ℤ) ⟨(x : ℤ) - 1, trivial⟩ :=
  rfl

/-! ### Central product polynomials and arbitrarily slow super-polynomial growth -/

/-- The central product polynomial `∏_{j = -r}^r (X - j)` in `Polynomial ℤ`. -/
noncomputable def centralProdPoly (r : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (Polynomial.X - Polynomial.C j)

private lemma monic_centralProdPoly (r : ℕ) : (centralProdPoly r).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C j

private lemma card_Icc_neg_natCast (r : ℕ) :
    (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
  rw [Int.card_Icc]
  omega

private lemma natDegree_centralProdPoly (r : ℕ) :
    (centralProdPoly r).natDegree = 2 * r + 1 := by
  rw [centralProdPoly,
    Polynomial.natDegree_prod_of_monic (h := fun j _ ↦ Polynomial.monic_X_sub_C j),
    Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_X_sub_C j, Finset.sum_const,
    card_Icc_neg_natCast, smul_eq_mul, mul_one]

private lemma eval_centralProdPoly_eq_zero_of_natAbs_le {r : ℕ} {x : ℤ} (hx : x.natAbs ≤ r) :
    (centralProdPoly r).eval x = 0 := by
  rw [centralProdPoly, Polynomial.eval_prod]
  have hmem : x ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
    simp only [Finset.mem_Icc]
    have habs : |x| ≤ (r : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hx
    exact abs_le.mp habs
  exact Finset.prod_eq_zero hmem (by simp)

private noncomputable def centralSeriesFun (c : ℕ → ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (x.natAbs + 1), (centralProdPoly (c i)).eval x

private lemma centralSeriesFun_eq_sum_range {c : ℕ → ℕ} (hc : StrictMono c) {x : ℤ} {N : ℕ}
    (hN : x.natAbs + 1 ≤ N) :
    centralSeriesFun c x = ∑ i ∈ Finset.range N, (centralProdPoly (c i)).eval x := by
  rw [centralSeriesFun, ← Finset.sum_subset (Finset.range_mono hN)]
  intro i hi hknot
  simp only [Finset.mem_range, not_lt] at hi hknot
  have hle : x.natAbs ≤ c i := (by omega : x.natAbs ≤ i).trans (hc.id_le i)
  rw [eval_centralProdPoly_eq_zero_of_natAbs_le hle]

private lemma centralSeriesFun_eq_sum_range_of_le {c : ℕ → ℕ} (hc : StrictMono c) {x : ℤ} {k : ℕ}
    (hk : x.natAbs ≤ c k) :
    centralSeriesFun c x = ∑ i ∈ Finset.range k, (centralProdPoly (c i)).eval x := by
  let N : ℕ := max (x.natAbs + 1) k
  rw [centralSeriesFun_eq_sum_range hc (le_max_left _ _ : x.natAbs + 1 ≤ N)]
  rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _ : k ≤ N))]
  intro i hi hknot
  simp only [Finset.mem_range, not_lt] at hi hknot
  have hle : x.natAbs ≤ c i := hk.trans (hc.monotone hknot)
  rw [eval_centralProdPoly_eq_zero_of_natAbs_le hle]

private lemma eval_sum_centralProdPoly (N : ℕ) (c : ℕ → ℕ) (x : ℤ) :
    (∑ i ∈ Finset.range N, centralProdPoly (c i)).eval x =
      ∑ i ∈ Finset.range N, (centralProdPoly (c i)).eval x := by
  change Polynomial.evalRingHom x (∑ i ∈ Finset.range N, centralProdPoly (c i)) = _
  exact map_sum (Polynomial.evalRingHom x) _ _

private lemma centralSeriesFun_isLIPZ {c : ℕ → ℕ} (hc : StrictMono c) :
    IsLIPZ (centralSeriesFun c) := by
  rw [isLIPZ_iff]
  intro X
  let N : ℕ := X.sup fun x : ℤ ↦ x.natAbs + 1
  refine ⟨∑ i ∈ Finset.range N, centralProdPoly (c i), fun x hx ↦ ?_⟩
  have hle : x.natAbs + 1 ≤ N := Finset.le_sup (f := fun x : ℤ ↦ x.natAbs + 1) hx
  rw [centralSeriesFun_eq_sum_range hc hle, eval_sum_centralProdPoly]

private noncomputable def centralSeries {c : ℕ → ℕ} (hc : StrictMono c) :
    LIP (Set.univ : Set ℤ) :=
  toLIPUniv (centralSeriesFun c) (centralSeriesFun_isLIPZ hc)

private lemma natDegree_sum_centralProdPoly {c : ℕ → ℕ} (hc : StrictMono c) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), centralProdPoly (c i)).natDegree = 2 * c k + 1 := by
  rw [Finset.sum_range_succ, add_comm]
  have hlt : (∑ i ∈ Finset.range k, centralProdPoly (c i)).degree <
      (centralProdPoly (c k)).degree := by
    rw [Polynomial.degree_eq_natDegree (monic_centralProdPoly (c k)).ne_zero,
      natDegree_centralProdPoly]
    refine (Polynomial.degree_sum_le (Finset.range k) _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Polynomial.degree_eq_natDegree (monic_centralProdPoly (c i)).ne_zero,
      natDegree_centralProdPoly]
    have hci : c i < c k := hc (Finset.mem_range.mp hi)
    exact Nat.cast_lt.mpr (by omega)
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, natDegree_centralProdPoly]

private lemma centralSeries_not_mem_range_toLIPRingHom {c : ℕ → ℕ} (hc : StrictMono c) :
    centralSeries hc ∉ (toLIPRingHom (Set.univ : Set ℤ)).range := by
  rintro ⟨p, hp⟩
  let k : ℕ := p.natDegree
  let Q : Polynomial ℤ := ∑ i ∈ Finset.range (k + 1), centralProdPoly (c i)
  have hQdeg : Q.natDegree = 2 * c k + 1 := natDegree_sum_centralProdPoly hc k
  have hk_le : k ≤ c k := hc.id_le k
  have hQp_ne : Q - p ≠ 0 := by
    intro h0
    have heq := congrArg Polynomial.natDegree (sub_eq_zero.mp h0)
    rw [hQdeg] at heq
    omega
  let S : Finset ℤ := Finset.Icc (-(c (k + 1) : ℤ)) (c (k + 1) : ℤ)
  have hroots : ∀ z ∈ S, (Q - p).eval z = 0 := by
    intro z hz
    simp only [S, Finset.mem_Icc] at hz
    have hz_le : z.natAbs ≤ c (k + 1) := by
      have habs : |z| ≤ (c (k + 1) : ℤ) := abs_le.mpr hz
      have hcast : (z.natAbs : ℤ) ≤ (c (k + 1) : ℤ) := by
        rw [Int.natCast_natAbs]
        exact habs
      exact_mod_cast hcast
    have hval := congrArg (fun g : LIP UnivZ ↦ (g : UnivZ → ℤ) ⟨z, trivial⟩) hp
    simp only [coe_toLIPRingHom_apply, centralSeries, coe_toLIPUniv] at hval
    rw [centralSeriesFun_eq_sum_range_of_le hc hz_le, ← eval_sum_centralProdPoly] at hval
    rw [Polynomial.eval_sub, ← hval, sub_self]
  have hsub : S ⊆ (Q - p).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQp_ne, Polynomial.IsRoot]
    exact hroots z hz
  have hcard1 : S.card ≤ (Q - p).roots.card := by
    calc
      S.card ≤ (Q - p).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Q - p).roots.card := Multiset.toFinset_card_le _
  have hcard2 : (Q - p).roots.card ≤ (Q - p).natDegree := Polynomial.card_roots' (Q - p)
  have hQpdeg : (Q - p).natDegree ≤ Q.natDegree := by
    refine (Polynomial.natDegree_sub_le Q p).trans (max_le le_rfl ?_)
    rw [hQdeg]
    omega
  rw [card_Icc_neg_natCast] at hcard1
  have hck : c k < c (k + 1) := hc (Nat.lt_succ_self k)
  omega

private lemma centralSeriesFun_natAbs_le_pow {c : ℕ → ℕ} (hc : StrictMono c) {k : ℕ} {z : ℤ}
    (hz2 : 2 ≤ z.natAbs) (hlo : c k ≤ z.natAbs) (hhi : z.natAbs ≤ c (k + 1)) :
    (centralSeriesFun c z).natAbs ≤ z.natAbs ^ (4 * c k + 4) := by
  rw [centralSeriesFun_eq_sum_range_of_le hc hhi]
  have h2z_pos : 1 ≤ 2 * z.natAbs := by omega
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ((centralProdPoly (c i)).eval z).natAbs ≤ (2 * z.natAbs) ^ (2 * c k + 1) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hci_le : c i ≤ c k := hc.monotone hik
    have hexp_le : 2 * c i + 1 ≤ 2 * c k + 1 := by omega
    rw [centralProdPoly, Polynomial.eval_prod, Int.natAbs_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    calc
      ∏ j ∈ Finset.Icc (-(c i : ℤ)) (c i : ℤ), (z - j).natAbs
          ≤ ∏ _j ∈ Finset.Icc (-(c i : ℤ)) (c i : ℤ), (2 * z.natAbs) := by
            refine Finset.prod_le_prod fun j hj ↦ ?_
            simp only [Finset.mem_Icc] at hj
            have hj_abs : j.natAbs ≤ c i := by
              have habs : |j| ≤ (c i : ℤ) := abs_le.mpr hj
              have hcast : (j.natAbs : ℤ) ≤ (c i : ℤ) := by
                rw [Int.natCast_natAbs]
                exact habs
              exact_mod_cast hcast
            have htri : (z - j).natAbs ≤ z.natAbs + j.natAbs := Int.natAbs_sub_le z j
            omega
      _ = (2 * z.natAbs) ^ (2 * c i + 1) := by
            rw [Finset.prod_const, card_Icc_neg_natCast]
      _ ≤ (2 * z.natAbs) ^ (2 * c k + 1) :=
            Nat.pow_le_pow_right h2z_pos hexp_le
  calc
    (∑ i ∈ Finset.range (k + 1), (centralProdPoly (c i)).eval z).natAbs
        ≤ ∑ i ∈ Finset.range (k + 1), ((centralProdPoly (c i)).eval z).natAbs :=
          Int.natAbs_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (k + 1), (2 * z.natAbs) ^ (2 * c k + 1) :=
          Finset.sum_le_sum hterm
    _ = (k + 1) * (2 * z.natAbs) ^ (2 * c k + 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (2 * z.natAbs) * (2 * z.natAbs) ^ (2 * c k + 1) := by
          have hk_le : k ≤ c k := hc.id_le k
          exact Nat.mul_le_mul_right _ (by omega)
    _ = (2 * z.natAbs) ^ (2 * c k + 2) := by
          rw [← pow_succ']
    _ ≤ (z.natAbs ^ 2) ^ (2 * c k + 2) := by
          refine Nat.pow_le_pow_left ?_ _
          nlinarith
    _ = z.natAbs ^ (4 * c k + 4) := by
          rw [← pow_mul]
          congr 1
          omega

private lemma abs_centralSeriesFun_lt_rpow {c : ℕ → ℕ} (hc : StrictMono c) {τ : ℕ → ℝ} {k : ℕ}
    {z : ℤ} (hz2 : 2 ≤ z.natAbs) (hlo : c k ≤ z.natAbs) (hhi : z.natAbs ≤ c (k + 1))
    (hτ : 4 * (c k : ℝ) + 4 < τ z.natAbs) :
    |(centralSeriesFun c z : ℝ)| < (|z| : ℝ) ^ τ z.natAbs := by
  have hnat := centralSeriesFun_natAbs_le_pow hc hz2 hlo hhi
  have hlhs : |(centralSeriesFun c z : ℝ)| = ((centralSeriesFun c z).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hrhs : (|z| : ℝ) = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hreal1 : |(centralSeriesFun c z : ℝ)| ≤ (|z| : ℝ) ^ (4 * c k + 4) := by
    have hcast : ((centralSeriesFun c z).natAbs : ℝ) ≤
        ((z.natAbs ^ (4 * c k + 4) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hlhs, hrhs]
    simpa [Nat.cast_pow] using hcast
  have hz_gt_one : (1 : ℝ) < (|z| : ℝ) := by
    have hcast : ((2 : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast hz2
    rw [hrhs]
    push_cast at hcast
    linarith
  have hexp : (((4 * c k + 4 : ℕ) : ℝ)) < τ z.natAbs := by
    push_cast
    exact hτ
  calc
    |(centralSeriesFun c z : ℝ)| ≤ (|z| : ℝ) ^ (4 * c k + 4) := hreal1
    _ = (|z| : ℝ) ^ (((4 * c k + 4 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    _ < (|z| : ℝ) ^ τ z.natAbs := Real.rpow_lt_rpow_of_exponent_lt hz_gt_one hexp

private def iterStepPair {U : Set ℤ} (step : ℕ → U) : ℕ → U × ℕ
  | 0 => (step 1, 1)
  | k + 1 =>
    let c_next := ((iterStepPair step k).1 : ℤ).natAbs + 1
    (step c_next, c_next)

private lemma exists_infinite_seq_and_cutoff {U : Set ℤ} (hU : U.Infinite) {τ : ℕ → ℝ}
    (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop) :
    ∃ (u : ℕ → U) (c : ℕ → ℕ),
      StrictMono c ∧
      ∀ k : ℕ,
        2 ≤ (u k : ℤ).natAbs ∧
        c k + 1 ≤ (u k : ℤ).natAbs ∧
        c (k + 1) = (u k : ℤ).natAbs + 1 ∧
        4 * (c k : ℝ) + 4 < τ (u k : ℤ).natAbs := by
  have hstep : ∀ m : ℕ, ∃ z : U,
      2 ≤ (z : ℤ).natAbs ∧ m + 1 ≤ (z : ℤ).natAbs ∧ 4 * (m : ℝ) + 4 < τ (z : ℤ).natAbs := by
    intro m
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hτ (4 * (m : ℝ) + 5))
    let M : ℕ := max (max 2 (m + 1)) N
    have hdiff : (U \ (Set.Icc (-(M : ℤ)) (M : ℤ))).Infinite :=
      hU.sdiff (Set.finite_Icc _ _)
    obtain ⟨x, hxU, hxnot⟩ := hdiff.nonempty
    simp only [Set.mem_Icc, not_and, not_le] at hxnot
    have hM_lt : M < x.natAbs := by
      by_cases hneg : -(M : ℤ) ≤ x
      · have hgt := hxnot hneg
        have hcast : (M : ℤ) < (x.natAbs : ℤ) := by
          rw [Int.natCast_natAbs]
          exact lt_of_lt_of_le hgt (le_abs_self x)
        exact_mod_cast hcast
      · push Not at hneg
        have hcast : (M : ℤ) < (x.natAbs : ℤ) := by
          rw [Int.natCast_natAbs]
          have habs : (M : ℤ) < -x := by omega
          exact lt_of_lt_of_le habs (neg_le_abs x)
        exact_mod_cast hcast
    refine ⟨⟨x, hxU⟩, ?_, ?_, ?_⟩
    · exact le_trans (le_trans (le_max_left 2 (m + 1)) (le_max_left _ N)) hM_lt.le
    · exact le_trans (le_trans (le_max_right 2 (m + 1)) (le_max_left _ N)) hM_lt.le
    · have hN_le : N ≤ x.natAbs := le_trans (le_max_right _ N) hM_lt.le
      linarith [hN x.natAbs hN_le]
  choose chooseU hchooseU using hstep
  let u : ℕ → U := fun k ↦ (iterStepPair chooseU k).1
  let c : ℕ → ℕ := fun k ↦ (iterStepPair chooseU k).2
  have hc_succ : ∀ k : ℕ, c (k + 1) = (u k : ℤ).natAbs + 1 := fun _ ↦ rfl
  have hu_prop : ∀ k : ℕ,
      2 ≤ (u k : ℤ).natAbs ∧ c k + 1 ≤ (u k : ℤ).natAbs ∧
        4 * (c k : ℝ) + 4 < τ (u k : ℤ).natAbs := by
    intro k
    cases k with
    | zero => exact hchooseU 1
    | succ k => exact hchooseU (((iterStepPair chooseU k).1 : ℤ).natAbs + 1)
  have hc_mono : StrictMono c := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [hc_succ k]
    have hck := (hu_prop k).2.1
    omega
  exact ⟨u, c, hc_mono, fun k ↦
    ⟨(hu_prop k).1, (hu_prop k).2.1, hc_succ k, (hu_prop k).2.2⟩⟩

/-- For any infinite subset `U ⊆ ℤ` and any sequence `τ : ℕ → ℝ` diverging to `+∞`, there exist
`f : LIP U` not belonging to the image of `Polynomial ℤ` and an infinite subset `X : Set U` such
that `0 < |(x : ℤ)|` and `|f(x)| < |(x : ℤ)| ^ τ(|(x : ℤ)|)` for all `x ∈ X`. -/
theorem exists_not_mem_range_toLIPRingHom_abs_lt_rpow {U : Set ℤ} (hU : U.Infinite)
    {τ : ℕ → ℝ} (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop) :
    ∃ (f : LIP U) (X : Set U),
      f ∉ (toLIPRingHom U).range ∧ X.Infinite ∧
        ∀ x ∈ X, 0 < |(x : ℤ)| ∧
          |((f : U → ℤ) x : ℝ)| < (|(x : ℤ)| : ℝ) ^ τ (x : ℤ).natAbs := by
  obtain ⟨u, c, hc, hprop⟩ := exists_infinite_seq_and_cutoff hU hτ
  let g : LIP UnivZ := centralSeries hc
  let f : LIP U := restrictUniv g
  let X : Set U := Set.range u
  have hf_not_poly : f ∉ (toLIPRingHom U).range := by
    rintro ⟨p, hp⟩
    have hrest : restrictUniv (toLIPRingHom UnivZ p) = toLIPRingHom U p :=
      LIP.ext fun _ ↦ rfl
    have hg_eq : g = toLIPRingHom UnivZ p :=
      restrictUniv_injective hU (hp.symm.trans hrest.symm)
    exact centralSeries_not_mem_range_toLIPRingHom hc ⟨p, hg_eq.symm⟩
  have hu_inj : Function.Injective u := by
    have hmono : StrictMono (fun k : ℕ ↦ (u k : ℤ).natAbs) := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      have h1 := (hprop k).2.2.1
      have h2 := (hprop (k + 1)).2.1
      omega
    intro j k hjk
    exact hmono.injective (congrArg (fun z : U ↦ (z : ℤ).natAbs) hjk)
  refine ⟨f, X, hf_not_poly, Set.infinite_range_of_injective hu_inj, ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨hz2, hlo, hhi, hτk⟩ := hprop k
  refine ⟨?_, ?_⟩
  · have hpos : (2 : ℤ) ≤ |(u k : ℤ)| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz2
    omega
  · have hlo' : c k ≤ (u k : ℤ).natAbs := by omega
    have hhi' : (u k : ℤ).natAbs ≤ c (k + 1) := by omega
    have hval : ((f : U → ℤ) (u k) : ℝ) = (centralSeriesFun c (u k : ℤ) : ℝ) := by
      simp only [f, g, coe_restrictUniv_apply, centralSeries, coe_toLIPUniv]
    rw [hval]
    exact abs_centralSeriesFun_lt_rpow hc hz2 hlo' hhi' hτk

/-- For any sequence `τ : ℕ → ℝ` diverging to `+∞`, there exist `f : LIP (Set.univ : Set ℤ)` not
belonging to the image of `Polynomial ℤ` and an infinite subset `X : Set ℤ` such that `0 < |x|`
and `|f(x)| < |x| ^ τ(|x|)` for all `x ∈ X`. -/
theorem exists_not_mem_range_toLIPRingHom_univ_abs_lt_rpow {τ : ℕ → ℝ}
    (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop) :
    ∃ (f : LIP (Set.univ : Set ℤ)) (X : Set ℤ),
      f ∉ (toLIPRingHom (Set.univ : Set ℤ)).range ∧ X.Infinite ∧
        ∀ x ∈ X, 0 < |x| ∧
          |((f : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, trivial⟩ : ℝ)| < (|x| : ℝ) ^ τ x.natAbs := by
  obtain ⟨f, X, hf, hX, hbound⟩ :=
    exists_not_mem_range_toLIPRingHom_abs_lt_rpow (Set.infinite_univ : UnivZ.Infinite) hτ
  refine ⟨f, Subtype.val '' X, hf, hX.image Subtype.coe_injective.injOn, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hbound x hx

/-! ### Factorial lower bound on `{0, ..., d}` for degree-`d` integer polynomials -/

private lemma natAbs_iterate_leftDiff_le (k : ℕ) (g : ℤ → ℤ) (x : ℤ) (B : ℕ)
    (hB : ∀ y : ℤ, x - (k : ℤ) ≤ y → y ≤ x → (g y).natAbs ≤ B) :
    ((leftDiff^[k]) g x).natAbs ≤ 2 ^ k * B := by
  induction k generalizing g B with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact hB x (by omega) le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep := ih (leftDiff g) (2 * B) fun y hlo hhi ↦ by
      have h1 : (g y).natAbs ≤ B := hB y (by omega) hhi
      have h2 : (g (y - 1)).natAbs ≤ B := hB (y - 1) (by omega) (by omega)
      have htri : (g y - g (y - 1)).natAbs ≤ (g y).natAbs + (g (y - 1)).natAbs :=
        Int.natAbs_sub_le _ _
      rw [leftDiff_def]
      omega
    calc
      ((leftDiff^[k]) (leftDiff g) x).natAbs ≤ 2 ^ k * (2 * B) := hstep
      _ = 2 ^ (k + 1) * B := by ring

private noncomputable def polyDiff (p : Polynomial ℤ) : Polynomial ℤ :=
  p - p.comp (Polynomial.X - Polynomial.C 1)

private lemma eval_polyDiff (p : Polynomial ℤ) (x : ℤ) :
    (polyDiff p).eval x = leftDiff (fun z ↦ p.eval z) x := by
  simp [polyDiff, leftDiff_def, Polynomial.eval_comp]

private lemma eval_iterate_polyDiff (k : ℕ) (p : Polynomial ℤ) (x : ℤ) :
    ((polyDiff^[k]) p).eval x = (leftDiff^[k]) (fun z ↦ p.eval z) x := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    have hfun : (fun z ↦ (polyDiff p).eval z) = leftDiff (fun z ↦ p.eval z) :=
      funext (eval_polyDiff p)
    rw [hfun]

private lemma polyDiff_C (c : ℤ) : polyDiff (Polynomial.C c) = 0 := by
  simp [polyDiff]

private lemma polyDiff_add (p q : Polynomial ℤ) : polyDiff (p + q) = polyDiff p + polyDiff q := by
  simp only [polyDiff, Polynomial.add_comp]
  ring

private lemma polyDiff_C_mul (c : ℤ) (p : Polynomial ℤ) :
    polyDiff (Polynomial.C c * p) = Polynomial.C c * polyDiff p := by
  simp only [polyDiff, Polynomial.mul_comp, Polynomial.C_comp]
  ring

private lemma iterate_polyDiff_add (k : ℕ) (p q : Polynomial ℤ) :
    (polyDiff^[k]) (p + q) = (polyDiff^[k]) p + (polyDiff^[k]) q := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      polyDiff_add, ih]

private lemma iterate_polyDiff_C_mul (k : ℕ) (c : ℤ) (p : Polynomial ℤ) :
    (polyDiff^[k]) (Polynomial.C c * p) = Polynomial.C c * (polyDiff^[k]) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, polyDiff_C_mul, ih]

private lemma polyDiff_X_pow_succ (n : ℕ) :
    ∃ r : Polynomial ℤ, r.degree < (n : WithBot ℕ) ∧
      polyDiff (Polynomial.X ^ (n + 1)) =
        Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X ^ n + r := by
  have hsub : Polynomial.X - Polynomial.C (1 : ℤ) = Polynomial.X + Polynomial.C (-1 : ℤ) := by
    simp [sub_eq_add_neg]
  have hcomp : (Polynomial.X ^ (n + 1)).comp (Polynomial.X - Polynomial.C (1 : ℤ)) =
      (Polynomial.X + Polynomial.C (-1 : ℤ)) ^ (n + 1) := by
    rw [Polynomial.pow_comp, Polynomial.X_comp, hsub]
  rw [polyDiff, hcomp, add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right, C_neg, C_1]
  refine ⟨-(∑ i ∈ Finset.range n,
    Polynomial.X ^ i * Polynomial.C (-1 : ℤ) ^ (n + 1 - i) * ((n + 1).choose i : Polynomial ℤ)),
    ?_, ?_⟩
  · rw [Polynomial.degree_neg]
    refine (Polynomial.degree_sum_le (Finset.range n) _).trans_lt ?_
    refine (Finset.sup_lt_iff (by exact WithBot.bot_lt_coe n)).mpr fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    calc
      (Polynomial.X ^ i * Polynomial.C (-1 : ℤ) ^ (n + 1 - i) *
          ((n + 1).choose i : Polynomial ℤ)).degree
          ≤ (Polynomial.X ^ i * Polynomial.C (-1 : ℤ) ^ (n + 1 - i)).degree +
              ((n + 1).choose i : Polynomial ℤ).degree :=
            Polynomial.degree_mul_le _ _
      _ ≤ ((Polynomial.X ^ i).degree + (Polynomial.C (-1 : ℤ) ^ (n + 1 - i)).degree) + 0 := by
            gcongr
            · exact Polynomial.degree_mul_le _ _
            · exact Polynomial.degree_natCast_le _
      _ ≤ ((i : WithBot ℕ) + 0) + 0 := by
            gcongr
            · exact Polynomial.degree_X_pow_le i
            · rw [← map_pow]
              exact Polynomial.degree_C_le
      _ = (i : WithBot ℕ) := by simp
      _ < (n : WithBot ℕ) := Nat.cast_lt.mpr hin
  · simp only [C_neg, C_1, map_add, map_natCast, Nat.cast_add, Nat.cast_one]
    ring

private lemma iterate_polyDiff_eq_C_factorial_mul_coeff (d : ℕ) (p : Polynomial ℤ)
    (hp : p.degree ≤ (d : WithBot ℕ)) :
    (polyDiff^[d]) p = Polynomial.C ((d.factorial : ℤ) * p.coeff d) := by
  induction d generalizing p with
  | zero =>
    rw [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact Polynomial.eq_C_of_degree_le_zero hp
  | succ d ih =>
    let q : Polynomial ℤ := p.erase (d + 1)
    have hsplit : p = q + Polynomial.C (p.coeff (d + 1)) * Polynomial.X ^ (d + 1) := by
      rw [add_comm, Polynomial.C_mul_X_pow_eq_monomial]
      exact (Polynomial.monomial_add_erase p (d + 1)).symm
    have hq_coeff : q.coeff (d + 1) = 0 := Finsupp.erase_same
    have hq_deg : q.degree ≤ (d : WithBot ℕ) := by
      have hq_le : q.degree ≤ ((d + 1 : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_erase_le p (d + 1)).trans hp
      have hq_lt : q.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [Polynomial.degree_eq_natDegree hq0] at hq_le ⊢
          have hle : q.natDegree ≤ d + 1 := WithBot.coe_le_coe.mp hq_le
          refine WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hle fun heq ↦ ?_)
          have hlc : q.leadingCoeff = 0 := by
            rw [Polynomial.leadingCoeff, Nat.cast_inj.mp heq, hq_coeff]
          exact hq0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [Polynomial.degree_eq_natDegree hq0] at hq_lt ⊢
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hq_lt))
    obtain ⟨r, hr_deg, hr_eq⟩ := polyDiff_X_pow_succ d
    have hq_vanish : (polyDiff^[d + 1]) q = 0 := by
      rw [Function.iterate_succ_apply', ih q hq_deg, polyDiff_C]
    have hX_step : (polyDiff^[d + 1]) (Polynomial.X ^ (d + 1)) =
        Polynomial.C (((d + 1).factorial : ℤ)) := by
      rw [Function.iterate_succ_apply, hr_eq]
      have hsum_deg : (Polynomial.C ((d + 1 : ℕ) : ℤ) * Polynomial.X ^ d + r).degree ≤
          (d : WithBot ℕ) := by
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_ hr_deg.le)
        calc
          (Polynomial.C ((d + 1 : ℕ) : ℤ) * Polynomial.X ^ d).degree
              ≤ (Polynomial.C ((d + 1 : ℕ) : ℤ)).degree + (Polynomial.X ^ d).degree :=
                Polynomial.degree_mul_le _ _
          _ ≤ 0 + (d : WithBot ℕ) := by
                gcongr
                · exact Polynomial.degree_C_le
                · exact Polynomial.degree_X_pow_le d
          _ = (d : WithBot ℕ) := zero_add _
      rw [ih _ hsum_deg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        mul_one, Polynomial.coeff_eq_zero_of_degree_lt hr_deg, add_zero, Nat.factorial_succ]
      push_cast
      rw [mul_comm]
    have hp_coeff : (q + Polynomial.C (p.coeff (d + 1)) * Polynomial.X ^ (d + 1)).coeff (d + 1) =
        p.coeff (d + 1) := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        hq_coeff, zero_add]
    rw [hsplit, iterate_polyDiff_add, iterate_polyDiff_C_mul, hq_vanish, zero_add, hX_step,
      ← map_mul, mul_comm, hp_coeff]

/-- For any nonzero integer polynomial `p` of natural degree `d`, there exists `x ∈ {0, ..., d}`
such that `d! ≤ 2^d * |p(x)|`. -/
theorem exists_mem_Icc_factorial_le_two_pow_mul_natAbs_eval {p : Polynomial ℤ} (hp : p ≠ 0)
    {d : ℕ} (hd : p.natDegree = d) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ d ∧ d.factorial ≤ 2 ^ d * (p.eval x).natAbs := by
  have hnonempty : (Finset.Icc (0 : ℤ) (d : ℤ)).Nonempty :=
    ⟨0, Finset.left_mem_Icc.mpr (Nat.cast_nonneg d)⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    Finset.exists_max_image (Finset.Icc (0 : ℤ) (d : ℤ)) (fun y : ℤ ↦ (p.eval y).natAbs) hnonempty
  simp only [Finset.mem_Icc] at hx₀_mem
  refine ⟨x₀, hx₀_mem.1, hx₀_mem.2, ?_⟩
  have hdeg : p.degree ≤ (d : WithBot ℕ) := by
    rw [← hd]
    exact Polynomial.degree_le_natDegree
  have hiter : ((polyDiff^[d]) p).eval (d : ℤ) = (d.factorial : ℤ) * p.coeff d := by
    rw [iterate_polyDiff_eq_C_factorial_mul_coeff d p hdeg, Polynomial.eval_C]
  have hcoeff_ne : p.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlb : d.factorial ≤ ((leftDiff^[d]) (fun z ↦ p.eval z) (d : ℤ)).natAbs := by
    rw [← eval_iterate_polyDiff, hiter, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hcoeff_ne)
  have hub : ((leftDiff^[d]) (fun z ↦ p.eval z) (d : ℤ)).natAbs ≤
      2 ^ d * (p.eval x₀).natAbs := by
    refine natAbs_iterate_leftDiff_le d (fun z ↦ p.eval z) (d : ℤ) (p.eval x₀).natAbs ?_
    intro y hlo hhi
    exact hx₀_max y (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
  exact hlb.trans hub

/-- Real-valued form of `exists_mem_Icc_factorial_le_two_pow_mul_natAbs_eval`: for any nonzero
integer polynomial `p` of natural degree `d`, there exists `x ∈ {0, ..., d}` with
`d! / 2^d ≤ |p(x)|`. -/
theorem exists_mem_Icc_factorial_div_two_pow_le_abs_eval {p : Polynomial ℤ} (hp : p ≠ 0)
    {d : ℕ} (hd : p.natDegree = d) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ d ∧ (d.factorial : ℝ) / (2 : ℝ) ^ d ≤ |((p.eval x : ℤ) : ℝ)| := by
  obtain ⟨x, hx0, hxd, hbound⟩ := exists_mem_Icc_factorial_le_two_pow_mul_natAbs_eval hp hd
  refine ⟨x, hx0, hxd, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hcast : ((d.factorial : ℕ) : ℝ) ≤ ((2 ^ d * (p.eval x).natAbs : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hrhs : |((p.eval x : ℤ) : ℝ)| = (((p.eval x).natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hrhs, mul_comm]
  simpa [Nat.cast_mul, Nat.cast_pow] using hcast

/-! ### Sharp global growth threshold for `LIP Set.univ` -/

private def stdEnumFun : ℕ → ℤ
  | 0 => 0
  | n + 1 => if n % 2 = 0 then ((n / 2 + 1 : ℕ) : ℤ) else -((n / 2 + 1 : ℕ) : ℤ)

private def stdEnumInvFun : ℤ → ℕ
  | (0 : ℕ) => 0
  | (m + 1 : ℕ) => 2 * m + 1
  | Int.negSucc m => 2 * m + 2

private def stdEnum : ℕ ≃ UnivZ where
  toFun n := ⟨stdEnumFun n, trivial⟩
  invFun z := stdEnumInvFun (z : ℤ)
  left_inv n := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [stdEnumFun]
      split_ifs with h
      · simp only [stdEnumInvFun]
        omega
      · have hcast : -((n / 2 + 1 : ℕ) : ℤ) = Int.negSucc (n / 2) := by omega
        rw [hcast]
        simp only [stdEnumInvFun]
        omega
  right_inv z := by
    rcases z with ⟨z, hz⟩
    apply Subtype.ext
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ m =>
        simp only [stdEnumInvFun, stdEnumFun]
        have hmod : (2 * m) % 2 = 0 := by omega
        have hdiv : (2 * m) / 2 = m := by omega
        simp [hmod, hdiv]
    | negSucc m =>
      simp only [stdEnumInvFun, stdEnumFun]
      have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      change -((m + 1 : ℕ) : ℤ) = Int.negSucc m
      omega

private lemma stdEnum_zero : (stdEnum 0 : ℤ) = 0 :=
  rfl

private lemma stdEnum_two_mul_add_one (m : ℕ) : (stdEnum (2 * m + 1) : ℤ) = (m + 1 : ℤ) := by
  change stdEnumFun (2 * m + 1) = (m + 1 : ℤ)
  simp only [stdEnumFun]
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hmod, hdiv]

private lemma stdEnum_two_mul_add_two (m : ℕ) : (stdEnum (2 * m + 2) : ℤ) = -((m + 1 : ℤ)) := by
  change stdEnumFun (2 * m + 2) = -((m + 1 : ℤ))
  simp only [stdEnumFun]
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [hdiv]

private noncomputable def stdInitSet (i : ℕ) : Finset UnivZ :=
  (Finset.range i).image stdEnum

private lemma card_stdInitSet (i : ℕ) : (stdInitSet i).card = i := by
  rw [stdInitSet, Finset.card_image_of_injective _ stdEnum.injective, Finset.card_range]

private lemma stdInitSet_succ (i : ℕ) :
    stdInitSet (i + 1) = insert (stdEnum i) (stdInitSet i) := by
  rw [stdInitSet, Finset.range_add_one, Finset.image_insert, stdInitSet]

private lemma notMem_stdInitSet (i : ℕ) : stdEnum i ∉ stdInitSet i := by
  simp only [stdInitSet, Finset.mem_image, Finset.mem_range, not_exists, not_and]
  intro j hj hEq
  exact hj.ne (stdEnum.injective hEq)

private lemma exists_interval_stdInitSet {i : ℕ} (hi : 1 ≤ i) :
    ∃ a : ℤ,
      (∀ k : ℤ, 0 ≤ k → k ≤ ((i - 1 : ℕ) : ℤ) → (⟨a + k, trivial⟩ : UnivZ) ∈ stdInitSet i) ∧
      ∀ x ∈ stdInitSet i, 2 * (x : ℤ).natAbs ≤ i := by
  have hiff : ∀ n : ℕ, 1 ≤ n → ∀ z : ℤ,
      (⟨z, trivial⟩ : UnivZ) ∈ stdInitSet n ↔
        -(((n - 1) / 2 : ℕ) : ℤ) ≤ z ∧ z ≤ ((n / 2 : ℕ) : ℤ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      intro z
      rcases eq_or_ne n 0 with rfl | hn0
      · have h1 : stdInitSet 1 = {stdEnum 0} := by
          rw [stdInitSet_succ, stdInitSet, Finset.range_zero, Finset.image_empty, insert_empty_eq]
        rw [h1, Finset.mem_singleton, Subtype.ext_iff, stdEnum_zero]
        dsimp
        omega
      · rw [stdInitSet_succ, Finset.mem_insert, Subtype.ext_iff, ih (by omega)]
        rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_pos : 1 ≤ m := by omega
          have hval : (stdEnum n : ℤ) = -(m : ℤ) := by
            rw [show n = 2 * (m - 1) + 2 by omega, stdEnum_two_mul_add_two]
            omega
          rw [hval]
          have hdiv1 : (n - 1) / 2 = m - 1 := by omega
          have hdiv2 : n / 2 = m := by omega
          have hdiv3 : (n + 1 - 1) / 2 = m := by omega
          have hdiv4 : (n + 1) / 2 = m := by omega
          rw [hdiv1, hdiv2, hdiv3, hdiv4]
          dsimp
          omega
        · have hval : (stdEnum n : ℤ) = (m + 1 : ℤ) := by
            rw [hm, stdEnum_two_mul_add_one]
          rw [hval]
          have hdiv1 : (n - 1) / 2 = m := by omega
          have hdiv2 : n / 2 = m := by omega
          have hdiv3 : (n + 1 - 1) / 2 = m := by omega
          have hdiv4 : (n + 1) / 2 = m + 1 := by omega
          rw [hdiv1, hdiv2, hdiv3, hdiv4]
          dsimp
          omega
  refine ⟨-(((i - 1) / 2 : ℕ) : ℤ), fun k hk0 hki ↦ ?_, fun x hx ↦ ?_⟩
  · refine (hiff i hi _).mpr ⟨by omega, ?_⟩
    have hsum : ((i - 1 : ℕ) : ℤ) = (((i - 1) / 2 : ℕ) : ℤ) + ((i / 2 : ℕ) : ℤ) := by omega
    omega
  · obtain ⟨hlo, hhi⟩ := (hiff i hi (x : ℤ)).mp hx
    have habs : ((x : ℤ).natAbs : ℤ) ≤ ((i / 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr ⟨by omega, by omega⟩
    have hnat : (x : ℤ).natAbs ≤ i / 2 := by exact_mod_cast habs
    omega

private lemma factorial_div_two_pow_mono_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a.factorial : ℝ) / (2 : ℝ) ^ a ≤ (b.factorial : ℝ) / (2 : ℝ) ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      refine (ih hab').trans ?_
      rw [Nat.factorial_succ, pow_succ', Nat.cast_mul]
      have hb2 : (2 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ b + 1)
      have h1 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) / 2 := by linarith
      calc
        (b.factorial : ℝ) / (2 : ℝ) ^ b
            = 1 * ((b.factorial : ℝ) / (2 : ℝ) ^ b) := (one_mul _).symm
        _ ≤ (((b + 1 : ℕ) : ℝ) / 2) * ((b.factorial : ℝ) / (2 : ℝ) ^ b) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) / (2 * (2 : ℝ) ^ b) := by ring

private lemma two_pow_le_factorial_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    2 ^ m ≤ m.factorial := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 3 with rfl | hm3
    · decide
    · have hm4 : 4 ≤ m := by omega
      rw [pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) (ih hm4)

private lemma factorial_div_two_pow_le_of_four_le {a b : ℕ} (hb : 4 ≤ b) (hab : a ≤ b) :
    (a.factorial : ℝ) / (2 : ℝ) ^ a ≤ (b.factorial : ℝ) / (2 : ℝ) ^ b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h4 : ((Nat.factorial 0 : ℕ) : ℝ) / (2 : ℝ) ^ 0 ≤
        ((Nat.factorial 4 : ℕ) : ℝ) / (2 : ℝ) ^ 4 := by
      norm_num [Nat.factorial]
    exact h4.trans (factorial_div_two_pow_mono_of_one_le (by decide) hb)
  · exact factorial_div_two_pow_mono_of_one_le ha hab

private lemma half_le_factorial_div_two_pow_of_five_le {m : ℕ} (hm : 5 ≤ m) :
    (m : ℝ) / 2 ≤ (m.factorial : ℝ) / (2 : ℝ) ^ m := by
  have hprev_nat : 2 ^ (m - 1) ≤ (m - 1).factorial :=
    two_pow_le_factorial_of_four_le (by omega)
  have hprev : (2 : ℝ) ^ (m - 1) ≤ ((m - 1).factorial : ℝ) := by
    exact_mod_cast hprev_nat
  have hfac : m.factorial = m * (m - 1).factorial := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp [pow_succ']
  rw [div_le_div_iff₀ (by positivity) (by positivity), hpow, hfac, Nat.cast_mul]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- If `f : LIP (Set.univ : Set ℤ)` satisfies `|f(x)| < (2|x| - 1)! / 2^{2|x| - 1}` for all but
finitely many `x : ℤ`, then `f` is the restriction of an integer polynomial. -/
theorem mem_range_toLIPRingHom_univ_of_cofinite_abs_lt (f : LIP (Set.univ : Set ℤ))
    (hgrowth : {x : (Set.univ : Set ℤ) |
      (((2 * (x : ℤ).natAbs - 1).factorial : ℝ) / (2 : ℝ) ^ (2 * (x : ℤ).natAbs - 1)) ≤
        |((f : ↥(Set.univ : Set ℤ) → ℤ) x : ℝ)|}.Finite) :
    f ∈ (toLIPRingHom (Set.univ : Set ℤ)).range := by
  by_contra hnot_poly
  let P : ℕ → Polynomial ℤ := fun i ↦ interpIntPoly f (stdInitSet i)
  let c : ℕ → ℤ := fun i ↦ (P i).coeff (i - 1)
  have hP_succ : ∀ i : ℕ,
      P (i + 1) = P i + Polynomial.C (c (i + 1)) *
        ∏ z ∈ stdInitSet i, (Polynomial.X - Polynomial.C (z : ℤ)) := by
    intro i
    have hins := interpIntPoly_insert_eq_coeff f (notMem_stdInitSet i)
    rw [← stdInitSet_succ, card_stdInitSet] at hins
    simpa [P, c] using hins
  let I_good : Set ℕ := {i : ℕ | 6 ≤ i ∧ c i ≠ 0}
  have hI_inf : I_good.Infinite := by
    by_contra hI_fin
    rw [Set.not_infinite] at hI_fin
    let N : ℕ := max 6 ((hI_fin.toFinset.sup id) + 1)
    have hc_zero : ∀ i ≥ N, c i = 0 := by
      intro i hi
      by_contra hne
      have hmem : i ∈ hI_fin.toFinset := hI_fin.mem_toFinset.mpr ⟨by omega, hne⟩
      have hle := Finset.le_sup (f := id) hmem
      simp only [id_eq] at hle
      omega
    have hP_const : ∀ k : ℕ, P (N + k) = P N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, hP_succ (N + k), hc_zero (N + k + 1) (by omega), Polynomial.C_0,
          zero_mul, add_zero, ih]
    refine hnot_poly ⟨P N, LIP.ext fun x ↦ ?_⟩
    let k : ℕ := stdEnum.symm x + 1
    have hx_mem : x ∈ stdInitSet (N + k) := by
      rw [stdInitSet, Finset.mem_image]
      exact ⟨stdEnum.symm x, Finset.mem_range.mpr (by omega), stdEnum.apply_symm_apply x⟩
    simp only [coe_toLIPRingHom_apply]
    change (P N).eval (x : ℤ) = (f : UnivZ → ℤ) x
    rw [← hP_const k]
    exact eval_interpIntPoly_of_mem f hx_mem
  let S_bad : Set UnivZ :=
    {x : UnivZ |
      (((2 * (x : ℤ).natAbs - 1).factorial : ℝ) / (2 : ℝ) ^ (2 * (x : ℤ).natAbs - 1)) ≤
        |((f : UnivZ → ℤ) x : ℝ)|}
  have hex_bad : ∀ i ∈ I_good, ∃ x ∈ S_bad,
      (((i - 1).factorial : ℝ) / (2 : ℝ) ^ (i - 1)) ≤ |((f : UnivZ → ℤ) x : ℝ)| := by
    rintro i ⟨hi6, hci⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hci ⊢
    let M : Polynomial ℤ := ∏ z ∈ stdInitSet m, (Polynomial.X - Polynomial.C (z : ℤ))
    have hM_monic : M.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C (z : ℤ)
    have hM_deg : M.natDegree = m := by
      rw [show M = ∏ z ∈ stdInitSet m, (Polynomial.X - Polynomial.C (z : ℤ)) from rfl,
        Polynomial.natDegree_prod_of_monic (stdInitSet m)
          (fun z : UnivZ ↦ Polynomial.X - Polynomial.C (z : ℤ))
          (fun z _ ↦ Polynomial.monic_X_sub_C (z : ℤ)),
        Finset.sum_congr rfl fun (z : UnivZ) _ ↦ Polynomial.natDegree_X_sub_C (z : ℤ),
        Finset.sum_const, card_stdInitSet, smul_eq_mul, mul_one]
    have hPm_deg : (P m).degree < (m : WithBot ℕ) := by
      simpa [P, card_stdInitSet] using degree_interpIntPoly_lt f (stdInitSet m)
    have hPm_coeff : (P m).coeff m = 0 := Polynomial.coeff_eq_zero_of_degree_lt hPm_deg
    have hM_coeff : M.coeff m = 1 := by
      rw [← hM_deg, Polynomial.coeff_natDegree, hM_monic.leadingCoeff]
    have hP_coeff : (P (m + 1)).coeff m = c (m + 1) := by
      rw [hP_succ m]
      change (P m + Polynomial.C (c (m + 1)) * M).coeff m = c (m + 1)
      rw [Polynomial.coeff_add, hPm_coeff, zero_add, Polynomial.coeff_C_mul, hM_coeff, mul_one]
    have hP_ne : P (m + 1) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hP_coeff
      exact hci hP_coeff.symm
    have hP_natDeg : (P (m + 1)).natDegree = m := by
      apply le_antisymm
      · have hlt : (P (m + 1)).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
          simpa [P, card_stdInitSet] using degree_interpIntPoly_lt f (stdInitSet (m + 1))
        rw [Polynomial.degree_eq_natDegree hP_ne] at hlt
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hP_coeff]
        exact hci
    obtain ⟨a, ha_int, ha_bound⟩ := exists_interval_stdInitSet (by omega : 1 ≤ m + 1)
    simp only [Nat.add_sub_cancel] at ha_int
    let q : Polynomial ℤ := (P (m + 1)).comp (Polynomial.X + Polynomial.C a)
    have hshift_monic : (Polynomial.X + Polynomial.C a).Monic := Polynomial.monic_X_add_C a
    have hshift_deg : (Polynomial.X + Polynomial.C a).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_X_add_C]
      exact one_ne_zero
    have hq_ne : q ≠ 0 := by
      intro h0
      have hlc := congrArg Polynomial.leadingCoeff h0
      rw [Polynomial.leadingCoeff_comp hshift_deg, hshift_monic.leadingCoeff, one_pow,
        mul_one, Polynomial.leadingCoeff_zero] at hlc
      exact hP_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
    have hq_deg : q.natDegree = m := by
      rw [Polynomial.natDegree_comp, hP_natDeg, Polynomial.natDegree_X_add_C, mul_one]
    obtain ⟨k, hk0, hkm, hk_bound⟩ := exists_mem_Icc_factorial_div_two_pow_le_abs_eval hq_ne hq_deg
    let x : UnivZ := ⟨a + k, trivial⟩
    have hx_mem : x ∈ stdInitSet (m + 1) := ha_int k hk0 hkm
    have hx_eval : (f : UnivZ → ℤ) x = q.eval k := by
      have hev := eval_interpIntPoly_of_mem f hx_mem
      change (P (m + 1)).eval (a + k) = (f : UnivZ → ℤ) x at hev
      rw [← hev, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        add_comm]
    have h_ab : 2 * (x : ℤ).natAbs - 1 ≤ m := by
      have h2 := ha_bound x hx_mem
      omega
    have h_fac_le :
        (((2 * (x : ℤ).natAbs - 1).factorial : ℝ) / (2 : ℝ) ^ (2 * (x : ℤ).natAbs - 1)) ≤
          ((m.factorial : ℝ) / (2 : ℝ) ^ m) :=
      factorial_div_two_pow_le_of_four_le (by omega) h_ab
    have h_fx : ((m.factorial : ℝ) / (2 : ℝ) ^ m) ≤ |((f : UnivZ → ℤ) x : ℝ)| := by
      rw [hx_eval]
      exact hk_bound
    exact ⟨x, h_fac_le.trans h_fx, h_fx⟩
  choose g hg_bad hg_lb using hex_bad
  have hfiber_fin : ∀ x : UnivZ, {i : ℕ | ∃ hi : i ∈ I_good, g i hi = x}.Finite := by
    intro x
    let B : ℕ := 2 * ((f : UnivZ → ℤ) x).natAbs + 1
    refine (Set.finite_Iic B).subset ?_
    rintro i ⟨hi, rfl⟩
    have hlb := hg_lb i hi
    have hhalf := half_le_factorial_div_two_pow_of_five_le (by have := hi.1; omega : 5 ≤ i - 1)
    have hcast : ((i - 1 : ℕ) : ℝ) / 2 ≤
        ((((f : UnivZ → ℤ) (g i hi)).natAbs : ℕ) : ℝ) := by
      have hrhs : |((f : UnivZ → ℤ) (g i hi) : ℝ)| =
          ((((f : UnivZ → ℤ) (g i hi)).natAbs : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← hrhs]
      exact hhalf.trans hlb
    have hnat : i - 1 ≤ 2 * ((f : UnivZ → ℤ) (g i hi)).natAbs := by
      have hmul : ((i - 1 : ℕ) : ℝ) ≤
          (2 : ℝ) * ((((f : UnivZ → ℤ) (g i hi)).natAbs : ℕ) : ℝ) := by linarith
      exact_mod_cast hmul
    simp only [Set.mem_Iic, B]
    omega
  have hsub_union : I_good ⊆ ⋃ x ∈ S_bad, {i : ℕ | ∃ hi : i ∈ I_good, g i hi = x} := by
    intro i hi
    exact Set.mem_biUnion (hg_bad i hi) ⟨hi, rfl⟩
  exact hI_inf ((hgrowth.biUnion fun x _ ↦ hfiber_fin x).subset hsub_union)

/-! ### Alternating central-product series and sharpness of the factorial bound -/

/-- Pointwise evaluation of the alternating central-product series
`∑_{i=0}^∞ (-1)^i ∏_{|j| ≤ i} (x - j)`, truncated at `i ≤ x.natAbs`. -/
noncomputable def altCentralSeriesFun (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (x.natAbs + 1), (-1 : ℤ) ^ i * (centralProdPoly i).eval x

private lemma altCentralSeriesFun_eq_sum_range {x : ℤ} {N : ℕ} (hN : x.natAbs + 1 ≤ N) :
    altCentralSeriesFun x =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (centralProdPoly i).eval x := by
  rw [altCentralSeriesFun, ← Finset.sum_subset (Finset.range_mono hN)]
  intro i hi hknot
  simp only [Finset.mem_range, not_lt] at hi hknot
  rw [eval_centralProdPoly_eq_zero_of_natAbs_le (by omega : x.natAbs ≤ i), mul_zero]

private lemma altCentralSeriesFun_eq_sum_range_natAbs (x : ℤ) :
    altCentralSeriesFun x =
      ∑ i ∈ Finset.range x.natAbs, (-1 : ℤ) ^ i * (centralProdPoly i).eval x := by
  rw [altCentralSeriesFun, Finset.sum_range_succ, eval_centralProdPoly_eq_zero_of_natAbs_le le_rfl,
    mul_zero, add_zero]

private lemma altCentralSeriesFun_eq_sum_range_of_le {x : ℤ} {N : ℕ} (hx : x.natAbs ≤ N) :
    altCentralSeriesFun x =
      ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (centralProdPoly i).eval x := by
  rw [altCentralSeriesFun_eq_sum_range_natAbs, ← Finset.sum_subset (Finset.range_mono hx)]
  intro i hi hknot
  simp only [Finset.mem_range, not_lt] at hi hknot
  rw [eval_centralProdPoly_eq_zero_of_natAbs_le hknot, mul_zero]

/-- The alternating central-product function `altCentralSeriesFun` is locally integer polynomial
on `ℤ`. -/
theorem altCentralSeriesFun_isLIPZ : IsLIPZ altCentralSeriesFun := by
  rw [isLIPZ_iff]
  intro X
  let N : ℕ := X.sup fun x : ℤ ↦ x.natAbs + 1
  refine ⟨∑ i ∈ Finset.range N, Polynomial.C ((-1 : ℤ) ^ i) * centralProdPoly i, fun x hx ↦ ?_⟩
  have hle : x.natAbs + 1 ≤ N := Finset.le_sup (f := fun x : ℤ ↦ x.natAbs + 1) hx
  rw [altCentralSeriesFun_eq_sum_range hle]
  change _ = Polynomial.evalRingHom x
    (∑ i ∈ Finset.range N, Polynomial.C ((-1 : ℤ) ^ i) * centralProdPoly i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- The alternating central-product series `f(x) = ∑_{i=0}^∞ (-1)^i ∏_{|j| ≤ i} (x - j)` in
`LIP (Set.univ : Set ℤ)`. -/
noncomputable def altCentralSeries : LIP (Set.univ : Set ℤ) :=
  toLIPUniv altCentralSeriesFun altCentralSeriesFun_isLIPZ

/-- At `x = 0`, `altCentralSeries` vanishes. -/
@[simp]
theorem altCentralSeries_eval_zero :
    (altCentralSeries : ↥(Set.univ : Set ℤ) → ℤ) ⟨0, trivial⟩ = 0 := by
  change altCentralSeriesFun 0 = 0
  simp [altCentralSeriesFun_eq_sum_range_natAbs]

/-- `altCentralSeries` does not lie in the image of `Polynomial ℤ`. -/
theorem altCentralSeries_not_mem_range_toLIPRingHom :
    altCentralSeries ∉ (toLIPRingHom (Set.univ : Set ℤ)).range := by
  rintro ⟨p, hp⟩
  let k : ℕ := p.natDegree
  let Q : Polynomial ℤ :=
    ∑ i ∈ Finset.range (k + 1), Polynomial.C ((-1 : ℤ) ^ i) * centralProdPoly i
  have hQdeg : Q.natDegree = 2 * k + 1 := by
    rw [show Q = ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : ℤ) ^ i) * centralProdPoly i from rfl,
      Finset.sum_range_succ, add_comm]
    have hlead_monic : (Polynomial.C ((-1 : ℤ) ^ k) * centralProdPoly k).natDegree = 2 * k + 1 := by
      have hunit : IsUnit ((-1 : ℤ) ^ k) := (isUnit_one.neg).pow k
      rw [Polynomial.natDegree_C_mul hunit.ne_zero, natDegree_centralProdPoly]
    have hlead_ne : Polynomial.C ((-1 : ℤ) ^ k) * centralProdPoly k ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr ((isUnit_one.neg).pow k).ne_zero)
        (monic_centralProdPoly k).ne_zero
    have hlt : (∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℤ) ^ i) * centralProdPoly i).degree <
        (Polynomial.C ((-1 : ℤ) ^ k) * centralProdPoly k).degree := by
      rw [Polynomial.degree_eq_natDegree hlead_ne, hlead_monic]
      refine (Polynomial.degree_sum_le (Finset.range k) _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      calc
        (Polynomial.C ((-1 : ℤ) ^ i) * centralProdPoly i).degree
            ≤ (Polynomial.C ((-1 : ℤ) ^ i)).degree + (centralProdPoly i).degree :=
              Polynomial.degree_mul_le _ _
        _ ≤ 0 + ((2 * i + 1 : ℕ) : WithBot ℕ) := by
              gcongr
              · exact Polynomial.degree_C_le
              · rw [Polynomial.degree_eq_natDegree (monic_centralProdPoly i).ne_zero,
                  natDegree_centralProdPoly]
        _ = ((2 * i + 1 : ℕ) : WithBot ℕ) := zero_add _
        _ < ((2 * k + 1 : ℕ) : WithBot ℕ) := by
              have hik : i < k := Finset.mem_range.mp hi
              exact WithBot.coe_lt_coe.mpr
                (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hik (by decide)) 1)
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hlead_monic]
  have hQp_ne : Q - p ≠ 0 := by
    intro h0
    have heq := congrArg Polynomial.natDegree (sub_eq_zero.mp h0)
    rw [hQdeg] at heq
    omega
  let S : Finset ℤ := Finset.Icc (-(k + 1 : ℤ)) (k + 1 : ℤ)
  have hroots : ∀ z ∈ S, (Q - p).eval z = 0 := by
    intro z hz
    simp only [S, Finset.mem_Icc] at hz
    have hz_le : z.natAbs ≤ k + 1 := by
      have habs : |z| ≤ ((k + 1 : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hcast : (z.natAbs : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]
        exact habs
      exact_mod_cast hcast
    have hval := congrArg (fun g : LIP (Set.univ : Set ℤ) ↦
      (g : ↥(Set.univ : Set ℤ) → ℤ) ⟨z, trivial⟩) hp
    simp only [coe_toLIPRingHom_apply, altCentralSeries, coe_toLIPUniv] at hval
    rw [altCentralSeriesFun_eq_sum_range_of_le hz_le] at hval
    have hQeval : Q.eval z =
        ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (centralProdPoly i).eval z := by
      change Polynomial.evalRingHom z Q = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [Polynomial.eval_sub, hQeval, ← hval, sub_self]
  have hsub : S ⊆ (Q - p).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQp_ne, Polynomial.IsRoot]
    exact hroots z hz
  have hcard1 : S.card ≤ (Q - p).roots.card := by
    calc
      S.card ≤ (Q - p).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Q - p).roots.card := Multiset.toFinset_card_le _
  have hcard2 : (Q - p).roots.card ≤ (Q - p).natDegree := Polynomial.card_roots' (Q - p)
  have hQpdeg : (Q - p).natDegree ≤ Q.natDegree := by
    refine (Polynomial.natDegree_sub_le Q p).trans (max_le le_rfl ?_)
    rw [hQdeg]
    omega
  have hScard : S.card = 2 * k + 3 := by
    have hS : S = Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) := by
      simp [S]
    rw [hS, card_Icc_neg_natCast]
    omega
  rw [hScard] at hcard1
  omega

private lemma eval_centralProdPoly_neg (i : ℕ) (x : ℤ) :
    (centralProdPoly i).eval (-x) = -((centralProdPoly i).eval x) := by
  rw [centralProdPoly, Polynomial.eval_prod, Polynomial.eval_prod]
  let inv : ℤ → ℤ := fun j ↦ -j
  have hinv_bij : Function.Bijective inv :=
    ⟨fun _ _ h ↦ neg_inj.mp h, fun j ↦ ⟨-j, neg_neg j⟩⟩
  have hbij : ∀ j ∈ Finset.Icc (-(i : ℤ)) (i : ℤ), inv j ∈ Finset.Icc (-(i : ℤ)) (i : ℤ) := by
    intro j hj
    simp only [Finset.mem_Icc, inv] at hj ⊢
    omega
  rw [← Finset.prod_bijective inv hinv_bij (fun j ↦ ⟨fun h ↦ hbij j h, fun h ↦ by
    have := hbij (-j) h
    simpa [inv] using this⟩) (fun _ _ ↦ rfl)]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, inv]
  have hneg : ∀ j ∈ Finset.Icc (-(i : ℤ)) (i : ℤ), -x - -j = (-1 : ℤ) * (x - j) := by
    intro j _
    ring
  rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, card_Icc_neg_natCast]
  have hpow : (-1 : ℤ) ^ (2 * i + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hpow, neg_one_mul]

private lemma altCentralSeriesFun_neg (x : ℤ) :
    altCentralSeriesFun (-x) = -(altCentralSeriesFun x) := by
  rw [altCentralSeriesFun, altCentralSeriesFun, Int.natAbs_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_centralProdPoly_neg, mul_neg]

private lemma eval_centralProdPoly_natCast_succ (n i : ℕ) (hi : i ≤ n) :
    (centralProdPoly i).eval ((n + 1 : ℕ) : ℤ) =
      ((∏ m ∈ Finset.Icc (n + 1 - i) (n + 1 + i), m : ℕ) : ℤ) := by
  rw [centralProdPoly, Polynomial.eval_prod, Nat.cast_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  let f : ℤ → ℕ := fun j ↦ ((n + 1 : ℤ) - j).toNat
  refine Finset.prod_bij (fun j _ ↦ f j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, f] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ hEq
    simp only [Finset.mem_Icc, f] at hj₁ hj₂ hEq
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨(n + 1 : ℤ) - (m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [f]
    omega
  · intro j hj
    simp only [Finset.mem_Icc, f] at hj ⊢
    omega

private lemma alternating_sum_mono_bound (n : ℕ) (t : ℕ → ℕ)
    (ht : ∀ i < n, t i ≤ t (i + 1)) :
    0 ≤ (-1 : ℤ) ^ n * (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ)) ∧
    (-1 : ℤ) ^ n * (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ)) ≤ (t n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, hle⟩ := ih fun i hi ↦ ht i (Nat.lt_succ_of_lt hi)
    have hsign1 : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ n = -1 := by
      rw [pow_succ', mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    have hsign2 : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsplit : (-1 : ℤ) ^ (n + 1) *
        (∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i * (t i : ℤ)) =
        (t (n + 1) : ℤ) - (-1 : ℤ) ^ n *
          (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ)) := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n + 1) * ((-1 : ℤ) ^ i * (t i : ℤ)) =
            -((-1 : ℤ) ^ n * ((-1 : ℤ) ^ i * (t i : ℤ))) := by
        intro i _
        rw [pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
      calc
        -( (-1 : ℤ) ^ n * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ) ) +
            (-1 : ℤ) ^ (n + 1) * ((-1 : ℤ) ^ (n + 1) * (t (n + 1) : ℤ))
            = -( (-1 : ℤ) ^ n * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ) ) +
                ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1)) * (t (n + 1) : ℤ) := by ring
        _ = (t (n + 1) : ℤ) - (-1 : ℤ) ^ n *
              ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ) := by
              rw [hsign2]; ring
    have htn : (t n : ℤ) ≤ (t (n + 1) : ℤ) := by exact_mod_cast ht n (Nat.lt_succ_self n)
    rw [hsplit]
    exact ⟨by linarith, by linarith⟩

/-- For every `x : ℤ`, `|altCentralSeries x| ≤ (2|x| - 1)!`. -/
theorem natAbs_altCentralSeries_le_factorial (x : ℤ) :
    ((altCentralSeries : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, trivial⟩).natAbs ≤
      (2 * x.natAbs - 1).factorial := by
  change (altCentralSeriesFun x).natAbs ≤ (2 * x.natAbs - 1).factorial
  have hpos : ∀ n : ℕ,
      (altCentralSeriesFun ((n + 1 : ℕ) : ℤ)).natAbs ≤ (2 * n + 1).factorial := by
    intro n
    rw [altCentralSeriesFun_eq_sum_range_natAbs, Int.natAbs_natCast]
    let t : ℕ → ℕ := fun i ↦ ∏ m ∈ Finset.Icc (n + 1 - i) (n + 1 + i), m
    have hsum_eq : ∑ i ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ i * (centralProdPoly i).eval ((n + 1 : ℕ) : ℤ) =
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [eval_centralProdPoly_natCast_succ n i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hsum_eq]
    have ht_mono : ∀ i < n, t i ≤ t (i + 1) := by
      intro i hi
      have hsub : Finset.Icc (n + 1 - i) (n + 1 + i) ⊆
          Finset.Icc (n + 1 - (i + 1)) (n + 1 + (i + 1)) := by
        intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      refine Finset.prod_le_prod_of_subset_of_one_le hsub fun m hm _ ↦ ?_
      simp only [Finset.mem_Icc] at hm
      omega
    obtain ⟨h0, hle⟩ := alternating_sum_mono_bound n t ht_mono
    have habs_eq : (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ)).natAbs =
        ((-1 : ℤ) ^ n * (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ))).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    rw [habs_eq]
    have hcast :
        ((((-1 : ℤ) ^ n * (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (t i : ℤ))).natAbs : ℕ) : ℤ) ≤
          ((t n : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_nonneg h0]
      exact hle
    have htn_eq : t n = (2 * n + 1).factorial := by
      simp only [t, show n + 1 - n = 1 by omega, show n + 1 + n = 2 * n + 1 by omega,
        ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.prod_Ico_id_eq_factorial]
    rw [← htn_eq]
    exact_mod_cast hcast
  cases x with
  | ofNat n =>
    cases n with
    | zero =>
      rw [altCentralSeriesFun_eq_sum_range_natAbs]
      simp
    | succ n =>
      rw [show Int.ofNat (n + 1) = ((n + 1 : ℕ) : ℤ) from rfl, Int.natAbs_natCast,
        show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      exact hpos n
  | negSucc n =>
    have hneg : Int.negSucc n = -(((n + 1 : ℕ) : ℤ)) := by omega
    rw [hneg, altCentralSeriesFun_neg, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_natCast,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    exact hpos n

end Papers.arxiv_2401_17955
