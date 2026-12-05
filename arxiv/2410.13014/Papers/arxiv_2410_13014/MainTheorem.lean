module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velibor Bojković, Jovana Nikolić, Mladen
   Zekić, "A note on rational surgeries on a Hopf link", arXiv:2410.13014 (v1),
   https://arxiv.org/abs/2410.13014, DOI: https://doi.org/10.21136/CMJ.2023.0144-22. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13014/README.md.
-/

public import Papers.arxiv_2410_13014.StandardCF
public import Papers.arxiv_2410_13014.SurgeryCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Rational Surgeries on a Hopf Link and $\mathbb{S}^3$ Criterion

This module formalizes the main results, illustrative examples, and $\mathbb{S}^3$ surgery
criterion of Bojković, Nikolić, and Zekić (`arXiv:2410.13014v1`):

## Main declarations

* `slamDunk_hopfSurgery`, `slamDunk_hopfLink_dehnFilling`: the slam-dunk equivalence identifying
  $(m, p/q)$ Hopf link surgery with $L(a, b)$ for $a/b = m - q/p$ (Section 1, line 59 and
  `\label{Figure:HopfLink}`).
* `hopfSurgery_theorem_basic_of_slopeValue`,
  `hopfSurgery_theorem_basic_dehnFilling_of_slopeValue`,
  `hopfSurgery_theorem_basic_canonical`, `hopfSurgery_theorem_basic_tail_add_one`,
  `hopfSurgery_isLensSpaceSurgery`: Theorem 1.1 (`\label{Theorem:Basic}`, lines 84–87 and
  `\label{Figure:HopfLinkRational1}`), classifying the lens space $L(a, b)$ resulting from
  $([a_0; a_1, \dots, a_n], [b_0; b_1, \dots, b_m + 1])$ Hopf link surgery in both general
  continued-fraction form and canonical $b > 0$ (with $\infty \mapsto L(1, 0) \cong \mathbb{S}^3$)
  form, as well as proving every rational Hopf link surgery is a lens space surgery.
* `remark1_2_nonunique_presentation`: Remark 1.2 (lines 105–106), verifying that $(2, 3/2)$ yields
  both $-4/1$ and $4/3$ from $[1; 2]$ and $[2; -2]$ while $L(-4, 1) \cong L(4, 3)$.
* `example1_3_hopfSurgery`: Example 1.3 (lines 172–186), verifying that $(5/2, 109/57)$ yields
  $L(-431, 257) \cong L(431, 174)$.
* `example1_4_hopfSurgery`: Example 1.4 (lines 188–190), verifying that $(3/2, 3/4)$ yields
  $L(1, 0) \cong \mathbb{S}^3$.
* `hopfSurgery_sphere_of_mul_sub_mul_eq_one_or_neg_one`,
  `hopfSurgery_sphere_dehnFilling_of_mul_sub_mul`, `hopfSurgery_sphere_of_rat`: Corollary 3.2
  (`\label{cor: sphere}`, lines 376–407), proving that $(p/q, r/s)$ Hopf link surgery yields
  $\mathbb{S}^3$ whenever $p r - q s = \pm 1$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_13014

open Metric Set Topology PaperLib.LowDimTopology TauCeti
open scoped OnePoint

private theorem isLensSpaceSurgery_of_homeomorph_lensSpaceManifold
    {x₀ x₁ : OnePoint ℚ} {a b : ℤ} {hab : IsCoprime a b}
    (h : Nonempty (hopfSurgerySpace x₀ x₁ ≃ₜ LensSpaceManifold a b hab)) :
    IsLensSpaceSurgery isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) := by
  rw [isLensSpaceSurgery_hopfSlopes_iff]
  obtain ⟨e⟩ := h
  exact (isLensSpaceManifold_lensSpaceManifold a b hab).of_homeomorph e.symm

private theorem cfEval_cons_rat {a₀ a₁ : ℤ} {rest : List ℤ} {r s : ℚ} (hr : r ≠ 0)
    (h : cfEval a₁ rest = (r : OnePoint ℚ)) (hs : r⁻¹ + (a₀ : ℚ) = s) :
    cfEval a₀ (a₁ :: rest) = (s : OnePoint ℚ) := by
  rw [cfEval_cons, h, projInv_coe_of_ne_zero hr, projAdd_coe, hs]

/-! ### 1. Slam-dunk equivalence (Section 1, line 59 and `\label{Figure:HopfLink}`) -/

/-- **Slam-dunk theorem on the Hopf link** (`arXiv:2410.13014v1`, Section 1, line 59 and
`\label{Figure:HopfLink}`): for `m : ℤ` and coprime `p, q : ℤ` (`p ≠ 0`, `q ≠ 0`), Hopf link
surgery with coefficients `(m, p/q)` is a lens space surgery yielding `L(a, b)` whenever
`IsCoprime a b`, `b ≠ 0`, and `(a : ℚ) / (b : ℚ) = m - q / p`. -/
theorem slamDunk_hopfSurgery (m : ℤ) {p q a b : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hb : b ≠ 0)
    (hpq : IsCoprime p q) (hab : IsCoprime a b)
    (hfrac : (a : ℚ) / (b : ℚ) = (m : ℚ) - (q : ℚ) / (p : ℚ)) :
    IsLensSpaceSurgery isSolidTorusLinkNeighborhood_hopfSolidTorus
        (hopfSlopes ((m : ℚ) : OnePoint ℚ) (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)) ∧
      Nonempty (hopfSurgerySpace ((m : ℚ) : OnePoint ℚ)
        (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ) ≃ₜ LensSpaceManifold a b hab) := by
  have hhom := hopfSurgerySpace_homeomorph_slamDunk_rat m hp hq hb hpq hab hfrac
  exact ⟨isLensSpaceSurgery_of_homeomorph_lensSpaceManifold hhom, hhom⟩

/-- Arbitrary `LinkDehnFilling` form of the slam-dunk equivalence on the Hopf link: every
3-manifold `Y` realizing `(m, p/q)` surgery on `LowDimTopology.hopfSolidTorus` is homeomorphic to
`LensSpaceManifold a b hab` (`a/b = m - q/p`). -/
theorem slamDunk_hopfLink_dehnFilling (m : ℤ) {p q a b : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hb : b ≠ 0) (hpq : IsCoprime p q) (hab : IsCoprime a b)
    (hfrac : (a : ℚ) / (b : ℚ) = (m : ℚ) - (q : ℚ) / (p : ℚ))
    {Y : Type*} [TopologicalSpace Y]
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus
      (hopfSlopes ((m : ℚ) : OnePoint ℚ) (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)) Y) :
    IsLensSpaceManifold Y ∧ Nonempty (Y ≃ₜ LensSpaceManifold a b hab) := by
  obtain ⟨e₁⟩ := nonempty_homeomorph_hopfSurgerySpace F
  obtain ⟨e₂⟩ := (slamDunk_hopfSurgery m hp hq hb hpq hab hfrac).2
  have he : Nonempty (Y ≃ₜ LensSpaceManifold a b hab) := ⟨e₁.trans e₂⟩
  exact ⟨(isLensSpaceManifold_lensSpaceManifold a b hab).of_homeomorph (e₁.trans e₂).symm, he⟩

/-! ### 2. Main theorem: Theorem 1.1 (`\label{Theorem:Basic}`, lines 84–87) -/

/-- **Theorem 1.1**: rational surgery on the Hopf link with framings
`[a₀; a₁, …, aₙ]` and `[b₀; b₁, …, bₘ + 1]` is a lens space surgery and yields `L(a, b)` for any
coprime integer pair `(a, b)` satisfying
`slopeValue (a, b) = [-bₘ; …, -b₀, a₀, …, aₙ]^{(-1)^{m+1}} - 1`. -/
theorem hopfSurgery_theorem_basic_of_slopeValue (a₀ b₀ : ℤ) (as bs : List ℤ) {a b : ℤ}
    (hab : IsCoprime a b)
    (heq : projSub
      (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as) (bs.length + 1)) 1 =
        slopeValue (a, b)) :
    IsLensSpaceSurgery isSolidTorusLinkNeighborhood_hopfSolidTorus
        (hopfSlopes (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs)) ∧
      Nonempty (hopfSurgerySpace (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs) ≃ₜ
        LensSpaceManifold a b hab) := by
  have hhom := hopfSurgerySpace_homeomorph_lensSpaceManifold_of_cfEvalSnocAddOne a₀ b₀ as bs hab heq
  exact ⟨isLensSpaceSurgery_of_homeomorph_lensSpaceManifold hhom, hhom⟩

/-- Arbitrary `LinkDehnFilling` form of **Theorem 1.1**: every
3-manifold `Y` realizing `([a₀; a₁, …, aₙ], [b₀; b₁, …, bₘ + 1])` surgery on the Hopf link is a
lens space manifold homeomorphic to `LensSpaceManifold a b hab`. -/
theorem hopfSurgery_theorem_basic_dehnFilling_of_slopeValue (a₀ b₀ : ℤ) (as bs : List ℤ)
    {a b : ℤ} (hab : IsCoprime a b)
    (heq : projSub
      (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as) (bs.length + 1)) 1 =
        slopeValue (a, b))
    {Y : Type*} [TopologicalSpace Y]
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus
      (hopfSlopes (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs)) Y) :
    IsLensSpaceManifold Y ∧ Nonempty (Y ≃ₜ LensSpaceManifold a b hab) := by
  obtain ⟨e₁⟩ := nonempty_homeomorph_hopfSurgerySpace F
  obtain ⟨e₂⟩ := (hopfSurgery_theorem_basic_of_slopeValue a₀ b₀ as bs hab heq).2
  exact ⟨(isLensSpaceManifold_lensSpaceManifold a b hab).of_homeomorph (e₁.trans e₂).symm,
    ⟨e₁.trans e₂⟩⟩

/-- Canonical `b > 0` / `(1, 0)` form of **Theorem 1.1**:
for every `([a₀; a₁, …, aₙ], [b₀; b₁, …, bₘ + 1])`, there exist coprime integers `(a, b)` with
`b > 0` and `(a : ℚ) / (b : ℚ) = rhs` when `rhs ∈ ℚ` (and `(a, b) = (1, 0)` giving
$L(1, 0) \cong \mathbb{S}^3$ when `rhs = ∞`), such that the Hopf surgery yields
`LensSpaceManifold a b hab`. -/
theorem hopfSurgery_theorem_basic_canonical (a₀ b₀ : ℤ) (as bs : List ℤ) :
    IsLensSpaceSurgery isSolidTorusLinkNeighborhood_hopfSolidTorus
        (hopfSlopes (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs)) ∧
      ∃ (a b : ℤ) (hab : IsCoprime a b),
        0 ≤ b ∧
        (projSub (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as)
            (bs.length + 1)) 1 = ∞ → a = 1 ∧ b = 0) ∧
        (∀ r : ℚ,
          projSub (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as)
              (bs.length + 1)) 1 = (r : OnePoint ℚ) →
            0 < b ∧ (a : ℚ) / (b : ℚ) = r) ∧
        slopeValue (a, b) =
          projSub (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as)
            (bs.length + 1)) 1 ∧
        Nonempty (hopfSurgerySpace (cfEval a₀ as) (cfEvalSnocAddOne b₀ bs) ≃ₜ
          LensSpaceManifold a b hab) := by
  cases hrhs :
      projSub (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as) (bs.length + 1))
        1 with
  | infty =>
    have hslope :
        projSub (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as)
            (bs.length + 1)) 1 =
          slopeValue (1, 0) := by
      rw [hrhs, slopeValue_of_snd_eq_zero rfl]
    obtain ⟨hsurg, hhom⟩ :=
      hopfSurgery_theorem_basic_of_slopeValue a₀ b₀ as bs isCoprime_one_left hslope
    refine ⟨hsurg, 1, 0, isCoprime_one_left, le_rfl, fun _ ↦ ⟨rfl, rfl⟩, ?_, ?_, hhom⟩
    · intro r hcr
      exact absurd hcr (OnePoint.infty_ne_coe r)
    · exact slopeValue_of_snd_eq_zero rfl
  | coe r =>
    have hab : IsCoprime r.num (r.den : ℤ) :=
      isPrimitive_prod_iff.mp (isPrimitive_num_den r)
    have hden_pos : (0 : ℤ) < (r.den : ℤ) := Nat.cast_pos.mpr r.pos
    have hdiv : (r.num : ℚ) / ((r.den : ℤ) : ℚ) = r := by
      simpa using Rat.num_div_den r
    have hslope :
        projSub (projSignPow (cfEvalPrepend ((b₀ :: bs).reverse.map (-·)) a₀ as)
            (bs.length + 1)) 1 =
          slopeValue (r.num, (r.den : ℤ)) := by
      rw [hrhs, slopeValue_of_snd_ne_zero hden_pos.ne', hdiv]
    obtain ⟨hsurg, hhom⟩ := hopfSurgery_theorem_basic_of_slopeValue a₀ b₀ as bs hab hslope
    refine ⟨hsurg, r.num, (r.den : ℤ), hab, hden_pos.le, ?_, ?_, ?_, hhom⟩
    · intro hinf
      exact absurd hinf (OnePoint.coe_ne_infty r)
    · intro r' hr'
      have hrr' : r = r' := OnePoint.coe_eq_coe.mp hr'
      subst hrr'
      exact ⟨hden_pos, hdiv⟩
    · rw [slopeValue_of_snd_ne_zero hden_pos.ne', hdiv]

/-- Explicit non-empty tail (`m ≥ 1`) form of **Theorem 1.1**:
for `p/q = [a₀; a₁, …, aₙ]` and `r/s = [b₀; b₁, …, bₘ + 1]` (`bs = bsInit ++ [bLast]`), Hopf
surgery produces `LensSpaceManifold a b hab` whenever `slopeValue (a, b)` equals
`[-bₘ; …, -b₀, a₀, …, aₙ]^{(-1)^{m+1}} - 1`. -/
theorem hopfSurgery_theorem_basic_tail_add_one (a₀ b₀ bLast : ℤ) (as bsInit : List ℤ)
    {a b : ℤ} (hab : IsCoprime a b)
    (heq : projSub
      (projSignPow (cfEvalPrepend ((b₀ :: (bsInit ++ [bLast])).reverse.map (-·)) a₀ as)
        (bsInit.length + 2)) 1 = slopeValue (a, b)) :
    IsLensSpaceSurgery isSolidTorusLinkNeighborhood_hopfSolidTorus
        (hopfSlopes (cfEval a₀ as) (cfEval b₀ (bsInit ++ [bLast + 1]))) ∧
      Nonempty (hopfSurgerySpace (cfEval a₀ as) (cfEval b₀ (bsInit ++ [bLast + 1])) ≃ₜ
        LensSpaceManifold a b hab) := by
  have heq' : projSub
      (projSignPow (cfEvalPrepend ((b₀ :: (bsInit ++ [bLast])).reverse.map (-·)) a₀ as)
        ((bsInit ++ [bLast]).length + 1)) 1 = slopeValue (a, b) := by
    simpa [List.length_append, add_assoc] using heq
  have h := hopfSurgery_theorem_basic_of_slopeValue a₀ b₀ as (bsInit ++ [bLast]) hab heq'
  rw [cfEvalSnocAddOne_append_singleton] at h
  exact h

/-- Every rational surgery on the Hopf link (including coefficients equal to `∞`) is a lens space
surgery (`arXiv:2410.13014v1`, Abstract line 31 and Theorem 1.1). -/
theorem hopfSurgery_isLensSpaceSurgery (x₀ x₁ : OnePoint ℚ) :
    IsLensSpaceSurgery isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) := by
  cases x₁ with
  | infty =>
    cases x₀ with
    | infty =>
      have hhom := hopfSurgerySpace_homeomorph_lensSpaceManifold_infty_right
        (a := 1) (b := 0) isCoprime_one_left
      rw [slopeValue_of_snd_eq_zero rfl] at hhom
      exact isLensSpaceSurgery_of_homeomorph_lensSpaceManifold hhom
    | coe p =>
      have hab : IsCoprime p.num (p.den : ℤ) :=
        isPrimitive_prod_iff.mp (isPrimitive_num_den p)
      have hden : (p.den : ℤ) ≠ 0 := (Nat.cast_pos.mpr p.pos).ne'
      have hhom := hopfSurgerySpace_homeomorph_lensSpaceManifold_infty_right hab
      rw [slopeValue_of_snd_ne_zero hden, show ((p.num : ℚ) / ((p.den : ℤ) : ℚ)) = p by
        simpa using Rat.num_div_den p] at hhom
      exact isLensSpaceSurgery_of_homeomorph_lensSpaceManifold hhom
  | coe r =>
    cases x₀ with
    | infty =>
      have hab : IsCoprime r.num (r.den : ℤ) :=
        isPrimitive_prod_iff.mp (isPrimitive_num_den r)
      have hden : (r.den : ℤ) ≠ 0 := (Nat.cast_pos.mpr r.pos).ne'
      have hhom := hopfSurgerySpace_homeomorph_lensSpaceManifold_infty_left hab
      rw [slopeValue_of_snd_ne_zero hden, show ((r.num : ℚ) / ((r.den : ℤ) : ℚ)) = r by
        simpa using Rat.num_div_den r] at hhom
      exact isLensSpaceSurgery_of_homeomorph_lensSpaceManifold hhom
    | coe p =>
      rcases exists_cfEvalSnocAddOne_eq (ratStandardCF r).1 (ratStandardCF r).2 with
        ⟨b₀, bs, -, hcf₁⟩
      have h0 : cfEval (ratStandardCF p).1 (ratStandardCF p).2 = (p : OnePoint ℚ) :=
        cfEval_ratStandardCF p
      have h1 : cfEvalSnocAddOne b₀ bs = (r : OnePoint ℚ) := by
        rw [← hcf₁, cfEval_ratStandardCF]
      have h := (hopfSurgery_theorem_basic_canonical (ratStandardCF p).1 b₀
        (ratStandardCF p).2 bs).1
      rwa [h0, h1] at h

/-! ### 3. Remark 1.2, Example 1.3, and Example 1.4 (`arXiv:2410.13014v1`, Section 1) -/

/-- **Remark 1.2** (`arXiv:2410.13014v1`, Section 1, lines 105–106): for `p/q = 2 = [2]` and
`r/s = 3/2 = [1; 2] = [2; -2]`, Theorem 1.1 yields two distinct fractions `-4/1` and `4/3`, while
the resulting lens spaces `L(-4, 1)` and `L(4, 3)` are homeomorphic. -/
theorem remark1_2_nonunique_presentation :
    cfEval 2 [] = ((2 : ℚ) : OnePoint ℚ) ∧
      cfEvalSnocAddOne 1 [1] = (((3 / 2 : ℚ) : OnePoint ℚ)) ∧
      cfEvalSnocAddOne 2 [-3] = (((3 / 2 : ℚ) : OnePoint ℚ)) ∧
      projSub (projSignPow (cfEvalPrepend ([1, 1].reverse.map (-·)) 2 []) 2) 1 =
        ((-4 : ℚ) : OnePoint ℚ) ∧
      projSub (projSignPow (cfEvalPrepend ([2, -3].reverse.map (-·)) 2 []) 2) 1 =
        (((4 / 3 : ℚ) : OnePoint ℚ)) ∧
      ((-4 : ℚ) / 1 ≠ (4 / 3 : ℚ)) ∧
      Nonempty (hopfSurgerySpace ((2 : ℚ) : OnePoint ℚ) (((3 / 2 : ℚ) : OnePoint ℚ)) ≃ₜ
        LensSpaceManifold (-4) 1 isCoprime_one_right) ∧
      ∃ hcop43 : IsCoprime (4 : ℤ) 3,
        Nonempty (hopfSurgerySpace ((2 : ℚ) : OnePoint ℚ) (((3 / 2 : ℚ) : OnePoint ℚ)) ≃ₜ
          LensSpaceManifold 4 3 hcop43) ∧
        Nonempty (LensSpaceManifold (-4) 1 isCoprime_one_right ≃ₜ
          LensSpaceManifold 4 3 hcop43) := by
  have hp : cfEval 2 [] = ((2 : ℚ) : OnePoint ℚ) := cfEval_nil 2
  have hr₁ : cfEvalSnocAddOne 1 [1] = (((3 / 2 : ℚ) : OnePoint ℚ)) := by
    rw [cfEvalSnocAddOne_cons, cfEvalSnocAddOne_nil, projInv_coe_of_ne_zero (by norm_num),
      projAdd_coe]
    congr 1; norm_num
  have hr₂ : cfEvalSnocAddOne 2 [-3] = (((3 / 2 : ℚ) : OnePoint ℚ)) := by
    rw [cfEvalSnocAddOne_cons, cfEvalSnocAddOne_nil, projInv_coe_of_ne_zero (by norm_num),
      projAdd_coe]
    congr 1; norm_num
  have hval₁ : projSub (projSignPow (cfEvalPrepend ([1, 1].reverse.map (-·)) 2 []) 2) 1 =
      ((-4 : ℚ) : OnePoint ℚ) := by
    have hlist : ([1, 1].reverse.map (-·)) = [-1, -1] := by decide
    rw [hlist, cfEvalPrepend_cons_eq_cfEval]
    have hs1 : cfEval (-1) [2] = (((-1 / 2 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) (cfEval_nil 2) (by norm_num)
    have hs2 : cfEval (-1) [-1, 2] = ((-3 : ℚ) : OnePoint ℚ) :=
      cfEval_cons_rat (by norm_num) hs1 (by norm_num)
    rw [List.singleton_append, hs2, projSignPow_of_even (by decide), projSub_coe]
    congr 1; norm_num
  have hval₂ : projSub (projSignPow (cfEvalPrepend ([2, -3].reverse.map (-·)) 2 []) 2) 1 =
      (((4 / 3 : ℚ) : OnePoint ℚ)) := by
    have hlist : ([2, -3].reverse.map (-·)) = [3, -2] := by decide
    rw [hlist, cfEvalPrepend_cons_eq_cfEval]
    have hs1 : cfEval (-2) [2] = (((-3 / 2 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) (cfEval_nil 2) (by norm_num)
    have hs2 : cfEval 3 [-2, 2] = (((7 / 3 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) hs1 (by norm_num)
    rw [List.singleton_append, hs2, projSignPow_of_even (by decide), projSub_coe]
    congr 1; norm_num
  have hhom₁ : Nonempty (hopfSurgerySpace ((2 : ℚ) : OnePoint ℚ) (((3 / 2 : ℚ) : OnePoint ℚ)) ≃ₜ
      LensSpaceManifold (-4) 1 isCoprime_one_right) := by
    have hs :
        projSub (projSignPow (cfEvalPrepend ([1, 1].reverse.map (-·)) 2 []) 2) 1 =
          slopeValue (-4, 1) := by
      rw [hval₁, slopeValue_of_snd_ne_zero one_ne_zero]
      congr 1; norm_num
    have h := (hopfSurgery_theorem_basic_of_slopeValue 2 1 [] [1] isCoprime_one_right hs).2
    rwa [hp, hr₁] at h
  have hcop43 : IsCoprime (4 : ℤ) 3 := ⟨1, -1, by norm_num⟩
  have hhom₂ : Nonempty (hopfSurgerySpace ((2 : ℚ) : OnePoint ℚ) (((3 / 2 : ℚ) : OnePoint ℚ)) ≃ₜ
      LensSpaceManifold 4 3 hcop43) := by
    have hs :
        projSub (projSignPow (cfEvalPrepend ([2, -3].reverse.map (-·)) 2 []) 2) 1 =
          slopeValue (4, 3) := by
      rw [hval₂, slopeValue_of_snd_ne_zero (by decide)]
      norm_num
    have h := (hopfSurgery_theorem_basic_of_slopeValue 2 2 [] [-3] hcop43 hs).2
    rwa [hp, hr₂] at h
  have hcop4n1 : IsCoprime (4 : ℤ) (-1) := isCoprime_one_right.neg_right
  have hmod : (-1 : ℤ) ≡ 3 [ZMOD 4] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by norm_num⟩
  have hcongr : Nonempty (LensSpaceManifold (-4) 1 isCoprime_one_right ≃ₜ
      LensSpaceManifold 4 3 hcop43) :=
    ⟨(lensSpaceManifoldNeg hcop4n1 (by simpa using isCoprime_one_right)).trans
      (lensSpaceManifoldCongrMod hcop4n1 hcop43 hmod)⟩
  exact ⟨hp, hr₁, hr₂, hval₁, hval₂, by norm_num, hhom₁, hcop43, hhom₂, hcongr⟩

/-- **Example 1.3** (`arXiv:2410.13014v1`, Section 1, lines 172–186):
Hopf link surgery with `(5/2, 109/57)` yields `L(-431, 257) ≅ L(431, 174)`. -/
theorem example1_3_hopfSurgery :
    cfEval 2 [2] = (((5 / 2 : ℚ) : OnePoint ℚ)) ∧
      cfEvalSnocAddOne 1 [1, 10, 2, 1] = (((109 / 57 : ℚ) : OnePoint ℚ)) ∧
      projSub (projSignPow (cfEvalPrepend ([1, 1, 10, 2, 1].reverse.map (-·)) 2 [2]) 5) 1 =
        (((-431 / 257 : ℚ) : OnePoint ℚ)) ∧
      (∃ hcop1 : IsCoprime (-431 : ℤ) 257,
        Nonempty (hopfSurgerySpace (((5 / 2 : ℚ) : OnePoint ℚ)) (((109 / 57 : ℚ) : OnePoint ℚ)) ≃ₜ
          LensSpaceManifold (-431) 257 hcop1)) ∧
      (∃ hcop2 : IsCoprime (431 : ℤ) 174,
        Nonempty (hopfSurgerySpace (((5 / 2 : ℚ) : OnePoint ℚ)) (((109 / 57 : ℚ) : OnePoint ℚ)) ≃ₜ
          LensSpaceManifold 431 174 hcop2)) := by
  have hp : cfEval 2 [2] = (((5 / 2 : ℚ) : OnePoint ℚ)) :=
    cfEval_cons_rat (by norm_num) (cfEval_nil 2) (by norm_num)
  have hr : cfEvalSnocAddOne 1 [1, 10, 2, 1] = (((109 / 57 : ℚ) : OnePoint ℚ)) := by
    rw [cfEvalSnocAddOne_cons, cfEvalSnocAddOne_cons, cfEvalSnocAddOne_cons,
      cfEvalSnocAddOne_cons, cfEvalSnocAddOne_nil,
      projInv_coe_of_ne_zero (by norm_num), projAdd_coe,
      projInv_coe_of_ne_zero (by norm_num), projAdd_coe,
      projInv_coe_of_ne_zero (by norm_num), projAdd_coe,
      projInv_coe_of_ne_zero (by norm_num), projAdd_coe]
    congr 1; norm_num
  have hval :
      projSub (projSignPow (cfEvalPrepend ([1, 1, 10, 2, 1].reverse.map (-·)) 2 [2]) 5) 1 =
        (((-431 / 257 : ℚ) : OnePoint ℚ)) := by
    have hlist : ([1, 1, 10, 2, 1].reverse.map (-·)) = [-1, -2, -10, -1, -1] := by decide
    rw [hlist, cfEvalPrepend_cons_eq_cfEval]
    have hs1 : cfEval (-1) [2, 2] = (((-3 / 5 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) hp (by norm_num)
    have hs2 : cfEval (-1) [-1, 2, 2] = (((-8 / 3 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) hs1 (by norm_num)
    have hs3 : cfEval (-10) [-1, -1, 2, 2] = (((-83 / 8 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) hs2 (by norm_num)
    have hs4 : cfEval (-2) [-10, -1, -1, 2, 2] = (((-174 / 83 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) hs3 (by norm_num)
    have hs5 : cfEval (-1) [-2, -10, -1, -1, 2, 2] = (((-257 / 174 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) hs4 (by norm_num)
    have hpow : projSignPow (cfEval (-1) [-2, -10, -1, -1, 2, 2]) 5 =
        (((-174 / 257 : ℚ) : OnePoint ℚ)) := by
      rw [hs5, projSignPow_of_odd (by decide), projInv_coe_of_ne_zero (by norm_num)]
      congr 1; norm_num
    have hprep : [-2, -10, -1, -1] ++ [2, 2] = [-2, -10, -1, -1, 2, 2] := rfl
    rw [hprep, hpow, projSub_coe]
    congr 1; norm_num
  have hcop1 : IsCoprime (-431 : ℤ) 257 := ⟨96, 161, by norm_num⟩
  have hcop2 : IsCoprime (431 : ℤ) 174 := ⟨65, -161, by norm_num⟩
  have hhom₁ : Nonempty (hopfSurgerySpace (((5 / 2 : ℚ) : OnePoint ℚ))
      (((109 / 57 : ℚ) : OnePoint ℚ)) ≃ₜ LensSpaceManifold (-431) 257 hcop1) := by
    have hs :
        projSub (projSignPow (cfEvalPrepend ([1, 1, 10, 2, 1].reverse.map (-·)) 2 [2]) 5) 1 =
          slopeValue (-431, 257) := by
      rw [hval, slopeValue_of_snd_ne_zero (by decide)]
      norm_num
    have h := (hopfSurgery_theorem_basic_of_slopeValue 2 1 [2] [1, 10, 2, 1] hcop1 hs).2
    rwa [hp, hr] at h
  have hcop_neg : IsCoprime (431 : ℤ) (-257) := ⟨-96, -161, by norm_num⟩
  have hmod : (-257 : ℤ) ≡ 174 [ZMOD 431] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by norm_num⟩
  have hhom₂ : Nonempty (hopfSurgerySpace (((5 / 2 : ℚ) : OnePoint ℚ))
      (((109 / 57 : ℚ) : OnePoint ℚ)) ≃ₜ LensSpaceManifold 431 174 hcop2) :=
    ⟨hhom₁.some.trans <| (lensSpaceManifoldNeg hcop_neg (by simpa using hcop1)).trans
      (lensSpaceManifoldCongrMod hcop_neg hcop2 hmod)⟩
  exact ⟨hp, hr, hval, ⟨hcop1, hhom₁⟩, ⟨hcop2, hhom₂⟩⟩

/-- **Example 1.4** (`arXiv:2410.13014v1`, Section 1, lines 188–190):
Hopf link surgery with `(3/2, 3/4)` yields `L(1, 0) ≅ \mathbb{S}^3`. -/
theorem example1_4_hopfSurgery :
    cfEval 1 [2] = (((3 / 2 : ℚ) : OnePoint ℚ)) ∧
      cfEvalSnocAddOne 0 [1, 2] = (((3 / 4 : ℚ) : OnePoint ℚ)) ∧
      projSub (projSignPow (cfEvalPrepend ([0, 1, 2].reverse.map (-·)) 1 [2]) 3) 1 = ∞ ∧
      Nonempty (hopfSurgerySpace (((3 / 2 : ℚ) : OnePoint ℚ)) (((3 / 4 : ℚ) : OnePoint ℚ)) ≃ₜ
        LensSpaceManifold 1 0 isCoprime_one_left) ∧
      Nonempty (hopfSurgerySpace (((3 / 2 : ℚ) : OnePoint ℚ)) (((3 / 4 : ℚ) : OnePoint ℚ)) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hp : cfEval 1 [2] = (((3 / 2 : ℚ) : OnePoint ℚ)) :=
    cfEval_cons_rat (by norm_num) (cfEval_nil 2) (by norm_num)
  have hr : cfEvalSnocAddOne 0 [1, 2] = (((3 / 4 : ℚ) : OnePoint ℚ)) := by
    rw [cfEvalSnocAddOne_cons, cfEvalSnocAddOne_cons, cfEvalSnocAddOne_nil,
      projInv_coe_of_ne_zero (by norm_num), projAdd_coe,
      projInv_coe_of_ne_zero (by norm_num), projAdd_coe]
    congr 1; norm_num
  have hval : projSub (projSignPow (cfEvalPrepend ([0, 1, 2].reverse.map (-·)) 1 [2]) 3) 1 =
      ∞ := by
    have hlist : ([0, 1, 2].reverse.map (-·)) = [-2, -1, 0] := by decide
    rw [hlist, cfEvalPrepend_cons_eq_cfEval]
    have hs1 : cfEval 0 [1, 2] = (((2 / 3 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) hp (by norm_num)
    have hs2 : cfEval (-1) [0, 1, 2] = (((1 / 2 : ℚ) : OnePoint ℚ)) :=
      cfEval_cons_rat (by norm_num) hs1 (by norm_num)
    have hs3 : cfEval (-2) [-1, 0, 1, 2] = ((0 : ℚ) : OnePoint ℚ) :=
      cfEval_cons_rat (by norm_num) hs2 (by norm_num)
    have hprep : [-1, 0] ++ [1, 2] = [-1, 0, 1, 2] := rfl
    rw [hprep, hs3, projSignPow_of_odd (by decide), projInv_zero, projSub_infty]
  have hhom₁ : Nonempty (hopfSurgerySpace (((3 / 2 : ℚ) : OnePoint ℚ))
      (((3 / 4 : ℚ) : OnePoint ℚ)) ≃ₜ LensSpaceManifold 1 0 isCoprime_one_left) := by
    have hs :
        projSub (projSignPow (cfEvalPrepend ([0, 1, 2].reverse.map (-·)) 1 [2]) 3) 1 =
          slopeValue (1, 0) := by
      rw [hval, slopeValue_of_snd_eq_zero rfl]
    have h := (hopfSurgery_theorem_basic_of_slopeValue 1 0 [2] [1, 2] isCoprime_one_left hs).2
    rwa [hp, hr] at h
  have hhom₂ : Nonempty (hopfSurgerySpace (((3 / 2 : ℚ) : OnePoint ℚ))
      (((3 / 4 : ℚ) : OnePoint ℚ)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨hhom₁.some.trans (lensSpaceManifoldHomeomorphSphere 1 0 isCoprime_one_left rfl)⟩
  exact ⟨hp, hr, hval, hhom₁, hhom₂⟩

/-! ### 4. Criterion for $\mathbb{S}^3$ surgery (`\label{cor: sphere}`, lines 376–407) -/

/-- **Corollary 3.2**: for rational surgery coefficients `p/q` and `r/s`
(`q ≠ 0`, `s ≠ 0`) satisfying `p * r - q * s = ±1`, surgery on the Hopf link yields $\mathbb{S}^3$.
-/
theorem hopfSurgery_sphere_of_mul_sub_mul_eq_one_or_neg_one {p q r s : ℤ} (hq : q ≠ 0)
    (hs : s ≠ 0) (hprs : p * r - q * s = 1 ∨ p * r - q * s = -1) :
    Nonempty (hopfSurgerySpace (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)
        (((r : ℚ) / (s : ℚ) : ℚ) : OnePoint ℚ) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let a₀ : ℤ := (ratStandardCF ((p : ℚ) / (q : ℚ))).1
  let as : List ℤ := (ratStandardCF ((p : ℚ) / (q : ℚ))).2
  have hstd : IsStandardCF a₀ as := isStandardCF_ratStandardCF _
  have hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ) := cfEval_ratStandardCF _
  obtain ⟨l, hl⟩ := exists_cfEval_zero_cons_append_eq_rat_div hq hs hstd hcf hprs
  have hsnoc : (((r : ℚ) / (s : ℚ) : ℚ) : OnePoint ℚ) =
      cfEvalSnocAddOne 0 ((a₀ :: as) ++ [l - 1]) := by
    rw [hl, cfEvalSnocAddOne_append_singleton, sub_add_cancel, List.cons_append]
  have hprep :
      cfEvalPrepend (((0 : ℤ) :: ((a₀ :: as) ++ [l - 1])).reverse.map (-·)) a₀ as =
        cfEval (-l + 1) ((a₀ :: as).reverse.map (-·) ++ 0 :: a₀ :: as) := by
    have hrev :
        ((0 : ℤ) :: ((a₀ :: as) ++ [l - 1])).reverse.map (-·) =
          (-l + 1) :: ((a₀ :: as).reverse.map (-·) ++ [0]) := by
      simp only [List.reverse_cons, List.reverse_append, List.map_append, List.map_cons,
        List.map_nil, neg_zero]
      have hneg : -(l - 1) = -l + 1 := by ring
      rw [hneg, List.append_assoc]
      rfl
    rw [hrev, cfEvalPrepend_cons_eq_cfEval, List.append_assoc]
    rfl
  have hlen : ((a₀ :: as) ++ [l - 1]).length + 1 = as.length + 3 := by
    simp [List.length_append]
  have hcalc :
      projSub
          (projSignPow
            (cfEvalPrepend (((0 : ℤ) :: ((a₀ :: as) ++ [l - 1])).reverse.map (-·)) a₀ as)
            (((a₀ :: as) ++ [l - 1]).length + 1))
          1 =
        if Even (as.length + 3) then ∞ else ((-1 : ℚ) : OnePoint ℚ) := by
    rw [hprep, hlen]
    exact projSub_projSignPow_cfEval_neg_add_one_reverse_zero_append l a₀ as (as.length + 3)
  by_cases hev : Even (as.length + 3)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hcalc
    have heq :
        projSub
            (projSignPow
              (cfEvalPrepend (((0 : ℤ) :: ((a₀ :: as) ++ [l - 1])).reverse.map (-·)) a₀ as)
              (((a₀ :: as) ++ [l - 1]).length + 1))
            1 =
          slopeValue (1, 0) := by
      rw [hcalc, slopeValue_of_snd_eq_zero rfl]
    obtain ⟨e⟩ := (hopfSurgery_theorem_basic_of_slopeValue a₀ 0 as ((a₀ :: as) ++ [l - 1])
      isCoprime_one_left heq).2
    rw [hcf, ← hsnoc] at e
    exact ⟨e.trans (lensSpaceManifoldHomeomorphSphere 1 0 isCoprime_one_left rfl)⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev] at hcalc
    have heq :
        projSub
            (projSignPow
              (cfEvalPrepend (((0 : ℤ) :: ((a₀ :: as) ++ [l - 1])).reverse.map (-·)) a₀ as)
              (((a₀ :: as) ++ [l - 1]).length + 1))
            1 =
          slopeValue (1, -1) := by
      rw [hcalc, slopeValue_of_snd_ne_zero (by decide)]
      congr 1; norm_num
    obtain ⟨e⟩ := (hopfSurgery_theorem_basic_of_slopeValue a₀ 0 as ((a₀ :: as) ++ [l - 1])
      isCoprime_one_left heq).2
    rw [hcf, ← hsnoc] at e
    exact ⟨e.trans (lensSpaceManifoldHomeomorphSphere 1 (-1) isCoprime_one_left rfl)⟩

/-- Arbitrary `LinkDehnFilling` form of **Corollary 3.2**: every
3-manifold `Y` obtained by Hopf link Dehn surgery with coefficients `p/q` and `r/s` satisfying
`p * r - q * s = ±1` is homeomorphic to $\mathbb{S}^3$. -/
theorem hopfSurgery_sphere_dehnFilling_of_mul_sub_mul {p q r s : ℤ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hprs : p * r - q * s = 1 ∨ p * r - q * s = -1) {Y : Type*} [TopologicalSpace Y]
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus
      (hopfSlopes (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)
        (((r : ℚ) / (s : ℚ) : ℚ) : OnePoint ℚ)) Y) :
    Nonempty (Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e₁⟩ := nonempty_homeomorph_hopfSurgerySpace F
  obtain ⟨e₂⟩ := hopfSurgery_sphere_of_mul_sub_mul_eq_one_or_neg_one hq hs hprs
  exact ⟨e₁.trans e₂⟩

/-- Reduced-rational form of **Corollary 3.2**: if `x y : ℚ` satisfy
`x.num * y.num - (x.den : ℤ) * (y.den : ℤ) = ±1`, then `(x, y)` Hopf surgery yields $\mathbb{S}^3$.
-/
theorem hopfSurgery_sphere_of_rat {x y : ℚ}
    (hxy : x.num * y.num - (x.den : ℤ) * (y.den : ℤ) = 1 ∨
      x.num * y.num - (x.den : ℤ) * (y.den : ℤ) = -1) :
    Nonempty (hopfSurgerySpace (x : OnePoint ℚ) (y : OnePoint ℚ) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hx : (x.num : ℚ) / ((x.den : ℤ) : ℚ) = x := by simpa using Rat.num_div_den x
  have hy : (y.num : ℚ) / ((y.den : ℤ) : ℚ) = y := by simpa using Rat.num_div_den y
  have h := hopfSurgery_sphere_of_mul_sub_mul_eq_one_or_neg_one
    (Nat.cast_pos.mpr x.pos).ne' (Nat.cast_pos.mpr y.pos).ne' hxy
  rwa [hx, hy] at h

end Papers.arxiv_2410_13014
