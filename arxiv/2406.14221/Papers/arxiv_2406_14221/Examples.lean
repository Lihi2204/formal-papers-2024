module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliusz Brzeziński, Jan Stevens, "On
   unsolvable equations of prime degree", arXiv:2406.14221, https://arxiv.org/abs/2406.14221v3,
   DOI: https://doi.org/10.1080/00029890.2026.2660614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2406_14221.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2406_14221.FieldExtensions
import Papers.arxiv_2406_14221.KroneckerTheorem
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Worked Examples and Counterexamples for Prime-Degree Solvability

This module formalizes worked examples and counterexamples from Juliusz Brzeziński and Jan
Stevens, *On unsolvable equations of prime degree* (`arXiv:2406.14221`), under standard Lean
axioms.

## Main declarations

- `quinticExample`, `quinticExampleBot`, `quinticExample_irreducible`,
  `quinticExample_deriv_roots`, `quinticExample_realRoots_card`,
  `quinticExample_not_solvableByRadicals`: the unsolvable quintic $X^5 - 4X - 2$ and its three
  real and two nonreal roots.
- `cubicTwo`, `cubicTwoBot`, `cubicTwo_solvable_one_real_root`: the solvable cubic $X^3 - 2$
  witnessing the unique-real-root and negative-discriminant branch of Kronecker's theorem and
  Galois' theorem.
- `erratum_epstein_requires_irreducible`: witness demonstrating that irreducibility of $\varphi$
  is indispensable in Proposition 16.
- `erratum_prop18_counterexample`: counterexample over $\mathbb{Q}(i)$ with $q = 28$ and
  $\alpha = \zeta_7 \sqrt[4]{2}$ showing that primality of $q$ is indispensable in Proposition 18.

## Source correspondence

- `Kronecker-Weber-final.tex` (`arXiv:2406.14221`):
  - Section 1 (`lines 310–326`, Figure 1 `\label{figgraph}`): `quinticExample`,
    `quinticExampleBot`, `quinticExample_irreducible`, `quinticExample_deriv_roots`,
    `quinticExample_realRoots_card`, `quinticExample_not_solvableByRadicals`.
  - Section 1 & Section 3 (`lines 215–220`, `257–263`, `726–732`, `1072–1077`): `cubicTwo`,
    `cubicTwoBot`, `cubicTwo_solvable_one_real_root`.
  - Section 4 (`lines 922–931`, Proposition 16 `\label{epstein}`):
    `erratum_epstein_requires_irreducible`.
  - Section 4 (`lines 1050–1059`, Proposition 18 without primality of $q$):
    `erratum_prop18_counterexample`.

## Formalization notes

- Proposition 18 (`lines 1050–1059`): omits the hypothesis that $q$ is prime;
  `erratum_prop18_counterexample` gives an explicit counterexample over $\mathbb{Q}(i)$ with
  $q = 28$.
- Historical remark on Proposition 16 (`lines 922–931`): Brzeziński and Stevens include
  `[irreducible]` on $\varphi$ while noting that Weber–Wellstein omitted it;
  `erratum_epstein_requires_irreducible` confirms irreducibility of $\varphi$ cannot be dropped.
-/

public section

open Polynomial IntermediateField
open scoped ComplexConjugate

namespace Papers.arxiv_2406_14221

/-! ### Private Algebraic Helpers -/

private lemma irreducible_map_ringEquiv {A B : Type*} [Field A] [Field B] (e : A ≃+* B)
    {g : A[X]} : Irreducible (g.map e.toRingHom) ↔ Irreducible g :=
  MulEquiv.irreducible_iff (Polynomial.mapEquiv e)

private noncomputable def ratEquivBot (F : Type*) [Field F] [CharZero F] :
    ℚ ≃+* (⊥ : Subfield F) :=
  RingEquiv.ofBijective (algebraMap ℚ (⊥ : Subfield F))
    ⟨(algebraMap ℚ (⊥ : Subfield F)).injective, fun x ↦ by
      have hle : (⊥ : Subfield F) ≤ (Rat.castHom F).fieldRange := bot_le
      obtain ⟨q, hq⟩ := hle x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩

private lemma aeval_ofReal_eq (f : ℚ[X]) (r : ℝ) :
    aeval (r : ℂ) f = ((aeval r f : ℝ) : ℂ) := by
  change eval₂ (algebraMap ℚ ℂ) (r : ℂ) f = Complex.ofRealHom (eval₂ (algebraMap ℚ ℝ) r f)
  rw [Polynomial.hom_eval₂]
  congr 1

private lemma realRoots_map_bot_card {f : ℚ[X]} (hf : f ≠ 0) :
    (realRoots (f.map (algebraMap ℚ (⊥ : Subfield ℂ)))).card =
      Nat.card {r : ℝ // aeval r f = 0} := by
  let fB := f.map (algebraMap ℚ (⊥ : Subfield ℂ))
  have hfB0 : fB ≠ 0 := Polynomial.map_ne_zero hf
  have heq : ∀ r : ℝ, aeval (r : ℂ) fB = 0 ↔ aeval r f = 0 := fun r ↦ by
    rw [show fB = f.map (algebraMap ℚ (⊥ : Subfield ℂ)) from rfl,
      Polynomial.aeval_map_algebraMap, aeval_ofReal_eq, Complex.ofReal_eq_zero]
  let ψ : {r : ℝ // aeval r f = 0} ≃ realRoots fB :=
    { toFun := fun r ↦ ⟨(r.1 : ℂ), (mem_realRoots_iff hfB0).mpr
        ⟨(heq r.1).mpr r.2, Complex.ofReal_im r.1⟩⟩
      invFun := fun z ↦ ⟨z.1.re, by
        have hz := (mem_realRoots_iff hfB0).mp z.2
        exact (heq z.1.re).mp ((Complex.ext rfl hz.2.symm : (z.1.re : ℂ) = z.1) ▸ hz.1)⟩
      left_inv := fun r ↦ Subtype.ext (Complex.ofReal_re r.1)
      right_inv := fun z ↦ Subtype.ext (Complex.ext rfl
        ((mem_realRoots_iff hfB0).mp z.2).2.symm) }
  rw [← Fintype.card_coe (realRoots fB), ← Nat.card_eq_fintype_card, ← Nat.card_congr ψ]

private lemma not_irreducible_map_of_mem_aeval {K E : Type*} [Field K] [Field E] [Algebra K E]
    (L : IntermediateField K E) {f : K[X]} (hf_deg : 1 < f.natDegree) {β : E}
    (hβ_mem : β ∈ L) (hβ : aeval β f = 0) : ¬ Irreducible (f.map (algebraMap K L)) := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf_deg
  let F : L[X] := f.map (algebraMap K L)
  let β' : L := ⟨β, hβ_mem⟩
  have hcoe := Polynomial.aeval_algHom_apply L.val β' f
  have hβ'_root : F.IsRoot β' := by
    rw [IsRoot.def, eval_map_algebraMap]
    exact L.val.injective (by simpa [β'] using hcoe.symm.trans hβ)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hβ'_root
  have hF_ne : F ≠ 0 := Polynomial.map_ne_zero hf0
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hF_ne)
  have hF_deg : F.natDegree = f.natDegree := natDegree_map _
  intro hmap_irr
  rcases hmap_irr.isUnit_or_isUnit hq with h1 | h2
  · have := Polynomial.natDegree_eq_zero_of_isUnit h1; rw [natDegree_X_sub_C] at this; omega
  · have h2d := Polynomial.natDegree_eq_zero_of_isUnit h2
    have hmul := natDegree_mul (X_sub_C_ne_zero β') hq_ne
    rw [← hq, hF_deg, natDegree_X_sub_C, h2d] at hmul
    omega

/-! ### Quintic Example `X^5 - 4X - 2` -/

/-- The quintic polynomial `X^5 - 4X - 2` over `ℚ`. -/
noncomputable def quinticExample : ℚ[X] := X ^ 5 - C 4 * X - C 2

/-- Propositional unfolding equation for `quinticExample`. -/
lemma quinticExample_def : quinticExample = X ^ 5 - C 4 * X - C 2 := by rfl

/-- `quinticExample` viewed over the prime subfield `⊥ : Subfield ℂ`. -/
noncomputable def quinticExampleBot : (⊥ : Subfield ℂ)[X] :=
  quinticExample.map (algebraMap ℚ (⊥ : Subfield ℂ))

/-- Propositional unfolding equation for `quinticExampleBot`. -/
lemma quinticExampleBot_def :
    quinticExampleBot = quinticExample.map (algebraMap ℚ (⊥ : Subfield ℂ)) := by rfl

/-- `X^5 - 4X - 2` is irreducible over `ℚ` by Eisenstein's criterion at `p = 2`. -/
theorem quinticExample_irreducible : Irreducible quinticExample := by
  let fZ : ℤ[X] := X ^ 5 - C 4 * X - C 2
  have hfZ_monic : fZ.Monic := by
    rw [show fZ = X ^ 5 - (C 4 * X + C 2) from sub_sub _ _ _]
    exact monic_X_pow_sub (by compute_degree! : (C 4 * X + C 2 : ℤ[X]).degree < (5 : ℕ))
  have hfZ_deg : fZ.natDegree = 5 := by dsimp only [fZ]; compute_degree!
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hmem : ∀ {n : ℕ}, n < fZ.natDegree → fZ.coeff n ∈ P := fun {n} hn ↦ by
    rw [hfZ_deg] at hn; rw [Ideal.mem_span_singleton]; interval_cases n <;> simp [fZ, coeff_X]
  have hnot_mem : fZ.coeff 0 ∉ P ^ 2 := by
    dsimp only [fZ, P]; rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simp
  have hfZ_irr : Irreducible fZ :=
    (hfZ_monic.isEisensteinAt_of_mem_of_notMem hP_prime.ne_top hmem hnot_mem).irreducible
      hP_prime hfZ_monic.isPrimitive (hfZ_deg ▸ by norm_num)
  have hmap : fZ.map (Int.castRingHom ℚ) = quinticExample := by
    rw [quinticExample_def]; simp [fZ]; rfl
  rw [← hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hfZ_monic.isPrimitive).mp hfZ_irr

/-- Real roots of the derivative `5x^4 - 4` of `x^5 - 4x - 2`. -/
theorem quinticExample_deriv_roots (x : ℝ) :
    5 * x ^ 4 - 4 = 0 ↔
      x = (4 / 5 : ℝ) ^ (1 / 4 : ℝ) ∨ x = -((4 / 5 : ℝ) ^ (1 / 4 : ℝ)) := by
  let c : ℝ := (4 / 5 : ℝ) ^ (1 / 4 : ℝ)
  have hc4 : c ^ 4 = 4 / 5 := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1 : 5 * x ^ 4 - 4 = 0 ↔ (x ^ 2) ^ 2 = (c ^ 2) ^ 2 := by
    constructor <;> intro h <;> linarith [hc4]
  have h2 : (x ^ 2) ^ 2 = (c ^ 2) ^ 2 ↔ x ^ 2 = c ^ 2 :=
    ⟨fun h ↦ (pow_left_inj₀ (sq_nonneg x) (sq_nonneg c) (by norm_num)).mp h, fun h ↦ by rw [h]⟩
  rw [h1, h2, sq_eq_sq_iff_eq_or_eq_neg]

/-- `X^5 - 4X - 2` has exactly 3 real roots and 5 complex roots. -/
theorem quinticExample_realRoots_card :
    (realRoots quinticExampleBot).card = 3 ∧
    (complexRoots quinticExampleBot).card = 5 ∧
    Nat.card {r : ℝ // aeval r quinticExample = 0} = 3 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 5 - 4 * x - 2
  let c : ℝ := (4 / 5 : ℝ) ^ (1 / 4 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_lt1 : c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hc4 : c ^ 4 = 4 / 5 := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hderiv : ∀ x : ℝ, HasDerivAt g (5 * x ^ 4 - 4) x := fun x ↦ by
    simpa [g] using ((hasDerivAt_pow 5 x).sub ((hasDerivAt_id x).const_mul (4 : ℝ))).sub_const 2
  have hcont : Continuous g := by fun_prop
  have hmono1 : StrictMonoOn g (Set.Iic (-c)) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic (-c)) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Iic] at hx
    have hpow : c ^ 4 < (-x) ^ 4 :=
      pow_lt_pow_left₀ (by linarith [Set.mem_Iio.mp hx]) hc_pos.le (by norm_num)
    rw [(hderiv x).deriv]; linarith [hc4, show (-x) ^ 4 = x ^ 4 by ring]
  have hanti2 : StrictAntiOn g (Set.Icc (-c) c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-c) c) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hpow : |x| ^ 4 < c ^ 4 :=
      pow_lt_pow_left₀ (abs_lt.mpr hx) (abs_nonneg x) (by norm_num)
    have h_eq : x ^ 4 = |x| ^ 4 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring
    rw [(hderiv x).deriv]; linarith [hc4, h_eq]
  have hmono3 : StrictMonoOn g (Set.Ici c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici c) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hpow : c ^ 4 < x ^ 4 := pow_lt_pow_left₀ (Set.mem_Ioi.mp hx) hc_pos.le (by norm_num)
    rw [(hderiv x).deriv]; linarith [hc4]
  obtain ⟨r₁, ⟨hr1_gt, hr1_lt⟩, hr1_eq⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1)
    hcont.continuousOn (by dsimp only [g]; norm_num : (0 : ℝ) ∈ Set.Ioo (g (-2)) (g (-1)))
  have hneg_c_pos : 0 < g (-c) := by
    have hlt := hmono1 (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr le_rfl) (by linarith)
    have hm1 : g (-1) = 1 := by dsimp only [g]; norm_num
    linarith
  obtain ⟨r₂, ⟨hr2_gt, hr2_lt⟩, hr2_eq⟩ := intermediate_value_Ioo' (by linarith : -c ≤ 0)
    hcont.continuousOn
    (⟨by dsimp only [g]; norm_num, hneg_c_pos⟩ : (0 : ℝ) ∈ Set.Ioo (g 0) (g (-c)))
  obtain ⟨r₃, ⟨hr3_gt, hr3_lt⟩, hr3_eq⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    hcont.continuousOn (by dsimp only [g]; norm_num : (0 : ℝ) ∈ Set.Ioo (g 1) (g 2))
  have haeval_iff : ∀ r : ℝ, aeval r quinticExample = 0 ↔ g r = 0 := fun r ↦ by
    rw [quinticExample_def]; simp only [map_sub, map_pow, map_mul, map_ofNat, aeval_X]; rfl
  have hroot_mem : ∀ r : ℝ, aeval r quinticExample = 0 ↔ r ∈ ({r₁, r₂, r₃} : Finset ℝ) := by
    intro r
    rw [haeval_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hr
      rcases le_or_gt r (-c) with hle1 | hgt1
      · exact Or.inl (hmono1.injOn hle1 (Set.mem_Iic.mpr (by linarith)) (hr.trans hr1_eq.symm))
      · rcases le_or_gt r c with hle2 | hgt2
        · exact Or.inr (Or.inl (hanti2.injOn ⟨hgt1.le, hle2⟩ ⟨hr2_gt.le, by linarith⟩
            (hr.trans hr2_eq.symm)))
        · exact Or.inr (Or.inr (hmono3.injOn hgt2.le (Set.mem_Ici.mpr (by linarith))
            (hr.trans hr3_eq.symm)))
    · rintro (rfl | rfl | rfl) <;> assumption
  have hcard_finset : ({r₁, r₂, r₃} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [show r₁ ≠ r₂ by linarith, show r₁ ≠ r₃ by linarith]),
      Finset.card_insert_of_notMem (by simp [show r₂ ≠ r₃ by linarith]), Finset.card_singleton]
  have hcard_nat : Nat.card {r : ℝ // aeval r quinticExample = 0} = 3 := by
    let φ : {r : ℝ // aeval r quinticExample = 0} ≃ ({r₁, r₂, r₃} : Finset ℝ) :=
      { toFun := fun r ↦ ⟨r.1, (hroot_mem r.1).mp r.2⟩,
        invFun := fun r ↦ ⟨r.1, (hroot_mem r.1).mpr r.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_finset]
  have hirr_bot : Irreducible quinticExampleBot := by
    rw [quinticExampleBot_def]
    exact (irreducible_map_ringEquiv (ratEquivBot ℂ)).mpr quinticExample_irreducible
  have hdeg_bot : quinticExampleBot.natDegree = 5 := by
    rw [quinticExampleBot_def, natDegree_map, quinticExample_def]; compute_degree!
  refine ⟨?_, ?_, hcard_nat⟩
  · rw [quinticExampleBot_def, realRoots_map_bot_card quinticExample_irreducible.ne_zero,
      hcard_nat]
  · rw [complexRoots_card_eq_natDegree_of_irreducible hirr_bot, hdeg_bot]

/-- `X^5 - 4X - 2` is not solvable by radicals over `ℚ`. -/
theorem quinticExample_not_solvableByRadicals : ¬ IsPolySolvableByRadicals quinticExample := by
  intro hsolv
  let e : ℚ ≃+* (⊥ : Subfield ℝ) := ratEquivBot ℝ
  let fR : (⊥ : Subfield ℝ)[X] := quinticExample.map e.toRingHom
  have hfR_irr : Irreducible fR := (irreducible_map_ringEquiv e).mpr quinticExample_irreducible
  have hfR_deg : fR.natDegree = 5 := by
    dsimp only [fR]; rw [natDegree_map, quinticExample_def]; compute_degree!
  have hkron := kronecker_theorem_subfieldReal ⊥ hfR_irr (by rw [hfR_deg]; decide)
    (by rw [hfR_deg]; decide)
    (isPolySolvableByRadicals_map_ringEquiv e quinticExample_irreducible.ne_zero hsolv)
  have heq : ∀ r : ℝ, aeval r fR = 0 ↔ aeval r quinticExample = 0 := fun r ↦ by
    have hcomp : (algebraMap (⊥ : Subfield ℝ) ℝ).comp e.toRingHom = algebraMap ℚ ℝ :=
      RingHom.ext fun q ↦ by simp [e, ratEquivBot]
    simp only [fR, aeval_def, eval₂_map, hcomp]
  let φ : {r : ℝ // aeval r fR = 0} ≃ {r : ℝ // aeval r quinticExample = 0} :=
    { toFun := fun r ↦ ⟨r.1, (heq r.1).mp r.2⟩, invFun := fun r ↦ ⟨r.1, (heq r.1).mpr r.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard : Nat.card {r : ℝ // aeval r fR = 0} = 3 := by
    rw [Nat.card_congr φ]; exact quinticExample_realRoots_card.2.2
  rw [hcard, hfR_deg] at hkron; omega

/-! ### Solvable Cubic `X^3 - 2` (Unique Real Root and Negative Discriminant) -/

/-- The cubic polynomial `X^3 - 2` over `ℚ`. -/
noncomputable def cubicTwo : ℚ[X] := X ^ 3 - C 2

/-- Propositional unfolding equation for `cubicTwo`. -/
lemma cubicTwo_def : cubicTwo = X ^ 3 - C 2 := by rfl

/-- `cubicTwo` viewed over the prime subfield `⊥ : Subfield ℂ`. -/
noncomputable def cubicTwoBot : (⊥ : Subfield ℂ)[X] :=
  cubicTwo.map (algebraMap ℚ (⊥ : Subfield ℂ))

/-- Propositional unfolding equation for `cubicTwoBot`. -/
lemma cubicTwoBot_def :
    cubicTwoBot = cubicTwo.map (algebraMap ℚ (⊥ : Subfield ℂ)) := by rfl

/-- `X^3 - 2` is irreducible of prime degree `3`, solvable by radicals, has a unique real root,
and has negative discriminant, witnessing the unique-real-root and negative-discriminant branch of
Kronecker's theorem and Galois' theorem. -/
theorem cubicTwo_solvable_one_real_root :
    Irreducible cubicTwo ∧
    cubicTwo.natDegree = 3 ∧
    IsPolySolvableByRadicals cubicTwo ∧
    Nat.card {r : ℝ // aeval r cubicTwo = 0} = 1 ∧
    (cubicTwo.discr : ℝ) < 0 ∧
    Irreducible cubicTwoBot ∧
    cubicTwoBot.natDegree = 3 ∧
    IsPolySolvableByRadicals cubicTwoBot ∧
    HasRealCoeffs cubicTwoBot ∧
    (realRoots cubicTwoBot).card = 1 ∧
    (complexRoots cubicTwoBot).card = 3 ∧
    (cubicTwoBot.discr : ℂ).re < 0 := by
  have hcube_eq : cubicTwo = (X ^ 3 - 2 : ℚ[X]) := by rw [cubicTwo_def, map_ofNat]
  have h_irr : Irreducible cubicTwo := hcube_eq ▸ TauCeti.irreducible_X_pow_three_sub_two
  have h_deg : cubicTwo.natDegree = 3 := by rw [cubicTwo_def]; compute_degree!
  have h_solv : IsPolySolvableByRadicals cubicTwo := by
    rw [isPolySolvableByRadicals_iff]
    intro α hα
    have hα_root : aeval α cubicTwo = 0 := (mem_rootSet.mp hα).2
    rw [cubicTwo_def, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hα_root
    have h2 : (algebraMap ℚ (AlgebraicClosure ℚ) 2 : AlgebraicClosure ℚ) ∈
        solvableByRad ℚ (AlgebraicClosure ℚ) := IntermediateField.algebraMap_mem _ 2
    exact solvableByRad.rad_mem (n := 3) (by norm_num) (hα_root ▸ h2)
  let r₀ : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hr0_pos : 0 < r₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hr0_cube : r₀ ^ 3 = 2 := by
    dsimp only [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have haeval_iff : ∀ r : ℝ, aeval r cubicTwo = 0 ↔ r = r₀ := fun r ↦ by
    rw [cubicTwo_def, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero,
      show algebraMap ℚ ℝ 2 = (2 : ℝ) by norm_num]
    refine ⟨fun hr ↦ ?_, fun hr ↦ hr ▸ hr0_cube⟩
    have hfac : (r - r₀) * ((r + r₀ / 2) ^ 2 + 3 / 4 * r₀ ^ 2) = 0 := by
      linarith [show (r - r₀) * ((r + r₀ / 2) ^ 2 + 3 / 4 * r₀ ^ 2) = r ^ 3 - r₀ ^ 3 by ring,
        hr, hr0_cube]
    rcases mul_eq_zero.mp hfac with h0 | hpos
    · linarith
    · exfalso; nlinarith [sq_nonneg (r + r₀ / 2), sq_pos_of_pos hr0_pos]
  let φ : {r : ℝ // aeval r cubicTwo = 0} ≃ Unit :=
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨r₀, (haeval_iff r₀).mpr rfl⟩,
      left_inv := fun r ↦ Subtype.ext ((haeval_iff r.1).mp r.2).symm, right_inv := fun _ ↦ rfl }
  have h_real_card : Nat.card {r : ℝ // aeval r cubicTwo = 0} = 1 := by
    rw [Nat.card_congr φ, Nat.card_unique]
  have h_discr_val : cubicTwo.discr = -108 := hcube_eq ▸ TauCeti.discr_X_pow_three_sub_two
  have h_discr_neg : (cubicTwo.discr : ℝ) < 0 := by rw [h_discr_val]; norm_num
  let eBot : ℚ ≃+* (⊥ : Subfield ℂ) := ratEquivBot ℂ
  have hmap_bot : cubicTwoBot = cubicTwo.map eBot.toRingHom := by rw [cubicTwoBot_def]; congr 1
  have hbot_irr : Irreducible cubicTwoBot := hmap_bot ▸ (irreducible_map_ringEquiv eBot).mpr h_irr
  have hbot_deg : cubicTwoBot.natDegree = 3 := by rw [cubicTwoBot_def, natDegree_map, h_deg]
  have hbot_real : HasRealCoeffs cubicTwoBot := by
    refine hasRealCoeffs_of_forall_im_eq_zero (fun z hz ↦ ?_) cubicTwoBot
    obtain ⟨r, rfl⟩ := (bot_le : (⊥ : Subfield ℂ) ≤ Complex.ofRealHom.fieldRange) hz
    exact Complex.ofReal_im r
  have hbot_discr : (cubicTwoBot.discr : ℂ).re < 0 := by
    have hd_map : cubicTwoBot.discr = algebraMap ℚ (⊥ : Subfield ℂ) cubicTwo.discr := by
      rw [cubicTwoBot_def]
      exact Polynomial.discr_map_of_natDegree_eq (algebraMap ℚ (⊥ : Subfield ℂ))
        (natDegree_map (algebraMap ℚ (⊥ : Subfield ℂ)))
    rw [hd_map, h_discr_val, show ((algebraMap ℚ (⊥ : Subfield ℂ) (-108) :
      (⊥ : Subfield ℂ)) : ℂ) = (-108 : ℂ) from by norm_cast]
    norm_num
  refine ⟨h_irr, h_deg, h_solv, h_real_card, h_discr_neg, hbot_irr, hbot_deg,
    hmap_bot ▸ isPolySolvableByRadicals_map_ringEquiv eBot h_irr.ne_zero h_solv, hbot_real, ?_, ?_,
    hbot_discr⟩
  · rw [cubicTwoBot_def, realRoots_map_bot_card h_irr.ne_zero, h_real_card]
  · rw [complexRoots_card_eq_natDegree_of_irreducible hbot_irr, hbot_deg]

/-! ### Erratum: Indispensability of Irreducibility in Epstein's Criterion -/

private lemma cubicSevenPoly_irreducible :
    Irreducible (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) := by
  let fZ : ℤ[X] := X ^ 3 + X ^ 2 - C 2 * X - C 1
  have hfZ_deg : fZ.natDegree = 3 := by dsimp only [fZ]; compute_degree!
  have hfZ_monic : fZ.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hfZ_deg]; simp [fZ, coeff_X, coeff_one]
  let f : ℚ[X] := X ^ 3 + X ^ 2 - 2 * X - 1
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hf_deg]; decide : f.natDegree ∈ Finset.Icc 1 3) fun r hr ↦ ?_
  have hr' : aeval r fZ = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]; change eval r (fZ.map (algebraMap ℤ ℚ)) = 0
    rw [show fZ.map (algebraMap ℤ ℚ) = f by simp [fZ, f]]; exact hr
  obtain ⟨m, rfl, hm_dvd⟩ := exists_integer_of_is_root_of_monic hfZ_monic hr'
  rw [show fZ.coeff 0 = -1 by simp [fZ, coeff_X], dvd_neg] at hm_dvd
  rw [IsRoot.def] at hr
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hm_dvd) with rfl | rfl <;>
    · have hev := hr
      simp only [map_neg, map_one, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat,
        eval_one] at hev
      norm_num at hev

/-- Counterexample showing why irreducibility of `φ` cannot be omitted from Epstein's
reducibility-degree criterion: `f = X^3 + X^2 - 2X - 1` is irreducible of prime degree `3`,
`φ = (X - 1) * f` is reducible of degree `4`, and every complex root `β` of `f` satisfies
`aeval β φ = 0` and makes `f` reducible over `ℚ⟮β⟯`, yet `¬ (f.natDegree ∣ φ.natDegree)`. -/
theorem erratum_epstein_requires_irreducible :
    let f : ℚ[X] := X ^ 3 + X ^ 2 - 2 * X - 1
    let φ : ℚ[X] := (X - 1) * f
    Irreducible f ∧ f.natDegree.Prime ∧ f.natDegree = 3 ∧
      ¬ Irreducible φ ∧ φ.natDegree = 4 ∧
      (∃ β : ℂ, aeval β f = 0) ∧
      (∀ β : ℂ, aeval β f = 0 →
        aeval β φ = 0 ∧ ¬ Irreducible (f.map (algebraMap ℚ ℚ⟮β⟯))) ∧
      ¬ (f.natDegree ∣ φ.natDegree) := by
  intro f φ
  have hf_irr : Irreducible f := cubicSevenPoly_irreducible
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hX1_deg : (X - 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have hX1_ne : (X - 1 : ℚ[X]) ≠ 0 := by
    simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1 : ℚ)
  have hφ_not_irr : ¬ Irreducible φ := fun hirr ↦ by
    rcases hirr.isUnit_or_isUnit (rfl : φ = (X - 1) * f) with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit h2; omega
  have hφ_deg : φ.natDegree = 4 := by
    dsimp only [φ]; rw [natDegree_mul hX1_ne hf_irr.ne_zero, hX1_deg, hf_deg]
  have hex_root : ∃ β : ℂ, aeval β f = 0 := by
    have hfC_deg : 0 < (f.map (algebraMap ℚ ℂ)).degree := by
      rw [degree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
        degree_eq_natDegree hf_irr.ne_zero, hf_deg]
      exact Nat.cast_pos.mpr (by norm_num)
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℚ ℂ)) hfC_deg.ne'
    exact ⟨β, by rw [aeval_def, eval₂_eq_eval_map]; exact IsRoot.def.mp hβ⟩
  have h_reducible : ∀ β : ℂ, aeval β f = 0 →
      aeval β φ = 0 ∧ ¬ Irreducible (f.map (algebraMap ℚ ℚ⟮β⟯)) := fun β hβ ↦
    ⟨by simp [φ, hβ], not_irreducible_map_of_mem_aeval ℚ⟮β⟯ (by rw [hf_deg]; decide)
      (IntermediateField.mem_adjoin_simple_self ℚ β) hβ⟩
  exact ⟨hf_irr, by rw [hf_deg]; decide, hf_deg, hφ_not_irr, hφ_deg, hex_root, h_reducible,
    by rw [hf_deg, hφ_deg]; decide⟩

/-! ### Erratum: Indispensability of Primality of `q` in the `radNorm` Dichotomy -/

private noncomputable abbrev gaussianRat : Subfield ℂ :=
  (IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)).toSubfield

private lemma gaussianRat_isConjInvariant :
    IsConjInvariant gaussianRat ∧ Complex.I ∈ gaussianRat := by
  let Kif : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
  have hI : Complex.I ∈ Kif := IntermediateField.mem_adjoin_simple_self ℚ Complex.I
  let S : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | z ∈ Kif ∧ star z ∈ Kif}
      mul_mem' := fun {a b} ha hb ↦ ⟨Kif.mul_mem ha.1 hb.1, by
        rw [star_mul, mul_comm]; exact Kif.mul_mem ha.2 hb.2⟩
      add_mem' := fun {a b} ha hb ↦ ⟨Kif.add_mem ha.1 hb.1, by
        rw [star_add]; exact Kif.add_mem ha.2 hb.2⟩
      inv_mem' := fun {a} ha ↦ ⟨Kif.inv_mem ha.1, by rw [star_inv₀]; exact Kif.inv_mem ha.2⟩
      algebraMap_mem' := fun q ↦ ⟨Kif.algebraMap_mem q, by
        change (starRingEnd ℂ) (algebraMap ℚ ℂ q) ∈ Kif
        rw [Complex.conj_eq_iff_im.mpr (by simp)]; exact Kif.algebraMap_mem q⟩ }
  have hle : Kif ≤ S := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨hI, by change (starRingEnd ℂ) Complex.I ∈ Kif; rw [Complex.conj_I]; exact Kif.neg_mem hI⟩
  rw [isConjInvariant_iff]
  exact ⟨fun z hz ↦ (hle hz).2, hI⟩

private lemma gaussianRat_isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨X ^ 2 + 1, ?_, by simp⟩
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  exact ne_zero_of_natDegree_gt (by rw [hdeg]; exact Nat.zero_lt_two)

private lemma gaussianRat_minpoly_deg :
    (minpoly ℚ Complex.I).natDegree = 2 ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)) = 2 := by
  have hI_alg := gaussianRat_isAlgebraic_I
  have _ : FiniteDimensional ℚ ℚ⟮Complex.I⟯ :=
    IntermediateField.adjoin.finiteDimensional hI_alg.isIntegral
  have hdeg2 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hne : (X ^ 2 + 1 : ℚ[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (by rw [hdeg2]; exact Nat.zero_lt_two)
  have hdeg_le : (minpoly ℚ Complex.I).natDegree ≤ 2 :=
    hdeg2 ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ Complex.I (by simp)) hne
  have hfin_eq : Module.finrank ℚ ℚ⟮Complex.I⟯ = (minpoly ℚ Complex.I).natDegree :=
    simple_extension_finrank hI_alg
  have hfin_pos : 0 < Module.finrank ℚ ℚ⟮Complex.I⟯ := Module.finrank_pos
  have hfin_ne1 : Module.finrank ℚ ℚ⟮Complex.I⟯ ≠ 1 := fun h1 ↦ by
    have hbot : ℚ⟮Complex.I⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp
      (hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ Complex.I)
    have him := congr_arg Complex.im hq; simp at him
  omega

private lemma radNorm_28_128_eq : radNorm 28 (128 : gaussianRat) = Real.sqrt 2 := by
  let a : gaussianRat := (128 : gaussianRat)
  have ha_coe : (a : ℂ) = (128 : ℂ) := by norm_cast
  have hsq : (radNorm 28 a) ^ 2 = 2 := by
    rw [radNorm_def, ha_coe, show Complex.normSq (128 : ℂ) = (2 : ℝ) ^ (14 : ℕ) by
      norm_num [Complex.normSq_apply]]
    change (((2 : ℝ) ^ (14 : ℕ)) ^ (1 / (28 : ℝ))) ^ (2 : ℕ) = 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 2 14, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← hsq, Real.sqrt_sq (radNorm_nonneg 28 a)]

private lemma radNorm_28_128_notMem :
    (radNorm 28 (128 : gaussianRat) : ℂ) ∉ gaussianRat := by
  intro hmem
  let Kif := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
  obtain ⟨c, hc, -⟩ := simple_extension_unique_repr gaussianRat_isAlgebraic_I
    (⟨(radNorm 28 (128 : gaussianRat) : ℂ), hmem⟩ : Kif)
  have hdeg2 : (minpoly ℚ Complex.I).natDegree = 2 := gaussianRat_minpoly_deg.1
  let i0 : Fin (minpoly ℚ Complex.I).natDegree := ⟨0, by omega⟩
  let i1 : Fin (minpoly ℚ Complex.I).natDegree := ⟨1, by omega⟩
  have hcoe : (radNorm 28 (128 : gaussianRat) : ℂ) = (c i0 : ℂ) + (c i1 : ℂ) * Complex.I := by
    have hv : (radNorm 28 (128 : gaussianRat) : ℂ) =
        ∑ i, ((c i • (⟨Complex.I, IntermediateField.mem_adjoin_simple_self ℚ Complex.I⟩ : Kif) ^
          (i : ℕ) : Kif) : ℂ) := (congr_arg Subtype.val hc).trans (IntermediateField.coe_sum Kif _)
    have hsum : ∀ x : Fin (minpoly ℚ Complex.I).natDegree → ℂ,
        (∑ j : Fin (minpoly ℚ Complex.I).natDegree, x j) = x i0 + x i1 := fun x ↦ by
      rw [← Equiv.sum_comp (finCongr hdeg2.symm), Fin.sum_univ_two]; rfl
    rw [hv, hsum]; simp [Algebra.smul_def, i0, i1]
  have him := congr_arg Complex.im hcoe
  simp at him
  have hre' : radNorm 28 (128 : gaussianRat) = (c i0 : ℝ) := by
    simpa [him.symm] using congr_arg Complex.re hcoe
  exact irrational_sqrt_two ⟨c i0, (radNorm_28_128_eq.symm.trans hre').symm⟩

private lemma zeta7_star_eq_inv {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    ζ ≠ 0 ∧ star ζ = ζ⁻¹ := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hnorm : Complex.normSq ζ = 1 :=
    (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg ζ) (by norm_num : 7 ≠ 0)).mp
      (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have hmul : ζ * star ζ = 1 := by
    change ζ * (starRingEnd ℂ) ζ = 1; rw [Complex.mul_conj, hnorm, Complex.ofReal_one]
  exact ⟨hζ0, mul_left_cancel₀ hζ0 (by rw [hmul, mul_inv_cancel₀ hζ0])⟩

private lemma zeta7_real_root_of_poly {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) {k : ℕ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    (ζ ^ k + ζ ^ (7 - k)).im = 0 ∧
      (ζ ^ k + ζ ^ (7 - k)) ^ 3 + (ζ ^ k + ζ ^ (7 - k)) ^ 2 -
        2 * (ζ ^ k + ζ ^ (7 - k)) - 1 = 0 := by
  obtain ⟨hζ0, hstar_ζ⟩ := zeta7_star_eq_inv hζ
  have hinv_pow : (ζ⁻¹) ^ k = ζ ^ (7 - k) := mul_left_cancel₀ (pow_ne_zero k hζ0) <| by
    rw [← mul_pow, mul_inv_cancel₀ hζ0, one_pow, ← pow_add, Nat.add_sub_cancel' (by omega),
      hζ.pow_eq_one]
  have hinv_sub : (ζ⁻¹) ^ (7 - k) = ζ ^ k := mul_left_cancel₀ (pow_ne_zero (7 - k) hζ0) <| by
    rw [← mul_pow, mul_inv_cancel₀ hζ0, one_pow, ← pow_add, Nat.sub_add_cancel (by omega),
      hζ.pow_eq_one]
  have him : (ζ ^ k + ζ ^ (7 - k)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, starRingEnd_apply, star_add, star_pow, star_pow, hstar_ζ,
      hinv_pow, hinv_sub, add_comm]
  let w : ℂ := ζ ^ k
  have hw7 : w ^ 7 = 1 := by
    dsimp only [w]; rw [← pow_mul, mul_comm k 7, pow_mul, hζ.pow_eq_one, one_pow]
  have hw0 : w ≠ 0 := pow_ne_zero k hζ0
  have hgeom : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 = 0 := by
    have hmul : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6) = 0 := by
      rw [show (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6) = w ^ 7 - 1 by ring,
        hw7, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
  have hpow6 : ζ ^ (7 - k) = w ^ 6 := mul_left_cancel₀ hw0 <| by
    calc w * ζ ^ (7 - k) = ζ ^ (k + (7 - k)) := by dsimp only [w]; rw [← pow_add]
      _ = w ^ 7 := by rw [Nat.add_sub_cancel' (by omega), hζ.pow_eq_one, hw7]
      _ = w * w ^ 6 := by ring
  have hpoly : w ^ 3 * ((ζ ^ k + ζ ^ (7 - k)) ^ 3 + (ζ ^ k + ζ ^ (7 - k)) ^ 2 -
      2 * (ζ ^ k + ζ ^ (7 - k)) - 1) = 0 := by
    change w ^ 3 * ((w + ζ ^ (7 - k)) ^ 3 + (w + ζ ^ (7 - k)) ^ 2 -
      2 * (w + ζ ^ (7 - k)) - 1) = 0
    rw [hpow6]
    calc w ^ 3 * ((w + w ^ 6) ^ 3 + (w + w ^ 6) ^ 2 - 2 * (w + w ^ 6) - 1)
        = (w ^ 7) ^ 3 + 3 * (w ^ 7) ^ 2 * w ^ 2 + 3 * (w ^ 7) * w ^ 4 + w ^ 6 +
            (w ^ 7) ^ 2 * w + 2 * (w ^ 7) * w ^ 3 + w ^ 5 - 2 * (w ^ 7) * w ^ 2 -
            2 * w ^ 4 - w ^ 3 := by ring
      _ = 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 := by rw [hw7]; ring
      _ = 0 := hgeom
  exact ⟨him, (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 3 hw0)⟩

private lemma zeta7_root_ne {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) (j k : ℕ)
    (hj1 : 1 ≤ j) (hjk : j < k) (hk3 : k ≤ 3) :
    ζ ^ j + ζ ^ (7 - j) ≠ ζ ^ k + ζ ^ (7 - k) := by
  intro heq
  have hmul : ζ ^ (j + k) * ((ζ ^ j + ζ ^ (7 - j)) - (ζ ^ k + ζ ^ (7 - k))) =
      (ζ ^ j - ζ ^ k) * (ζ ^ (j + k) - 1) := by
    rw [mul_sub, mul_add, mul_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
      show j + k + (7 - j) = 7 + k by omega, show j + k + (7 - k) = 7 + j by omega,
      pow_add ζ 7 k, pow_add ζ 7 j, hζ.pow_eq_one, one_mul, one_mul, pow_add ζ j k]; ring
  rw [sub_eq_zero.mpr heq, mul_zero] at hmul
  rcases mul_eq_zero.mp hmul.symm with h1 | h2
  · have := hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (sub_eq_zero.mp h1)
    omega
  · exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.mp h2)

private lemma prop18Poly_props :
    let f : gaussianRat[X] := X ^ 3 + X ^ 2 - C (2 : gaussianRat) * X - 1
    HasRealCoeffs f ∧ f.natDegree = 3 ∧ Irreducible f := by
  intro f
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hreal : HasRealCoeffs f := by
    rw [hasRealCoeffs_iff_exists_real_poly]
    refine ⟨X ^ 3 + X ^ 2 - C 2 * X - 1, by rw [hf_deg]; compute_degree!, ?_⟩
    simp only [f, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, map_ofNat]
  let Kif := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
  let e : Kif ≃+* gaussianRat :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let fQ : ℚ[X] := X ^ 3 + X ^ 2 - 2 * X - 1
  have _ : FiniteDimensional ℚ Kif :=
    IntermediateField.adjoin.finiteDimensional gaussianRat_isAlgebraic_I.isIntegral
  have hfQ_deg : fQ.natDegree = 3 := by dsimp only [fQ]; compute_degree!
  have hcop : Nat.Coprime fQ.natDegree (Module.finrank ℚ Kif) := by
    rw [hfQ_deg, gaussianRat_minpoly_deg.2]; decide
  have hfKif_irr : Irreducible (fQ.map (algebraMap ℚ Kif)) :=
    irreducible_of_coprime_finrank cubicSevenPoly_irreducible hcop
  have hf_eq : f = (fQ.map (algebraMap ℚ Kif)).map e.toRingHom := by
    simp only [f, fQ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]; rfl
  exact ⟨hreal, hf_deg, hf_eq ▸ (irreducible_map_ringEquiv e).mpr hfKif_irr⟩

/-- Explicit counterexample disproving the `radNorm` dichotomy when primality of `q` is omitted:
over `K = ℚ(i)`, the cubic `f = X^3 + X^2 - 2X - 1` is irreducible of odd prime degree `3` with
real coefficients, `K⟮α⟯` with `α = ζ_7 * 2^(1/4)` and `α ^ 28 = 128` (`q = 28`) is a normal,
conjugation-invariant extension over which `f` becomes reducible, and `(radNorm 28 128 : ℂ) ∉ K`,
yet `(realRoots f).card = 3 ≠ 1`. -/
theorem erratum_prop18_counterexample :
    let K : Subfield ℂ := (IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)).toSubfield
    let f : K[X] := X ^ 3 + X ^ 2 - C (2 : K) * X - 1
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
    let r₂ : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
    let α : ℂ := ζ * r₂
    let a : K := (128 : K)
    IsConjInvariant K ∧ Complex.I ∈ K ∧
      Irreducible f ∧ f.natDegree = 3 ∧ f.natDegree.Prime ∧ Odd f.natDegree ∧ HasRealCoeffs f ∧
      ¬ (28 : ℕ).Prime ∧ (28 = f.natDegree → ∃ ε : K, IsPrimitiveRoot (ε : ℂ) f.natDegree) ∧
      α ^ 28 = (a : ℂ) ∧ α ∉ K ∧
      K⟮α⟯ = IntermediateField.adjoin K ({ζ, r₂} : Set ℂ) ∧ Normal K K⟮α⟯ ∧
      IsConjInvariant K⟮α⟯.toSubfield ∧
      ¬ Irreducible (f.map (algebraMap K K⟮α⟯)) ∧
      (radNorm 28 a : ℂ) ∉ K ∧
      (realRoots f).card = 3 ∧ (complexRoots f).card = 3 ∧ (realRoots f).card ≠ 1 := by
  intro K f ζ r₂ α a
  have hK_conj : IsConjInvariant K := gaussianRat_isConjInvariant.1
  have hI_mem : Complex.I ∈ K := gaussianRat_isConjInvariant.2
  have hf_real : HasRealCoeffs f := prop18Poly_props.1
  have hf_deg : f.natDegree = 3 := prop18Poly_props.2.1
  have hf_irr : Irreducible f := prop18Poly_props.2.2
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  obtain ⟨hζ0, hstar_ζ⟩ := zeta7_star_eq_inv hζ
  have hr2_pow4 : r₂ ^ 4 = (2 : ℂ) := by
    dsimp only [r₂]; rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα_pow28 : α ^ 28 = (a : ℂ) := by
    have hζ28 : ζ ^ 28 = 1 := by
      rw [show (28 : ℕ) = 7 * 4 by rfl, pow_mul, hζ.pow_eq_one, one_pow]
    have hr28 : r₂ ^ 28 = (128 : ℂ) := by
      rw [show (28 : ℕ) = 4 * 7 by rfl, pow_mul, hr2_pow4]; norm_num
    have ha_coe : (a : ℂ) = (128 : ℂ) := by norm_cast
    dsimp only [α]; rw [mul_pow, hζ28, hr28, one_mul, ha_coe]
  have hρ_not : (radNorm 28 a : ℂ) ∉ K := radNorm_28_128_notMem
  have hα_not : α ∉ K := fun hα_mem ↦ by
    have hstar_mem : star α ∈ K := (isConjInvariant_iff.mp hK_conj) α hα_mem
    have hζ_mul : ζ * star ζ = 1 := by rw [hstar_ζ, mul_inv_cancel₀ hζ0]
    have hr2_sq : r₂ * star r₂ = (Real.sqrt 2 : ℂ) := by
      dsimp only [r₂]
      rw [← starRingEnd_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.sqrt_eq_rpow]
    have hρ_eq : (radNorm 28 a : ℂ) = α * star α := by
      calc (radNorm 28 a : ℂ) = (Real.sqrt 2 : ℂ) := congr_arg ((↑) : ℝ → ℂ) radNorm_28_128_eq
        _ = (ζ * star ζ) * (r₂ * star r₂) := by rw [hζ_mul, hr2_sq, one_mul]
        _ = α * star α := by dsimp only [α]; rw [star_mul]; ring
    exact hρ_not (hρ_eq ▸ K.mul_mem hα_mem hstar_mem)
  have hadj_eq : K⟮α⟯ = IntermediateField.adjoin K ({ζ, r₂} : Set ℂ) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact mul_mem (IntermediateField.subset_adjoin K _ (by simp))
        (IntermediateField.subset_adjoin K _ (by simp))
    · rw [IntermediateField.adjoin_le_iff]
      have hα_mem : α ∈ K⟮α⟯ := IntermediateField.mem_adjoin_simple_self K α
      have hζ4 : ζ ^ 4 = α ^ 4 / ((2 : K) : ℂ) := by
        have h2coe : ((2 : K) : ℂ) = 2 := by norm_cast
        dsimp only [α]; rw [mul_pow, hr2_pow4, h2coe, mul_div_cancel_right₀ _ (by norm_num)]
      have hζ_mem : ζ ∈ K⟮α⟯ := by
        have hζ4_mem : ζ ^ 4 ∈ K⟮α⟯ :=
          hζ4 ▸ K⟮α⟯.div_mem (K⟮α⟯.pow_mem hα_mem 4) (IntermediateField.algebraMap_mem K⟮α⟯ 2)
        have hζ8 : ζ = (ζ ^ 4) ^ 2 := by
          rw [← pow_mul, show 4 * 2 = 7 + 1 by rfl, pow_add, hζ.pow_eq_one, one_mul, pow_one]
        exact hζ8 ▸ K⟮α⟯.pow_mem hζ4_mem 2
      have hr2_mem : r₂ ∈ K⟮α⟯ :=
        (mul_div_cancel_left₀ r₂ hζ0).symm ▸ K⟮α⟯.div_mem hα_mem hζ_mem
      rintro z (rfl | hz)
      · exact hζ_mem
      · exact (Set.mem_singleton_iff.mp hz) ▸ hr2_mem
  have hζ_mem : ζ ∈ K⟮α⟯ := hadj_eq ▸ IntermediateField.subset_adjoin K _ (by simp)
  have hr2_mem : r₂ ∈ K⟮α⟯ := hadj_eq ▸ IntermediateField.subset_adjoin K _ (by simp)
  have hnormal : Normal K K⟮α⟯ := by
    let g₁ : K[X] := X ^ 4 - C (2 : K)
    let g₂ : K[X] := X ^ 7 - 1
    let g : K[X] := g₁ * g₂
    have hg1_deg : g₁.natDegree = 4 := by dsimp only [g₁]; compute_degree!
    have hg2_deg : g₂.natDegree = 7 := by dsimp only [g₂]; compute_degree!
    have hg_ne : g ≠ 0 := mul_ne_zero
      (ne_zero_of_natDegree_gt (by rw [hg1_deg]; exact Nat.succ_pos 3))
      (ne_zero_of_natDegree_gt (by rw [hg2_deg]; exact Nat.succ_pos 6))
    let r₂' : K⟮α⟯ := ⟨r₂, hr2_mem⟩
    let i' : K⟮α⟯ := algebraMap K K⟮α⟯ ⟨Complex.I, hI_mem⟩
    let ζ' : K⟮α⟯ := ⟨ζ, hζ_mem⟩
    let α' : K⟮α⟯ := ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩
    have hr2'_pow4 : r₂' ^ 4 = algebraMap K K⟮α⟯ (2 : K) :=
      Subtype.ext (by change r₂ ^ 4 = ((2 : K) : ℂ); rw [hr2_pow4]; norm_cast)
    have hζ'_prim : IsPrimitiveRoot ζ' 7 :=
      (IsPrimitiveRoot.map_iff_of_injective (Subfield.subtype K⟮α⟯.toSubfield).injective).mp hζ
    have hg1_splits : (g₁.map (algebraMap K K⟮α⟯)).Splits := by
      have hg1_map : g₁.map (algebraMap K K⟮α⟯) =
          (X - C r₂') * (X - C (i' * r₂')) * (X - C (-r₂')) * (X - C (-i' * r₂')) := by
        dsimp only [g₁]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hr2'_pow4]
        have hCi : (C i' : K⟮α⟯[X]) ^ 2 = -1 := by
          rw [← map_pow, show i' ^ 2 = -1 from Subtype.ext Complex.I_sq, map_neg, map_one]
        simp only [map_pow, map_mul, map_neg]
        linear_combination (C r₂' ^ 2 * X ^ 2 - C r₂' ^ 4) * hCi
      rw [hg1_map]
      exact (((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
        (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)
    have hg2_splits : (g₂.map (algebraMap K K⟮α⟯)).Splits := by
      dsimp only [g₂]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, ← C_1]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ'_prim (one_pow 7)
    have hr2'_root : r₂' ∈ g.rootSet K⟮α⟯ :=
      mem_rootSet'.mpr ⟨Polynomial.map_ne_zero hg_ne, by simp [g, g₁, hr2'_pow4]⟩
    have hζ'_root : ζ' ∈ g.rootSet K⟮α⟯ :=
      mem_rootSet'.mpr ⟨Polynomial.map_ne_zero hg_ne, by simp [g, g₂, hζ'_prim.pow_eq_one]⟩
    have hα'_alg : IsAlgebraic K α' := ⟨X ^ 28 - C a, fun h0 ↦ by
      have hd := congr_arg natDegree h0; rw [natDegree_X_pow_sub_C, natDegree_zero] at hd; omega,
      by simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; exact Subtype.ext hα_pow28⟩
    have htop_if : IntermediateField.adjoin K ({α'} : Set K⟮α⟯) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      have hle : K⟮α⟯ ≤ (IntermediateField.adjoin K ({α'} : Set K⟮α⟯)).map K⟮α⟯.val :=
        adjoin_simple_le_iff.mpr ⟨α', mem_adjoin_simple_self K α', rfl⟩
      obtain ⟨z, hz, hzy⟩ := hle y.2; exact Subtype.ext hzy ▸ hz
    have hadj_top : Algebra.adjoin K (g.rootSet K⟮α⟯) = ⊤ := eq_top_iff.mpr <| by
      rw [← top_toSubalgebra, ← htop_if, adjoin_simple_toSubalgebra_of_isAlgebraic hα'_alg,
        Algebra.adjoin_le_iff]
      intro z hz; rw [Set.mem_singleton_iff.mp hz]
      exact mul_mem (Algebra.subset_adjoin hζ'_root) (Algebra.subset_adjoin hr2'_root)
    have _ : g.IsSplittingField K K⟮α⟯ :=
      ⟨by rw [show g = g₁ * g₂ from rfl, Polynomial.map_mul]; exact hg1_splits.mul hg2_splits,
        hadj_top⟩
    exact Normal.of_isSplittingField g
  have hL_conj : IsConjInvariant K⟮α⟯.toSubfield := by
    rw [isConjInvariant_adjoin_singleton_iff hK_conj α]
    have hstar_ζ' : star ζ = ζ ^ 6 := mul_left_cancel₀ hζ0 <| by
      rw [hstar_ζ, mul_inv_cancel₀ hζ0, ← pow_succ', hζ.pow_eq_one]
    have hstar_r2 : star r₂ = r₂ := by
      dsimp only [r₂]; rw [← starRingEnd_apply, Complex.conj_ofReal]
    have hstar_α : star α = r₂ * ζ ^ 6 := by
      dsimp only [α]; rw [star_mul, hstar_r2, hstar_ζ']
    exact hstar_α ▸ K⟮α⟯.mul_mem hr2_mem (K⟮α⟯.pow_mem hζ_mem 6)
  have hfaeval : ∀ z : ℂ, z ^ 3 + z ^ 2 - 2 * z - 1 = 0 → aeval z f = 0 := fun z hz ↦ by
    dsimp only [f]
    simp only [map_sub, map_add, map_pow, map_mul, aeval_X, aeval_C, map_one]
    have h2coe : ((2 : K) : ℂ) = 2 := by norm_cast
    change z ^ 3 + z ^ 2 - ((2 : K) : ℂ) * z - 1 = 0; rwa [h2coe]
  have hred : ¬ Irreducible (f.map (algebraMap K K⟮α⟯)) :=
    not_irreducible_map_of_mem_aeval K⟮α⟯ (by rw [hf_deg]; decide)
      (K⟮α⟯.add_mem (K⟮α⟯.pow_mem hζ_mem 1) (K⟮α⟯.pow_mem hζ_mem 6))
      (hfaeval _ (zeta7_real_root_of_poly hζ (k := 1) (by norm_num) (by norm_num)).2)
  have hcomp_card : (complexRoots f).card = 3 := by
    rw [complexRoots_card_eq_natDegree_of_irreducible hf_irr, hf_deg]
  have hreal_card : (realRoots f).card = 3 := by
    let β : ℕ → ℂ := fun k ↦ ζ ^ k + ζ ^ (7 - k)
    have hβ_mem : ∀ {k : ℕ}, 1 ≤ k → k ≤ 3 → β k ∈ realRoots f := fun hk1 hk3 ↦
      (mem_realRoots_iff hf_irr.ne_zero).mpr
        ⟨hfaeval _ (zeta7_real_root_of_poly hζ hk1 hk3).2,
          (zeta7_real_root_of_poly hζ hk1 hk3).1⟩
    have hsub : ({β 1, β 2, β 3} : Finset ℂ) ⊆ realRoots f := fun z hz ↦ by
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact hβ_mem (by norm_num) (by norm_num)
    have h12 : β 1 ≠ β 2 := zeta7_root_ne hζ 1 2 (by norm_num) (by norm_num) (by norm_num)
    have h13 : β 1 ≠ β 3 := zeta7_root_ne hζ 1 3 (by norm_num) (by norm_num) (by norm_num)
    have h23 : β 2 ≠ β 3 := zeta7_root_ne hζ 2 3 (by norm_num) (by norm_num) (by norm_num)
    have hcard3 : ({β 1, β 2, β 3} : Finset ℂ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have h3_le : 3 ≤ (realRoots f).card := hcard3 ▸ Finset.card_le_card hsub
    have hle_3 : (realRoots f).card ≤ 3 := hcomp_card ▸ realRoots_card_le_complexRoots_card f
    omega
  exact ⟨hK_conj, hI_mem, hf_irr, hf_deg, by rw [hf_deg]; decide, by rw [hf_deg]; decide, hf_real,
    by decide, fun h ↦ by rw [hf_deg] at h; omega, hα_pow28, hα_not, hadj_eq, hnormal, hL_conj,
    hred, hρ_not, hreal_card, hcomp_card, by omega⟩

end Papers.arxiv_2406_14221
