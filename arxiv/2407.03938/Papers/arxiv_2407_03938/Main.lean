module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Leader, Kada Williams, "Monochromatic
   Sumsets in Countable Colourings of Abelian Groups", arXiv:2407.03938,
   https://arxiv.org/abs/2407.03938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
import PaperLib.GroupTheory.Torsion.DivisibleStructure
import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.DFinsupp.Sigma
import Mathlib.Data.Rat.Encodable
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.GroupTheory.Torsion
import Papers.arxiv_2407_03938.OddDivisibleExtension
import Papers.arxiv_2407_03938.Profiles

/-!
# Monochromatic Sumsets in Countable Colourings of Abelian Groups

This module completes the formalization of Theorem 1 of Leader and Williams
(`arXiv:2407.03938`, "Monochromatic Sumsets in Countable Colourings of Abelian Groups"): every
abelian group containing no elements of order 4 admits a countable colouring with no distinct `x`
and `y` for which `{2 • x, 2 • y, x + y}` is monochromatic (equivalently, no two-element subset
`S` whose sumset `S + S` is monochromatic).

## Main declarations

- `no_monochromatic_two_sumset`: main theorem (`\label{main}` of `main.tex`).
- `no_monochromatic_card_two_sumset`: equivalent 2-element sumset `S + S` formulation.
- `noOrderFour_int_prod_zmod_two`, `zmod_four_has_order_four`: intended-domain non-vacuity
  witness on `ℤ × ZMod 2` (mixed infinite order and 2-torsion without order 4) and sharpness
  witness on `ZMod 4`.

## Source correspondence

- `main.tex` (`\label{main}`, lines 115–119 and 170–231):
  Baer splitting `H ≃+ D × X`, Prüfer decomposition of `D` at odd primes, quotient embedding of
  `X / T` into a rational direct sum, halving-uniqueness on `T`-cosets, and product colouring.

## Formalization Notes

None.
-/

public section

open scoped DirectSum

namespace Papers.arxiv_2407_03938

section InternalHelpers

private lemma pruferGroup_two_nsmul_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (t : Rat.PruferGroup p) (ht : 2 • t = 0) : t = 0 := by
  obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero hp t
  have hcop : Nat.Coprime 2 (p ^ k) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)).pow_right k
  obtain ⟨a, b, hab⟩ := hcop.isCoprime
  have h2z : ((2 : ℕ) : ℤ) • t = 0 := by rw [natCast_zsmul]; exact ht
  have hpkz : ((p ^ k : ℕ) : ℤ) • t = 0 := by rw [natCast_zsmul]; exact hk
  calc
    t = (1 : ℤ) • t := (one_zsmul t).symm
    _ = (a * ((2 : ℕ) : ℤ) + b * ((p ^ k : ℕ) : ℤ)) • t := by rw [hab]
    _ = a • (((2 : ℕ) : ℤ) • t) + b • (((p ^ k : ℕ) : ℤ) • t) := by
          rw [add_zsmul, mul_zsmul, mul_zsmul]
    _ = 0 := by rw [h2z, hpkz, smul_zero, smul_zero, add_zero]

private lemma homocyclicSocleIndex_two_isEmpty (D : Type*) [AddCommGroup D]
    (hD2 : ∀ d : D, 2 • d = 0 → d = 0) :
    IsEmpty (AddCommGroup.HomocyclicSocleIndex (AddCommGroup.primaryComponent D 2) 2) := by
  classical
  let P := AddCommGroup.primaryComponent D 2
  let _ : Module (ZMod 2) (AddCommGroup.pSocle P 2) := AddCommGroup.instModuleZModPSocle P 2
  refine ⟨fun i ↦ ?_⟩
  let b := @Module.Basis.ofVectorSpace (ZMod 2) (AddCommGroup.pSocle P 2) _ _
    (AddCommGroup.instModuleZModPSocle P 2)
  have hne : b i ≠ 0 := b.ne_zero i
  have h2 : 2 • ((b i : AddCommGroup.pSocle P 2) : P).1 = 0 := by
    simpa using congrArg Subtype.val ((AddCommGroup.mem_pSocle_iff).mp (b i).2)
  have h0 : ((b i : AddCommGroup.pSocle P 2) : P).1 = 0 := hD2 _ h2
  exact hne (Subtype.ext (Subtype.ext h0))

private lemma exists_divisibleOddTorsion_coloring (G : Type*) [AddCommGroup G] :
    ∃ cD : oddTorsion (OddDivisibleClosure G) → ℕ,
      ∀ d e : oddTorsion (OddDivisibleClosure G),
        cD (2 • d) = cD (2 • e) → cD (2 • d) = cD (d + e) → d = e := by
  classical
  let H := OddDivisibleClosure G
  let D := oddTorsion H
  have hD_tor : IsAddTorsion D := isAddTorsion_oddTorsion H
  let eTor : D ≃+ AddCommGroup.torsion D :=
    ((AddEquiv.addSubgroupCongr (AddCommGroup.torsion_eq_top_iff.mpr hD_tor)).trans
      AddSubgroup.topEquiv).symm
  let ePrufer := AddCommGroup.divisibleTorsionEquiv D
  let κ : Nat.Primes → Type _ := fun p ↦
    AddCommGroup.HomocyclicSocleIndex (AddCommGroup.primaryComponent D p.1) p.1
  let I_D := Σ p : Nat.Primes, κ p
  let J_D := {p : Nat.Primes // p.1 ≠ 2}
  have hne2 : ∀ ij : I_D, ij.1.1 ≠ 2 := by
    rintro ⟨⟨p, hp⟩, i⟩ hp2
    have hp_eq : (⟨p, hp⟩ : Nat.Primes) = ⟨2, Nat.prime_two⟩ := Subtype.ext hp2
    have hempty : IsEmpty (κ ⟨2, Nat.prime_two⟩) :=
      homocyclicSocleIndex_two_isEmpty D fun d hd ↦
        Subtype.ext (oddTorsion_two_nsmul_eq_zero d.2 (by simpa using congrArg Subtype.val hd))
    exact hempty.false (hp_eq ▸ i)
  let kind : I_D → J_D := fun ij ↦ ⟨ij.1, hne2 ij⟩
  let eFlat :
      (⨁ p : Nat.Primes, ⨁ _ : κ p, Rat.PruferGroup p.1) ≃+
        (⨁ ij : I_D, Rat.PruferGroup (kind ij).1.1) :=
    { DFinsupp.sigmaCurryEquiv.symm with
      map_add' := DFinsupp.sigmaUncurry_add }
  let eD := (eTor.trans ePrufer).trans eFlat
  have hcount : ∀ j : J_D, Countable (Rat.PruferGroup j.1.1) :=
    fun j ↦ countable_pruferGroup j.1.1
  have hno2 : ∀ (j : J_D) (t : Rat.PruferGroup j.1.1), 2 • t = 0 → t = 0 :=
    fun j t ht ↦ pruferGroup_two_nsmul_eq_zero j.1.2 j.2 t ht
  obtain ⟨cP, hcP⟩ := exists_directSumProfile_coloring hno2 kind
  refine ⟨fun d ↦ cP (eD d), fun d e h1 h2 ↦ eD.injective (hcP (eD d) (eD e) ?_ ?_)⟩
  · simpa only [map_nsmul] using h1
  · simpa only [map_nsmul, map_add] using h2

private lemma torsion_quotient_oddTorsion_two_nsmul_eq_zero {H : Type*} [AddCommGroup H]
    [PaperLib.AddCommGroup.IsDivisible (oddTorsion H)] (hH : NoOrderFour H)
    {t : H ⧸ oddTorsion H} (ht : t ∈ AddCommGroup.torsion (H ⧸ oddTorsion H)) :
    2 • t = 0 := by
  let D := oddTorsion H
  let X := H ⧸ D
  let eBaer : H ≃+ D × X := D.divisibleProdQuotientEquiv
  let s : X →+ H := eBaer.symm.toAddMonoidHom.comp (AddMonoidHom.inr D X)
  have hs_inj : Function.Injective s := by
    intro a b hab
    have hprod := eBaer.symm.injective hab
    exact congrArg Prod.snd hprod
  have hX : NoOrderFour X := NoOrderFour.of_injective hH hs_inj
  have hq_s : ∀ x : X, QuotientAddGroup.mk (s x) = x := by
    intro x
    have happ := AddSubgroup.divisibleProdQuotientEquiv_apply D (s x)
    have hinv : eBaer (s x) = (0, x) := eBaer.apply_symm_apply (0, x)
    exact (congrArg Prod.snd happ).symm.trans (congrArg Prod.snd hinv)
  have hx_fin : IsOfFinAddOrder t := (AddCommGroup.mem_torsion t).mp ht
  let n : ℕ := addOrderOf t
  have hn_pos : 0 < n := hx_fin.addOrderOf_pos
  have hn4 : ¬ 4 ∣ n := by
    rintro ⟨r, hnr⟩
    have hr_pos : 0 < r := by omega
    have h4rx : 4 • (r • t) = 0 := by
      rw [← mul_nsmul, mul_comm r 4, ← hnr]
      exact addOrderOf_nsmul_eq_zero t
    have h2rx : 2 • (r • t) = 0 :=
      (noOrderFour_iff_four_nsmul_eq_zero.mp hX) (r • t) h4rx
    have h2r_mul : (2 * r) • t = 0 := by
      rwa [mul_comm 2 r, mul_nsmul]
    have hdvd : n ∣ 2 * r := addOrderOf_dvd_of_nsmul_eq_zero h2r_mul
    have hle : n ≤ 2 * r := Nat.le_of_dvd (by omega) hdvd
    omega
  let m : ℕ := if Odd n then n else n / 2
  have hm_odd : Odd m := by
    by_cases hodd : Odd n
    · simp [m, hodd]
    · have hev : Even n := Nat.not_odd_iff_even.mp hodd
      obtain ⟨k, hk⟩ := hev
      have hk_eq : n / 2 = k := by omega
      have hm_eq : m = k := by simp [m, hodd, hk_eq]
      rw [hm_eq]
      by_contra hk_not_odd
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hk_not_odd
      exact hn4 ⟨j, by omega⟩
  have hm_zero : m • (2 • t) = 0 := by
    by_cases hodd : Odd n
    · have hm_eq : m = n := by simp [m, hodd]
      rw [hm_eq, smul_comm n 2 t, addOrderOf_nsmul_eq_zero, smul_zero]
    · have hn_eq : 2 * m = n := by
        have hev : Even n := Nat.not_odd_iff_even.mp hodd
        obtain ⟨k, hk⟩ := hev
        have hk_eq : n / 2 = k := by omega
        simp [m, hodd, hk_eq]
        omega
      rw [← mul_nsmul, hn_eq]
      exact addOrderOf_nsmul_eq_zero t
  have h2t_fin : IsOfFinAddOrder (2 • t) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm_odd.pos, hm_zero⟩
  have h2t_odd : Odd (addOrderOf (2 • t)) :=
    hm_odd.of_dvd_nat (addOrderOf_dvd_of_nsmul_eq_zero hm_zero)
  have hs_odd : s (2 • t) ∈ D := by
    rw [mem_oddTorsion_iff]
    refine ⟨hs_inj.isOfFinAddOrder_iff.mpr h2t_fin, ?_⟩
    rwa [addOrderOf_injective s hs_inj (2 • t)]
  rw [← hq_s (2 • t), QuotientAddGroup.eq_zero_iff]
  exact hs_odd

private lemma exists_quotient_torsion_coloring (X : Type*) [AddCommGroup X] :
    ∃ cX : X → ℕ,
      ∀ x y : X, cX (2 • x) = cX (2 • y) → cX (2 • x) = cX (x + y) →
        x - y ∈ AddCommGroup.torsion X := by
  classical
  let T := AddCommGroup.torsion X
  let Q := X ⧸ T
  let V := DivisibleHull Q
  let b := Module.Basis.ofVectorSpace ℚ V
  let eV := AddCommGroup.ratDirectSumEquivOfBasis b
  let π : X →+ (⨁ _ : Module.Basis.ofVectorSpaceIndex ℚ V, ℚ) :=
    eV.toAddMonoidHom.comp ((DivisibleHull.coeAddMonoidHom Q).comp (QuotientAddGroup.mk' T))
  have hno2 : ∀ (_ : Unit) (t : ℚ), 2 • t = 0 → t = 0 := fun _ t ht ↦ by
    rw [two_nsmul] at ht
    linarith
  obtain ⟨cY, hcY⟩ :=
    exists_directSumProfile_coloring hno2 (fun _ : Module.Basis.ofVectorSpaceIndex ℚ V ↦ ())
  refine ⟨fun x ↦ cY (π x), fun x y h1 h2 ↦ ?_⟩
  have hπ1 : cY (2 • π x) = cY (2 • π y) := by simpa only [map_nsmul] using h1
  have hπ2 : cY (2 • π x) = cY (π x + π y) := by simpa only [map_nsmul, map_add] using h2
  have hπ_eq : π x = π y := hcY (π x) (π y) hπ1 hπ2
  have hdiv_eq : (DivisibleHull.coeAddMonoidHom Q (QuotientAddGroup.mk' T x)) =
      DivisibleHull.coeAddMonoidHom Q (QuotientAddGroup.mk' T y) :=
    eV.injective hπ_eq
  have hq_eq : QuotientAddGroup.mk' T x = QuotientAddGroup.mk' T y :=
    DivisibleHull.coe_injective hdiv_eq
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
  exact hq_eq

private lemma eq_of_sub_mem_torsion_of_halvable {X : Type*} [AddCommGroup X]
    (hX : NoOrderFour X)
    (hT2 : ∀ t ∈ AddCommGroup.torsion X, 2 • t = 0)
    {u v : X} (hsub : u - v ∈ AddCommGroup.torsion X)
    (hu : ∃ g : X, 2 • g = u) (hv : ∃ h : X, 2 • h = v) :
    u = v := by
  obtain ⟨g, rfl⟩ := hu
  obtain ⟨h, rfl⟩ := hv
  have h2sub : 2 • (g - h) ∈ AddCommGroup.torsion X := by
    rwa [smul_sub]
  have h4sub : 4 • (g - h) = 0 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, mul_nsmul]
    exact hT2 _ h2sub
  have h2eq0 : 2 • (g - h) = 0 :=
    (noOrderFour_iff_four_nsmul_eq_zero.mp hX) (g - h) h4sub
  rw [smul_sub, sub_eq_zero] at h2eq0
  exact h2eq0

private lemma exists_halvable_coloring_of_oddDivisibleClosure (G : Type*) [AddCommGroup G]
    (hG : NoOrderFour G) :
    ∃ cH : OddDivisibleClosure G → ℕ,
      ∀ a b : OddDivisibleClosure G,
        cH (2 • a) = cH (2 • b) → cH (2 • a) = cH (a + b) → a = b := by
  classical
  let H := OddDivisibleClosure G
  have hH : NoOrderFour H := noOrderFour_oddDivisibleClosure hG
  let D := oddTorsion H
  let X := H ⧸ D
  let eBaer : H ≃+ D × X := D.divisibleProdQuotientEquiv
  let s : X →+ H := eBaer.symm.toAddMonoidHom.comp (AddMonoidHom.inr D X)
  have hs_inj : Function.Injective s := fun a b hab ↦
    congrArg Prod.snd (eBaer.symm.injective hab)
  have hX : NoOrderFour X := NoOrderFour.of_injective hH hs_inj
  have hT2 : ∀ t ∈ AddCommGroup.torsion X, 2 • t = 0 :=
    fun t ht ↦ torsion_quotient_oddTorsion_two_nsmul_eq_zero hH ht
  obtain ⟨cD, hcD⟩ := exists_divisibleOddTorsion_coloring G
  obtain ⟨cX, hcX⟩ := exists_quotient_torsion_coloring X
  let c3 : H → ℕ × ℕ × Bool := fun h ↦
    (cD (eBaer h).1, cX (eBaer h).2, decide (∃ w : H, 2 • w = h))
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (ℕ × ℕ × Bool)
  refine ⟨fun h ↦ enc (c3 h), fun a b h1 h2 ↦ ?_⟩
  have hc1 : c3 (2 • a) = c3 (2 • b) := henc h1
  have hc2 : c3 (2 • a) = c3 (a + b) := henc h2
  have hd_eq : (eBaer a).1 = (eBaer b).1 := by
    refine hcD (eBaer a).1 (eBaer b).1 ?_ ?_
    · simpa [c3, map_nsmul] using congrArg Prod.fst hc1
    · simpa [c3, map_nsmul, map_add] using congrArg Prod.fst hc2
  have hx_sub : (eBaer a).2 - (eBaer b).2 ∈ AddCommGroup.torsion X := by
    refine hcX (eBaer a).2 (eBaer b).2 ?_ ?_
    · simpa [c3, map_nsmul] using congrArg (fun p ↦ p.2.1) hc1
    · simpa [c3, map_nsmul, map_add] using congrArg (fun p ↦ p.2.1) hc2
  have hhalf_eq : decide (∃ w : H, 2 • w = 2 • a) = decide (∃ w : H, 2 • w = a + b) :=
    congrArg (fun p ↦ p.2.2) hc2
  have hhalf_a : decide (∃ w : H, 2 • w = 2 • a) = true :=
    decide_eq_true ⟨a, rfl⟩
  have hhalf_ab : ∃ w : H, 2 • w = a + b :=
    of_decide_eq_true (hhalf_eq.symm.trans hhalf_a)
  have hhalf_x_ab : ∃ g : X, 2 • g = (eBaer a).2 + (eBaer b).2 := by
    obtain ⟨w, hw⟩ := hhalf_ab
    refine ⟨(eBaer w).2, ?_⟩
    have hbaer := congrArg (fun h ↦ (eBaer h).2) hw
    simpa [map_nsmul, map_add] using hbaer
  have hsub_coset : 2 • (eBaer a).2 - ((eBaer a).2 + (eBaer b).2) ∈ AddCommGroup.torsion X := by
    have hdiff : 2 • (eBaer a).2 - ((eBaer a).2 + (eBaer b).2) = (eBaer a).2 - (eBaer b).2 := by
      rw [two_nsmul]; abel
    rwa [hdiff]
  have h2x_eq : 2 • (eBaer a).2 = (eBaer a).2 + (eBaer b).2 :=
    eq_of_sub_mem_torsion_of_halvable hX hT2 hsub_coset ⟨(eBaer a).2, rfl⟩ hhalf_x_ab
  have hx_eq : (eBaer a).2 = (eBaer b).2 := by
    rw [two_nsmul] at h2x_eq
    exact add_left_cancel h2x_eq
  exact eBaer.injective (Prod.ext hd_eq hx_eq)

end InternalHelpers

section MainTheorem

/-- **Leader–Williams Theorem**: Every additive abelian group `G` containing no
elements of order `4` admits a countable colouring `c : G → ℕ` such that there do not exist
distinct `x, y : G` with `{2 • x, 2 • y, x + y}` monochromatic. -/
theorem no_monochromatic_two_sumset {G : Type*} [AddCommGroup G]
    (hG : ∀ g : G, addOrderOf g ≠ 4) :
    ∃ c : G → ℕ,
      ¬ ∃ x y : G, x ≠ y ∧ c (2 • x) = c (2 • y) ∧ c (2 • x) = c (x + y) := by
  obtain ⟨cH, hcH⟩ := exists_halvable_coloring_of_oddDivisibleClosure G ((noOrderFour_iff G).mpr hG)
  let ι := toOddDivisibleClosure G
  have hι := toOddDivisibleClosure_injective G
  refine ⟨fun g ↦ cH (ι g), ?_⟩
  rintro ⟨x, y, hxy, h1, h2⟩
  have h1' : cH (2 • ι x) = cH (2 • ι y) := by simpa only [map_nsmul] using h1
  have h2' : cH (2 • ι x) = cH (ι x + ι y) := by simpa only [map_nsmul, map_add] using h2
  exact hxy (hι (hcH (ι x) (ι y) h1' h2'))

/-- Equivalent 2-element sumset formulation: if `G` is an additive abelian group with no elements of
order `4`, then there exists a countable colouring `c : G → ℕ` admitting no two-element subset
`S : Finset G` (`S.card = 2`) on whose sumset `{x + y | x ∈ S, y ∈ S}` the colouring `c` is
constant. -/
theorem no_monochromatic_card_two_sumset {G : Type*} [AddCommGroup G]
    (hG : ∀ g : G, addOrderOf g ≠ 4) :
    ∃ c : G → ℕ,
      ¬ ∃ (S : Finset G) (k : ℕ), S.card = 2 ∧
        ∀ x ∈ S, ∀ y ∈ S, c (x + y) = k := by
  classical
  obtain ⟨c, hc⟩ := no_monochromatic_two_sumset hG
  refine ⟨c, ?_⟩
  rintro ⟨S, k, hcard, hconst⟩
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hcard
  have hxS : x ∈ S := by rw [hS]; simp
  have hyS : y ∈ S := by rw [hS]; simp
  have h2x : c (2 • x) = k := by rw [two_nsmul]; exact hconst x hxS x hxS
  have h2y : c (2 • y) = k := by rw [two_nsmul]; exact hconst y hyS y hyS
  have hxyc : c (x + y) = k := hconst x hxS y hyS
  exact hc ⟨x, y, hxy, h2x.trans h2y.symm, h2x.trans hxyc.symm⟩

end MainTheorem

section NonVacuityAndSharpness

/-- Intended-domain non-vacuity witness: `ℤ × ZMod 2` mixes elements of infinite order with elements
of order `2`, contains no elements of order `4`, and therefore satisfies the hypotheses of
`no_monochromatic_two_sumset`. -/
theorem noOrderFour_int_prod_zmod_two :
    (∀ g : ℤ × ZMod 2, addOrderOf g ≠ 4) ∧
    (¬ IsOfFinAddOrder ((1 : ℤ), (0 : ZMod 2))) ∧
    (¬ IsOfFinAddOrder ((1 : ℤ), (1 : ZMod 2))) ∧
    addOrderOf (((1 : ℤ), (0 : ZMod 2)) - ((1 : ℤ), (1 : ZMod 2))) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← noOrderFour_def, noOrderFour_iff_four_nsmul_eq_zero]
    rintro ⟨a, b⟩ h4
    have h4a : (4 : ℤ) * a = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.fst h4
    have ha0 : a = 0 := by omega
    have h2b : 2 • b = 0 := by
      rw [two_nsmul, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    ext
    · simp [ha0]
    · exact h2b
  · intro hfin
    obtain ⟨n, hn, hnx⟩ := hfin.exists_nsmul_eq_zero
    have hna : (n : ℤ) * 1 = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.fst hnx
    omega
  · intro hfin
    obtain ⟨n, hn, hnx⟩ := hfin.exists_nsmul_eq_zero
    have hna : (n : ℤ) * 1 = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.fst hnx
    omega
  · have hdiff : (((1 : ℤ), (0 : ZMod 2)) - ((1 : ℤ), (1 : ZMod 2))) = ((0 : ℤ), (1 : ZMod 2)) := by
      ext <;> decide
    rw [hdiff]
    refine addOrderOf_eq_iff (Nat.two_pos) |>.mpr ⟨?_, ?_⟩
    · ext <;> decide
    · intro m hm0 hm2 h0
      have hm1 : m = 1 := by omega
      subst hm1
      have h1 : (1 : ZMod 2) = 0 := by simpa using congrArg Prod.snd h0
      exact (by decide : (1 : ZMod 2) ≠ 0) h1

/-- Sharpness witness: `ZMod 4` violates the order-4 exclusion hypothesis since `1 : ZMod 4` has
additive order `4`. -/
theorem zmod_four_has_order_four : addOrderOf (1 : ZMod 4) = 4 := by
  refine (addOrderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hm4 h0 ↦ ?_⟩
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl <;> revert h0 <;> decide

end NonVacuityAndSharpness

end Papers.arxiv_2407_03938

end
