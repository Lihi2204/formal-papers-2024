module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Kumbhakar, "New and General Type
   Meromorphic $1$-forms on Curves", arXiv:2408.00302, https://arxiv.org/abs/2408.00302, DOI:
   https://doi.org/10.1080/00927872.2025.2569453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00302.Defs
public import Papers.arxiv_2408_00302.RatFuncBridge
import Papers.arxiv_2408_00302.Pullback
public import Papers.arxiv_2408_00302.EllipticHyperelliptic

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Simple-Pole Residue Criteria, Sharpness, and Existence in `Ω(D)`

Formalizes Miranda's existence propositions (`Proposition 2.2`), `Theorem 1.2`, its counterexample
and hyperelliptic sharpness (`NGADE.tex:129–133`), `Corollary 1.3` on `Ω(D)`, `Remark 4.6`, and
`Example 4.7` (`arXiv:2408.00302`) under standard Lean axioms. Formalization notes:
`Theorem 1.2` counterexample on residue value sets (`main_simple_poles_set_counterexample`),
`Remark 4.6` (`remark_4_6_counterexample`, `remark_4_6_repaired`, `remark_4_6_repaired_witness`),
and `Example 4.7` (`example_4_7_ii_counterexample`, `example_4_7_ii_repaired`).
-/

public section
noncomputable section
open CategoryTheory TauCeti TauCeti.AlgebraicGeometry Finset
open TauCeti.AlgebraicGeometry.RegularProperCurveCat KaehlerDifferential
open scoped Polynomial IntermediateField PaperLib.AlgebraicGeometry.Curves
namespace Papers.arxiv_2408_00302

section ExistenceFromMiranda
variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Necessary and sufficient condition for existence of a 1-form with prescribed simple poles and
residues (`NGADE.tex:208–210`, Miranda Prop. 1.15): the sum of residues vanishes. -/
theorem exists_differential_simplePoles_residue {X : RegularProperCurveCat C}
    (S : Finset (Place C X.toScheme.functionField)) (c : S → C) :
    (∃ ω : Ω[X.toScheme.functionField⁄C],
      (∀ hω : ω ≠ 0, ∀ Q ∉ S, 0 ≤ kord hω Q) ∧ (∀ Q ∉ S, kres Q ω = 0) ∧
      (∀ hω : ω ≠ 0, ∀ P (hP : P ∈ S),
        (c ⟨P, hP⟩ = 0 → 0 ≤ kord hω P) ∧ (c ⟨P, hP⟩ ≠ 0 → kord hω P = -1)) ∧
      (∀ P (hP : P ∈ S), kres P ω = c ⟨P, hP⟩) ∧ ((∃ P : S, c P ≠ 0) → ω ≠ 0)) ↔
    ∑ P : S, c P = 0 := by
  constructor
  · rintro ⟨ω, -, hres_out, -, hres_in, -⟩
    have hsum := finsum_kres_eq_zero ω
    have hsupp : Function.support (fun P ↦ kres P ω) ⊆ (S : Set _) := fun P hP ↦
      by_contra fun hPS ↦ hP (hres_out P hPS)
    rw [finsum_eq_sum_of_support_subset _ hsupp, ← sum_coe_sort S] at hsum
    exact (sum_congr rfl fun P _ ↦ hres_in P.1 P.2).symm.trans hsum
  · intro hc
    obtain ⟨ω, h1, h2, h3, h4⟩ := exists_kaehlerDifferential_simplePoles_residue X.isFunctionField
      (isIntegrallyClosedIn_curve X) S (fun P _ ↦ placeDegree_eq_one X P) c hc
    simp_rw [← kord_def, ← kres_def] at h1 h2 h3
    exact ⟨ω, h1, fun Q hQ ↦ (eq_or_ne ω 0).elim
      (· ▸ kres_zero Q) (fun hω ↦ kres_eq_zero_of_nonneg_kord hω (h1 hω Q hQ)), h2, h3, h4⟩

/-- Existence of a 1-form on `X` with a single double pole at `P` and regular elsewhere
(`NGADE.tex:500, 506`, Miranda Problems VII.1). -/
theorem exists_differential_single_double_pole {X : RegularProperCurveCat C}
    (P : Place C X.toScheme.functionField) :
    ∃ (ω : Ω[X.toScheme.functionField⁄C]) (hω : ω ≠ 0),
      kord hω P = -2 ∧ ∀ Q ≠ P, 0 ≤ kord hω Q := by
  obtain ⟨ω, hω, hP, hreg⟩ := exists_kaehlerDifferential_single_double_pole X.isFunctionField
    (isIntegrallyClosedIn_curve X) P (placeDegree_eq_one X P)
  simp_rw [← kord_def] at hP hreg; exact ⟨ω, hω, hP, hreg⟩
end ExistenceFromMiranda

section RationalLinearIndependence
open _root_.Polynomial hiding C
private abbrev fli := @Fintype.linearIndependent_iff
private theorem exists_pow2_li {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] {N : ℕ}
    (hN : 1 ≤ N) :
    ∃ α : C, α ^ N = 2 ∧ LinearIndependent ℚ (fun i : Fin N ↦ α ^ (i : ℕ)) := by
  let f : ℤ[X] := X ^ N - Polynomial.C 2; have hN0 := Nat.ne_of_gt hN
  have hmon := monic_X_pow_sub_C (2 : ℤ) hN0
  have hdeg : f.degree = N := by rw [degree_eq_natDegree hmon.ne_zero, natDegree_X_pow_sub_C]
  have hirr : Irreducible f := irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two)
    (by rw [hmon.leadingCoeff, Ideal.mem_span_singleton]; decide) (fun n hn ↦ by
      rw [hdeg, Nat.cast_lt] at hn; rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C]
      rcases eq_or_ne n 0 with rfl | hn0 <;>
        [(rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hN0]; norm_num); simp [hn.ne, hn0]])
    (by rw [hdeg]; exact_mod_cast hN) (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      show f.coeff 0 = -2 by simp [f, hN0.symm]]; decide) hmon.isPrimitive
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : C) hN
  have hq : f.map (Int.castRingHom ℚ) = X ^ N - Polynomial.C 2 := by simp [f, map_ofNat]
  have hirrq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hirr
  have hlin := linearIndependent_pow (K := ℚ) α
  rw [← minpoly.eq_of_irreducible_of_monic (hq ▸ hirrq) (by simp [hα, map_ofNat])
    (hq ▸ hmon.map (Int.castRingHom ℚ)), natDegree_X_pow_sub_C] at hlin; exact ⟨α, hα, hlin⟩

/-- Over `[Field C] [IsAlgClosed C] [CharZero C]`, there exist `N` `ℚ`-linearly independent
elements for every `N : ℕ`. -/
theorem exists_rat_linearIndependent {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] (N : ℕ) :
    ∃ v : Fin N → C, LinearIndependent ℚ v := match N with
  | 0 => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | k + 1 => let ⟨_, _, hα⟩ := exists_pow2_li (C := C) (Nat.succ_pos k); ⟨_, hα⟩

/-- Over `[Field C] [IsAlgClosed C] [CharZero C]`, there exist `α, β ∈ C` with `1, α, β`
linearly independent over `ℚ`. -/
theorem exists_three_rat_linearIndependent {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ α β : C, LinearIndependent ℚ ![1, α, β] := by
  obtain ⟨α, -, hα⟩ := exists_pow2_li (C := C) (by decide : 1 ≤ 3)
  exact ⟨α, α ^ 2, by convert hα using 1; ext i; fin_cases i <;> simp⟩
private theorem sum_ne_zero_of_li {C : Type*} [Field C] [CharZero C] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (r : ι → C) (hr : LinearIndependent ℚ (fun i : s ↦ r i)) :
    ∑ i ∈ s, r i ≠ 0 := fun h0 ↦ let ⟨i₀, hi₀⟩ := hs; one_ne_zero (fli.mp hr (fun _ ↦ 1)
  (by rw [sum_coe_sort s (fun i ↦ (1 : ℚ) • r i)]; simpa [Rat.smul_def] using h0) ⟨i₀, hi₀⟩)
private theorem eq_zero_li_pair {C : Type*} [Field C] [CharZero C] {α : Type*} {U : Finset α}
    {k : ℕ} (hk2 : 2 ≤ k) (hkU : k ≤ U.card) {f : α → C} (hlin : ∀ S ⊆ U, S.card = k →
      LinearIndependent ℚ (fun x : S ↦ f x.1)) {P₁ P₂ : α} (hP₁ : P₁ ∈ U) (hP₂ : P₂ ∈ U)
    (hne : P₁ ≠ P₂) {a₁ a₂ : ℚ} (ha : a₁ • f P₁ + a₂ • f P₂ = 0) : a₁ = 0 ∧ a₂ = 0 := by
  classical
  have hsub : {P₁, P₂} ⊆ U := insert_subset hP₁ (singleton_subset_iff.mpr hP₂)
  obtain ⟨D, hDU, hDc⟩ := exists_subset_card_eq
    (by rw [card_sdiff_of_subset hsub, card_pair hne]; omega : k - 2 ≤ (U \ {P₁, P₂}).card)
  have hS := hlin ({P₁, P₂} ∪ D) (union_subset hsub (hDU.trans sdiff_subset))
    (by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hDU), card_pair hne, hDc]; omega)
  have h0 := fli.mp (hS.comp ![⟨P₁, by simp⟩, ⟨P₂, by simp⟩] fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (first | rfl | simp [hne, hne.symm] at h)) ![a₁, a₂]
    (by simpa [Fin.sum_univ_two] using ha); exact ⟨h0 0, h0 1⟩
private theorem li_zeroSum_ssub {C : Type*} [Field C] [CharZero C] {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : 2 ≤ S.card) {P₀ : α} (hP₀ : P₀ ∈ S) {c : α → C} (hsum : ∑ x ∈ S, c x = 0)
    (hr : LinearIndependent ℚ (fun x : ↥(S.erase P₀) ↦ c x.1)) :
    (∀ x ∈ S, c x ≠ 0) ∧ (∀ T ⊂ S, LinearIndependent ℚ (fun x : T ↦ c x.1)) := by
  refine ⟨fun x hx ↦ (eq_or_ne x P₀).elim (fun hx0 h0 ↦ ?_)
    (fun hx0 ↦ hr.ne_zero ⟨x, mem_erase.mpr ⟨hx0, hx⟩⟩), fun T hTS ↦ fli.mpr fun a ha ↦ ?_⟩
  · subst hx0; have h1 := add_sum_erase S c hP₀; rw [h0, zero_add, hsum] at h1
    exact sum_ne_zero_of_li _ (card_pos.mp (by rw [card_erase_of_mem hP₀]; omega)) c hr h1
  · obtain ⟨Q₀, hQ₀S, hQ₀T⟩ := exists_of_ssubset hTS
    let a' : α → ℚ := fun x ↦ if h : x ∈ T then a ⟨x, h⟩ else 0
    have hb0 := fli.mp hr (fun q ↦ a' q.1 - a' P₀) (by
      have hs := add_sum_erase S (fun q ↦ (a' q - a' P₀) • c q) hP₀
      rw [sub_self, zero_smul, zero_add, ← sum_coe_sort (S.erase P₀) _] at hs
      rw [hs]; simp_rw [sub_smul, sum_sub_distrib, ← smul_sum, hsum, smul_zero, sub_zero]
      rw [← sum_subset hTS.subset fun x _ hxT ↦ by simp [a', hxT], ← sum_coe_sort T]
      simpa [a'] using ha)
    have ha'P₀ : a' P₀ = 0 := if h : Q₀ = P₀ then h ▸ dite_eq_right_iff.mpr fun hm ↦
      absurd hm hQ₀T else by simpa [a', hQ₀T, h] using hb0 ⟨Q₀, mem_erase.mpr ⟨h, hQ₀S⟩⟩
    intro x; exact if hx0 : x.1 = P₀ then by simpa [a', x.2] using (hx0 ▸ ha'P₀ : a' x.1 = 0)
      else by simpa [a', x.2, ha'P₀] using hb0 ⟨x.1, mem_erase.mpr ⟨hx0, hTS.subset x.2⟩⟩
end RationalLinearIndependence

section SimplePoleTheorem
variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Under the hypotheses of Theorem 1.2, `ω` actually has at least `2g + 3` poles with nonzero
residue (`NGADE.tex:130`). -/
theorem card_nonzeroResFinset_ge_two_mul_genus_add_three {X : RegularProperCurveCat C}
    (ω : Ω[X.toScheme.functionField⁄C])
    (hcard : 2 * X.toScheme.genus C + 2 ≤ (nonzeroResFinset ω).card)
    (hlin : ∀ S ⊆ nonzeroResFinset ω, S.card = 2 * X.toScheme.genus C + 2 →
      LinearIndependent ℚ (fun P : S ↦ kres P.1 ω)) :
    2 * X.toScheme.genus C + 3 ≤ (nonzeroResFinset ω).card := by
  by_contra hlt; have hS := hlin (nonzeroResFinset ω) Finset.Subset.rfl (by omega)
  obtain ⟨P₀, hP₀⟩ := card_pos.mp (by omega : 0 < (nonzeroResFinset ω).card)
  exact sum_ne_zero_of_li _ ⟨P₀, hP₀⟩ (kres · ω) hS (sum_kres_nonzeroResFinset ω)

/-- **Theorem 1.2 (`\label{main-simple-poles}`, `NGADE.tex:123–125, 474–483`)**:
if `ω` has at least `2g + 2` poles with nonzero residues such that every `(2g + 2)`-subset of
those places has `ℚ`-linearly independent residues, then `ω` is new and of general type. -/
theorem isNew_and_isGeneralType_of_simplePoles_residues {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hcard : 2 * X.toScheme.genus C + 2 ≤ (nonzeroResFinset ω).card)
    (hlin : ∀ S ⊆ nonzeroResFinset ω, S.card = 2 * X.toScheme.genus C + 2 →
      LinearIndependent ℚ (fun P : S ↦ kres P.1 ω)) : IsNew ω ∧ IsGeneralType ω := by
  classical
  have hcard3 := card_nonzeroResFinset_ge_two_mul_genus_add_three ω hcard hlin
  have hpair {P₁ P₂} (h₁ : P₁ ∈ nonzeroResFinset ω) (h₂ : P₂ ∈ nonzeroResFinset ω)
      (hne : P₁ ≠ P₂) {a₁ a₂ : ℚ} (ha : a₁ • kres P₁ ω + a₂ • kres P₂ ω = 0) :=
    eq_zero_li_pair (f := fun P ↦ kres P ω) (by omega) hcard hlin h₁ h₂ hne ha
  refine ⟨(isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩, ?_⟩
  · rcases (isOld_iff ω).mp hold with ⟨Y, φ, η, hdeg, _, hpb_eq⟩
    have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
    have hinj : Set.InjOn (restrictPlace φ) (nonzeroResFinset ω) := fun P₁ hP₁ P₂ hP₂ hQ ↦
      by_contra fun hne ↦ (ramificationIndex_pos φ P₂).ne' (Nat.cast_injective (hpair hP₁ hP₂
        hne (by simp only [kres_pullbackDifferential φ hpb P₁, kres_pullbackDifferential φ hpb P₂,
          hQ, Rat.smul_def, Rat.cast_neg, Rat.cast_natCast]; ring :
          (ramificationIndex φ P₂ : ℚ) • kres P₁ ω +
            (-(ramificationIndex φ P₁ : ℚ)) • kres P₂ ω = 0)).1)
    have hram : ∀ P ∈ nonzeroResFinset ω, ramificationIndex φ P = φ.degree := fun P hP ↦ by
      have hrp := (mem_nonzeroResFinset_iff ω P).mp hP
      rw [kres_pullbackDifferential φ hpb P] at hrp
      have hfib : fiberPlaces φ (restrictPlace φ P) = {P} := eq_singleton_iff_unique_mem.mpr
        ⟨(mem_fiberPlaces_iff φ _ P).mpr rfl, fun P' hP' ↦ hinj (by
          rw [mem_coe, mem_nonzeroResFinset_iff, kres_pullbackDifferential φ hpb P',
            (mem_fiberPlaces_iff φ _ P').mp hP']
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (ramificationIndex_pos φ P').ne')
            (right_ne_zero_of_mul hrp)) hP ((mem_fiberPlaces_iff φ _ P').mp hP')⟩
      simpa [hfib] using sum_ramificationIndex_fiberPlaces_eq_degree φ (restrictPlace φ P)
    have hrh := sum_ramificationIndex_sub_one_le_riemann_hurwitz φ (nonzeroResFinset ω)
    rw [sum_congr rfl fun P hP ↦ by rw [hram P hP], sum_const, nsmul_eq_mul] at hrh
    have : (0 : ℤ) ≤ Y.toScheme.genus C := Int.natCast_nonneg _; zify at hcard3 hdeg; nlinarith
  · by_cases hhigh : ∃ P ∈ higherPolesFinset hω, kres P ω ≠ 0
    · exact isGeneralType_of_higherPole_kres_ne_zero hω hhigh
    · push Not at hhigh
      obtain ⟨P₁, hP₁⟩ := card_pos.mp (by omega : 0 < (nonzeroResFinset ω).card)
      obtain ⟨P₂, hP₂, hne⟩ := exists_mem_ne (by omega : 1 < (nonzeroResFinset ω).card) P₁
      refine (isGeneralType_iff ω).mpr ⟨hω, fun hex ↦ (mem_nonzeroResFinset_iff ω P₁).mp hP₁
        ((key_proposition_exact hex hω).2.2 P₁), fun hexp ↦ ?_, fun hweier ↦ ?_⟩
      · obtain ⟨_, _, c, _, hres⟩ := key_proposition_exponential hexp hω
        have hsp (P) (hP : P ∈ nonzeroResFinset ω) : P ∈ simplePolesFinset hω := by
          have hz := (mem_nonzeroResFinset_iff ω P).mp hP; have := kord_neg_of_kres_ne_zero hω hz
          have hnh := mt (hhigh P) hz
          rw [mem_higherPolesFinset_iff] at hnh; rw [mem_simplePolesFinset_iff]; omega
        obtain ⟨m₁, hm₁, hk₁⟩ := hres P₁ (hsp P₁ hP₁); obtain ⟨m₂, -, hk₂⟩ := hres P₂ (hsp P₂ hP₂)
        exact hm₁ (neg_eq_zero.mp (Int.cast_injective (hpair hP₁ hP₂ hne.symm (by
          simp only [hk₁, hk₂, Rat.smul_def, Rat.cast_neg, Rat.cast_intCast]; ring :
            (m₂ : ℚ) • kres P₁ ω + (-(m₁ : ℚ)) • kres P₂ ω = 0)).2))
      · have := (isHolomorphic_iff ω).mp (key_proposition_weierstrass hweier) hω P₁
        have := kord_neg_of_kres_ne_zero hω ((mem_nonzeroResFinset_iff ω P₁).mp hP₁); omega
end SimplePoleTheorem

section P1PullbackAndLogHelpers
open _root_.RatFunc hiding C X
private abbrev P1F (C : Type*) [Field C] := (projectiveLineCurve C).toScheme.functionField
private abbrev P1Ω (C : Type*) [Field C] := Ω[P1F C⁄C]
variable {C : Type*} [Field C]
private def sqHom (a : C) : RatFunc C →ₐ[C] RatFunc C := (IntermediateField.val _).comp
  (algEquivOfTranscendental ((RatFunc.X - RatFunc.C a) ^ 2 : RatFunc C) (by
    apply transcendental_of_ne_C; rintro ⟨c, hc⟩; have hd := congrArg intDegree hc
    rw [← algebraMap_X, ← algebraMap_C, ← map_sub, ← map_pow, intDegree_polynomial,
      ← algebraMap_C, intDegree_polynomial, sq, Polynomial.natDegree_mul
      (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero a),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C] at hd; omega)).toAlgHom
private def sqP1 (a : C) : projectiveLineCurve C ⟶ projectiveLineCurve C := homOfAlgHom
  ((p1EquivRatFunc C).symm.toAlgHom.comp ((sqHom a).comp (p1EquivRatFunc C).toAlgHom))
private theorem sqHom_X (a : C) : sqHom a RatFunc.X = (RatFunc.X - RatFunc.C a) ^ 2 := by
  simp [sqHom]
private theorem sqHom_C (a c : C) : sqHom a (RatFunc.C c) = RatFunc.C c := by
  rw [← algebraMap_eq_C, AlgHom.commutes, algebraMap_eq_C]
private theorem sqP1_apply (a : C) (f : RatFunc C) :
    (sqP1 a).hom.functionFieldAlgHom C (p1OfRatFunc f) = p1OfRatFunc (sqHom a f) := by
  rw [sqP1, functionFieldAlgHom_homOfAlgHom]; change (p1EquivRatFunc C).symm (sqHom a
    (p1EquivRatFunc C (p1OfRatFunc f))) = _; rw [p1EquivRatFunc_p1OfRatFunc, p1OfRatFunc_def]
private theorem pb_sqP1 (a : C) (f : RatFunc C) : pullbackDifferential (sqP1 a)
    (p1OfRatFunc f • p1Dx C) = p1OfRatFunc (sqHom a f * (2 * (RatFunc.X - RatFunc.C a))) •
    p1Dx C := by
  rw [pullbackDifferential_smul, sqP1_apply]; conv_lhs => rw [p1Dx_def, pullbackDifferential_D,
    ← p1OfRatFunc_X, sqP1_apply, sqHom_X, D_p1OfRatFunc]
  rw [smul_smul, ← p1OfRatFunc_mul, deriv_pow, deriv_sub, deriv_X, deriv_C, sub_zero, mul_one]
  congr 2; simp [Nat.cast_ofNat]
private theorem deg_sqP1 [IsAlgClosed C] (a : C) : 2 ≤ (sqP1 a).degree := by
  have hord := ord_pullback_eq (sqP1 a) (p1Point a) (p1X C)
  rw [← p1OfRatFunc_X, sqP1_apply, sqHom_X, p1OfRatFunc_pow, p1OfRatFunc_sub, p1OfRatFunc_X,
    p1OfRatFunc_C, Place.ord_pow, ord_p1X_sub_C_p1Point] at hord
  set Q := restrictPlace (sqP1 a) (p1Point a)
  have hle := single_le_sum (fun P _ ↦ Nat.zero_le (ramificationIndex (sqP1 a) P))
    ((mem_fiberPlaces_iff (sqP1 a) Q (p1Point a)).mpr rfl)
  rw [sum_ramificationIndex_fiberPlaces_eq_degree] at hle
  have := Int.natCast_nonneg (ramificationIndex (sqP1 a) (p1Point a))
  rcases eq_p1Infty_or_exists_eq_p1Point Q with h | ⟨b, hb⟩
  · rw [h, ord_p1X_p1Infty] at hord; omega
  · rw [hb] at hord; rcases eq_or_ne b 0 with rfl | hb0 <;> [rw [ord_p1X_p1Point_zero] at hord;
      rw [ord_p1X_p1Point_of_ne_zero hb0] at hord] <;> omega
private theorem isOld_p1Pole [IsAlgClosed C] [CharZero C] {a c : C} (hc : c ≠ 0) :
    IsOld (p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a)) • p1Dx C) := by
  refine (isOld_iff _).mpr ⟨projectiveLineCurve C, sqP1 a, p1OfRatFunc (RatFunc.C (c / 2) /
      RatFunc.X) • p1Dx C, deg_sqP1 a, fun h0 ↦ ?_, ?_⟩
  · rw [p1OfRatFunc_smul_p1Dx_eq_zero_iff, div_eq_zero_iff] at h0
    exact h0.elim (fun h ↦ div_ne_zero hc two_ne_zero (C_injective (by simpa using h))) X_ne_zero
  · rw [pb_sqP1]; congr 2; rw [map_div₀, sqHom_C, sqHom_X, show RatFunc.C (c / 2) =
      RatFunc.C c / 2 by rw [map_div₀, map_ofNat]]; field_simp [TauCeti.RatFunc.X_sub_C_ne_zero a]
private def p1Log {ι : Type*} (s : Finset ι) (r b : ι → C) : RatFunc C :=
  ∑ i ∈ s, RatFunc.C (r i) / (RatFunc.X - RatFunc.C (b i))
private def p1LogForm {ι : Type*} (s : Finset ι) (r b : ι → C) : P1Ω C :=
  p1OfRatFunc (p1Log s r b) • p1Dx C
private theorem p1LogForm_sum {ι : Type*} (s : Finset ι) (r b : ι → C) : p1LogForm s r b =
    ∑ i ∈ s, p1OfRatFunc (RatFunc.C (r i) / (RatFunc.X - RatFunc.C (b i))) • p1Dx C := by
  rw [p1LogForm, p1Log, p1OfRatFunc_sum, sum_smul]
variable [IsAlgClosed C] [CharZero C]
private theorem kres_logAdd_pt {ι : Type*} (s : Finset ι) (r b : ι → C) (hb : Set.InjOn b s)
    (ω₀ : P1Ω C) (hω₀ : ∀ P, kres P ω₀ = 0) {i : ι} (hi : i ∈ s) :
    kres (p1Point (b i)) (p1LogForm s r b + ω₀) = r i := by
  rw [kres_add, hω₀, add_zero, p1LogForm_sum, kres_def, Place.kaehlerResidueOfPerfectField_sum]
  simp_rw [← kres_def]; rw [sum_eq_single i (fun j hj hji ↦ kres_C_div_X_sub_C_p1Point_ne
    (hb.ne hi hj (Ne.symm hji)) (r j)) (fun h ↦ absurd hi h), kres_C_div_X_sub_C_p1Point_self]
private theorem kres_log_pt {ι : Type*} (s : Finset ι) (r b : ι → C) (hb : Set.InjOn b s) {i : ι}
    (hi : i ∈ s) : kres (p1Point (b i)) (p1LogForm s r b) = r i := by
  simpa using kres_logAdd_pt s r b hb 0 (fun _ ↦ kres_zero _) hi
private theorem p1LogForm_ne_zero {ι : Type*} {s : Finset ι} {r b : ι → C} (hb : Set.InjOn b s)
    {i : ι} (hi : i ∈ s) (hr : r i ≠ 0) : p1LogForm s r b ≠ 0 :=
  fun h0 ↦ hr ((kres_log_pt s r b hb hi).symm.trans (by rw [h0, kres_zero]))
private theorem kres_logAdd_ne {ι : Type*} (s : Finset ι) (r b : ι → C) (ω₀ : P1Ω C)
    (hω₀ : ∀ P, kres P ω₀ = 0) {a : C} (ha : ∀ i ∈ s, a ≠ b i) :
    kres (p1Point a) (p1LogForm s r b + ω₀) = 0 := by
  rw [kres_add, hω₀, add_zero, p1LogForm_sum, kres_def, Place.kaehlerResidueOfPerfectField_sum]
  simp_rw [← kres_def]; exact sum_eq_zero fun j hj ↦ kres_C_div_X_sub_C_p1Point_ne (ha j hj) _
private theorem kres_logAdd_inf {ι : Type*} (s : Finset ι) (r b : ι → C) (hb : Set.InjOn b s)
    (ω₀ : P1Ω C) (hω₀ : ∀ P, kres P ω₀ = 0) :
    kres (p1Infty C) (p1LogForm s r b + ω₀) = -∑ i ∈ s, r i := by
  classical
  have hsum := finsum_kres_eq_zero (p1LogForm s r b + ω₀)
  have hsupp : Function.support (fun P ↦ kres P (p1LogForm s r b + ω₀)) ⊆
      (insert (p1Infty C) (s.image fun i ↦ p1Point (b i)) : Finset _) := fun P hP ↦ by
    rw [mem_coe, mem_insert, mem_image]
    refine (eq_p1Infty_or_exists_eq_p1Point P).elim Or.inl fun ⟨a, ha⟩ ↦ by
      subst ha; by_contra h; push Not at h
      exact hP (kres_logAdd_ne s r b ω₀ hω₀ fun i hi he ↦ h.2 i hi (congrArg p1Point he.symm))
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    sum_insert (fun h ↦ let ⟨_, _, h⟩ := mem_image.mp h; p1Point_ne_p1Infty _ h),
    sum_image (fun i hi j hj hij ↦ hb hi hj (p1Point_injective hij)),
    sum_congr rfl fun i hi ↦ kres_logAdd_pt s r b hb ω₀ hω₀ hi] at hsum
  exact eq_neg_of_add_eq_zero_left hsum
private theorem nz_logAdd_eq {ι : Type*} [DecidableEq (Place C (P1F C))] (s : Finset ι)
    (r b : ι → C) (hb : Set.InjOn b s) (hr : ∀ i ∈ s, r i ≠ 0) (hs : -∑ i ∈ s, r i ≠ 0)
    (ω₀ : P1Ω C) (hω₀ : ∀ P, kres P ω₀ = 0) :
    nonzeroResFinset (p1LogForm s r b + ω₀) =
      insert (p1Infty C) (s.image fun i ↦ p1Point (b i)) := by
  ext P; rw [mem_nonzeroResFinset_iff, mem_insert, mem_image]; refine ⟨fun hP ↦
    (eq_p1Infty_or_exists_eq_p1Point P).elim Or.inl fun ⟨a, ha⟩ ↦ by
      subst ha; by_contra h; push Not at h; exact hP (kres_logAdd_ne s r b ω₀ hω₀ fun i hi he ↦
        h.2 i hi (congrArg p1Point he.symm)), ?_⟩
  rintro (rfl | ⟨i, hi, rfl⟩); · rwa [kres_logAdd_inf s r b hb ω₀ hω₀]
  · rw [kres_logAdd_pt s r b hb ω₀ hω₀ hi]; exact hr i hi
private theorem sp_log_eq {ι : Type*} [DecidableEq (Place C (P1F C))] (s : Finset ι)
    (r b : ι → C) (hb : Set.InjOn b s) (hr : ∀ i ∈ s, r i ≠ 0) (hs : -∑ i ∈ s, r i ≠ 0)
    (hω : p1LogForm s r b ≠ 0) :
    simplePolesFinset hω = insert (p1Infty C) (s.image fun i ↦ p1Point (b i)) := by
  have toInt (Q : Place C (P1F C)) {f} : 0 ≤ Q.ord f → f ∈ Q.integers :=
    (Place.mem_integers_iff_ord_nonneg Q).mpr
  have toOrd (Q : Place C (P1F C)) {f} : f ∈ Q.integers → 0 ≤ Q.ord f :=
    (Place.mem_integers_iff_ord_nonneg Q).mp
  have hrat (c a : C) : p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a)) =
      algebraMap C (P1F C) c / (p1X C - algebraMap C _ a) := by
    rw [p1OfRatFunc_div, p1OfRatFunc_C, p1OfRatFunc_sub, p1OfRatFunc_X, p1OfRatFunc_C]
  have hterm (Q : Place C (P1F C)) {c : C} (hc0 : c ≠ 0) (a : C)
      (h0 : Q.ord (p1X C - algebraMap C _ a) = 0) :
      p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a)) ∈ Q.integers := toInt Q (by
    rw [hrat, Q.ord_div ((map_ne_zero _).mpr hc0) (p1X_sub_C_ne_zero a),
      Place.ord_algebraMap, h0]; norm_num)
  have hω' : p1OfRatFunc (p1Log s r b) • p1Dx C ≠ 0 := hω
  have hf := p1OfRatFunc_ne_zero (p1OfRatFunc_ne_zero_of_smul_p1Dx_ne_zero hω')
  ext P; rw [mem_simplePolesFinset_iff, mem_insert, mem_image]; refine ⟨fun hP ↦ ?_, ?_⟩
  · rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩; · exact Or.inl rfl
    by_cases ha : ∃ i ∈ s, b i = a; · obtain ⟨i, hi, rfl⟩ := ha; exact Or.inr ⟨i, hi, rfl⟩
    push Not at ha; suffices 0 ≤ kord hω (p1Point a) by omega
    rw [show kord hω (p1Point a) = kord hω' (p1Point a) from rfl,
      kord_smul_p1Dx_p1Point hω' a, ← ord_p1OfRatFunc_p1Point a]
    refine toOrd _ ?_; rw [p1Log, p1OfRatFunc_sum]
    exact sum_mem fun j hj ↦ hterm _ (hr j hj) _
      (ord_p1X_sub_C_p1Point_of_ne fun he ↦ ha j hj he.symm)
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · have hkres : kres (p1Infty C) (p1LogForm s r b) = -∑ i ∈ s, r i := by
        simpa using kres_logAdd_inf s r b hb 0 (fun _ ↦ kres_zero _)
      have hlt := kord_neg_of_kres_ne_zero hω (hkres.symm ▸ hs)
      have h0 : 0 ≤ (p1Infty C).ord (p1X C * p1OfRatFunc (p1Log s r b)) := toOrd _ (by
        rw [p1Log, p1OfRatFunc_sum, mul_sum]; refine sum_mem fun j hj ↦ toInt _ (by
          have hc0 : algebraMap C (P1F C) (r j) ≠ 0 := (map_ne_zero _).mpr (hr j hj)
          rw [hrat, mul_div_assoc', (p1Infty C).ord_div (mul_ne_zero (p1X_ne_zero C) hc0)
            (p1X_sub_C_ne_zero _), (p1Infty C).ord_mul (p1X_ne_zero C) hc0, ord_p1X_p1Infty,
            Place.ord_algebraMap, ord_p1X_sub_C_p1Infty]; norm_num))
      rw [(p1Infty C).ord_mul (p1X_ne_zero C) hf, ord_p1X_p1Infty,
        ord_p1OfRatFunc_p1Infty] at h0
      have hk := kord_smul_p1Dx_p1Infty hω'; change kord hω (p1Infty C) = _ at hk; omega
    · have hlt := kord_neg_of_kres_ne_zero hω (kres_log_pt s r b hb hi ▸ hr i hi)
      have h0 : 0 ≤ (p1Point (b i)).ord ((p1X C - algebraMap C _ (b i)) *
          p1OfRatFunc (p1Log s r b)) := toOrd _ (by
        rw [p1Log, p1OfRatFunc_sum, mul_sum]; refine sum_mem fun j hj ↦ ?_
        by_cases hji : j = i
        · subst hji; rw [hrat, mul_div_cancel₀ _ (p1X_sub_C_ne_zero _)]
          exact Place.algebraMap_mem_integers _ _
        · exact mul_mem (toInt _ (by rw [ord_p1X_sub_C_p1Point]; norm_num))
            (hterm _ (hr j hj) _ (ord_p1X_sub_C_p1Point_of_ne (hb.ne hi hj (Ne.symm hji)))))
      rw [Place.ord_mul _ (p1X_sub_C_ne_zero _) hf, ord_p1X_sub_C_p1Point,
        ord_p1OfRatFunc_p1Point, ← kord_smul_p1Dx_p1Point hω'] at h0
      change 0 ≤ 1 + kord hω (p1Point (b i)) at h0; omega
omit [IsAlgClosed C] in
private theorem li_erase_ins {α ι : Type*} [DecidableEq α] {s : Finset ι} {f : ι → α}
    (hf : Set.InjOn f s) {a₀ : α} (ha₀ : a₀ ∉ s.image f) {v : α → C} {r : ι → C}
    (hvr : ∀ i ∈ s, v (f i) = r i) (hr : LinearIndependent ℚ (fun i : s ↦ r i)) :
    LinearIndependent ℚ (fun P : ↥((insert a₀ (s.image f)).erase a₀) ↦ v P.1) := by
  let e := Equiv.ofBijective (fun i : s ↦ (⟨f i.1, (erase_insert ha₀).symm ▸
    mem_image_of_mem f i.2⟩ : ↥((insert a₀ (s.image f)).erase a₀)))
    ⟨fun i j hij ↦ Subtype.ext (hf i.2 j.2 (congrArg Subtype.val hij)), fun P ↦
      let ⟨i, hi, hiP⟩ := mem_image.mp ((mem_insert.mp (mem_erase.mp P.2).2).resolve_left
        (mem_erase.mp P.2).1); ⟨⟨i, hi⟩, Subtype.ext hiP⟩⟩
  convert hr.comp e.symm e.symm.injective using 1; ext P
  exact (congrArg v (congrArg Subtype.val (e.apply_symm_apply P)).symm).trans (hvr _ (e.symm P).2)
private theorem newGen_logAdd {ι : Type*} (s : Finset ι) (hs : 2 ≤ s.card) (r b : ι → C)
    (hb : Set.InjOn b s) (hr : LinearIndependent ℚ (fun i : s ↦ r i)) (ω₀ : P1Ω C)
    (hω₀ : ∀ P, kres P ω₀ = 0) :
    IsNew (p1LogForm s r b + ω₀) ∧ IsGeneralType (p1LogForm s r b + ω₀) := by
  classical
  let ω := p1LogForm s r b + ω₀; have hr_ne : ∀ i ∈ s, r i ≠ 0 := fun i hi ↦ hr.ne_zero ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < s.card)
  have hsum_ne : -∑ i ∈ s, r i ≠ 0 := neg_ne_zero.mpr (sum_ne_zero_of_li s ⟨i₀, hi₀⟩ r hr)
  have hω : ω ≠ 0 := fun h0 ↦ hr_ne i₀ hi₀ (by
    have hk := congrArg (kres (p1Point (b i₀))) h0
    rwa [kres_logAdd_pt s r b hb ω₀ hω₀ hi₀, kres_zero] at hk)
  let S : Finset (Place C (P1F C)) := insert (p1Infty C) (s.image fun i ↦ p1Point (b i))
  have hnz : nonzeroResFinset ω = S := nz_logAdd_eq s r b hb hr_ne hsum_ne ω₀ hω₀
  have hnot : p1Infty C ∉ s.image (fun i ↦ p1Point (b i)) := fun h ↦
    let ⟨_, _, h⟩ := mem_image.mp h; p1Point_ne_p1Infty _ h
  have himg : Set.InjOn (fun i ↦ p1Point (b i)) s := fun i hi j hj h ↦
    hb hi hj (p1Point_injective h)
  have hSc : S.card = s.card + 1 := by rw [card_insert_of_notMem hnot, card_image_of_injOn himg]
  obtain ⟨-, hprop⟩ := li_zeroSum_ssub (by omega : 2 ≤ S.card) (mem_insert_self _ _)
    (hnz ▸ sum_kres_nonzeroResFinset ω) (li_erase_ins (f := fun i ↦ p1Point (b i))
      (v := fun P ↦ kres P ω) himg hnot (fun i hi ↦ kres_logAdd_pt s r b hb ω₀ hω₀ hi) hr)
  exact isNew_and_isGeneralType_of_simplePoles_residues hω
    (by rw [hnz, genus_projectiveLineCurve]; omega) fun T hT hTc ↦ hprop T
      (Finset.ssubset_iff_subset_ne.mpr ⟨hnz ▸ hT, fun h ↦ by
        rw [h, genus_projectiveLineCurve] at hTc; omega⟩)
end P1PullbackAndLogHelpers

section CounterexampleAndSharpness
open _root_.RatFunc hiding C X
variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Counterexample showing that in Theorem 1.2 the `ℚ`-linear independence hypothesis must be
indexed by places rather than placed on subsets of the image set of residue values: on `ℙ¹`,
`ω = (2x/(x^2 - 1) + √2 · 2x/(x^2 - 4)) dx` has `5` simple poles with nonzero residues whose
value set `{1, √2, -2 - 2√2}` has every `2`-subset `ℚ`-linearly independent, yet `IsOld ω`. -/
theorem main_simple_poles_set_counterexample [DecidableEq C] :
    ∃ ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C], ∃ hω : ω ≠ 0,
      (nonzeroResFinset ω).card = 5 ∧ (∀ P ∈ nonzeroResFinset ω, P ∈ simplePolesFinset hω) ∧
      (Finset.image (fun P ↦ kres P ω) (nonzeroResFinset ω)).card = 3 ∧
      (∀ S ⊆ Finset.image (fun P ↦ kres P ω) (nonzeroResFinset ω),
        S.card = 2 * (projectiveLineCurve C).toScheme.genus C + 2 →
        LinearIndependent ℚ (fun c : S ↦ (c : C))) ∧ IsOld ω := by
  classical
  obtain ⟨r, -, hlin_1r⟩ := exists_pow2_li (C := C) (by decide : 1 ≤ 2)
  have hcomb (a b : ℚ) (h : (a : C) + (b : C) * r = 0) : a = 0 ∧ b = 0 :=
    have h0 := fli.mp hlin_1r ![a, b] (by simpa [Fin.sum_univ_two, Rat.smul_def] using h)
    ⟨by simpa using h0 0, by simpa using h0 1⟩
  have hinf_ne : -2 - 2 * r ≠ 0 := fun h0 ↦
    absurd (hcomb (-2) (-2) (by push_cast; linear_combination h0)).1 (by norm_num)
  let b : Fin 4 → C := ![1, -1, 2, -2]; let res : Fin 4 → C := ![1, 1, r, r]
  have hb_inj : Function.Injective b := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [b] at h)
  have hres_ne : ∀ i : Fin 4, res i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [res, show r ≠ 0 by simpa using hlin_1r.ne_zero 1]
  have hsum_res : -∑ i : Fin 4, res i = -2 - 2 * r := by simp [Fin.sum_univ_four, res]; ring
  let ω := p1LogForm univ res b
  have hres_pt (i) := kres_log_pt univ res b hb_inj.injOn (mem_univ i)
  have hres_inf : kres (p1Infty C) ω = -2 - 2 * r := by
    simpa [ω, hsum_res] using kres_logAdd_inf univ res b hb_inj.injOn 0 (fun _ ↦ kres_zero _)
  have hω : ω ≠ 0 := p1LogForm_ne_zero hb_inj.injOn (mem_univ 0) (hres_ne 0)
  have hnz_eq : nonzeroResFinset ω = insert (p1Infty C) (univ.image fun i ↦ p1Point (b i)) := by
    have h := nz_logAdd_eq univ res b hb_inj.injOn (fun i _ ↦ hres_ne i)
      (hsum_res.symm ▸ hinf_ne) 0 (fun _ ↦ kres_zero _)
    rw [add_zero] at h; simpa [ω] using h
  have hsp_eq := sp_log_eq univ res b hb_inj.injOn (fun i _ ↦ hres_ne i)
    (hsum_res.symm ▸ hinf_ne) hω
  have himg_eq : image (fun P ↦ kres P ω) (nonzeroResFinset ω) = {1, r, -2 - 2 * r} := by
    ext z; simp only [mem_image, hnz_eq, mem_insert, mem_singleton]; refine ⟨fun ⟨P, hP, hz⟩ ↦
      hz ▸ hP.elim (fun h ↦ Or.inr (Or.inr (h ▸ hres_inf))) (fun ⟨i, _, hi⟩ ↦ by
        rw [← hi, hres_pt i]; fin_cases i <;> simp [res]), ?_⟩
    rintro (rfl | rfl | rfl) <;> [exact ⟨_, Or.inr ⟨0, mem_univ _, rfl⟩, hres_pt 0⟩;
      exact ⟨_, Or.inr ⟨2, mem_univ _, rfl⟩, hres_pt 2⟩; exact ⟨_, Or.inl rfl, hres_inf⟩]
  have hold : IsOld ω := (isOld_iff ω).mpr ⟨projectiveLineCurve C, sqP1 0, p1OfRatFunc
      (RatFunc.C (1 : C) / (RatFunc.X - RatFunc.C 1) + RatFunc.C r / (RatFunc.X - RatFunc.C 4))
      • p1Dx C, deg_sqP1 0, fun h0 ↦ one_ne_zero (by
      have hk := congrArg (kres (p1Point (1 : C))) h0
      rwa [kres_zero, p1OfRatFunc_add, add_smul, kres_add, kres_C_div_X_sub_C_p1Point_self,
        kres_C_div_X_sub_C_p1Point_ne (by norm_num : (1 : C) ≠ 4), add_zero] at hk), by
    have hx := TauCeti.RatFunc.X_sub_C_ne_zero (k := C)
    let f (a c : C) : RatFunc C := RatFunc.C c / (RatFunc.X - RatFunc.C a)
    have e (a c : C) : RatFunc.C c / (RatFunc.X ^ 2 - RatFunc.C (a ^ 2)) * (2 * RatFunc.X) =
        f a c + f (-a) c := by
      rw [div_add_div _ _ (hx a) (hx (-a)), mul_comm _ (2 * RatFunc.X), mul_div_assoc']
      congr 1 <;> simp only [map_pow, map_neg] <;> ring
    have e1 := e 1 1; have e2 := e 2 r; rw [one_pow] at e1
    rw [show (2 : C) ^ 2 = 4 by norm_num] at e2; rw [pb_sqP1]; congr 2
    simp only [map_add, map_div₀, map_sub, sqHom_C, sqHom_X, map_zero, sub_zero, p1Log,
      Fin.sum_univ_four]; change _ = f 1 1 + f (-1) 1 + f 2 r + f (-2) r
    rw [add_mul, e1, e2]; ring⟩
  refine ⟨ω, hω, ?_, fun P hP ↦ (hnz_eq.trans hsp_eq.symm) ▸ hP, ?_, fun S hS hSc ↦ ?_, hold⟩
  · rw [hnz_eq, card_insert_of_notMem (fun h ↦ let ⟨_, _, h⟩ := mem_image.mp h
      p1Point_ne_p1Infty _ h), card_image_of_injOn fun i _ j _ h ↦ hb_inj (p1Point_injective h),
      card_fin]
  · rw [himg_eq, card_insert_of_notMem fun h ↦ ?_, card_pair fun h ↦
      absurd (hcomb 2 3 (by push_cast; linear_combination h)).1 (by norm_num)]
    simp only [mem_insert, mem_singleton] at h; rcases h with h | h <;> [have := hcomb 1 (-1);
      have := hcomb 3 2] <;> exact absurd (this (by push_cast; linear_combination h)).1
        (by norm_num)
  · rw [genus_projectiveLineCurve, mul_zero, zero_add] at hSc
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hSc; rw [fli]; intro a ha
    have hu : (univ : Finset ↥({x, y} : Finset C)) = {⟨x, by simp⟩, ⟨y, by simp⟩} := by
      ext ⟨z, hz⟩; simp [eq_comm]
    rw [hu, sum_pair (fun h ↦ hxy (congrArg Subtype.val h)), Rat.smul_def, Rat.smul_def] at ha
    have h02 (p q : ℚ) (h : (p : C) * 1 + (q : C) * (-2 - 2 * r) = 0) : p = 0 ∧ q = 0 := by
      have := hcomb (p - 2 * q) (-2 * q) (by push_cast; linear_combination h)
      exact ⟨by linarith, by linarith⟩
    have h12 (p q : ℚ) (h : (p : C) * r + (q : C) * (-2 - 2 * r) = 0) : p = 0 ∧ q = 0 := by
      have := hcomb (-2 * q) (p - 2 * q) (by push_cast; linear_combination h)
      exact ⟨by linarith, by linarith⟩
    have hx := himg_eq ▸ hS (mem_insert_self x _)
    have hy := himg_eq ▸ hS (mem_insert_of_mem (mem_singleton_self y))
    simp only [mem_insert, mem_singleton] at hx hy
    have hxy0 : a ⟨x, mem_insert_self _ _⟩ = 0 ∧ a ⟨y, by simp⟩ = 0 := by
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
        | exact absurd rfl hxy | exact hcomb _ _ (by linear_combination ha)
        | exact h02 _ _ ha | exact (hcomb _ _ (by linear_combination ha)).symm
        | exact h12 _ _ ha | exact (h02 _ _ (by linear_combination ha)).symm
        | exact (h12 _ _ (by linear_combination ha)).symm
    rintro ⟨z, hz⟩; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> [exact hxy0.1; exact hxy0.2]

/-- **Sharpness of Theorem 1.2 on any odd-model curve (`NGADE.tex:129–133`)**:
pulling back `∑ t, r t / (x - e t) dx` along the degree-`2` projection `X ⟶ ℙ¹` gives an old
1-form with `2g + 2` simple poles and nonzero residues such that every proper subset of
`nonzeroResFinset ω` has `ℚ`-linearly independent residues. -/
theorem main_simple_poles_sharpness_oddModel {X : RegularProperCurveCat C} {g : ℕ}
    (M : OddModel X g) :
    ∃ (ω : Ω[X.toScheme.functionField⁄C]) (hω : ω ≠ 0),
      (nonzeroResFinset ω).card = 2 * X.toScheme.genus C + 2 ∧
      simplePolesFinset hω = nonzeroResFinset ω ∧
      (∀ S ⊂ nonzeroResFinset ω, LinearIndependent ℚ (fun P : S ↦ kres P.1 ω)) ∧ IsOld ω := by
  classical
  obtain ⟨r, hr_lin⟩ := exists_rat_linearIndependent (C := C) (2 * g + 1)
  have hr_ne : ∀ t, r t ≠ 0 := fun t ↦ hr_lin.ne_zero t
  have hsum_r_ne : -∑ t : Fin (2 * g + 1), r t ≠ 0 := neg_ne_zero.mpr
    (sum_ne_zero_of_li univ univ_nonempty r (hr_lin.comp Subtype.val Subtype.val_injective))
  let η : P1Ω C := p1LogForm univ r M.e
  have hη_pt (t) := kres_log_pt univ r M.e M.he.injOn (mem_univ t)
  have hη_inf : kres (p1Infty C) η = -∑ t, r t := by
    simpa [η] using kres_logAdd_inf univ r M.e M.he.injOn 0 (fun _ ↦ kres_zero _)
  have hη : η ≠ 0 := p1LogForm_ne_zero M.he.injOn (mem_univ 0) (hr_ne 0)
  let _ := M.ratFuncAlgebra; let φ : X ⟶ projectiveLineCurve C := homOfAlgHom ((C⟮M.x⟯.val.comp
    (algEquivOfTranscendental M.x M.hx).toAlgHom).comp (p1EquivRatFunc C).toAlgHom)
  have hφ_x : φ.hom.functionFieldAlgHom C (p1X C) = M.x := by
    rw [functionFieldAlgHom_homOfAlgHom]
    change C⟮M.x⟯.val (algEquivOfTranscendental M.x M.hx (p1EquivRatFunc C (p1X C))) = _
    rw [p1EquivRatFunc_p1X, IntermediateField.coe_val, algEquivOfTranscendental_X]
  let ω := pullbackDifferential φ η; have hω : ω ≠ 0 := pullbackDifferential_ne_zero φ hη
  have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr rfl
  have hres_inf : restrictPlace φ M.inftyPlace = p1Infty C ∧
      ramificationIndex φ M.inftyPlace = 2 := by
    have hord := ord_pullback_eq φ M.inftyPlace (p1X C); rw [hφ_x, M.ord_inftyPlace_x] at hord
    have hp := Int.natCast_nonneg (ramificationIndex φ M.inftyPlace)
    rcases eq_p1Infty_or_exists_eq_p1Point (restrictPlace φ M.inftyPlace) with h | ⟨a, ha⟩
    · rw [h, ord_p1X_p1Infty] at hord; exact ⟨h, by omega⟩
    · rw [ha] at hord; rcases eq_or_ne a 0 with rfl | ha0 <;> [rw [ord_p1X_p1Point_zero] at hord;
        rw [ord_p1X_p1Point_of_ne_zero ha0] at hord] <;> nlinarith
  have hφ_deg : 2 ≤ φ.degree := by
    have hle := single_le_sum (fun P _ ↦ Nat.zero_le (ramificationIndex φ P))
      ((mem_fiberPlaces_iff φ (p1Infty C) M.inftyPlace).mpr hres_inf.1)
    rw [sum_ramificationIndex_fiberPlaces_eq_degree] at hle; omega
  have hres_pt {P : Place C X.toScheme.functionField} {a : C}
      (hPa : 0 < P.ord (M.x - algebraMap C _ a)) : restrictPlace φ P = p1Point a := by
    have hord := ord_pullback_eq φ P (p1X C - algebraMap C _ a)
    rw [map_sub, AlgHom.commutes, hφ_x] at hord
    have hpos : 0 < (restrictPlace φ P).ord (p1X C - algebraMap C _ a) := by
      have := Int.natCast_nonneg (ramificationIndex φ P); nlinarith
    by_contra hne; by_cases hinf : restrictPlace φ P = p1Infty C <;>
      [rw [hinf, ord_p1X_sub_C_p1Infty] at hpos; rw [ord_p1X_sub_C_ne hne hinf] at hpos] <;> omega
  have hres_spec (t) : restrictPlace φ (M.specialPlace t) = p1Point (M.e t) ∧
      ramificationIndex φ (M.specialPlace t) = 2 := by
    have hq := hres_pt (by rw [M.ord_specialPlace_x_sub_self t]; norm_num)
    have hord := ord_pullback_eq φ (M.specialPlace t) (p1X C - algebraMap C _ (M.e t))
    rw [map_sub, AlgHom.commutes, hφ_x, M.ord_specialPlace_x_sub_self t, hq,
      ord_p1X_sub_C_p1Point] at hord; exact ⟨hq, by omega⟩
  let S_X := insert M.inftyPlace (univ.image M.specialPlace)
  have hnot_inf : M.inftyPlace ∉ univ.image M.specialPlace := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    exact fun t ↦ M.specialPlace_ne_inftyPlace t
  have hnz_eq : nonzeroResFinset ω = S_X := by
    ext P; rw [mem_nonzeroResFinset_iff, mem_insert, mem_image]; refine ⟨fun hP ↦ ?_, ?_⟩
    · refine (M.place_trichotomy P).elim (fun h ↦ h ▸ Or.inl rfl) fun h ↦ h.elim
        (fun ⟨t, h⟩ ↦ h ▸ Or.inr ⟨t, mem_univ _, rfl⟩) fun ⟨a, ha, hPa, _, _⟩ ↦ absurd ?_ hP
      rw [kres_pullbackDifferential φ hpb P, hres_pt (a := a) (by omega), ← add_zero η,
        kres_logAdd_ne univ r M.e 0 (fun _ ↦ kres_zero _) fun t _ ↦ ha t, mul_zero]
    · rintro (rfl | ⟨t, _, rfl⟩)
      · rw [kres_pullbackDifferential φ hpb M.inftyPlace, hres_inf.1, hres_inf.2, hη_inf]
        exact mul_ne_zero (by norm_num) hsum_r_ne
      · rw [kres_pullbackDifferential φ hpb (M.specialPlace t), (hres_spec t).1, (hres_spec t).2,
          hη_pt t]; exact mul_ne_zero (by norm_num) (hr_ne t)
  have hsimp_eq : simplePolesFinset hω = nonzeroResFinset ω := by
    ext P; rw [mem_simplePolesFinset_pullback_iff hpb hη hω, sp_log_eq univ r M.e M.he.injOn
      (fun t _ ↦ hr_ne t) hsum_r_ne hη, hnz_eq]; simp only [S_X, mem_insert, mem_image]
    refine ⟨fun hP ↦ ?_, fun hP ↦ hP.elim (fun h ↦ h ▸ Or.inl hres_inf.1)
      fun ⟨t, _, h⟩ ↦ h ▸ Or.inr ⟨t, mem_univ t, (hres_spec t).1.symm⟩⟩
    refine (M.place_trichotomy P).elim (fun h ↦ h ▸ Or.inl rfl) fun h ↦ h.elim
      (fun ⟨t, h⟩ ↦ h ▸ Or.inr ⟨t, mem_univ _, rfl⟩) fun ⟨a, ha, hPa, _, _⟩ ↦ ?_
    rw [hres_pt (a := a) (by omega)] at hP
    exact absurd hP fun h ↦ h.elim (p1Point_ne_p1Infty _) fun ⟨t, _, ht⟩ ↦
      ha t (p1Point_injective ht).symm
  have hcard : (nonzeroResFinset ω).card = 2 * X.toScheme.genus C + 2 := by
    rw [M.genus_eq, hnz_eq, card_insert_of_notMem hnot_inf, card_image_of_injective _
      M.specialPlace_injective, card_fin]
  have hr_spec : LinearIndependent ℚ (fun P : ↥(S_X.erase M.inftyPlace) ↦ kres P.1 ω) := by
    refine li_erase_ins (f := M.specialPlace) (v := fun P ↦ kres P ω) (r := fun t ↦ (2 : C) * r t)
      M.specialPlace_injective.injOn hnot_inf (fun t _ ↦ ?_) (fli.mpr fun f hf t ↦
        (mul_eq_zero.mp (fli.mp hr_lin (fun s ↦ 2 * f ⟨s, mem_univ s⟩) (by simpa [Rat.smul_def,
          mul_left_comm, mul_assoc] using hf) t.1)).resolve_left two_ne_zero)
    rw [kres_pullbackDifferential φ hpb (M.specialPlace t), (hres_spec t).1, (hres_spec t).2,
      hη_pt t]; norm_num
  obtain ⟨-, hproper⟩ := li_zeroSum_ssub (by rw [← hnz_eq, hcard]; omega : 2 ≤ S_X.card)
    (mem_insert_self _ _) (by rw [← hnz_eq]; exact sum_kres_nonzeroResFinset ω) hr_spec
  exact ⟨ω, hω, hcard, hsimp_eq, fun S hS ↦ hproper S (hnz_eq ▸ hS),
    (isOld_iff ω).mpr ⟨projectiveLineCurve C, φ, η, hφ_deg, hη, rfl⟩⟩

/-- **Sharpness of Theorem 1.2 for every genus `g : ℕ` (`NGADE.tex:129–133`)**. -/
theorem main_simple_poles_sharpness (g : ℕ) :
    ∃ (X : RegularProperCurveCat C) (ω : Ω[X.toScheme.functionField⁄C]) (hω : ω ≠ 0),
      X.toScheme.genus C = g ∧ (nonzeroResFinset ω).card = 2 * g + 2 ∧
      simplePolesFinset hω = nonzeroResFinset ω ∧
      (∀ S ⊂ nonzeroResFinset ω, LinearIndependent ℚ (fun P : S ↦ kres P.1 ω)) ∧ IsOld ω := by
  classical
  cases g with
  | zero =>
    let s0 : Finset Unit := {()}; let r0 : Unit → C := fun _ ↦ 1; let b0 : Unit → C := fun _ ↦ 0
    let ω := p1LogForm s0 r0 b0; have hb0 : Set.InjOn b0 s0 := fun _ _ _ _ _ ↦ rfl
    have hω : ω ≠ 0 := p1LogForm_ne_zero hb0 (mem_singleton_self ()) one_ne_zero
    have hnz : nonzeroResFinset ω = {p1Infty C, p1Point (0 : C)} := by
      have h := nz_logAdd_eq s0 r0 b0 hb0 (fun _ _ ↦ one_ne_zero) (by simp [s0, r0]) 0
        (fun _ ↦ kres_zero _); rw [add_zero] at h
      ext P; rw [h, mem_insert, mem_image, mem_insert, mem_singleton]
      simp only [s0, b0, mem_singleton, true_and, exists_const]; exact or_congr_right eq_comm
    have hcard : (nonzeroResFinset ω).card = 2 := by
      rw [hnz, card_pair (p1Point_ne_p1Infty (0 : C)).symm]
    refine ⟨projectiveLineCurve C, ω, hω, genus_projectiveLineCurve, hcard, ?_, fun S hS ↦ ?_, ?_⟩
    · ext P; rw [sp_log_eq s0 r0 b0 hb0 (fun _ _ ↦ one_ne_zero) (by simp [s0, r0]) hω, hnz,
        mem_insert, mem_image, mem_insert, mem_singleton]
      simp only [s0, b0, mem_singleton, true_and, exists_const]; exact or_congr_right eq_comm
    · have : Subsingleton S :=
        card_le_one_iff_subsingleton_coe.mp (by have := card_lt_card hS; omega)
      rw [fli]; intro a ha x
      rw [Fintype.sum_eq_single x fun y hy ↦ (hy (Subsingleton.elim y x)).elim] at ha
      exact (smul_eq_zero.mp ha).elim Rat.cast_eq_zero.mp fun h ↦
        ((mem_nonzeroResFinset_iff ω x.1).mp (hS.subset x.2) h).elim
    · rw [show ω = p1OfRatFunc (RatFunc.C (1 : C) / (RatFunc.X - RatFunc.C (0 : C))) • p1Dx C by
        simp only [ω, s0, r0, b0, p1LogForm, p1Log, sum_singleton]]
      exact isOld_p1Pole one_ne_zero
  | succ k =>
    let e : Fin (2 * (k + 1) + 1) → C := fun t ↦ (t.1 : C)
    have he : Function.Injective e := fun i j h ↦ Fin.ext (Nat.cast_injective h)
    obtain ⟨ω, hω, hcard, hsimp, hproper, hold⟩ :=
      main_simple_poles_sharpness_oddModel (oddModelOfOddRoots (by omega : 1 ≤ k + 1) he)
    exact ⟨curveOfOddRoots (by omega : 1 ≤ k + 1) he, ω, hω, genus_curveOfOddRoots _ he,
      by rwa [genus_curveOfOddRoots _ he] at hcard, hsimp, hproper, hold⟩

/-- **Corollary 1.3(i) (`\label{existence-in-omega-D}`, `NGADE.tex:137–142, 500`)**:
if `D ≥ 0` has support of size at least `2g + 3`, then `Ω(D)` contains infinitely many new and
general type `1`-forms. -/
theorem corollary_1_3_i {X : RegularProperCurveCat C}
    {D : Divisor C X.toScheme.functionField} (hD : 0 ≤ D)
    (hcard : 2 * X.toScheme.genus C + 3 ≤ D.support.card) :
    {ω ∈ (omegaDivisor X D : Set Ω[X.toScheme.functionField⁄C]) |
      IsNew ω ∧ IsGeneralType ω}.Infinite := by
  classical
  set S := D.support; obtain ⟨P₀, hP₀⟩ := card_pos.mp (by omega : 0 < S.card)
  let S' := S.erase P₀; let e : S' ≃ Fin S'.card := S'.equivFin
  obtain ⟨v, hv⟩ := exists_rat_linearIndependent (C := C) S'.card
  let c₀ (P) : C := if h : P ∈ S' then v (e ⟨P, h⟩) else 0
  let c (P) : C := if P = P₀ then -∑ q ∈ S', c₀ q else c₀ P
  have hc_sum : ∑ P ∈ S, c P = 0 := by
    rw [← add_sum_erase S c hP₀]; dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      sum_congr rfl fun P hP ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hP).1,
      neg_add_cancel]
  have hr : LinearIndependent ℚ (fun P : ↥S' ↦ c P.1) := by
    convert hv.comp e e.injective using 1; ext P
    dsimp only [c, c₀]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp P.2).1]
    split_ifs with h; · rfl
    · exact absurd P.2 h
  obtain ⟨hc_ne, hproper⟩ := li_zeroSum_ssub (by omega : 2 ≤ S.card) hP₀ hc_sum hr
  obtain ⟨ω₀, hreg, hres_out, hpoles, hres_in, hne_fn⟩ :=
    (exists_differential_simplePoles_residue S (fun P ↦ c P.1)).mpr (by rwa [sum_coe_sort S c])
  have hω₀ : ω₀ ≠ 0 := hne_fn ⟨⟨P₀, hP₀⟩, hc_ne P₀ hP₀⟩
  have hnz_eq : nonzeroResFinset ω₀ = S := by
    ext P; rw [mem_nonzeroResFinset_iff]; by_cases hP : P ∈ S <;> [exact (hres_in P hP).symm ▸
      iff_of_true (hc_ne P hP) hP; exact iff_of_false (not_not.mpr (hres_out P hP)) hP]
  have hω₀_mem : ω₀ ∈ omegaDivisor X D := (mem_omegaDivisor_iff).mpr fun hω ↦
    WeilDivisor.le_iff.mpr fun Q ↦ by
      rw [WeilDivisor.coeff_neg, coeff_kdiv]; by_cases hQS : Q ∈ S
      · have : 0 ≤ D.coeff Q := WeilDivisor.coeff_le_coeff hD Q
        have := WeilDivisor.mem_support_iff.mp hQS; have := (hpoles hω Q hQS).2 (hc_ne Q hQS)
        omega
      · have := not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr hQS)
        have := hreg hω Q hQS; omega
  have hω₀_ng := isNew_and_isGeneralType_of_simplePoles_residues hω₀ (by rw [hnz_eq]; omega)
    fun T hT hTc ↦ by
      have hTSS := Finset.ssubset_iff_subset_ne.mpr ⟨hnz_eq ▸ hT, fun h ↦ by rw [h] at hTc; omega⟩
      convert hproper T hTSS using 1; ext P; exact hres_in P.1 (hTSS.subset P.2)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ algebraMap C
      X.toScheme.functionField ((n + 1 : ℕ) : C) • ω₀) (fun m n hmn ↦ by
      have hk := congrArg (kres P₀) hmn; simp only [kres_smul_const, hres_in P₀ hP₀] at hk
      exact Nat.succ_inj.mp (Nat.cast_injective (mul_right_cancel₀ (hc_ne P₀ hP₀) hk))) fun n ↦
    let u : Cˣ := Units.mk0 ((n + 1 : ℕ) : C) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    ⟨(omegaDivisor X D).smul_mem _ hω₀_mem, (isNew_smul_const u ω₀).mpr hω₀_ng.1,
      (isGeneralType_smul_const u ω₀).mpr hω₀_ng.2⟩

/-- **Corollary 1.3(ii) (`\label{existence-in-omega-D}`, `NGADE.tex:137–142, 500`)**:
if `D ≥ 0` has a point of multiplicity at least `2`, then `Ω(D)` contains a new `1`-form. -/
theorem corollary_1_3_ii {X : RegularProperCurveCat C}
    {D : Divisor C X.toScheme.functionField} (hD : 0 ≤ D)
    (hm : ∃ S : Place C X.toScheme.functionField, 2 ≤ D.coeff S) :
    ∃ ω ∈ omegaDivisor X D, IsNew ω := by
  classical
  obtain ⟨S, hS⟩ := hm; obtain ⟨ω, hω, hordS, hreg⟩ := exists_differential_single_double_pole S
  refine ⟨ω, (mem_omegaDivisor_iff).mpr fun h0 ↦ WeilDivisor.le_iff.mpr fun Q ↦ ?_,
    (isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩⟩
  · rw [WeilDivisor.coeff_neg, coeff_kdiv, kord_congr rfl h0 hω Q]; by_cases hQS : Q = S
    · subst hQS; omega
    · have : 0 ≤ D.coeff Q := WeilDivisor.coeff_le_coeff hD Q; have := hreg Q hQS; omega
  · rcases (isOld_iff ω).mp hold with ⟨Y, φ, η, _, hη, hpb_eq⟩
    have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
    have hQ := (obv_higher_pole hpb hη hω).2.1 S ((mem_higherPolesFinset_iff hω S).mpr (by omega))
    have hfib : fiberPlaces φ (restrictPlace φ S) = {S} := eq_singleton_iff_unique_mem.mpr
      ⟨(mem_fiberPlaces_iff φ _ S).mpr rfl, fun P hP ↦ by
        have hPh := (obv_higher_pole hpb hη hω).2.2 _ hQ P hP
        rw [mem_higherPolesFinset_iff] at hPh; by_contra hPS; have := hreg P hPS; omega⟩
    have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ (restrictPlace φ S)
    rw [hfib, sum_singleton] at hsum; have hdvd := ramificationIndex_dvd_kord_add_one hpb hη hω S
    rw [hordS, hsum] at hdvd
    have := Int.le_of_dvd one_pos (by simpa using dvd_neg.mpr hdvd : (φ.degree : ℤ) ∣ 1); omega

omit [IsAlgClosed C] [CharZero C] in
private theorem isExp_p1Pole (a : C) {c : C} (hc : c ≠ 0) :
    IsExponentialType (p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a)) • p1Dx C) :=
  (isExponentialType_iff _).mpr ⟨p1X C - algebraMap C _ a, c⁻¹, p1X_sub_C_ne_zero a,
    inv_ne_zero hc, by rw [map_sub, Derivation.map_algebraMap, sub_zero, ← p1Dx_def,
      p1OfRatFunc_div, p1OfRatFunc_C, p1OfRatFunc_sub, p1OfRatFunc_X, p1OfRatFunc_C, map_inv₀,
      mul_inv, inv_inv, div_eq_mul_inv, mul_comm]⟩

/-- Counterexample to `NGADE.tex` Remark 4.6 (lines 484–486): two forms `ω₁, ω₂` on `ℙ¹` with
the same four simple poles `{1, 2, 3, ∞}` both satisfy Theorem 1.2, yet `ω₁ + ω₂` is
`IsExponentialType` and `IsOld`. -/
theorem remark_4_6_counterexample :
    ∃ ω₁ ω₂ : Ω[(projectiveLineCurve C).toScheme.functionField⁄C],
      ∃ (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0),
        (simplePolesFinset h₁ : Set _) =
          {p1Point (1 : C), p1Point (2 : C), p1Point (3 : C), p1Infty C} ∧
        (simplePolesFinset h₂ : Set _) =
          {p1Point (1 : C), p1Point (2 : C), p1Point (3 : C), p1Infty C} ∧
        2 * (projectiveLineCurve C).toScheme.genus C + 2 ≤ (nonzeroResFinset ω₁).card ∧
        (∀ S ⊆ nonzeroResFinset ω₁,
          S.card = 2 * (projectiveLineCurve C).toScheme.genus C + 2 →
          LinearIndependent ℚ (fun P : S ↦ kres P.1 ω₁)) ∧
        2 * (projectiveLineCurve C).toScheme.genus C + 2 ≤ (nonzeroResFinset ω₂).card ∧
        (∀ S ⊆ nonzeroResFinset ω₂,
          S.card = 2 * (projectiveLineCurve C).toScheme.genus C + 2 →
          LinearIndependent ℚ (fun P : S ↦ kres P.1 ω₂)) ∧
        IsNew ω₁ ∧ IsGeneralType ω₁ ∧ IsNew ω₂ ∧ IsGeneralType ω₂ ∧
        IsExponentialType (ω₁ + ω₂) ∧ IsOld (ω₁ + ω₂) := by
  classical
  obtain ⟨α, β, hlin⟩ := exists_three_rat_linearIndependent (C := C)
  let b : Fin 3 → C := ![1, 2, 3]; let r₁ : Fin 3 → C := ![1, α, β]
  let r₂ : Fin 3 → C := ![1, -α, -β]
  have hb : Function.Injective b := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [b] at h)
  have hr₂_lin : LinearIndependent ℚ r₂ := fli.mpr fun c hc i ↦ by
    have h0 := fli.mp hlin ![c 0, -c 1, -c 2]
      (by simpa [Fin.sum_univ_three, r₂, Rat.smul_def] using hc)
    fin_cases i <;> [simpa using h0 0; simpa using h0 1; simpa using h0 2]
  have check_form (r : Fin 3 → C) (hr : LinearIndependent ℚ r) :
      ∃ hω : p1LogForm univ r b ≠ 0,
        (simplePolesFinset hω : Set _) = {p1Point (1 : C), p1Point (2 : C), p1Point (3 : C),
          p1Infty C} ∧
        2 * (projectiveLineCurve C).toScheme.genus C + 2 ≤
          (nonzeroResFinset (p1LogForm univ r b)).card ∧
        (∀ S ⊆ nonzeroResFinset (p1LogForm univ r b),
          S.card = 2 * (projectiveLineCurve C).toScheme.genus C + 2 →
          LinearIndependent ℚ (fun P : S ↦ kres P.1 (p1LogForm univ r b))) ∧
        IsNew (p1LogForm univ r b) ∧ IsGeneralType (p1LogForm univ r b) := by
    let ω := p1LogForm univ r b
    have hr_ne : ∀ i ∈ (univ : Finset (Fin 3)), r i ≠ 0 := fun i _ ↦ hr.ne_zero i
    have hsum_ne : -∑ i, r i ≠ 0 := neg_ne_zero.mpr
      (sum_ne_zero_of_li univ univ_nonempty r (hr.comp Subtype.val Subtype.val_injective))
    have hω : ω ≠ 0 := p1LogForm_ne_zero hb.injOn (mem_univ 0) (hr.ne_zero 0)
    let S : Finset (Place C (P1F C)) := insert (p1Infty C) (univ.image fun i ↦ p1Point (b i))
    have hnz : nonzeroResFinset ω = S := by
      have h := nz_logAdd_eq univ r b hb.injOn hr_ne hsum_ne 0 (fun _ ↦ kres_zero _)
      rw [add_zero] at h; exact h
    have hnot : p1Infty C ∉ (univ : Finset (Fin 3)).image (fun i ↦ p1Point (b i)) := fun h ↦
      let ⟨_, _, h⟩ := mem_image.mp h; p1Point_ne_p1Infty _ h
    have himg : Set.InjOn (fun i ↦ p1Point (b i)) (univ : Finset (Fin 3)) :=
      fun i _ j _ h ↦ hb (p1Point_injective h)
    have hSc : S.card = 4 := by
      rw [card_insert_of_notMem hnot, card_image_of_injOn himg, card_fin]
    have hcard : 2 * (projectiveLineCurve C).toScheme.genus C + 2 ≤
        (nonzeroResFinset ω).card := by
      rw [hnz, hSc, genus_projectiveLineCurve]; omega
    obtain ⟨-, hprop⟩ := li_zeroSum_ssub (by rw [hSc]; omega : 2 ≤ S.card) (mem_insert_self _ _)
      (hnz ▸ sum_kres_nonzeroResFinset ω) (li_erase_ins (f := fun i ↦ p1Point (b i))
        (v := fun P ↦ kres P ω) himg hnot
        (fun i _ ↦ kres_log_pt univ r b hb.injOn (mem_univ i))
        (hr.comp Subtype.val Subtype.val_injective))
    have hlin_res : ∀ T ⊆ nonzeroResFinset ω,
        T.card = 2 * (projectiveLineCurve C).toScheme.genus C + 2 →
        LinearIndependent ℚ (fun P : T ↦ kres P.1 ω) := fun T hT hTc ↦
      hprop T (Finset.ssubset_iff_subset_ne.mpr ⟨hnz ▸ hT, fun h ↦ by
        rw [h, hSc, genus_projectiveLineCurve] at hTc; omega⟩)
    obtain ⟨hn, hg⟩ := isNew_and_isGeneralType_of_simplePoles_residues hω hcard hlin_res
    refine ⟨hω, ?_, hcard, hlin_res, hn, hg⟩
    rw [sp_log_eq univ r b hb.injOn hr_ne hsum_ne hω]; ext P
    simp only [mem_coe, mem_insert, mem_image, mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, rfl⟩); · exact Or.inr (Or.inr (Or.inr rfl))
      · fin_cases i <;> (dsimp only [b]; first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)))
    · rintro (rfl | rfl | rfl | rfl) <;>
        [exact Or.inr ⟨0, rfl⟩; exact Or.inr ⟨1, rfl⟩; exact Or.inr ⟨2, rfl⟩; exact Or.inl rfl]
  obtain ⟨h₁, hs₁, hc₁, hl₁, hn₁, hg₁⟩ := check_form r₁ hlin
  obtain ⟨h₂, hs₂, hc₂, hl₂, hn₂, hg₂⟩ := check_form r₂ hr₂_lin
  have hsum : p1LogForm univ r₁ b + p1LogForm univ r₂ b =
      p1OfRatFunc (RatFunc.C (2 : C) / (RatFunc.X - RatFunc.C (1 : C))) • p1Dx C := by
    rw [p1LogForm, p1LogForm, ← add_smul, ← p1OfRatFunc_add, p1Log, p1Log, ← sum_add_distrib,
      Fin.sum_univ_three]; simp only [← add_div, ← map_add]
    have h0 : r₁ 0 + r₂ 0 = 2 := by norm_num [r₁, r₂]
    simp only [h0, show r₁ 1 + r₂ 1 = 0 by simp [r₁, r₂], show r₁ 2 + r₂ 2 = 0 by simp [r₁, r₂],
      map_zero, zero_div, add_zero, b, Matrix.cons_val_zero]
  exact ⟨_, _, h₁, h₂, hs₁, hs₂, hc₁, hl₁, hc₂, hl₂, hn₁, hg₁, hn₂, hg₂,
    hsum ▸ isExp_p1Pole 1 two_ne_zero, hsum ▸ isOld_p1Pole two_ne_zero⟩

/-- Repaired Remark 4.6 (`NGADE.tex:484–486`): a `ℚ`-linear combination of differentials satisfying
Theorem 1.2, with at least one nonzero coefficient and `ℚ`-linearly independent residue subspaces
on the nonzero-coefficient summands, is `IsNew` and `IsGeneralType`. -/
theorem remark_4_6_repaired {X : RegularProperCurveCat C} {ι : Type*} (s : Finset ι)
    (ω : ι → Ω[X.toScheme.functionField⁄C]) (r : ι → ℚ)
    (hr_ne : ∃ i ∈ s, r i ≠ 0)
    (hω_ne : ∀ i ∈ s, ω i ≠ 0)
    (hcard : ∀ i ∈ s, 2 * X.toScheme.genus C + 2 ≤ (nonzeroResFinset (ω i)).card)
    (hlin : ∀ i ∈ s, ∀ S ⊆ nonzeroResFinset (ω i), S.card = 2 * X.toScheme.genus C + 2 →
      LinearIndependent ℚ (fun P : S ↦ kres P.1 (ω i)))
    (hindep : iSupIndep fun i : {i : ι // i ∈ s ∧ r i ≠ 0} ↦
      Submodule.span ℚ (Set.range fun P ↦ kres P (ω i.1))) :
    IsNew (∑ i ∈ s, algebraMap C X.toScheme.functionField (r i : C) • ω i) ∧
      IsGeneralType (∑ i ∈ s, algebraMap C X.toScheme.functionField (r i : C) • ω i) := by
  classical
  set θ := ∑ i ∈ s, algebraMap C X.toScheme.functionField (r i : C) • ω i
  let I := {i : ι // i ∈ s ∧ r i ≠ 0}
  let V (i : I) : Submodule ℚ C := Submodule.span ℚ (Set.range fun P ↦ kres P (ω i.1))
  let s₀ := s.filter fun i ↦ r i ≠ 0
  let f : s₀ → I := fun i ↦ ⟨i.1, (mem_filter.mp i.2).1, (mem_filter.mp i.2).2⟩
  have hf : Function.Injective f := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : I → ι) h)
  let u : Finset I := s₀.attach.map ⟨f, hf⟩
  let _ : Fintype I := ⟨u, fun j ↦ mem_map.mpr ⟨⟨j.1, mem_filter.mpr j.2⟩, mem_attach _ _, rfl⟩⟩
  have hind := (iSupIndep_iff_finsetSum_eq_imp_eq V).mp hindep
  have hkres (P) : kres P θ = ∑ i : I, (r i.1 : ℚ) • kres P (ω i.1) := by
    change kres P (∑ i ∈ s, algebraMap C X.toScheme.functionField (r i : C) • ω i) = _
    rw [kres_def, Place.kaehlerResidueOfPerfectField_sum]
    simp_rw [← kres_def, kres_smul_const, ← Rat.smul_def]
    rw [← sum_filter_of_ne (p := fun i ↦ r i ≠ 0) fun i _ h ↦
      fun h0 ↦ h (by simp [h0]), ← sum_attach s₀ fun i ↦ (r i : ℚ) • kres P (ω i)]
    exact (sum_map s₀.attach ⟨f, hf⟩ fun i ↦ (r i.1 : ℚ) • kres P (ω i.1)).symm
  have hmem (P) : P ∈ nonzeroResFinset θ ↔ ∃ i ∈ s, r i ≠ 0 ∧ P ∈ nonzeroResFinset (ω i) := by
    simp only [mem_nonzeroResFinset_iff, hkres P, ne_eq]
    refine ⟨fun hne ↦ by_contra fun h ↦ hne ?_, ?_⟩
    · push Not at h
      exact sum_eq_zero fun i _ ↦ by rw [h i.1 i.2.1 i.2.2, smul_zero]
    · rintro ⟨i₀, hi₀s, hi₀r, hi₀P⟩ hsum
      have h0 := hind univ (fun i ↦ (r i.1 : ℚ) • kres P (ω i.1)) (fun _ ↦ 0)
        (fun i _ ↦ ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩),
          Submodule.zero_mem _⟩)
        (by simpa using hsum) ⟨i₀, hi₀s, hi₀r⟩ (mem_univ _)
      exact hi₀P ((smul_eq_zero.mp h0).resolve_left hi₀r)
  obtain ⟨i₀, hi₀s, hi₀r⟩ := hr_ne
  have hsub₀ : nonzeroResFinset (ω i₀) ⊆ nonzeroResFinset θ :=
    fun P hP ↦ (hmem P).mpr ⟨i₀, hi₀s, hi₀r, hP⟩
  have hcard₀ : 2 * X.toScheme.genus C + 2 ≤ (nonzeroResFinset θ).card :=
    (hcard i₀ hi₀s).trans (card_le_card hsub₀)
  have hθ_ne : θ ≠ 0 := by
    by_cases hsingle : ∀ j ∈ s, r j ≠ 0 → j = i₀
    · have hθ_eq : θ = algebraMap C X.toScheme.functionField (r i₀ : C) • ω i₀ := by
        dsimp only [θ]
        rw [← sum_filter_of_ne (p := fun i ↦ r i ≠ 0) fun i _ h ↦
          fun h0 ↦ h (by simp [h0]), sum_eq_single i₀
          (fun j hj hne ↦ absurd (hsingle j (mem_filter.mp hj).1 (mem_filter.mp hj).2) hne)
          (fun h ↦ absurd (mem_filter.mpr ⟨hi₀s, hi₀r⟩) h)]
      rw [hθ_eq]
      exact smul_ne_zero ((map_ne_zero _).mpr (Rat.cast_ne_zero.mpr hi₀r)) (hω_ne i₀ hi₀s)
    · obtain ⟨P₀, hP₀⟩ := card_pos.mp (by omega : 0 < (nonzeroResFinset θ).card)
      intro h0; exact (mem_nonzeroResFinset_iff θ P₀).mp hP₀ (by rw [h0, kres_zero])
  refine isNew_and_isGeneralType_of_simplePoles_residues hθ_ne hcard₀ fun S hS hSc ↦ ?_
  rw [fli]; intro a ha
  have hsum_eq : ∑ i : I, (r i.1 : ℚ) • (∑ P : S, a P • kres P.1 (ω i.1)) = 0 := by
    have ha' : ∑ P : S, a P • ∑ i : I, (r i.1 : ℚ) • kres P.1 (ω i.1) = 0 := by
      simpa only [hkres] using ha
    simp_rw [smul_sum, smul_comm (a _)] at ha'
    rw [sum_comm] at ha'
    simpa only [← smul_sum] using ha'
  have hsum_i (i : I) : ∑ P : S, a P • kres P.1 (ω i.1) = 0 := by
    have h0 := hind univ (fun j ↦ (r j.1 : ℚ) • ∑ P : S, a P • kres P.1 (ω j.1)) (fun _ ↦ 0)
      (fun j _ ↦ ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _ fun P _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨P.1, rfl⟩)), Submodule.zero_mem _⟩)
      (by simpa using hsum_eq) i (mem_univ _)
    exact (smul_eq_zero.mp h0).resolve_left i.2.2
  have ha_i (i : I) {P₀ : S} (hP₀ : P₀.1 ∈ nonzeroResFinset (ω i.1)) : a P₀ = 0 := by
    let Si := S ∩ nonzeroResFinset (ω i.1)
    have hSi_le : Si.card ≤ 2 * X.toScheme.genus C + 2 :=
      (card_le_card inter_subset_left).trans hSc.le
    have hle_diff : 2 * X.toScheme.genus C + 2 - Si.card ≤
        (nonzeroResFinset (ω i.1) \ Si).card := by
      rw [card_sdiff_of_subset (inter_subset_right : Si ⊆ nonzeroResFinset (ω i.1))]
      have := hcard i.1 i.2.1; change _ ≤ (nonzeroResFinset (ω i.1)).card - Si.card; omega
    obtain ⟨D, hD_sub, hD_card⟩ := exists_subset_card_eq hle_diff
    let T := Si ∪ D
    have hT_sub : T ⊆ nonzeroResFinset (ω i.1) :=
      union_subset inter_subset_right (hD_sub.trans sdiff_subset)
    have hT_card : T.card = 2 * X.toScheme.genus C + 2 := by
      rw [card_union_of_disjoint (disjoint_sdiff.mono_right hD_sub), hD_card]; omega
    let b (P : Place C X.toScheme.functionField) : ℚ := if h : P ∈ S then a ⟨P, h⟩ else 0
    have hb_sum : ∑ Q : T, b Q.1 • kres Q.1 (ω i.1) = 0 := by
      rw [sum_coe_sort T (fun Q ↦ b Q • kres Q (ω i.1)), ← sum_subset subset_union_left
        (fun Q hQT hQSi ↦ by
          have hQD : Q ∈ D := (mem_union.mp hQT).resolve_left hQSi
          have hQS : Q ∉ S := fun hS' ↦ (mem_sdiff.mp (hD_sub hQD)).2 (mem_inter.mpr
            ⟨hS', (mem_sdiff.mp (hD_sub hQD)).1⟩)
          simp [b, hQS]),
        sum_subset inter_subset_left (fun Q hQS hQSi ↦ by
          have hQnz : Q ∉ nonzeroResFinset (ω i.1) :=
            fun h ↦ hQSi (mem_inter.mpr ⟨hQS, h⟩)
          rw [mem_nonzeroResFinset_iff, not_ne_iff] at hQnz; rw [hQnz, smul_zero]),
        ← sum_coe_sort S (fun Q ↦ b Q • kres Q (ω i.1))]
      simpa [b] using hsum_i i
    have hb0 := fli.mp (hlin i.1 i.2.1 T hT_sub hT_card) (fun Q ↦ b Q.1) hb_sum
      ⟨P₀.1, mem_union_left D (mem_inter.mpr ⟨P₀.2, hP₀⟩)⟩
    simpa [b, P₀.2] using hb0
  intro P₀
  obtain ⟨i, hi_s, hi_r, hi_P⟩ := (hmem P₀.1).mp (hS P₀.2)
  exact ha_i ⟨i, hi_s, hi_r⟩ hi_P

private theorem p1LogForm_two_poles_spec (c b : Fin 2 → C) (hb : Function.Injective b)
    (hc : LinearIndependent ℚ c) :
    p1LogForm univ c b ≠ 0 ∧
      2 * (projectiveLineCurve C).toScheme.genus C + 2 ≤
        (nonzeroResFinset (p1LogForm univ c b)).card ∧
      (∀ S ⊆ nonzeroResFinset (p1LogForm univ c b),
        S.card = 2 * (projectiveLineCurve C).toScheme.genus C + 2 →
        LinearIndependent ℚ (fun P : S ↦ kres P.1 (p1LogForm univ c b))) := by
  classical
  let η := p1LogForm univ c b
  have hc_ne : ∀ j, c j ≠ 0 := fun j ↦ hc.ne_zero j
  have hsum_ne : -∑ j : Fin 2, c j ≠ 0 := neg_ne_zero.mpr
    (sum_ne_zero_of_li univ univ_nonempty c (hc.comp Subtype.val Subtype.val_injective))
  have hη_ne : η ≠ 0 := p1LogForm_ne_zero hb.injOn (mem_univ 0) (hc_ne 0)
  have hnz : nonzeroResFinset η = insert (p1Infty C) (univ.image fun j ↦ p1Point (b j)) := by
    simpa [η] using nz_logAdd_eq univ c b hb.injOn (fun j _ ↦ hc_ne j) hsum_ne 0
      (fun _ ↦ kres_zero _)
  have hnot : p1Infty C ∉ univ.image (fun j ↦ p1Point (b j)) := fun h ↦
    let ⟨_, _, h⟩ := mem_image.mp h; p1Point_ne_p1Infty _ h
  have himg : Set.InjOn (fun j ↦ p1Point (b j)) ((univ : Finset (Fin 2)) : Set (Fin 2)) :=
    fun i _ j _ h ↦ hb (p1Point_injective h)
  have hcard : (nonzeroResFinset η).card = 3 := by
    rw [hnz, card_insert_of_notMem hnot, card_image_of_injOn himg, card_fin]
  obtain ⟨-, hprop⟩ := li_zeroSum_ssub (by rw [← hnz, hcard]; decide)
    (mem_insert_self (p1Infty C) _) (by rw [← hnz]; exact sum_kres_nonzeroResFinset η)
    (li_erase_ins (f := fun j ↦ p1Point (b j)) (v := fun P ↦ kres P η) himg hnot
      (fun j _ ↦ kres_log_pt univ c b hb.injOn (mem_univ j))
      (hc.comp Subtype.val Subtype.val_injective))
  exact ⟨hη_ne, by rw [genus_projectiveLineCurve, hcard]; decide, fun S hS hSc ↦
    hprop S (Finset.ssubset_iff_subset_ne.mpr ⟨hnz ▸ hS, fun h ↦ by
      rw [h, ← hnz, hcard, genus_projectiveLineCurve] at hSc; omega⟩)⟩

private theorem span_kres_p1LogForm_two_le (c b : Fin 2 → C) (hb : Function.Injective b) :
    Submodule.span ℚ (Set.range fun P ↦ kres P (p1LogForm univ c b)) ≤
      Submodule.span ℚ (Set.range c) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, rfl⟩
  dsimp only
  rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
  · have hk : kres (p1Infty C) (p1LogForm univ c b) = -(c 0 + c 1) := by
      simpa [Fin.sum_univ_two] using
        kres_logAdd_inf univ c b hb.injOn 0 (fun _ ↦ kres_zero _)
    rw [hk]
    exact Submodule.neg_mem _ (Submodule.add_mem _
      (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
  · by_cases ha0 : a = b 0
    · subst ha0
      have hk := kres_log_pt univ c b hb.injOn (mem_univ 0)
      rw [hk]; exact Submodule.subset_span ⟨0, rfl⟩
    · by_cases ha1 : a = b 1
      · subst ha1
        have hk := kres_log_pt univ c b hb.injOn (mem_univ 1)
        rw [hk]; exact Submodule.subset_span ⟨1, rfl⟩
      · have hk : kres (p1Point a) (p1LogForm univ c b) = 0 := by
          simpa using kres_logAdd_ne univ c b 0 (fun _ ↦ kres_zero _) fun j _ ↦ by
            fin_cases j <;> assumption
        rw [hk]; exact Submodule.zero_mem _

/-- Non-vacuity witness for `remark_4_6_repaired` on `ℙ¹`: two distinct differentials `ω 0, ω 1`
with simple poles `{0, 1, ∞}` and `{2, 3, ∞}` and residues generated by four `ℚ`-linearly
independent elements `v 0, v 1, v 2, v 3 : C` satisfy all hypotheses of `remark_4_6_repaired`
with `r = ![1, 2]`, so `1 • ω 0 + 2 • ω 1` is new and of general type. -/
theorem remark_4_6_repaired_witness :
    ∃ (ω : Fin 2 → Ω[(projectiveLineCurve C).toScheme.functionField⁄C]),
      let r : Fin 2 → ℚ := ![1, 2]
      ω 0 ≠ ω 1 ∧ r 0 ≠ r 1 ∧
      (∃ i ∈ (univ : Finset (Fin 2)), r i ≠ 0) ∧
      (∀ i ∈ (univ : Finset (Fin 2)), ω i ≠ 0) ∧
      (∀ i ∈ (univ : Finset (Fin 2)),
        2 * (projectiveLineCurve C).toScheme.genus C + 2 ≤ (nonzeroResFinset (ω i)).card) ∧
      (∀ i ∈ (univ : Finset (Fin 2)), ∀ S ⊆ nonzeroResFinset (ω i),
        S.card = 2 * (projectiveLineCurve C).toScheme.genus C + 2 →
        LinearIndependent ℚ (fun P : S ↦ kres P.1 (ω i))) ∧
      iSupIndep (fun i : {i : Fin 2 // i ∈ (univ : Finset (Fin 2)) ∧ r i ≠ 0} ↦
        Submodule.span ℚ (Set.range fun P ↦ kres P (ω i.1))) ∧
      IsNew (∑ i ∈ (univ : Finset (Fin 2)),
        algebraMap C (projectiveLineCurve C).toScheme.functionField (r i : C) • ω i) ∧
      IsGeneralType (∑ i ∈ (univ : Finset (Fin 2)),
        algebraMap C (projectiveLineCurve C).toScheme.functionField (r i : C) • ω i) := by
  classical
  obtain ⟨v, hv⟩ := exists_rat_linearIndependent (C := C) 4
  let b₀ : Fin 2 → C := ![0, 1]; let b₁ : Fin 2 → C := ![2, 3]
  let idx₀ : Fin 2 → Fin 4 := ![0, 1]; let idx₁ : Fin 2 → Fin 4 := ![2, 3]
  let c₀ : Fin 2 → C := v ∘ idx₀; let c₁ : Fin 2 → C := v ∘ idx₁
  have hb₀ : Function.Injective b₀ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [b₀] at h)
  have hb₁ : Function.Injective b₁ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [b₁] at h)
  have hc₀ : LinearIndependent ℚ c₀ := hv.comp idx₀ fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (first | rfl | exact absurd (Fin.val_eq_of_eq h) (by decide))
  have hc₁ : LinearIndependent ℚ c₁ := hv.comp idx₁ fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (first | rfl | exact absurd (Fin.val_eq_of_eq h) (by decide))
  obtain ⟨h0_ne, h0_card, h0_lin⟩ := p1LogForm_two_poles_spec c₀ b₀ hb₀ hc₀
  obtain ⟨h1_ne, h1_card, h1_lin⟩ := p1LogForm_two_poles_spec c₁ b₁ hb₁ hc₁
  let ω : Fin 2 → Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
    ![p1LogForm univ c₀ b₀, p1LogForm univ c₁ b₁]
  refine ⟨ω, ?_⟩
  intro r
  have hω_01 : ω 0 ≠ ω 1 := fun heq ↦ hc₀.ne_zero 0 (by
    have hk0 : kres (p1Point (0 : C)) (ω 0) = c₀ 0 :=
      kres_log_pt univ c₀ b₀ hb₀.injOn (mem_univ 0)
    have hk1 : kres (p1Point (0 : C)) (ω 1) = 0 := by
      simpa [ω] using kres_logAdd_ne univ c₁ b₁ 0 (fun _ ↦ kres_zero _) fun j _ ↦ by
        fin_cases j <;> norm_num [b₁]
    rw [← hk0, heq, hk1])
  have hle₀ : Submodule.span ℚ (Set.range fun P ↦ kres P (ω 0)) ≤
      Submodule.span ℚ (v '' {0, 1}) :=
    (span_kres_p1LogForm_two_le c₀ b₀ hb₀).trans (Submodule.span_le.mpr
      (Set.range_subset_iff.mpr fun j ↦ by
        fin_cases j <;> exact Submodule.subset_span ⟨_, by simp [idx₀], rfl⟩))
  have hle₁ : Submodule.span ℚ (Set.range fun P ↦ kres P (ω 1)) ≤
      Submodule.span ℚ (v '' {2, 3}) :=
    (span_kres_p1LogForm_two_le c₁ b₁ hb₁).trans (Submodule.span_le.mpr
      (Set.range_subset_iff.mpr fun j ↦ by
        fin_cases j <;> exact Submodule.subset_span ⟨_, by simp [idx₁], rfl⟩))
  have hdisj : Disjoint (Submodule.span ℚ (Set.range fun P ↦ kres P (ω 0)))
      (Submodule.span ℚ (Set.range fun P ↦ kres P (ω 1))) :=
    Disjoint.mono hle₀ hle₁ (hv.disjoint_span_image (Set.disjoint_left.mpr fun x h0 h1 ↦ by
      fin_cases x <;> simp at h0 h1))
  have hindep : iSupIndep fun i : {i : Fin 2 // i ∈ (univ : Finset (Fin 2)) ∧ r i ≠ 0} ↦
      Submodule.span ℚ (Set.range fun P ↦ kres P (ω i.1)) := by
    rw [iSupIndep_def]; rintro ⟨i, hi⟩
    fin_cases i
    · refine hdisj.mono_right (iSup_le fun ⟨j, hj⟩ ↦ iSup_le fun hne ↦ ?_)
      fin_cases j
      · exact absurd (Subtype.ext rfl) hne
      · exact le_rfl
    · refine hdisj.symm.mono_right (iSup_le fun ⟨j, hj⟩ ↦ iSup_le fun hne ↦ ?_)
      fin_cases j
      · exact le_rfl
      · exact absurd (Subtype.ext rfl) hne
  have hr_ne : ∃ i ∈ (univ : Finset (Fin 2)), r i ≠ 0 := ⟨0, mem_univ 0, by norm_num [r]⟩
  have hω_ne : ∀ i ∈ (univ : Finset (Fin 2)), ω i ≠ 0 := fun i _ ↦ by
    fin_cases i <;> [exact h0_ne; exact h1_ne]
  have hcard : ∀ i ∈ (univ : Finset (Fin 2)),
      2 * (projectiveLineCurve C).toScheme.genus C + 2 ≤ (nonzeroResFinset (ω i)).card :=
    fun i _ ↦ by fin_cases i <;> [exact h0_card; exact h1_card]
  have hlin : ∀ i ∈ (univ : Finset (Fin 2)), ∀ S ⊆ nonzeroResFinset (ω i),
      S.card = 2 * (projectiveLineCurve C).toScheme.genus C + 2 →
      LinearIndependent ℚ (fun P : S ↦ kres P.1 (ω i)) :=
    fun i _ ↦ by fin_cases i <;> [exact h0_lin; exact h1_lin]
  have hng := remark_4_6_repaired (X := projectiveLineCurve C) univ ω r hr_ne hω_ne hcard hlin
    hindep
  exact ⟨hω_01, by norm_num [r], hr_ne, hω_ne, hcard, hlin, hindep, hng.1, hng.2⟩

/-- Scaling a single differential satisfying Theorem 1.2 by any nonzero rational `r : ℚˣ`
preserves `IsNew ∧ IsGeneralType`. -/
theorem remark_4_6_smul_rat {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) (r : ℚˣ)
    (hcard : 2 * X.toScheme.genus C + 2 ≤ (nonzeroResFinset ω).card)
    (hlin : ∀ S ⊆ nonzeroResFinset ω, S.card = 2 * X.toScheme.genus C + 2 →
      LinearIndependent ℚ (fun P : S ↦ kres P.1 ω)) :
    IsNew (algebraMap C X.toScheme.functionField ((r : ℚ) : C) • ω) ∧
      IsGeneralType (algebraMap C X.toScheme.functionField ((r : ℚ) : C) • ω) :=
  let hng := isNew_and_isGeneralType_of_simplePoles_residues hω hcard hlin
  let u : Cˣ := Units.mk0 ((r : ℚ) : C) (Rat.cast_ne_zero.mpr r.ne_zero)
  ⟨(isNew_smul_const u ω).mpr hng.1, (isGeneralType_smul_const u ω).mpr hng.2⟩

/-- **Example 4.7(i) (`NGADE.tex:487–490`)**:
`ω = (1/(x - c₁) + α/(x - c₂) + β/(x - c₃) + x) dx` with distinct `c₁, c₂, c₃` and
`LinearIndependent ℚ ![1, α, β]` is new and of general type. -/
theorem example_4_7_i {c₁ c₂ c₃ α β : C}
    (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    (hlin : LinearIndependent ℚ ![1, α, β]) :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc (1 / (RatFunc.X - RatFunc.C c₁) +
        RatFunc.C α / (RatFunc.X - RatFunc.C c₂) +
        RatFunc.C β / (RatFunc.X - RatFunc.C c₃) + RatFunc.X) • p1Dx C
    IsNew ω ∧ IsGeneralType ω := by
  intro ω; let b : Fin 3 → C := ![c₁, c₂, c₃]; let r : Fin 3 → C := ![1, α, β]
  have hb : Function.Injective b := fun i j h ↦ by fin_cases i <;> fin_cases j <;>
    (first | rfl | simp [b, h₁₂, h₁₃, h₂₃, h₁₂.symm, h₁₃.symm, h₂₃.symm] at h)
  let ω₀ := p1OfRatFunc (algebraMap C[X] (RatFunc C) Polynomial.X) • p1Dx C
  have hω_eq : ω = p1LogForm univ r b + ω₀ := by
    dsimp only [ω, ω₀]; rw [p1LogForm, ← add_smul, ← p1OfRatFunc_add, p1Log, Fin.sum_univ_three,
      algebraMap_X]; congr 2; simp [b, r]
  exact hω_eq ▸ newGen_logAdd univ (by decide : 2 ≤ (univ : Finset (Fin 3)).card) r b hb.injOn
    (hlin.comp Subtype.val Subtype.val_injective) ω₀ (kres_poly_p1Dx Polynomial.X)

omit [IsAlgClosed C] in
private theorem logDeriv_X_sub {a b : C} (ha : a ≠ 0) (m : ℤ) :
    (p1OfRatFunc (RatFunc.C a * (RatFunc.X - RatFunc.C b) ^ m))⁻¹ •
      D C (P1F C) (p1OfRatFunc (RatFunc.C a * (RatFunc.X - RatFunc.C b) ^ m)) =
      p1OfRatFunc (RatFunc.C (m : C) / (RatFunc.X - RatFunc.C b)) • p1Dx C := by
  have ha' : algebraMap C (RatFunc C) a ≠ 0 := (map_ne_zero _).mpr ha
  have hxb : RatFunc.X - algebraMap C (RatFunc C) b ≠ 0 := by
    rw [algebraMap_eq_C]; exact TauCeti.RatFunc.X_sub_C_ne_zero b
  have hd (k : ℕ) : deriv ((RatFunc.X - RatFunc.C b) ^ k) =
      (k : RatFunc C) * (RatFunc.X - RatFunc.C b) ^ (k - 1) := by
    rw [deriv_pow, deriv_sub, deriv_X, deriv_C, sub_zero, mul_one]
  rw [D_p1OfRatFunc, smul_smul, ← p1OfRatFunc_inv, ← p1OfRatFunc_mul, deriv_mul, deriv_C,
    zero_mul, zero_add]; congr 2; match m with
  | Int.ofNat 0 => simp
  | Int.ofNat (n + 1) =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, hd (n + 1), Nat.add_sub_cancel]
    simp only [Int.cast_natCast, ← algebraMap_eq_C, map_natCast, pow_succ]; field_simp [ha', hxb]
  | Int.negSucc k =>
    rw [zpow_negSucc, deriv_inv, hd (k + 1), Nat.add_sub_cancel]
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, ← algebraMap_eq_C, map_neg, map_add,
      map_natCast, map_one, pow_succ]; field_simp [ha', hxb]

/-- Counterexample to `NGADE.tex` Example 4.7 (lines 491–495) when `n = 1`:
`c₁ · du₁ / u₁` with `u₁ = a₁ (x - b₁)^{m₁}` is exponential and old. -/
theorem example_4_7_ii_counterexample (a₁ b₁ c₁ : C) (ha₁ : a₁ ≠ 0) (hc₁ : c₁ ≠ 0)
    {m₁ : ℤ} (hm₁ : m₁ ≠ 0) :
    let u₁ : (projectiveLineCurve C).toScheme.functionField :=
      p1OfRatFunc (RatFunc.C a₁ * (RatFunc.X - RatFunc.C b₁) ^ m₁)
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      algebraMap C (projectiveLineCurve C).toScheme.functionField c₁ •
        (u₁⁻¹ • D C (projectiveLineCurve C).toScheme.functionField u₁)
    IsExponentialType ω ∧ IsOld ω := by
  intro u₁ ω; have hω_eq : ω = p1OfRatFunc (RatFunc.C (c₁ * (m₁ : C)) / (RatFunc.X -
      RatFunc.C b₁)) • p1Dx C := by
    dsimp only [ω, u₁]; rw [logDeriv_X_sub ha₁ m₁, smul_smul, ← p1OfRatFunc_C, ← p1OfRatFunc_mul,
      mul_div_assoc', ← map_mul]
  have hcm := mul_ne_zero hc₁ (Int.cast_ne_zero.mpr hm₁)
  exact ⟨hω_eq ▸ isExp_p1Pole b₁ hcm, hω_eq ▸ isOld_p1Pole hcm⟩

/-- Counterexample to `NGADE.tex` Example 4.7 (lines 491–495) when `n = 2` with `b 0 = b 1`:
even for `ℚ`-linearly independent `c₁, c₂`, `c₁ · du₁/u₁ + c₂ · du₂/u₂` collapses to an
exponential and old form. -/
theorem example_4_7_ii_duplicate_point_counterexample (a₁ a₂ b₀ c₁ c₂ : C)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hlin : LinearIndependent ℚ ![c₁, c₂]) :
    let u₁ : (projectiveLineCurve C).toScheme.functionField :=
      p1OfRatFunc (RatFunc.C a₁ * (RatFunc.X - RatFunc.C b₀) ^ (1 : ℤ))
    let u₂ : (projectiveLineCurve C).toScheme.functionField :=
      p1OfRatFunc (RatFunc.C a₂ * (RatFunc.X - RatFunc.C b₀) ^ (1 : ℤ))
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      algebraMap C (projectiveLineCurve C).toScheme.functionField c₁ • (u₁⁻¹ • D C _ u₁) +
        algebraMap C (projectiveLineCurve C).toScheme.functionField c₂ • (u₂⁻¹ • D C _ u₂)
    IsExponentialType ω ∧ IsOld ω := by
  intro u₁ u₂ ω
  have hsum : c₁ + c₂ ≠ 0 := by
    simpa [Fin.sum_univ_two] using
      sum_ne_zero_of_li univ (univ_nonempty : (univ : Finset (Fin 2)).Nonempty) ![c₁, c₂]
        (hlin.comp Subtype.val Subtype.val_injective)
  have hω_eq : ω = p1OfRatFunc (RatFunc.C (c₁ + c₂) / (RatFunc.X - RatFunc.C b₀)) • p1Dx C := by
    dsimp only [ω, u₁, u₂]; rw [logDeriv_X_sub ha₁ 1, logDeriv_X_sub ha₂ 1]
    simp only [Int.cast_one, mul_one, smul_smul, ← p1OfRatFunc_C, ← p1OfRatFunc_mul,
      ← add_smul, ← p1OfRatFunc_add, mul_div_assoc', ← map_mul, ← add_div, ← map_add]
  exact ⟨hω_eq ▸ isExp_p1Pole b₀ hsum, hω_eq ▸ isOld_p1Pole hsum⟩

/-- Counterexample to `NGADE.tex` Example 4.7 (lines 491–495) for `n = 3 ≥ 2` with distinct
`b i`, nonzero `a i` and `m i`, and pairwise non-rational-multiple `c i` (`v = 0`): taking
`b = ![1, -1, 0]`, `m = ![1, 1, 1]`, and `c = ![1, α, -(1 + α) / 2]` (`α ^ 2 = 2`) yields a form
that pulls back along `x + x⁻¹` (degree `2`) and is therefore `IsGeneralType ω ∧ IsOld ω`. -/
theorem example_4_7_ii_pairwise_counterexample :
    ∃ a b c : Fin 3 → C, ∃ m : Fin 3 → ℤ,
      Function.Injective b ∧ (∀ i, a i ≠ 0) ∧ (∀ i, m i ≠ 0) ∧ (∀ i, c i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ ∃ q : ℚ, c i = (q : C) * c j) ∧
      let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
        ∑ i : Fin 3, algebraMap C (projectiveLineCurve C).toScheme.functionField (c i) •
          ((p1OfRatFunc (RatFunc.C (a i) * (RatFunc.X - RatFunc.C (b i)) ^ (m i)))⁻¹ •
            D C (projectiveLineCurve C).toScheme.functionField
              (p1OfRatFunc (RatFunc.C (a i) * (RatFunc.X - RatFunc.C (b i)) ^ (m i))))
      IsGeneralType ω ∧ IsOld ω := by
  classical
  obtain ⟨α, -, hlin⟩ := exists_pow2_li (C := C) (by decide : 1 ≤ 2)
  have hcomb (p q : ℚ) (h : (p : C) + (q : C) * α = 0) : p = 0 ∧ q = 0 :=
    have h0 := fli.mp hlin ![p, q] (by simpa [Fin.sum_univ_two, Rat.smul_def] using h)
    ⟨by simpa using h0 0, by simpa using h0 1⟩
  have hα0 : α ≠ 0 := by simpa using hlin.ne_zero 1
  let a : Fin 3 → C := ![1, 1, 1]; let b : Fin 3 → C := ![1, -1, 0]; let m : Fin 3 → ℤ := ![1, 1, 1]
  let c : Fin 3 → C := ![1, α, -(1 + α) / 2]
  have hb : Function.Injective b := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [b] at h)
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i <;> simp [a]
  have hm : ∀ i, m i ≠ 0 := fun i ↦ by fin_cases i <;> simp [m]
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact one_ne_zero
    · exact hα0
    · exact fun h ↦ one_ne_zero
        (hcomb 1 1 (by change -(1 + α) / 2 = 0 at h; push_cast; linear_combination -2 * h)).1
  have hpair : ∀ i j, i ≠ j → ¬ ∃ q : ℚ, c i = (q : C) * c j := by
    rintro i j hij ⟨q, hq⟩; fin_cases i <;> fin_cases j
    · exact hij rfl
    · change (1 : C) = (q : C) * α at hq
      have h := (hcomb (-1) q (by push_cast; linear_combination -hq)).1; norm_num at h
    · change (1 : C) = (q : C) * (-(1 + α) / 2) at hq
      have h := hcomb (2 + q) q (by push_cast; linear_combination 2 * hq); linarith
    · change α = (q : C) * 1 at hq
      have h := (hcomb q (-1) (by push_cast; linear_combination -hq)).2; norm_num at h
    · exact hij rfl
    · change α = (q : C) * (-(1 + α) / 2) at hq
      have h := hcomb q (2 + q) (by push_cast; linear_combination 2 * hq); linarith
    · change -(1 + α) / 2 = (q : C) * 1 at hq
      have h := (hcomb (1 + 2 * q) 1 (by push_cast; linear_combination -2 * hq)).2; norm_num at h
    · change -(1 + α) / 2 = (q : C) * α at hq
      have h := (hcomb 1 (1 + 2 * q) (by push_cast; linear_combination -2 * hq)).1; norm_num at h
    · exact hij rfl
  refine ⟨a, b, c, m, hb, ha, hm, hc_ne, hpair, ?_⟩
  dsimp only
  have hω_eq : (∑ i : Fin 3, algebraMap C (P1F C) (c i) •
      ((p1OfRatFunc (RatFunc.C (a i) * (RatFunc.X - RatFunc.C (b i)) ^ (m i)))⁻¹ •
        D C (P1F C) (p1OfRatFunc (RatFunc.C (a i) * (RatFunc.X - RatFunc.C (b i)) ^ (m i))))) =
      p1LogForm univ c b := by
    rw [p1LogForm_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [logDeriv_X_sub (ha i) (m i), smul_smul, ← p1OfRatFunc_C, ← p1OfRatFunc_mul,
      mul_div_assoc', ← map_mul]
    congr 4; fin_cases i <;> simp [m]
  rw [hω_eq]
  have hsum_ne : -∑ i : Fin 3, c i ≠ 0 := by
    have hcsum : ∑ i : Fin 3, c i = (1 + α) / 2 := by
      rw [Fin.sum_univ_three]; change (1 : C) + α + -(1 + α) / 2 = (1 + α) / 2; ring
    rw [hcsum]; exact fun h ↦ one_ne_zero (hcomb 1 1 (by push_cast; linear_combination -2 * h)).1
  have hω : p1LogForm univ c b ≠ 0 := p1LogForm_ne_zero hb.injOn (mem_univ 0) (hc_ne 0)
  have hsp := sp_log_eq univ c b hb.injOn (fun i _ ↦ hc_ne i) hsum_ne hω
  have hp1 : p1Point (1 : C) ∈ simplePolesFinset hω := by
    rw [hsp]; exact mem_insert_of_mem (mem_image.mpr ⟨0, mem_univ 0, rfl⟩)
  have hpm1 : p1Point (-1 : C) ∈ simplePolesFinset hω := by
    rw [hsp]; exact mem_insert_of_mem (mem_image.mpr ⟨1, mem_univ 1, rfl⟩)
  have hk1 : kres (p1Point (1 : C)) (p1LogForm univ c b) = 1 :=
    kres_log_pt univ c b hb.injOn (mem_univ 0)
  have hk2 : kres (p1Point (-1 : C)) (p1LogForm univ c b) = α :=
    kres_log_pt univ c b hb.injOn (mem_univ 1)
  have hgen : IsGeneralType (p1LogForm univ c b) := by
    refine (isGeneralType_iff _).mpr ⟨hω, fun hex ↦ ?_, fun hexp ↦ ?_, fun hweier ↦ ?_⟩
    · exact one_ne_zero (hk1 ▸ (key_proposition_exact hex hω).2.2 (p1Point 1))
    · obtain ⟨_, _, d, -, hd⟩ := key_proposition_exponential hexp hω
      obtain ⟨m₁, hm₁, hm₁e⟩ := hd (p1Point 1) hp1; obtain ⟨m₂, -, hm₂e⟩ := hd (p1Point (-1)) hpm1
      rw [hk1] at hm₁e; rw [hk2] at hm₂e
      exact hm₁ (Int.cast_injective (neg_eq_zero.mp
        (hcomb (m₂ : ℚ) (-(m₁ : ℚ))
          (by push_cast; linear_combination (m₂ : C) * hm₁e - (m₁ : C) * hm₂e)).2))
    · have hhol := (isHolomorphic_iff _).mp (key_proposition_weierstrass hweier) hω (p1Point 1)
      have hkord := kord_neg_of_kres_ne_zero hω (hk1.symm ▸ one_ne_zero); omega
  refine ⟨hgen, ?_⟩
  let g : RatFunc C := (RatFunc.X ^ 2 + 1) / RatFunc.X
  have hx2 : (RatFunc.X ^ 2 + 1 : RatFunc C) =
      algebraMap C[X] (RatFunc C) (Polynomial.X ^ 2 + 1) := by
    simp [RatFunc.algebraMap_X]
  have hdeg2 : (Polynomial.X ^ 2 + 1 : C[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  have hp2 : (Polynomial.X ^ 2 + 1 : C[X]) ≠ 0 := fun h ↦ by
    have hnat := congrArg Polynomial.natDegree h
    rw [hdeg2, Polynomial.natDegree_zero] at hnat; exact absurd hnat (by decide)
  have hg : Transcendental C g := by
    apply transcendental_of_ne_C; rintro ⟨d, hcd⟩
    have hd := congrArg intDegree hcd
    rw [show g = (RatFunc.X ^ 2 + 1) / RatFunc.X from rfl,
      intDegree_div (hx2 ▸ RatFunc.algebraMap_ne_zero hp2) X_ne_zero, hx2,
      intDegree_polynomial, hdeg2, intDegree_X, intDegree_C] at hd
    omega
  let phiHom : RatFunc C →ₐ[C] RatFunc C :=
    (IntermediateField.val _).comp (algEquivOfTranscendental g hg).toAlgHom
  let φ : projectiveLineCurve C ⟶ projectiveLineCurve C := homOfAlgHom
    ((p1EquivRatFunc C).symm.toAlgHom.comp (phiHom.comp (p1EquivRatFunc C).toAlgHom))
  have hphiX : phiHom RatFunc.X = g := by simp [phiHom]
  have hphiC (k : C) : phiHom (RatFunc.C k) = RatFunc.C k := by
    rw [← algebraMap_eq_C, AlgHom.commutes, algebraMap_eq_C]
  have hφ_apply (f : RatFunc C) :
      φ.hom.functionFieldAlgHom C (p1OfRatFunc f) = p1OfRatFunc (phiHom f) := by
    dsimp only [φ]; rw [functionFieldAlgHom_homOfAlgHom]
    change (p1EquivRatFunc C).symm (phiHom (p1EquivRatFunc C (p1OfRatFunc f))) = _
    rw [p1EquivRatFunc_p1OfRatFunc, p1OfRatFunc_def]
  have hdeg : 2 ≤ φ.degree := by
    have hord := ord_pullback_eq φ (p1Point (1 : C)) (p1X C - algebraMap C _ 2)
    have hsub : φ.hom.functionFieldAlgHom C (p1X C - algebraMap C _ 2) =
        p1OfRatFunc ((RatFunc.X - 1) ^ 2 / RatFunc.X) := by
      rw [← p1OfRatFunc_X, ← p1OfRatFunc_C (2 : C), ← p1OfRatFunc_sub, hφ_apply, map_sub,
        hphiX, hphiC]; congr 1; simp only [g, map_ofNat]
      field_simp [RatFunc.X_ne_zero]; ring
    have hord_lhs : (p1Point (1 : C)).ord (p1OfRatFunc ((RatFunc.X - 1) ^ 2 / RatFunc.X)) = 2 := by
      have h1 : (1 : P1F C) = algebraMap C (P1F C) 1 := (map_one _).symm
      rw [p1OfRatFunc_div, p1OfRatFunc_pow, p1OfRatFunc_sub, p1OfRatFunc_X, p1OfRatFunc_one,
        (p1Point 1).ord_div (pow_ne_zero 2 (h1 ▸ p1X_sub_C_ne_zero (1 : C))) (p1X_ne_zero C),
        (p1Point 1).ord_pow, h1, ord_p1X_sub_C_p1Point, ord_p1X_p1Point_of_ne_zero one_ne_zero]
      norm_num
    rw [hsub, hord_lhs] at hord
    set Q := restrictPlace φ (p1Point (1 : C))
    have he_le := single_le_sum (fun P _ ↦ Nat.zero_le (ramificationIndex φ P))
      ((mem_fiberPlaces_iff φ Q (p1Point 1)).mpr rfl)
    rw [sum_ramificationIndex_fiberPlaces_eq_degree] at he_le
    rcases eq_p1Infty_or_exists_eq_p1Point Q with hQ | ⟨d, hd⟩
    · rw [hQ, ord_p1X_sub_C_p1Infty] at hord
      have := Int.natCast_nonneg (ramificationIndex φ (p1Point 1)); omega
    · rw [hd] at hord; rcases eq_or_ne d 2 with rfl | hd2
      · rw [ord_p1X_sub_C_p1Point] at hord; omega
      · rw [ord_p1X_sub_C_p1Point_of_ne hd2, mul_zero] at hord; omega
  let η : P1Ω C := p1OfRatFunc (RatFunc.C (1 / 2 : C) / (RatFunc.X - RatFunc.C 2) +
    RatFunc.C (α / 2) / (RatFunc.X - RatFunc.C (-2))) • p1Dx C
  have hη : η ≠ 0 := fun h0 ↦ by
    have hk := congrArg (kres (p1Point (2 : C))) h0
    simp only [η, p1OfRatFunc_add, add_smul, kres_add, kres_C_div_X_sub_C_p1Point_self,
      kres_C_div_X_sub_C_p1Point_ne (by norm_num : (2 : C) ≠ -2), add_zero, kres_zero] at hk
    norm_num at hk
  refine (isOld_iff _).mpr ⟨projectiveLineCurve C, φ, η, hdeg, hη, ?_⟩
  rw [pullbackDifferential_smul, hφ_apply]; conv_lhs => rw [p1Dx_def, pullbackDifferential_D,
    ← p1OfRatFunc_X, hφ_apply, hphiX, D_p1OfRatFunc]
  rw [smul_smul, ← p1OfRatFunc_mul, p1LogForm]; congr 2
  have hdg : RatFunc.deriv g = (RatFunc.X ^ 2 - 1) / RatFunc.X ^ 2 := by
    dsimp only [g]; rw [RatFunc.deriv_div', RatFunc.deriv_add, RatFunc.deriv_pow, RatFunc.deriv_X,
      RatFunc.deriv_one, add_zero]; field_simp [RatFunc.X_ne_zero]; ring
  have hg_sub : phiHom (RatFunc.X - RatFunc.C 2) = (RatFunc.X - 1) ^ 2 / RatFunc.X := by
    rw [map_sub, hphiX, hphiC]; dsimp only [g]; rw [map_ofNat]
    field_simp [RatFunc.X_ne_zero]; ring
  have hg_add : phiHom (RatFunc.X - RatFunc.C (-2)) = (RatFunc.X + 1) ^ 2 / RatFunc.X := by
    rw [map_sub, hphiX, hphiC]; dsimp only [g]; rw [map_neg, map_ofNat]
    field_simp [RatFunc.X_ne_zero]; ring
  have hb0 : b 0 = 1 := rfl
  have hb1 : b 1 = -1 := rfl
  have hb2 : b 2 = 0 := rfl
  have hc0 : c 0 = 1 := rfl
  have hc1 : c 1 = α := rfl
  have hc2 : c 2 = -(1 + α) / 2 := rfl
  rw [map_add, map_div₀ phiHom, map_div₀ phiHom, hphiC, hphiC, hg_sub, hg_add, hdg,
    p1Log, Fin.sum_univ_three, hb0, hb1, hb2, hc0, hc1, hc2]
  simp only [map_one, map_zero, sub_zero, map_neg, map_div₀, map_add, map_ofNat]
  have hx1 : RatFunc.X - (1 : RatFunc C) ≠ 0 := by
    simpa using TauCeti.RatFunc.X_sub_C_ne_zero (1 : C)
  have hxm1 : RatFunc.X + (1 : RatFunc C) ≠ 0 := by
    simpa [sub_neg_eq_add] using TauCeti.RatFunc.X_sub_C_ne_zero (-1 : C)
  field_simp [RatFunc.X_ne_zero, hx1, hxm1]; ring

/-- Repaired `NGADE.tex` Example 4.7 (lines 491–495): for `2 ≤ s.card`, distinct `b i`, nonzero
`a i`, nonzero integers `m i`, `ℚ`-linearly independent `c i`, and any `v : RatFunc C`, the form
`∑ i ∈ s, c i • (du_i / u_i) + dv` is new and of general type. -/
theorem example_4_7_ii_repaired {ι : Type*} (s : Finset ι) (hs : 2 ≤ s.card)
    (a b c : ι → C) (m : ι → ℤ)
    (ha : ∀ i ∈ s, a i ≠ 0) (hb : Set.InjOn b s) (hm : ∀ i ∈ s, m i ≠ 0)
    (hlin : LinearIndependent ℚ (fun i : s ↦ c i)) (v : RatFunc C) :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      (∑ i ∈ s, algebraMap C (projectiveLineCurve C).toScheme.functionField (c i) •
        ((p1OfRatFunc (RatFunc.C (a i) * (RatFunc.X - RatFunc.C (b i)) ^ (m i)))⁻¹ •
          D C (projectiveLineCurve C).toScheme.functionField
            (p1OfRatFunc (RatFunc.C (a i) * (RatFunc.X - RatFunc.C (b i)) ^ (m i))))) +
        D C (projectiveLineCurve C).toScheme.functionField (p1OfRatFunc v)
    IsNew ω ∧ IsGeneralType ω := by
  intro ω; let r : ι → C := fun i ↦ c i * (m i : C); let ω₀ := D C (P1F C) (p1OfRatFunc v)
  have hω_eq : ω = p1LogForm s r b + ω₀ := by
    dsimp only [ω, ω₀]; congr 1; rw [p1LogForm_sum]; refine sum_congr rfl fun i hi ↦ ?_
    rw [logDeriv_X_sub (ha i hi) (m i), smul_smul, ← p1OfRatFunc_C, ← p1OfRatFunc_mul,
      mul_div_assoc', ← map_mul]
  have hr_lin : LinearIndependent ℚ (fun i : s ↦ r i) := fli.mpr fun f hf i ↦
    (mul_eq_zero.mp (fli.mp hlin (fun j ↦ (m j.1 : ℚ) * f j) (by simpa [r, Rat.smul_def,
      mul_smul, mul_comm, mul_assoc] using hf) i)).resolve_left
      (Int.cast_ne_zero.mpr (hm i.1 i.2))
  exact hω_eq ▸ newGen_logAdd s hs r b hb hr_lin ω₀
    (fun P ↦ by rw [kres_def, Place.kaehlerResidueOfPerfectField_D])
end CounterexampleAndSharpness

end Papers.arxiv_2408_00302
