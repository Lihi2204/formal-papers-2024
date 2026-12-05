module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Conjecture: the set of
   prime numbers is supernatural", arXiv:2412.12041 (v1), https://arxiv.org/abs/2412.12041v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Fermat
public import Papers.arxiv_2412_12041.Experiments
public import Papers.arxiv_2412_12041.Monotonicity

/-!
# The Supernatural Prime Conjecture, Partial Evidence, and Implications

This module formalizes the main conjecture of Arnaud Mayeux,
*Conjecture: the set of prime numbers is supernatural* (`arXiv:2412.12041v1`), its reformulation
in terms of natural and supernatural subsets of `ℕ+`, the four unconditional partial cases
(polynomial functions, exponential-plus-constant functions `n ↦ a^n + b`, Fermat's function
`n ↦ 2^(2^n) + 1`, and the 89 experimental functions), the conditional implications
(infinitely many composite values for every non-constant natural function, infinitely many
composite Fermat numbers, and the consequence of the negation), and the extension to Knuth's
up-arrow hyperoperations.

## Main declarations

- `Papers.arxiv_2412_12041.primeSet`: the set `ℙ = {p : ℕ+ | PNat.Prime p}` of prime positive
  integers.
- `Papers.arxiv_2412_12041.MayeuxPrimeSupernaturalConjecture`: Conjecture 2.1,
  asserting `¬ (Set.range f ⊆ primeSet)` for every non-constant `f ∈ naturalFunctions`.
- `Papers.arxiv_2412_12041.IsNaturalSubset`, `Papers.arxiv_2412_12041.IsSupernaturalSubset`,
  `Papers.arxiv_2412_12041.mayeuxPrimeSupernaturalConjecture_iff_isSupernaturalSubset`:
  equivalence with the statement that `primeSet` is supernatural (Subsection 2.2).
- `Papers.arxiv_2412_12041.evidence_polynomial`, `Papers.arxiv_2412_12041.evidence_exp_add`,
  `Papers.arxiv_2412_12041.evidence_fermat`, `Papers.arxiv_2412_12041.evidence_experiments`:
  the four cases of Proposition 2.2.
- `Papers.arxiv_2412_12041.infinitely_many_composite_values_of_conjecture`: Proposition 3.1.
- `Papers.arxiv_2412_12041.infinitely_many_composite_fermat_of_conjecture`: Corollary 3.2.
- `Papers.arxiv_2412_12041.arbitrarily_large_prime_formula_of_not_conjecture`: Proposition 3.3.
- `Papers.arxiv_2412_12041.knuthArrow`, `Papers.arxiv_2412_12041.knuthFunctions`,
  `Papers.arxiv_2412_12041.MayeuxSuperKnuthConjecture`: Remark 3.4.

## Source correspondence

- `Mayeux_Hard_Conjecture.tex`: Section 2, Conjecture 2.1
  (`\label{conj}`, lines 305–308), Proposition 2.2 (`\label{evidence}`, lines 310–325),
  Subsection 2.2 (lines 327–330); Section 3, Proposition 3.1 (`\label{infini}`, lines 339–345),
  Corollary 3.2 (`\label{Fermatcor}`, lines 347–352), Proposition 3.3 (`\label{incredi}`,
  lines 354–359), and Remark 3.4 (lines 361–362).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_12041

/-- The set `ℙ = {2, 3, 5, 7, 11, ...}` of prime numbers in `ℕ+`. -/
def primeSet : Set ℕ+ :=
  {p : ℕ+ | PNat.Prime p}

@[simp]
theorem mem_primeSet_iff {p : ℕ+} : p ∈ primeSet ↔ PNat.Prime p :=
  Iff.rfl

theorem primeSet_infinite : primeSet.Infinite := by
  refine Set.Infinite.of_image (f := Subtype.val) ?_
  have himg : Subtype.val '' primeSet = {p : ℕ | p.Prime} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hn
      exact ⟨⟨n, hn.pos⟩, hn, rfl⟩
  rw [himg]
  exact Nat.infinite_setOfPred_prime

/-- Conjecture 2.1: For every non-constant natural function `f ∈ ℱ_Natural`,
the image `f(ℕ+)` is not contained in the set `ℙ` of prime numbers. -/
def MayeuxPrimeSupernaturalConjecture : Prop :=
  ∀ f ∈ naturalFunctions, ¬ (∃ c : ℕ+, f = Function.const ℕ+ c) →
    ¬ (Set.range f ⊆ primeSet)

/-- Subsection 2.2: An infinite subset `S ⊆ ℕ+` is natural if `S = f(ℕ+)` for some non-constant
natural function `f ∈ ℱ_Natural`. -/
def IsNaturalSubset (S : Set ℕ+) : Prop :=
  S.Infinite ∧
    ∃ f ∈ naturalFunctions, ¬ (∃ c : ℕ+, f = Function.const ℕ+ c) ∧ Set.range f = S

/-- Subsection 2.2: An infinite subset `S ⊆ ℕ+` is supernatural if it contains no natural
subset of `ℕ+`. -/
def IsSupernaturalSubset (S : Set ℕ+) : Prop :=
  S.Infinite ∧ ∀ A : Set ℕ+, IsNaturalSubset A → ¬ (A ⊆ S)

/-- Subsection 2.2 reformulation: Conjecture 2.1 holds if and only if the set `ℙ` of prime
numbers is supernatural. -/
theorem mayeuxPrimeSupernaturalConjecture_iff_isSupernaturalSubset :
    MayeuxPrimeSupernaturalConjecture ↔ IsSupernaturalSubset primeSet := by
  constructor
  · intro hconj
    refine ⟨primeSet_infinite, ?_⟩
    rintro A ⟨_, f, hf, hnc, rfl⟩ hsub
    exact hconj f hf hnc hsub
  · rintro ⟨_, hsup⟩ f hf hnc hsub
    exact hsup (Set.range f) ⟨infinite_range_of_not_const hf hnc, f, hf, hnc, rfl⟩ hsub

section Evidence

private theorem poly_eval_add_modEq (P : Polynomial ℕ) (n p : ℕ) :
    P.eval (n + p) ≡ P.eval n [MOD p] := by
  induction P using Polynomial.induction_on' with
  | add Q R ihQ ihR =>
      simp only [Polynomial.eval_add]
      exact ihQ.add ihR
  | monomial d a =>
      simp only [Polynomial.eval_monomial]
      have hbase : n + p ≡ n [MOD p] := by
        rw [Nat.modEq_iff_dvd]
        exact ⟨-1, by omega⟩
      exact Nat.ModEq.mul_left a (hbase.pow d)

/-- Proposition 2.2(1): Conjecture 2.1 holds for every non-constant polynomial function
`f ∈ ℱ_Polynomial`. -/
theorem evidence_polynomial {f : ℕ+ → ℕ+} (hf : f ∈ PolynomialFunctions)
    (hnc : ¬ ∃ c : ℕ+, f = Function.const ℕ+ c) :
    ¬ (Set.range f ⊆ primeSet) := by
  have hfnat : f ∈ naturalFunctions := polynomialFunctions_subset_naturalFunctions hf
  have hsm : StrictMono f := strictMono_of_not_const hfnat hnc
  have hlt12 : f 1 < f 2 := hsm (by decide : (1 : ℕ+) < 2)
  have hgt1 : 1 < (f 2 : ℕ) := lt_of_le_of_lt (f 1).pos hlt12
  obtain ⟨p, hp, hdvd2⟩ := Nat.exists_prime_and_dvd hgt1.ne'
  let pPos : ℕ+ := ⟨p, hp.pos⟩
  obtain ⟨P, hP, rfl⟩ := mem_polynomialFunctions_iff.mp hf
  have hlt2 : (2 : ℕ+) < 2 + pPos := PNat.lt_add_right 2 pPos
  have hlt_val : (evalPNatPoly P hP 2 : ℕ) < (evalPNatPoly P hP (2 + pPos) : ℕ) := hsm hlt2
  have hmod : P.eval ((2 + pPos : ℕ+) : ℕ) ≡ P.eval ((2 : ℕ+) : ℕ) [MOD p] := by
    rw [PNat.add_coe, PNat.val_ofNat]
    exact poly_eval_add_modEq P 2 p
  have hdvd_next : p ∣ (evalPNatPoly P hP (2 + pPos) : ℕ) := by
    rw [coe_evalPNatPoly] at hdvd2 ⊢
    have hlt_eval : P.eval ((2 : ℕ+) : ℕ) ≤ P.eval ((2 + pPos : ℕ+) : ℕ) := by
      simpa only [coe_evalPNatPoly] using hlt_val.le
    have hdiff : p ∣ P.eval ((2 + pPos : ℕ+) : ℕ) - P.eval ((2 : ℕ+) : ℕ) :=
      (Nat.modEq_iff_dvd' hlt_eval).mp hmod.symm
    have hsum := Nat.dvd_add hdiff hdvd2
    rwa [Nat.sub_add_cancel hlt_eval] at hsum
  have hp_le : p ≤ (evalPNatPoly P hP 2 : ℕ) := Nat.le_of_dvd (by omega) hdvd2
  have hnot_prime : ¬ PNat.Prime (evalPNatPoly P hP (2 + pPos)) :=
    Nat.not_prime_of_dvd_of_lt hdvd_next hp.one_lt (lt_of_le_of_lt hp_le hlt_val)
  intro hsub
  exact hnot_prime (hsub ⟨2 + pPos, rfl⟩)

/-- The exponential-plus-constant function `n ↦ a^n + b` on `ℕ+` for `a : ℕ+` and `b : ℕ`. -/
def expAddFun (a : ℕ+) (b : ℕ) (n : ℕ+) : ℕ+ :=
  ⟨(a : ℕ) ^ (n : ℕ) + b, by positivity⟩

@[simp, norm_cast]
theorem coe_expAddFun (a : ℕ+) (b : ℕ) (n : ℕ+) :
    ((expAddFun a b n : ℕ+) : ℕ) = (a : ℕ) ^ (n : ℕ) + b := by
  unfold expAddFun
  rfl

theorem expAddFun_mem_naturalFunctions (a : ℕ+) (b : ℕ) :
    expAddFun a b ∈ naturalFunctions := by
  rcases b with _ | b
  · have heq : expAddFun a 0 = fun n : ℕ+ ↦ pnatElev a n := by
      ext n
      apply Subtype.ext
      simp [expAddFun, pnatElev_def]
      rfl
    rw [heq]
    exact elev_mem_naturalFunctions (const_mem_naturalFunctions a) id_mem_naturalFunctions
  · let bPos : ℕ+ := (b).succPNat
    have heq : expAddFun a (b + 1) = (fun n : ℕ+ ↦ pnatElev a n) + Function.const ℕ+ bPos := by
      ext n
      apply Subtype.ext
      simp [expAddFun, bPos, pnatElev_def]
      rfl
    rw [heq]
    exact add_mem_naturalFunctions
      (elev_mem_naturalFunctions (const_mem_naturalFunctions a) id_mem_naturalFunctions)
      (const_mem_naturalFunctions bPos)

/-- Proposition 2.2(2): For every `a > 1` in `ℕ+` and `b : ℕ`, the function `n ↦ a^n + b`
does not map `ℕ+` into `ℙ`. -/
theorem evidence_exp_add {a : ℕ+} (ha : 1 < a) (b : ℕ) :
    ¬ (Set.range (expAddFun a b) ⊆ primeSet) := by
  intro hsub
  have ha2 : 2 ≤ (a : ℕ) := ha
  have hgt1 : 1 < (expAddFun a b 2 : ℕ) := by
    simp only [coe_expAddFun, PNat.val_ofNat]
    nlinarith
  obtain ⟨p, hp, hdvd2⟩ := Nat.exists_prime_and_dvd hgt1.ne'
  by_cases hp_dvd_a : p ∣ (a : ℕ)
  · have hp_le_a : p ≤ (a : ℕ) := Nat.le_of_dvd (by omega) hp_dvd_a
    have hp_lt_sq : p < (a : ℕ) ^ 2 := by nlinarith [hp.two_le]
    have hnot_prime : ¬ PNat.Prime (expAddFun a b 2) :=
      Nat.not_prime_of_dvd_of_lt hdvd2 hp.one_lt (lt_of_lt_of_le hp_lt_sq (Nat.le_add_right _ b))
    exact hnot_prime (hsub ⟨2, rfl⟩)
  · have : Fact p.Prime := ⟨hp⟩
    have ha_ne : ((a : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hp_dvd_a
    have hflt : ((a : ℕ) : ZMod p) ^ (p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one ha_ne
    let pSub1 : ℕ+ := (p - 2).succPNat
    have hpSub1_coe : (pSub1 : ℕ) = p - 1 := by
      have hp2 := hp.two_le
      simp only [pSub1, Nat.succPNat_coe]
      omega
    have hz2 : (((expAddFun a b 2 : ℕ+) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd2
    have hz_next : (((expAddFun a b (2 + pSub1) : ℕ+) : ℕ) : ZMod p) = 0 := by
      rw [coe_expAddFun, PNat.add_coe, PNat.val_ofNat, hpSub1_coe,
        Nat.cast_add, Nat.cast_pow, pow_add, hflt, mul_one]
      simpa [coe_expAddFun] using hz2
    have hdvd_next : p ∣ (expAddFun a b (2 + pSub1) : ℕ) :=
      (ZMod.natCast_eq_zero_iff _ p).mp hz_next
    have hlt_exp : 2 < 2 + (p - 1) := by have := hp.two_le; omega
    have hpow_lt : (a : ℕ) ^ 2 < (a : ℕ) ^ (2 + (p - 1)) :=
      Nat.pow_lt_pow_right (by omega) hlt_exp
    have hlt_val : (expAddFun a b 2 : ℕ) < (expAddFun a b (2 + pSub1) : ℕ) := by
      rw [coe_expAddFun, coe_expAddFun, PNat.add_coe, PNat.val_ofNat, hpSub1_coe]
      omega
    have hp_le : p ≤ (expAddFun a b 2 : ℕ) := Nat.le_of_dvd (by omega) hdvd2
    have hnot_prime : ¬ PNat.Prime (expAddFun a b (2 + pSub1)) :=
      Nat.not_prime_of_dvd_of_lt hdvd_next hp.one_lt (lt_of_le_of_lt hp_le hlt_val)
    exact hnot_prime (hsub ⟨2 + pSub1, rfl⟩)

/-- Proposition 2.2(3): Fermat's function `n ↦ 2^(2^n) + 1` does not map `ℕ+` into `ℙ`
(Euler's factorization `2^(2^5) + 1 = 641 × 6700417`). -/
theorem evidence_fermat : ¬ (Set.range fermatNatFun ⊆ primeSet) := by
  intro hsub
  have h5 : ¬ PNat.Prime (fermatNatFun 5) := expFun2_eq_fermatNatFun ▸ expFun2_five_not_prime
  exact h5 (hsub ⟨5, rfl⟩)

/-- Proposition 2.2(4): Conjecture 2.1 holds for every experimental function in Section 4. -/
theorem evidence_experiments {f : ℕ+ → ℕ+} (hf : f ∈ ExperimentalFunctions) :
    ¬ (Set.range f ⊆ primeSet) :=
  experimentalFunctions_range_not_subset_prime hf

end Evidence

section Implications

/-- Left-shift `n ↦ f (n + k)` of a function `f : ℕ+ → ℕ+` by `k : ℕ+`. -/
def shiftNaturalFunction (f : ℕ+ → ℕ+) (k : ℕ+) : ℕ+ → ℕ+ :=
  fun n ↦ f (n + k)

@[simp]
theorem shiftNaturalFunction_apply (f : ℕ+ → ℕ+) (k n : ℕ+) :
    shiftNaturalFunction f k n = f (n + k) := by
  unfold shiftNaturalFunction
  rfl

private theorem shiftNaturalFunction_mem_of_applyWord (k : ℕ+) :
    ∀ (σ : List OpLetter) {f : ℕ+ → ℕ+},
      f ∈ applyWord σ symbolSet → shiftNaturalFunction f k ∈ naturalFunctions
  | [], f, hσ => by
      rw [applyWord_nil] at hσ
      rcases mem_symbolSet_iff.mp hσ with rfl | ⟨c, rfl⟩
      · have heq : shiftNaturalFunction id k = id + Function.const ℕ+ k := by
          ext n
          rfl
        rw [heq]
        exact add_mem_naturalFunctions id_mem_naturalFunctions (const_mem_naturalFunctions k)
      · exact const_mem_naturalFunctions c
  | L :: τ, f, hσ => by
      rw [applyWord_cons] at hσ
      cases L with
      | add =>
          rw [OpLetter.apply_add, mem_addOp_iff] at hσ
          rcases hσ with hmem | ⟨g, hg, h, hh, rfl⟩
          · exact shiftNaturalFunction_mem_of_applyWord k τ hmem
          · exact add_mem_naturalFunctions
              (shiftNaturalFunction_mem_of_applyWord k τ hg)
              (shiftNaturalFunction_mem_of_applyWord k τ hh)
      | mul =>
          rw [OpLetter.apply_mul, mem_mulOp_iff] at hσ
          rcases hσ with hmem | ⟨g, hg, h, hh, rfl⟩
          · exact shiftNaturalFunction_mem_of_applyWord k τ hmem
          · exact mul_mem_naturalFunctions
              (shiftNaturalFunction_mem_of_applyWord k τ hg)
              (shiftNaturalFunction_mem_of_applyWord k τ hh)
      | elev =>
          rw [OpLetter.apply_elev, mem_elevOp_iff] at hσ
          rcases hσ with hmem | ⟨g, hg, h, hh, rfl⟩
          · exact shiftNaturalFunction_mem_of_applyWord k τ hmem
          · exact elev_mem_naturalFunctions
              (shiftNaturalFunction_mem_of_applyWord k τ hg)
              (shiftNaturalFunction_mem_of_applyWord k τ hh)

theorem shiftNaturalFunction_mem_naturalFunctions {f : ℕ+ → ℕ+}
    (hf : f ∈ naturalFunctions) (k : ℕ+) :
    shiftNaturalFunction f k ∈ naturalFunctions := by
  obtain ⟨σ, hσ⟩ := mem_naturalFunctions_iff.mp hf
  exact shiftNaturalFunction_mem_of_applyWord k σ hσ

theorem shiftNaturalFunction_strictMono {f : ℕ+ → ℕ+} (hf : StrictMono f) (k : ℕ+) :
    StrictMono (shiftNaturalFunction f k) :=
  fun _ _ hij ↦ hf (add_lt_add_left hij k)

/-- Proposition 3.1: Assuming Conjecture 2.1, for every non-constant
natural function `f ∈ ℱ_Natural`, the set `{x ∈ f(ℕ+) | ¬ PNat.Prime x}` of composite values
of `f` is infinite. -/
theorem infinitely_many_composite_values_of_conjecture
    (hconj : MayeuxPrimeSupernaturalConjecture)
    {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions)
    (hnc : ¬ ∃ c : ℕ+, f = Function.const ℕ+ c) :
    {x ∈ Set.range f | ¬ PNat.Prime x}.Infinite := by
  have hsm : StrictMono f := strictMono_of_not_const hf hnc
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  let g := shiftNaturalFunction f M
  have hg_mem : g ∈ naturalFunctions := shiftNaturalFunction_mem_naturalFunctions hf M
  have hg_sm : StrictMono g := shiftNaturalFunction_strictMono hsm M
  have hg_nc : ¬ ∃ c : ℕ+, g = Function.const ℕ+ c := by
    rintro ⟨c, hc⟩
    have hlt := hg_sm (by decide : (1 : ℕ+) < 2)
    rw [hc] at hlt
    exact lt_irrefl c hlt
  have hnot_sub : ¬ (Set.range g ⊆ primeSet) := hconj g hg_mem hg_nc
  rw [Set.not_subset] at hnot_sub
  obtain ⟨_, ⟨d, rfl⟩, hd_not_prime⟩ := hnot_sub
  let q : ℕ+ := d + M
  have hMq : M < q := PNat.lt_add_left M d
  have hle_fM : M ≤ f M := hsm.id_le M
  have hlt_fq : f M < f q := hsm hMq
  refine ⟨f q, ⟨⟨q, rfl⟩, hd_not_prime⟩, lt_of_le_of_lt hle_fM hlt_fq⟩

/-- Corollary 3.2: Assuming Conjecture 2.1, there are infinitely many
composite Fermat numbers in `ℕ+`. -/
theorem infinitely_many_composite_fermat_pnat_of_conjecture
    (hconj : MayeuxPrimeSupernaturalConjecture) :
    {n : ℕ+ | ¬ PNat.Prime (fermatNatFun n)}.Infinite := by
  have hnc : ¬ ∃ c : ℕ+, fermatNatFun = Function.const ℕ+ c := by
    rintro ⟨c, hc⟩
    have h1 : (fermatNatFun 1 : ℕ) = (c : ℕ) := congrArg Subtype.val (congrFun hc 1)
    have h2 : (fermatNatFun 2 : ℕ) = (c : ℕ) := congrArg Subtype.val (congrFun hc 2)
    simp only [fermatNatFun_apply, PNat.add_coe, coe_pnatElev, PNat.val_ofNat] at h1 h2
    omega
  have himg_inf := infinitely_many_composite_values_of_conjecture hconj
    fermatNatFun_mem_naturalFunctions hnc
  refine Set.Infinite.of_image (f := fermatNatFun) ?_
  have heq : fermatNatFun '' {n : ℕ+ | ¬ PNat.Prime (fermatNatFun n)} =
      {x ∈ Set.range fermatNatFun | ¬ PNat.Prime x} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, rfl⟩, hn⟩
    · rintro ⟨⟨n, rfl⟩, hn⟩
      exact ⟨n, hn, rfl⟩
  rw [heq]
  exact himg_inf

/-- Corollary 3.2 (`\label{Fermatcor}`, on `ℕ`): Assuming Conjecture 2.1, there are infinitely
many `n : ℕ` such that `Nat.fermatNumber n = 2^(2^n) + 1` is composite. -/
theorem infinitely_many_composite_fermat_of_conjecture
    (hconj : MayeuxPrimeSupernaturalConjecture) :
    {n : ℕ | ¬ (Nat.fermatNumber n).Prime}.Infinite := by
  have hsub : Subtype.val '' {n : ℕ+ | ¬ PNat.Prime (fermatNatFun n)} ⊆
      {n : ℕ | ¬ (Nat.fermatNumber n).Prime} := by
    rintro _ ⟨(n : ℕ+), hn, rfl⟩
    have heq : ((fermatNatFun n : ℕ+) : ℕ) = Nat.fermatNumber (n : ℕ) := by
      rw [fermatNatFun_apply, PNat.add_coe, coe_pnatElev, coe_pnatElev, PNat.val_ofNat,
        PNat.one_coe, Nat.fermatNumber]
    have hn' : ¬ ((fermatNatFun n : ℕ+) : ℕ).Prime := hn
    rwa [heq] at hn'
  exact (infinitely_many_composite_fermat_pnat_of_conjecture hconj |>.image
    Subtype.val_injective.injOn).mono hsub

/-- Proposition 3.3: If Conjecture 2.1 is false, then there exists a
strictly increasing natural function `f ∈ ℱ_Natural` (built solely from constants, `n`, `+`,
`×`, and `∧`) taking arbitrarily large prime values at every `n ∈ ℕ+`. -/
theorem arbitrarily_large_prime_formula_of_not_conjecture
    (hnot : ¬ MayeuxPrimeSupernaturalConjecture) :
    ∃ f ∈ naturalFunctions, StrictMono f ∧
      (∀ n : ℕ+, PNat.Prime (f n)) ∧
      (∀ M : ℕ+, ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → M < f n) := by
  unfold MayeuxPrimeSupernaturalConjecture at hnot
  push Not at hnot
  obtain ⟨f, hf, hnc, hsub⟩ := hnot
  have hnc' : ¬ ∃ c : ℕ+, f = Function.const ℕ+ c := by
    rintro ⟨c, hc⟩
    exact hnc c hc
  have hsm : StrictMono f := strictMono_of_not_const hf hnc'
  refine ⟨f, hf, hsm, fun n ↦ hsub ⟨n, rfl⟩, fun M ↦ ⟨M + 1, fun n hn ↦ ?_⟩⟩
  have hMn : M < n := lt_of_lt_of_le (PNat.lt_succ_self M) hn
  exact lt_of_lt_of_le hMn (hsm.id_le n)

end Implications

section KnuthRemark

/-- Remark 3.4: Knuth's up-arrow hyperoperation `a ↑^(k+1) b` on `ℕ+`, where `k = 0` is
`a ↑^1 b = pnatElev a b`. -/
def knuthArrow : ℕ → ℕ+ → ℕ+ → ℕ+
  | 0, a, b => pnatElev a b
  | k + 1, a, b => Nat.recOn (b.natPred) a (fun _ acc ↦ knuthArrow k a acc)

@[simp]
theorem knuthArrow_zero (a b : ℕ+) : knuthArrow 0 a b = pnatElev a b := by
  unfold knuthArrow
  rfl

/-- One-step closure operator `A_{↑^{k+1}}` for Knuth's up-arrow of rank `k + 1`. -/
def knuthOp (k : ℕ) (P : Set (ℕ+ → ℕ+)) : Set (ℕ+ → ℕ+) :=
  P ∪ {f | ∃ g ∈ P, ∃ h ∈ P, f = fun n ↦ knuthArrow k (g n) (h n)}

/-- The class of Knuth hyperoperation functions generated from `symbolSet` by `+`, `×`, and
all Knuth up-arrows `↑^{k+1}` (`k : ℕ`). -/
inductive IsKnuthFunction : (ℕ+ → ℕ+) → Prop
  | of_symbol {f : ℕ+ → ℕ+} (hf : f ∈ symbolSet) : IsKnuthFunction f
  | add {g h : ℕ+ → ℕ+} (hg : IsKnuthFunction g) (hh : IsKnuthFunction h) :
      IsKnuthFunction (g + h)
  | mul {g h : ℕ+ → ℕ+} (hg : IsKnuthFunction g) (hh : IsKnuthFunction h) :
      IsKnuthFunction (g * h)
  | arrow (k : ℕ) {g h : ℕ+ → ℕ+} (hg : IsKnuthFunction g) (hh : IsKnuthFunction h) :
      IsKnuthFunction (fun n ↦ knuthArrow k (g n) (h n))

/-- The set of Knuth hyperoperation functions `ℱ_Knuth` from Remark 3.4. -/
def knuthFunctions : Set (ℕ+ → ℕ+) :=
  {f | IsKnuthFunction f}

private theorem isKnuthFunction_of_applyWord :
    ∀ (σ : List OpLetter) {f : ℕ+ → ℕ+},
      f ∈ applyWord σ symbolSet → IsKnuthFunction f
  | [], f, hσ => by
      rw [applyWord_nil] at hσ
      exact IsKnuthFunction.of_symbol hσ
  | L :: τ, f, hσ => by
      rw [applyWord_cons] at hσ
      cases L with
      | add =>
          rw [OpLetter.apply_add, mem_addOp_iff] at hσ
          rcases hσ with hmem | ⟨g, hg, h, hh, rfl⟩
          · exact isKnuthFunction_of_applyWord τ hmem
          · exact IsKnuthFunction.add
              (isKnuthFunction_of_applyWord τ hg)
              (isKnuthFunction_of_applyWord τ hh)
      | mul =>
          rw [OpLetter.apply_mul, mem_mulOp_iff] at hσ
          rcases hσ with hmem | ⟨g, hg, h, hh, rfl⟩
          · exact isKnuthFunction_of_applyWord τ hmem
          · exact IsKnuthFunction.mul
              (isKnuthFunction_of_applyWord τ hg)
              (isKnuthFunction_of_applyWord τ hh)
      | elev =>
          rw [OpLetter.apply_elev, mem_elevOp_iff] at hσ
          rcases hσ with hmem | ⟨g, hg, h, hh, rfl⟩
          · exact isKnuthFunction_of_applyWord τ hmem
          · exact IsKnuthFunction.arrow 0
              (isKnuthFunction_of_applyWord τ hg)
              (isKnuthFunction_of_applyWord τ hh)

theorem naturalFunctions_subset_knuthFunctions :
    naturalFunctions ⊆ knuthFunctions := by
  intro f hf
  obtain ⟨σ, hσ⟩ := mem_naturalFunctions_iff.mp hf
  exact isKnuthFunction_of_applyWord σ hσ

/-- Remark 3.4 ("super-Knuth" conjecture): For every non-constant function `f ∈ ℱ_Knuth`,
`f(ℕ+) ⊄ ℙ`. -/
def MayeuxSuperKnuthConjecture : Prop :=
  ∀ f ∈ knuthFunctions, ¬ (∃ c : ℕ+, f = Function.const ℕ+ c) →
    ¬ (Set.range f ⊆ primeSet)

theorem mayeuxSuperKnuthConjecture_imp :
    MayeuxSuperKnuthConjecture → MayeuxPrimeSupernaturalConjecture :=
  fun hsk f hf hnc ↦ hsk f (naturalFunctions_subset_knuthFunctions hf) hnc

end KnuthRemark

end Papers.arxiv_2412_12041
