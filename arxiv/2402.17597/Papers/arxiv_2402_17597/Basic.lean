module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prairie Wentworth-Nice, "A duality for
   nonabelian group codes", arXiv:2402.17597, https://arxiv.org/abs/2402.17597. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import TauCeti.InformationTheory.Hamming


/-!
# Group Codes, Weight Enumerators, and Code Polymatroids

Core objects for finite group codes $\mathcal{H} \le \Gamma^\iota$: rate
$r' = \log_{|\Gamma|}|\mathcal{H}|$, Hamming weight, one-variable weight enumerator
$W_{\mathcal{H}}(z)$, conjugacy-class complete weight enumerator $\mathrm{cwe}_{\mathcal{H}}$,
linear-code embedding into multiplicative group codes, coordinate projections $\pi_S(\mathcal{H})$,
kernels, polymatroid rank $r_{\mathcal{H}}(S) = \log_{|\Gamma|}|\pi_S(\mathcal{H})|$, and the
polymatroid Tutte function $T_{P(\mathcal{H})}(x, y)$.

## Main declarations

* `Papers.arxiv_2402_17597.codeRate`, `Papers.arxiv_2402_17597.rpow_codeRate`,
  `Papers.arxiv_2402_17597.codeWeight`, `Papers.arxiv_2402_17597.codeWeightPoly`,
  `Papers.arxiv_2402_17597.codeWeightPoly_aeval`: group-code rate, Hamming weight, and
  one-variable weight enumerator.
* `Papers.arxiv_2402_17597.linearCodeToGroupCode`,
  `Papers.arxiv_2402_17597.codeRate_linearCodeToGroupCode`,
  `Papers.arxiv_2402_17597.codeWeightPoly_linearCodeToGroupCode`: embedding of a linear code over
  a field into a group code over its multiplicative additive group.
* `Papers.arxiv_2402_17597.cweCount`, `Papers.arxiv_2402_17597.codeCWE`,
  `Papers.arxiv_2402_17597.codeCWE_eq_sum`, `Papers.arxiv_2402_17597.aeval_codeCWE`:
  conjugacy-class counts and complete weight enumerator of a group code.
* `Papers.arxiv_2402_17597.projHom`, `Papers.arxiv_2402_17597.projSubgroup`,
  `Papers.arxiv_2402_17597.projKernel`, `Papers.arxiv_2402_17597.codePolymatroidRank`,
  `Papers.arxiv_2402_17597.isPolymatroidRank_codePolymatroidRank`,
  `Papers.arxiv_2402_17597.polymatroidTutte`: coordinate projections, kernels, polymatroid rank
  verification, and polymatroid Tutte function.

## Source correspondence

* `MacWilliamsPaper_V3.tex` (`arXiv:2402.17597v1`, Section 2 and
  Section 2.3): group-code rate, Hamming weight enumerator $W_{\mathcal{H}}(z)$, complete weight
  enumerator $\mathrm{cwe}_{\mathcal{H}}$, linear-code correspondence, associated polymatroid
  $P(\mathcal{H}) = (E, r_{\mathcal{H}})$, and Tutte function $T_{P(\mathcal{H})}(x, y)$.
-/

@[expose] public section

namespace Papers.arxiv_2402_17597

open TauCeti

/-! ### Rate, Hamming Weight, and Weight Enumerator -/

section BasicCode

variable {ι Γ : Type*} [Group Γ]

/-- The rate `log_{|Γ|} |H|` of a group code `H ≤ (ι → Γ)`. -/
noncomputable def codeRate (H : Subgroup (ι → Γ)) : ℝ :=
  Real.logb (Nat.card Γ) (Nat.card H)

/-- Definitional unfolding of `codeRate`. -/
theorem codeRate_def (H : Subgroup (ι → Γ)) :
    codeRate H = Real.logb (Nat.card Γ) (Nat.card H) :=
  rfl

/-- Raising `|Γ|` to `codeRate H` recovers `|H|` when `Γ` is nontrivial and finite and `ι` is
finite. -/
theorem rpow_codeRate [Finite ι] [Finite Γ] [Nontrivial Γ] (H : Subgroup (ι → Γ)) :
    (Nat.card Γ : ℝ) ^ codeRate H = (Nat.card H : ℝ) := by
  rw [codeRate_def]
  have hq : (1 : ℝ) < (Nat.card Γ : ℝ) := by
    exact_mod_cast Finite.one_lt_card_iff_nontrivial.mpr ‹_›
  have hH : (0 : ℝ) < (Nat.card H : ℝ) := by exact_mod_cast Nat.card_pos (α := H)
  exact Real.rpow_logb (by positivity) hq.ne' hH

/-- The rate of any finite group code is nonnegative. -/
theorem codeRate_nonneg [Finite ι] [Finite Γ] (H : Subgroup (ι → Γ)) :
    0 ≤ codeRate H := by
  rw [codeRate_def]
  rcases subsingleton_or_nontrivial Γ with hsub | hnt
  · have hu : Unique Γ := uniqueOfSubsingleton (1 : Γ)
    simp [Nat.card_unique]
  · have hq : (1 : ℝ) < (Nat.card Γ : ℝ) := by
      exact_mod_cast Finite.one_lt_card_iff_nontrivial.mpr hnt
    have hH : (1 : ℝ) ≤ (Nat.card H : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := H))
    exact Real.logb_nonneg hq hH

/-- The rate of `H ≤ (ι → Γ)` is at most `Fintype.card ι`. -/
theorem codeRate_le_card [Fintype ι] [Finite Γ] [Nontrivial Γ] (H : Subgroup (ι → Γ)) :
    codeRate H ≤ Fintype.card ι := by
  have hq : (1 : ℝ) < (Nat.card Γ : ℝ) := by
    exact_mod_cast Finite.one_lt_card_iff_nontrivial.mpr ‹_›
  have hle_nat : Nat.card H ≤ Nat.card Γ ^ Fintype.card ι :=
    (Nat.card_le_card_of_injective (fun h : H ↦ h.1) Subtype.val_injective).trans_eq
      (by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι)])
  have hle : (Nat.card H : ℝ) ≤ (Nat.card Γ : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hle_nat
  rw [codeRate_def, Real.logb_le_iff_le_rpow hq (by exact_mod_cast Nat.card_pos (α := H)),
    Real.rpow_natCast]
  exact hle

/-- The Hamming weight of a group word `h : ι → Γ`, counting coordinates `i` with `h i ≠ 1`. -/
noncomputable def codeWeight [Fintype ι] (h : ι → Γ) : ℕ := by
  classical exact hammingDist h 1

/-- Definitional unfolding of `codeWeight`. -/
theorem codeWeight_def [Fintype ι] (h : ι → Γ) :
    codeWeight h = by classical exact hammingDist h 1 :=
  rfl

/-- `codeWeight h` equals `hammingDist h 1` for any decidable equality on `Γ`. -/
@[simp]
theorem codeWeight_eq_hammingDist [Fintype ι] [DecidableEq Γ] (h : ι → Γ) :
    codeWeight h = hammingDist h 1 := by
  rw [codeWeight_def]
  simp only [hammingDist]

/-- The Hamming weight of `h : ι → Γ` equals `{i : ι | h i ≠ 1}.ncard`. -/
theorem codeWeight_eq_ncard_ne_one [Fintype ι] (h : ι → Γ) :
    codeWeight h = {i : ι | h i ≠ 1}.ncard := by
  classical
  rw [codeWeight_eq_hammingDist, hammingDist_eq_ncard_setOf_ne]
  rfl

/-- `codeWeight h` equals `n - |id(h)|`, matching the paper definition `n - |{i | h i = 1}|`. -/
theorem codeWeight_eq_card_sub_ncard_id [Fintype ι] (h : ι → Γ) :
    codeWeight h = Fintype.card ι - {i : ι | h i = 1}.ncard := by
  rw [codeWeight_eq_ncard_ne_one]
  have hcomp : {i : ι | h i ≠ 1} = {i : ι | h i = 1}ᶜ := by
    ext i
    simp
  rw [hcomp, Set.ncard_compl, Nat.card_eq_fintype_card]

/-- The identity word has weight `0`. -/
@[simp]
theorem codeWeight_one [Fintype ι] : codeWeight (1 : ι → Γ) = 0 := by
  classical
  rw [codeWeight_eq_hammingDist, hammingDist_self]

/-- A word has weight `0` if and only if it is the identity word `1`. -/
@[simp]
theorem codeWeight_eq_zero_iff [Fintype ι] (h : ι → Γ) :
    codeWeight h = 0 ↔ h = 1 := by
  classical
  rw [codeWeight_eq_hammingDist, hammingDist_eq_zero]

/-- The weight of any word is at most the word length `Fintype.card ι`. -/
theorem codeWeight_le_card [Fintype ι] (h : ι → Γ) :
    codeWeight h ≤ Fintype.card ι := by
  classical
  rw [codeWeight_eq_hammingDist]
  exact hammingDist_le_card_fintype

/-- The one-variable Hamming weight enumerator `W_H(z) = ∑_{h ∈ H} z ^ w(h)` of a finite group
code `H`. -/
noncomputable def codeWeightPoly [Fintype ι] [Finite Γ] (H : Subgroup (ι → Γ)) : Polynomial ℤ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  exact ∑ h : H, Polynomial.X ^ codeWeight (h : ι → Γ)

/-- Definitional unfolding of `codeWeightPoly`. -/
theorem codeWeightPoly_def [Fintype ι] [Finite Γ] (H : Subgroup (ι → Γ)) :
    codeWeightPoly H = by
      classical
      let _ : Fintype H := Fintype.ofFinite H
      exact ∑ h : H, Polynomial.X ^ codeWeight (h : ι → Γ) :=
  rfl

/-- Evaluating `codeWeightPoly H` in any commutative ring `R` via `Polynomial.aeval z`. -/
@[simp]
theorem codeWeightPoly_aeval [Fintype ι] [Finite Γ] {R : Type*} [CommRing R]
    (H : Subgroup (ι → Γ)) [Fintype H] (z : R) :
    Polynomial.aeval z (codeWeightPoly H) = ∑ h : H, z ^ codeWeight (h : ι → Γ) := by
  classical
  rw [codeWeightPoly_def]
  simp only [map_sum, map_pow, Polynomial.aeval_X]
  convert rfl

/-- Evaluating `codeWeightPoly H` at `1` gives `|H|`. -/
@[simp]
theorem codeWeightPoly_aeval_one [Fintype ι] [Finite Γ] {R : Type*} [CommRing R]
    (H : Subgroup (ι → Γ)) :
    Polynomial.aeval (1 : R) (codeWeightPoly H) = (Nat.card H : R) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [codeWeightPoly_aeval]
  simp [Nat.card_eq_fintype_card]

/-- Evaluating `codeWeightPoly H` at `0` gives `1` (the identity word has weight `0`). -/
@[simp]
theorem codeWeightPoly_aeval_zero [Fintype ι] [Finite Γ] {R : Type*} [CommRing R]
    (H : Subgroup (ι → Γ)) :
    Polynomial.aeval (0 : R) (codeWeightPoly H) = 1 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [codeWeightPoly_aeval, Finset.sum_eq_single (1 : H)]
  · simp
  · intro h _ hne
    have hpos : codeWeight (h : ι → Γ) ≠ 0 := by
      rw [ne_eq, codeWeight_eq_zero_iff]
      exact fun h1 ↦ hne (Subtype.ext h1)
    exact zero_pow hpos
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ 1))

/-- The `w`-th coefficient of `codeWeightPoly H` counts the codewords of weight `w`. -/
theorem coeff_codeWeightPoly [Fintype ι] [Finite Γ] (H : Subgroup (ι → Γ)) (w : ℕ) :
    (codeWeightPoly H).coeff w = Nat.card {h : H // codeWeight (h : ι → Γ) = w} := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [codeWeightPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext h
  simp [eq_comm]

/-- The degree of `codeWeightPoly H` is at most the code length `Fintype.card ι`. -/
theorem natDegree_codeWeightPoly_le [Fintype ι] [Finite Γ] (H : Subgroup (ι → Γ)) :
    (codeWeightPoly H).natDegree ≤ Fintype.card ι := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [codeWeightPoly_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun h _ ↦ by
    simpa [Polynomial.natDegree_X_pow] using codeWeight_le_card (h : ι → Γ)

end BasicCode

/-! ### Embedding Linear Codes as Group Codes -/

section LinearCodeEmbedding

/-- Viewing a linear code `C ≤ (ι → F)` over a field `F` as a group code inside
`ι → Multiplicative F`. -/
def linearCodeToGroupCode {F ι : Type*} [Field F] (C : LinearCode F ι) :
    Subgroup (ι → Multiplicative F) where
  carrier := {f | (fun i ↦ Multiplicative.toAdd (f i)) ∈ C}
  mul_mem' ha hb := C.add_mem ha hb
  one_mem' := C.zero_mem
  inv_mem' ha := C.neg_mem ha

/-- Membership characterization for `linearCodeToGroupCode`. -/
@[simp]
theorem mem_linearCodeToGroupCode_iff {F ι : Type*} [Field F] (C : LinearCode F ι)
    (f : ι → Multiplicative F) :
    f ∈ linearCodeToGroupCode C ↔ (fun i ↦ Multiplicative.toAdd (f i)) ∈ C :=
  Iff.rfl

/-- Canonical equivalence between a linear code `C` and `linearCodeToGroupCode C`. -/
def linearCodeEquivGroupCode {F ι : Type*} [Field F] (C : LinearCode F ι) :
    C ≃ linearCodeToGroupCode C where
  toFun x := ⟨fun i ↦ Multiplicative.ofAdd (x.1 i), x.2⟩
  invFun f := ⟨fun i ↦ Multiplicative.toAdd (f.1 i), f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem linearCodeEquivGroupCode_apply {F ι : Type*} [Field F] (C : LinearCode F ι)
    (x : C) (i : ι) :
    (linearCodeEquivGroupCode C x).1 i = Multiplicative.ofAdd (x.1 i) :=
  rfl

/-- Embedding a linear code into `ι → Multiplicative F` preserves cardinality. -/
theorem natCard_linearCodeToGroupCode {F ι : Type*} [Field F] (C : LinearCode F ι) :
    Nat.card (linearCodeToGroupCode C) = Nat.card C :=
  (Nat.card_congr (linearCodeEquivGroupCode C)).symm

/-- For a linear code `C` over a finite field `F` of finite length, `codeRate` equals `dim_F C`. -/
theorem codeRate_linearCodeToGroupCode {F ι : Type*} [Field F] [Finite F] [Finite ι]
    (C : LinearCode F ι) :
    codeRate (linearCodeToGroupCode C) = (Module.finrank F C : ℝ) := by
  rw [codeRate_def, natCard_linearCodeToGroupCode, Nat.card_congr Multiplicative.toAdd,
    Module.natCard_eq_pow_finrank (K := F) (V := C)]
  have hF : (1 : ℝ) < (Nat.card F : ℝ) := by
    exact_mod_cast Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow (by positivity) hF.ne']

/-- The group Hamming weight of `fun i ↦ Multiplicative.ofAdd (x i)` equals `hammingNorm x`. -/
theorem codeWeight_multiplicative_ofAdd {F ι : Type*} [Fintype ι] [AddGroup F] [DecidableEq F]
    (x : ι → F) :
    codeWeight (fun i ↦ Multiplicative.ofAdd (x i)) = hammingNorm x := by
  classical
  rw [codeWeight_eq_hammingDist]
  simp only [hammingDist, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i ↦ by simp)

/-- The group weight enumerator of `linearCodeToGroupCode C` equals the TauCeti weight polynomial
`(C : Set (ι → F)).weightPolynomial`. -/
theorem codeWeightPoly_linearCodeToGroupCode {F ι : Type*} [Field F] [Finite F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) :
    codeWeightPoly (linearCodeToGroupCode C) = (C : Set (ι → F)).weightPolynomial := by
  classical
  ext w
  rw [coeff_codeWeightPoly, Set.coeff_weightPolynomial, Set.weightDistribution_def]
  congr 1
  let e : {h : linearCodeToGroupCode C // codeWeight (h : ι → Multiplicative F) = w} ≃
      {x : ι → F // x ∈ (C : Set (ι → F)) ∧ hammingNorm x = w} :=
    { toFun := fun ⟨h, hw⟩ ↦
        ⟨fun i ↦ Multiplicative.toAdd (h.1 i), h.2, by
          rwa [← codeWeight_multiplicative_ofAdd]⟩
      invFun := fun ⟨x, hx, hw⟩ ↦
        ⟨⟨fun i ↦ Multiplicative.ofAdd (x i), hx⟩, by
          rwa [codeWeight_multiplicative_ofAdd]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact Nat.card_congr e

end LinearCodeEmbedding

/-! ### Complete Weight Enumerator -/

section CompleteWeightEnumerator

variable {ι Γ : Type*} [Group Γ]

/-- Number of codewords in `H` whose `m`-th coordinate lies in conjugacy class `c (t m)` for all
`m : ι`. -/
noncomputable def cweCount {k : ℕ} (H : Subgroup (ι → Γ)) (c : Fin k ≃ ConjClasses Γ)
    (t : ι → Fin k) : ℕ :=
  Nat.card {h : H // ∀ m : ι, ConjClasses.mk (h.1 m) = c (t m)}

/-- Definitional unfolding of `cweCount`. -/
theorem cweCount_def {k : ℕ} (H : Subgroup (ι → Γ)) (c : Fin k ≃ ConjClasses Γ)
    (t : ι → Fin k) :
    cweCount H c t = Nat.card {h : H // ∀ m : ι, ConjClasses.mk (h.1 m) = c (t m)} :=
  rfl

/-- The complete weight enumerator `cwe_H` of a finite group code `H` relative to an ordering
`c : Fin k ≃ ConjClasses Γ` of the conjugacy classes of `Γ`. -/
noncomputable def codeCWE {k : ℕ} [Fintype ι] (H : Subgroup (ι → Γ))
    (c : Fin k ≃ ConjClasses Γ) : MvPolynomial (Fin k) ℤ := by
  classical
  exact ∑ t : ι → Fin k, MvPolynomial.C (cweCount H c t : ℤ) * ∏ m : ι, MvPolynomial.X (t m)

/-- Definitional unfolding of `codeCWE`. -/
theorem codeCWE_def {k : ℕ} [Fintype ι] [DecidableEq ι] (H : Subgroup (ι → Γ))
    (c : Fin k ≃ ConjClasses Γ) :
    codeCWE H c =
      ∑ t : ι → Fin k, MvPolynomial.C (cweCount H c t : ℤ) * ∏ m : ι, MvPolynomial.X (t m) := by
  classical
  rw [codeCWE]
  convert rfl

/-- `codeCWE H c` rewritten as a direct sum over codewords `h ∈ H`. -/
theorem codeCWE_eq_sum {k : ℕ} [Fintype ι] (H : Subgroup (ι → Γ))
    (c : Fin k ≃ ConjClasses Γ) [Fintype H] :
    codeCWE H c =
      ∑ h : H, ∏ m : ι, MvPolynomial.X (c.symm (ConjClasses.mk (h.1 m))) := by
  classical
  rw [codeCWE_def]
  let g : H → ι → Fin k := fun h m ↦ c.symm (ConjClasses.mk (h.1 m))
  have hfib : ∀ t : ι → Fin k,
      ({h ∈ (Finset.univ : Finset H) | g h = t}).card = cweCount H c t := by
    intro t
    rw [cweCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, funext_iff]
    exact forall_congr' fun m ↦ c.symm_apply_eq
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_congr rfl fun h hh ↦ Finset.prod_congr rfl fun m _ ↦
        congrArg MvPolynomial.X (congrFun (Finset.mem_filter.mp hh).2 m),
    Finset.sum_const, nsmul_eq_mul, hfib t,
    ← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin k) ℤ)]

/-- Evaluating `codeCWE H c` in any commutative ring `R` sums `∏ m, v (c.symm (mk (h m)))` over
all codewords `h ∈ H`. -/
theorem aeval_codeCWE {k : ℕ} [Fintype ι] (H : Subgroup (ι → Γ))
    (c : Fin k ≃ ConjClasses Γ) [Fintype H] {R : Type*} [CommRing R] (v : Fin k → R) :
    MvPolynomial.aeval v (codeCWE H c) =
      ∑ h : H, ∏ m : ι, v (c.symm (ConjClasses.mk (h.1 m))) := by
  rw [codeCWE_eq_sum]
  simp

/-- Evaluating `codeCWE H c` at the all-ones vector gives `|H|`. -/
@[simp]
theorem aeval_one_codeCWE {k : ℕ} [Fintype ι] [Finite Γ] (H : Subgroup (ι → Γ))
    (c : Fin k ≃ ConjClasses Γ) {R : Type*} [CommRing R] :
    MvPolynomial.aeval (1 : Fin k → R) (codeCWE H c) = (Nat.card H : R) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [aeval_codeCWE]
  simp [Nat.card_eq_fintype_card]

end CompleteWeightEnumerator

/-! ### Coordinate Projections, Kernels, and Polymatroids -/

section Polymatroid

variable {ι Γ : Type*}

/-- Coordinate restriction homomorphism `(ι → Γ) →* (↥S → Γ)` onto a subset `S : Set ι`. -/
def projHom (Γ : Type*) [Group Γ] (S : Set ι) : (ι → Γ) →* (↥S → Γ) where
  toFun g i := g i.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluating `projHom Γ S g` at `i : S`. -/
@[simp]
theorem projHom_apply [Group Γ] (S : Set ι) (g : ι → Γ) (i : S) :
    projHom Γ S g i = g i.1 :=
  rfl

/-- Projection `π_S(H)` of a group code `H ≤ (ι → Γ)` onto the coordinates in `S`. -/
def projSubgroup [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) : Subgroup (↥S → Γ) :=
  H.map (projHom Γ S)

/-- Definitional unfolding of `projSubgroup`. -/
theorem projSubgroup_def [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) :
    projSubgroup H S = H.map (projHom Γ S) :=
  rfl

/-- Membership characterization for `projSubgroup H S`. -/
@[simp]
theorem mem_projSubgroup_iff [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) (y : ↥S → Γ) :
    y ∈ projSubgroup H S ↔ ∃ h ∈ H, ∀ i : S, h i.1 = y i := by
  simp [projSubgroup_def, Subgroup.mem_map, funext_iff]

/-- Restriction homomorphism from `H` onto `projSubgroup H S`. -/
def projResHom [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) : H →* projSubgroup H S :=
  ((projHom Γ S).comp H.subtype).codRestrict (projSubgroup H S) fun h ↦
    Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩

/-- `projResHom H S` is surjective onto `projSubgroup H S`. -/
theorem projResHom_surjective [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) :
    Function.Surjective (projResHom H S) := by
  rintro ⟨y, hy⟩
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hy
  exact ⟨⟨h, hh⟩, rfl⟩

@[simp]
theorem projResHom_apply [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) (h : H) (i : S) :
    (projResHom H S h).1 i = h.1 i.1 :=
  rfl

/-- Kernel `K_S` of the coordinate projection `H →* projSubgroup H S`. -/
def projKernel [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) : Subgroup H :=
  (projResHom H S).ker

/-- Definitional unfolding of `projKernel`. -/
theorem projKernel_def [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) :
    projKernel H S = (projResHom H S).ker :=
  rfl

/-- Every projection kernel `projKernel H S` is normal in `H`. -/
instance projKernel_normal [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) :
    (projKernel H S).Normal :=
  (projResHom H S).normal_ker

/-- A codeword `h : H` lies in `projKernel H S` iff `h.1 i = 1` for all `i ∈ S`. -/
@[simp]
theorem mem_projKernel_iff [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) (h : H) :
    h ∈ projKernel H S ↔ ∀ i ∈ S, h.1 i = 1 := by
  simp only [projKernel_def, MonoidHom.mem_ker, Subtype.ext_iff, funext_iff,
    projResHom_apply, OneMemClass.coe_one, Pi.one_apply, Subtype.forall]

/-- Product-of-cardinalities identity `|π_S(H)| * |K_S| = |H|`. -/
theorem natCard_projSubgroup_mul_natCard_projKernel [Group Γ] (H : Subgroup (ι → Γ)) (S : Set ι) :
    Nat.card (projSubgroup H S) * Nat.card (projKernel H S) = Nat.card H := by
  rw [Nat.mul_comm, projKernel_def]
  exact Subgroup.card_ker_mul_card_of_surjective (projResHom_surjective H S)

/-- `|π_∅(H)| = 1`. -/
theorem natCard_projSubgroup_empty [Group Γ] (H : Subgroup (ι → Γ)) :
    Nat.card (projSubgroup H (∅ : Set ι)) = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨1, fun _ ↦ Subtype.ext (funext fun i ↦ i.2.elim)⟩

/-- `|π_{univ}(H)| = |H|`. -/
theorem natCard_projSubgroup_univ [Group Γ] (H : Subgroup (ι → Γ)) :
    Nat.card (projSubgroup H (Set.univ : Set ι)) = Nat.card H := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun y ↦ ⟨fun i ↦ y.1 ⟨i, Set.mem_univ i⟩, by
        obtain ⟨h, hh, hy⟩ := (mem_projSubgroup_iff H Set.univ y.1).mp y.2
        have heq : (fun i ↦ y.1 ⟨i, Set.mem_univ i⟩) = h := funext fun i ↦ (hy ⟨i, trivial⟩).symm
        simpa only [heq] using hh⟩
      invFun := fun h ↦ ⟨fun i ↦ h.1 i.1, (mem_projSubgroup_iff H Set.univ _).mpr ⟨h.1, h.2,
        fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl) }

/-- Monotonicity of projected subgroup cardinality: `S ⊆ T → |π_S(H)| ≤ |π_T(H)|`. -/
theorem natCard_projSubgroup_mono [Finite ι] [Finite Γ] [Group Γ] (H : Subgroup (ι → Γ))
    {S T : Set ι} (hST : S ⊆ T) :
    Nat.card (projSubgroup H S) ≤ Nat.card (projSubgroup H T) := by
  let f : projSubgroup H T →* projSubgroup H S :=
    { toFun := fun y ↦ ⟨fun i ↦ y.1 ⟨i.1, hST i.2⟩, by
        obtain ⟨h, hh, hy⟩ := (mem_projSubgroup_iff H T y.1).mp y.2
        exact (mem_projSubgroup_iff H S _).mpr ⟨h, hh, fun i ↦ hy ⟨i.1, hST i.2⟩⟩⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨h, hh, hyh⟩ := (mem_projSubgroup_iff H S y).mp hy
    refine ⟨⟨fun i ↦ h i.1, (mem_projSubgroup_iff H T _).mpr ⟨h, hh, fun _ ↦ rfl⟩⟩, ?_⟩
    exact Subtype.ext (funext fun i ↦ hyh i)
  exact Nat.card_le_card_of_surjective f hsurj

private lemma natCard_mul_eq_natCard_sup_mul_inf {G : Type*} [Group G]
    (K₁ K₂ : Subgroup G) [K₂.Normal] :
    Nat.card K₁ * Nat.card K₂ = Nat.card ↥(K₁ ⊔ K₂) * Nat.card ↥(K₁ ⊓ K₂) := by
  have hsup : Nat.card K₂ * K₂.relIndex (K₁ ⊔ K₂) = Nat.card ↥(K₁ ⊔ K₂) := by
    have he := Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : K₂ ≤ K₁ ⊔ K₂)).toEquiv
    have hci := (K₂.subgroupOf (K₁ ⊔ K₂)).card_mul_index
    rw [he] at hci
    exact hci
  have hinf : Nat.card ↥(K₁ ⊓ K₂) * K₂.relIndex K₁ = Nat.card K₁ := by
    let e : ↥(K₁ ⊓ K₂) ≃ ↥(K₂.subgroupOf K₁) :=
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hci := (K₂.subgroupOf K₁).card_mul_index
    rw [← Nat.card_congr e] at hci
    exact hci
  have hrel : K₂.relIndex (K₁ ⊔ K₂) = K₂.relIndex K₁ := Subgroup.relIndex_sup_right K₁ K₂
  calc
    Nat.card K₁ * Nat.card K₂
      = (Nat.card ↥(K₁ ⊓ K₂) * K₂.relIndex K₁) * Nat.card K₂ := by rw [hinf]
    _ = (Nat.card K₂ * K₂.relIndex (K₁ ⊔ K₂)) * Nat.card ↥(K₁ ⊓ K₂) := by rw [hrel]; ring
    _ = Nat.card ↥(K₁ ⊔ K₂) * Nat.card ↥(K₁ ⊓ K₂) := by rw [hsup]

/-- Submodularity of projected subgroup cardinalities:
`|π_{S ∪ T}(H)| * |π_{S ∩ T}(H)| ≤ |π_S(H)| * |π_T(H)|`. -/
theorem natCard_projSubgroup_union_mul_inter_le [Finite ι] [Finite Γ] [Group Γ]
    (H : Subgroup (ι → Γ)) (S T : Set ι) :
    Nat.card (projSubgroup H (S ∪ T)) * Nat.card (projSubgroup H (S ∩ T)) ≤
      Nat.card (projSubgroup H S) * Nat.card (projSubgroup H T) := by
  have hinf : projKernel H S ⊓ projKernel H T = projKernel H (S ∪ T) := by
    ext h
    simp only [Subgroup.mem_inf, mem_projKernel_iff, Set.mem_union]
    exact ⟨fun ⟨hS, hT⟩ i hi ↦ hi.elim (hS i) (hT i),
      fun hU ↦ ⟨fun i hi ↦ hU i (Or.inl hi), fun i hi ↦ hU i (Or.inr hi)⟩⟩
  have hsup : projKernel H S ⊔ projKernel H T ≤ projKernel H (S ∩ T) := by
    refine sup_le (fun h hh ↦ (mem_projKernel_iff _ _ _).mpr fun i hi ↦
        (mem_projKernel_iff _ _ _).mp hh i hi.1)
      (fun h hh ↦ (mem_projKernel_iff _ _ _).mpr fun i hi ↦
        (mem_projKernel_iff _ _ _).mp hh i hi.2)
  have hker_prod : Nat.card (projKernel H S) * Nat.card (projKernel H T) =
      Nat.card ↥(projKernel H S ⊔ projKernel H T) *
        Nat.card ↥(projKernel H S ⊓ projKernel H T) :=
    natCard_mul_eq_natCard_sup_mul_inf (projKernel H S) (projKernel H T)
  have hsup_le : Nat.card ↥(projKernel H S ⊔ projKernel H T) ≤ Nat.card (projKernel H (S ∩ T)) :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, hsup x.2⟩) fun _ _ h ↦
      Subtype.ext (congrArg (fun z : ↥(projKernel H (S ∩ T)) ↦ z.1) h)
  have hker_le : Nat.card (projKernel H S) * Nat.card (projKernel H T) ≤
      Nat.card (projKernel H (S ∩ T)) * Nat.card (projKernel H (S ∪ T)) := by
    rw [hker_prod, hinf]
    exact Nat.mul_le_mul_right _ hsup_le
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hclear :
      Nat.card (projSubgroup H (S ∪ T)) * Nat.card (projSubgroup H (S ∩ T)) *
          (Nat.card H * Nat.card H) ≤
        Nat.card (projSubgroup H S) * Nat.card (projSubgroup H T) *
          (Nat.card H * Nat.card H) := by
    have h1 := natCard_projSubgroup_mul_natCard_projKernel H S
    have h2 := natCard_projSubgroup_mul_natCard_projKernel H T
    have h3 := natCard_projSubgroup_mul_natCard_projKernel H (S ∪ T)
    have h4 := natCard_projSubgroup_mul_natCard_projKernel H (S ∩ T)
    calc
      Nat.card (projSubgroup H (S ∪ T)) * Nat.card (projSubgroup H (S ∩ T)) *
          (Nat.card H * Nat.card H)
        = Nat.card (projSubgroup H (S ∪ T)) * Nat.card (projSubgroup H (S ∩ T)) *
            ((Nat.card (projSubgroup H S) * Nat.card (projKernel H S)) *
              (Nat.card (projSubgroup H T) * Nat.card (projKernel H T))) := by rw [h1, h2]
      _ = (Nat.card (projSubgroup H (S ∪ T)) * Nat.card (projSubgroup H (S ∩ T)) *
            Nat.card (projSubgroup H S) * Nat.card (projSubgroup H T)) *
            (Nat.card (projKernel H S) * Nat.card (projKernel H T)) := by ring
      _ ≤ (Nat.card (projSubgroup H (S ∪ T)) * Nat.card (projSubgroup H (S ∩ T)) *
            Nat.card (projSubgroup H S) * Nat.card (projSubgroup H T)) *
            (Nat.card (projKernel H (S ∩ T)) * Nat.card (projKernel H (S ∪ T))) :=
          Nat.mul_le_mul_left _ hker_le
      _ = Nat.card (projSubgroup H S) * Nat.card (projSubgroup H T) *
            ((Nat.card (projSubgroup H (S ∪ T)) * Nat.card (projKernel H (S ∪ T))) *
              (Nat.card (projSubgroup H (S ∩ T)) * Nat.card (projKernel H (S ∩ T)))) := by ring
      _ = Nat.card (projSubgroup H S) * Nat.card (projSubgroup H T) *
            (Nat.card H * Nat.card H) := by rw [h3, h4]
  exact Nat.le_of_mul_le_mul_right hclear (Nat.mul_pos hHpos hHpos)

/-- Polymatroid rank function `r_H(S) = log_{|Γ|} |π_S(H)|` associated to a group code `H`. -/
noncomputable def codePolymatroidRank [Group Γ] (H : Subgroup (ι → Γ)) (S : Finset ι) : ℝ :=
  Real.logb (Nat.card Γ) (Nat.card (projSubgroup H (S : Set ι)))

/-- Definitional unfolding of `codePolymatroidRank`. -/
theorem codePolymatroidRank_def [Group Γ] (H : Subgroup (ι → Γ)) (S : Finset ι) :
    codePolymatroidRank H S = Real.logb (Nat.card Γ) (Nat.card (projSubgroup H (S : Set ι))) :=
  rfl

/-- `codePolymatroidRank H ∅ = 0`. -/
@[simp]
theorem codePolymatroidRank_empty [Group Γ] (H : Subgroup (ι → Γ)) :
    codePolymatroidRank H ∅ = 0 := by
  simp [codePolymatroidRank_def]

/-- `codePolymatroidRank H Finset.univ = codeRate H`. -/
@[simp]
theorem codePolymatroidRank_univ [Fintype ι] [Group Γ] (H : Subgroup (ι → Γ)) :
    codePolymatroidRank H Finset.univ = codeRate H := by
  rw [codePolymatroidRank_def, Finset.coe_univ, natCard_projSubgroup_univ, codeRate_def]

/-- Raising `|Γ|` to `codePolymatroidRank H S` recovers `|π_S(H)|`. -/
theorem rpow_codePolymatroidRank [Finite ι] [Finite Γ] [Nontrivial Γ] [Group Γ]
    (H : Subgroup (ι → Γ)) (S : Finset ι) :
    (Nat.card Γ : ℝ) ^ codePolymatroidRank H S = (Nat.card (projSubgroup H (S : Set ι)) : ℝ) := by
  rw [codePolymatroidRank_def]
  have hq : (1 : ℝ) < (Nat.card Γ : ℝ) := by
    exact_mod_cast Finite.one_lt_card_iff_nontrivial.mpr ‹_›
  have hS : (0 : ℝ) < (Nat.card (projSubgroup H (S : Set ι)) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := projSubgroup H (S : Set ι))
  exact Real.rpow_logb (by positivity) hq.ne' hS

/-- `|Γ| ^ (r_H(E) - r_H(S)) = |K_S|` when `Γ` is nontrivial and finite and `ι` is finite. -/
theorem rpow_codePolymatroidRank_univ_sub [Fintype ι] [Finite Γ] [Nontrivial Γ] [Group Γ]
    (H : Subgroup (ι → Γ)) (S : Finset ι) :
    (Nat.card Γ : ℝ) ^ (codePolymatroidRank H Finset.univ - codePolymatroidRank H S) =
      (Nat.card (projKernel H (S : Set ι)) : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.card Γ : ℝ) := by exact_mod_cast Nat.card_pos (α := Γ)
  have hSpos : (Nat.card (projSubgroup H (S : Set ι)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := projSubgroup H (S : Set ι))).ne'
  rw [Real.rpow_sub hpos, rpow_codePolymatroidRank, rpow_codePolymatroidRank,
    Finset.coe_univ, natCard_projSubgroup_univ,
    ← natCard_projSubgroup_mul_natCard_projKernel H (S : Set ι), Nat.cast_mul,
    mul_div_cancel_left₀ _ hSpos]

/-- `|Γ| ^ (|S| - r_H(S)) = |Γ| ^ |S| / |π_S(H)|` when `Γ` is nontrivial and finite. -/
theorem rpow_card_sub_codePolymatroidRank [Finite ι] [Finite Γ] [Nontrivial Γ] [Group Γ]
    (H : Subgroup (ι → Γ)) (S : Finset ι) :
    (Nat.card Γ : ℝ) ^ ((S.card : ℝ) - codePolymatroidRank H S) =
      (Nat.card Γ : ℝ) ^ S.card / (Nat.card (projSubgroup H (S : Set ι)) : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.card Γ : ℝ) := by exact_mod_cast Nat.card_pos (α := Γ)
  rw [Real.rpow_sub hpos, Real.rpow_natCast, rpow_codePolymatroidRank]

private lemma natCard_projSubgroup_congr [Group Γ] (H : Subgroup (ι → Γ)) {S T : Set ι}
    (h : S = T) :
    Nat.card (projSubgroup H S) = Nat.card (projSubgroup H T) := by
  subst h
  rfl

/-- `codePolymatroidRank H` is a polymatroid rank function for every finite group code `H` over a
nontrivial finite group `Γ`. -/
theorem isPolymatroidRank_codePolymatroidRank [Finite ι] [DecidableEq ι] [Finite Γ] [Nontrivial Γ]
    [Group Γ] (H : Subgroup (ι → Γ)) :
    InformationTheory.IsPolymatroidRank (codePolymatroidRank H) := by
  have hq : (1 : ℝ) < (Nat.card Γ : ℝ) := by
    exact_mod_cast Finite.one_lt_card_iff_nontrivial.mpr ‹_›
  refine ⟨codePolymatroidRank_empty H, fun S T hST ↦ ?_, fun S T ↦ ?_⟩
  · simp only [codePolymatroidRank_def]
    refine Real.logb_le_logb_of_le hq ?_ ?_
    · exact_mod_cast Nat.card_pos (α := projSubgroup H (S : Set ι))
    · exact_mod_cast natCard_projSubgroup_mono H hST
  · have hsub_nat :
        Nat.card (projSubgroup H ((S ∪ T : Finset ι) : Set ι)) *
          Nat.card (projSubgroup H ((S ∩ T : Finset ι) : Set ι)) ≤
          Nat.card (projSubgroup H (S : Set ι)) * Nat.card (projSubgroup H (T : Set ι)) := by
      rw [natCard_projSubgroup_congr H (Finset.coe_union S T),
        natCard_projSubgroup_congr H (Finset.coe_inter S T)]
      exact natCard_projSubgroup_union_mul_inter_le H (S : Set ι) (T : Set ι)
    have hsub : (Nat.card (projSubgroup H ((S ∪ T : Finset ι) : Set ι)) : ℝ) *
        (Nat.card (projSubgroup H ((S ∩ T : Finset ι) : Set ι)) : ℝ) ≤
        (Nat.card (projSubgroup H (S : Set ι)) : ℝ) *
          (Nat.card (projSubgroup H (T : Set ι)) : ℝ) := by
      exact_mod_cast hsub_nat
    have hp1 : (0 : ℝ) < (Nat.card (projSubgroup H ((S ∪ T : Finset ι) : Set ι)) : ℝ) := by
      exact_mod_cast Nat.card_pos (α := projSubgroup H ((S ∪ T : Finset ι) : Set ι))
    have hp2 : (0 : ℝ) < (Nat.card (projSubgroup H ((S ∩ T : Finset ι) : Set ι)) : ℝ) := by
      exact_mod_cast Nat.card_pos (α := projSubgroup H ((S ∩ T : Finset ι) : Set ι))
    have hp3 : (0 : ℝ) < (Nat.card (projSubgroup H (S : Set ι)) : ℝ) := by
      exact_mod_cast Nat.card_pos (α := projSubgroup H (S : Set ι))
    have hp4 : (0 : ℝ) < (Nat.card (projSubgroup H (T : Set ι)) : ℝ) := by
      exact_mod_cast Nat.card_pos (α := projSubgroup H (T : Set ι))
    simp only [codePolymatroidRank_def]
    rw [← Real.logb_mul hp1.ne' hp2.ne', ← Real.logb_mul hp3.ne' hp4.ne']
    exact Real.logb_le_logb_of_le hq (mul_pos hp1 hp2) hsub

/-- The Tutte function `T_{P(H)}(x, y) = ∑_{S ⊆ E} (x - 1)^{r(E) - r(S)} (y - 1)^{|S| - r(S)}`
of the polymatroid associated to `H`. -/
noncomputable def polymatroidTutte [Fintype ι] [Group Γ] (H : Subgroup (ι → Γ)) (x y : ℝ) : ℝ :=
  ∑ S : Finset ι,
    (x - 1) ^ (codePolymatroidRank H Finset.univ - codePolymatroidRank H S) *
      (y - 1) ^ ((S.card : ℝ) - codePolymatroidRank H S)

/-- Definitional unfolding of `polymatroidTutte`. -/
theorem polymatroidTutte_def [Fintype ι] [Group Γ] (H : Subgroup (ι → Γ)) (x y : ℝ) :
    polymatroidTutte H x y =
      ∑ S : Finset ι,
        (x - 1) ^ (codePolymatroidRank H Finset.univ - codePolymatroidRank H S) *
          (y - 1) ^ ((S.card : ℝ) - codePolymatroidRank H S) :=
  rfl

end Polymatroid

end Papers.arxiv_2402_17597
