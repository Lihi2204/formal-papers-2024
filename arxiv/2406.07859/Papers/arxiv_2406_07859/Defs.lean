module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Computability.QueryComplexity.Relations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for Monotone Boolean Complexity Measures

This module defines the Boolean function complexity measures, monotone analogues, polynomial
sparsity, block composition, and iterated composition used in Byramji, Jha, Kayal, and Mittal
(*Relations between monotone complexity measures based on decision tree complexity*,
`arXiv:2406.07859`, Section 2), built on the canonical `Cslib` and `CslibFrontier` carriers.

## Main definitions

* `fractionalBlockSensitivityAt`, `fractionalBlockSensitivity`, `fractionalBlockSensitivityFor`:
  fractional block sensitivity `fbs(f, x)`, `fbs(f)`, and one-sided `fbs^z(f)` (Definition 3).
* `fractionalCertificateAt`: fractional certificate complexity `FC(f, x)` (Section 2).
* `restrictOnSupport`: the support restriction `f_x : {0, 1}^{n - |x|} → {0, 1}` fixing all
  `1`-coordinates of `x` to `1` (Section 2).
* `monotoneSensitivityAt`, `monotoneSensitivity`, `monotoneSensitivityFor`:
  `ms(f, x) := s(f_x, 0^{n - |x|})`, `ms(f)`, and `ms^z(f)` (Definition 5).
* `monotoneBlockSensitivityAt`, `monotoneBlockSensitivity`, `monotoneBlockSensitivityFor`:
  `mbs(f, x) := bs(f_x, 0^{n - |x|})`, `mbs(f)`, and `mbs^z(f)` (Definition 6).
* `fractionalMonotoneBlockSensitivityAt`, `fractionalMonotoneBlockSensitivity`,
  `fractionalMonotoneBlockSensitivityFor`:
  `fmbs(f, x) := fbs(f_x, 0^{n - |x|})`, `fmbs(f)`, and `fmbs^z(f)` (Definition 7).
* `monotoneCertificateAt`, `monotoneCertificate`, `monotoneCertificateFor`:
  hitting set / monotone certificate complexity `MCC(f, x) := C(f_x, 0^{n - |x|})`, `MCC(f)`,
  and `MCC^z(f)` (Definition 8).
* `monomialCoeff`, `sparsity`, `fourierSparsity`: multilinear polynomial coefficients `α_S`,
  sparsity `spar(f) := |{S ≠ ∅ : α_S ≠ 0}|`, and Fourier sparsity.
* `blockCompose`, `iterComp`: block composition `f ∘ g` and `l`-fold iterated composition `f^l`.

## Main results

* Attainment of optimal weights for `fractionalBlockSensitivityAt` and `fractionalCertificateAt`.
* Weak LP duality `fbs(f, x) ≤ FC(f, x)` and the chain `bs ≤ fbs ≤ FC ≤ C`.
* Direct `Fin n` characterizations of `ms`, `mbs`, `fmbs`, and `MCC` on zero-bit coordinates.
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Support, zero coordinates, and support restriction -/

/-- The set of coordinates where `x` takes the value `false` (`0`). -/
def zeroCoords {n : ℕ} (x : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = false

/-- The support of `x`: the set of coordinates where `x` takes the value `true` (`1`). -/
def suppCoords {n : ℕ} (x : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = true

@[simp]
theorem mem_zeroCoords {n : ℕ} {x : BitString n} {i : Fin n} :
    i ∈ zeroCoords x ↔ x i = false := by
  simp [zeroCoords]

@[simp]
theorem mem_suppCoords {n : ℕ} {x : BitString n} {i : Fin n} :
    i ∈ suppCoords x ↔ x i = true := by
  simp [suppCoords]

/-- The number of `0`-coordinates of `x` is `n - |x|`. -/
theorem card_zeroCoords {n : ℕ} (x : BitString n) : (zeroCoords x).card = n - weight x := by
  simpa [zeroCoords] using card_filter_eq_false_eq_card_sub_weight x

/-- The cardinality of `suppCoords x` is the Hamming weight `weight x`. -/
theorem card_suppCoords {n : ℕ} (x : BitString n) : (suppCoords x).card = weight x := by
  have h1 := card_zeroCoords x
  have h2 : (suppCoords x).card + (zeroCoords x).card = n := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_fin n
      ext i
      cases hx : x i <;> simp [hx]
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [mem_suppCoords, mem_zeroCoords] at hi1 hi2
      rw [hi1] at hi2
      exact Bool.false_ne_true hi2.symm
  have hw := weight_le_length x
  omega

/-- Reindexing a Boolean function along an equivalence `e : Fin m ≃ Fin n`. -/
def reindexFun {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n) : BooleanFunction m :=
  fun x ↦ f fun i ↦ x (e.symm i)

@[simp]
theorem reindexFun_apply {m n : ℕ} (e : Fin m ≃ Fin n) (f : BooleanFunction n) (x : BitString m) :
    reindexFun e f x = f fun i ↦ x (e.symm i) := by
  rfl

/-- Canonical order isomorphism from `Fin (n - weight x)` to the `0`-coordinates of `x`. -/
def zeroOrderIso {n : ℕ} (x : BitString n) : Fin (n - weight x) ≃o zeroCoords x :=
  (zeroCoords x).orderIsoOfFin (card_zeroCoords x)

/-- Embedding `Fin (n - weight x) ↪ Fin n` enumerating the `0`-bits of `x`. -/
def zeroEmb {n : ℕ} (x : BitString n) : Fin (n - weight x) ↪ Fin n :=
  ⟨fun k ↦ (zeroOrderIso x k).1, fun a b h ↦ by
    apply (zeroOrderIso x).injective
    exact Subtype.ext h⟩

@[simp]
theorem zeroEmb_apply {n : ℕ} (x : BitString n) (k : Fin (n - weight x)) :
    zeroEmb x k = (zeroOrderIso x k).1 := by
  rfl

theorem zeroEmb_apply_false {n : ℕ} (x : BitString n) (k : Fin (n - weight x)) :
    x (zeroEmb x k) = false :=
  mem_zeroCoords.mp (zeroOrderIso x k).2

theorem exists_zeroEmb_eq {n : ℕ} {x : BitString n} {i : Fin n} (hi : x i = false) :
    ∃ k : Fin (n - weight x), zeroEmb x k = i := by
  refine ⟨(zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr hi⟩, ?_⟩
  simp

/-- Lift a bitstring on the `n - |x|` zero coordinates of `x` back to `BitString n` by fixing
the support of `x` to `true`. -/
def embedZero {n : ℕ} (x : BitString n) (u : BitString (n - weight x)) : BitString n :=
  fun i ↦ if h : x i = false then u ((zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr h⟩) else true

theorem embedZero_apply_of_false {n : ℕ} (x : BitString n) (u : BitString (n - weight x))
    {i : Fin n} (hi : x i = false) :
    embedZero x u i = u ((zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr hi⟩) := by
  simp [embedZero, hi]

theorem embedZero_apply_of_true {n : ℕ} (x : BitString n) (u : BitString (n - weight x))
    {i : Fin n} (hi : x i = true) : embedZero x u i = true := by
  simp [embedZero, hi]

/-- `embedZero x u` recovers `u k` on the `k`-th zero coordinate of `x`. -/
theorem embedZero_apply_zeroEmb {n : ℕ} (x : BitString n) (u : BitString (n - weight x))
    (k : Fin (n - weight x)) : embedZero x u (zeroEmb x k) = u k := by
  rw [embedZero_apply_of_false x u (zeroEmb_apply_false x k)]
  congr 1
  exact (zeroOrderIso x).symm_apply_apply k

theorem le_embedZero {n : ℕ} (x : BitString n) (u : BitString (n - weight x)) :
    x ≤ embedZero x u := by
  intro i
  cases hi : x i
  · exact Bool.false_le _
  · rw [embedZero_apply_of_true x u hi]

theorem embedZero_false {n : ℕ} (x : BitString n) :
    embedZero x (fun _ ↦ false) = x := by
  funext i
  cases hi : x i <;> simp [embedZero, hi]

theorem embedZero_flipBlock_false {n : ℕ} (x : BitString n) (B : Block (n - weight x)) :
    embedZero x (flipBlock B (fun _ ↦ false)) = flipBlock (B.map (zeroEmb x)) x := by
  funext i
  cases hi : x i
  · rw [embedZero_apply_of_false x _ hi]
    set k := (zeroOrderIso x).symm ⟨i, mem_zeroCoords.mpr hi⟩
    have hk : zeroEmb x k = i := by simp [k]
    by_cases hmem : k ∈ B
    · have hmem' : i ∈ B.map (zeroEmb x) := Finset.mem_map.mpr ⟨k, hmem, hk⟩
      rw [flipBlock_apply_of_mem hmem, flipBlock_apply_of_mem hmem', hi]
    · have hmem' : i ∉ B.map (zeroEmb x) := by
        rw [Finset.mem_map]
        rintro ⟨k', hk', heq⟩
        exact hmem (((zeroEmb x).injective (heq.trans hk.symm)) ▸ hk')
      rw [flipBlock_apply_of_notMem hmem, flipBlock_apply_of_notMem hmem', hi]
  · rw [embedZero_apply_of_true x _ hi]
    have hnot : i ∉ B.map (zeroEmb x) := by
      rw [Finset.mem_map]
      rintro ⟨k, -, rfl⟩
      exact Bool.false_ne_true ((zeroEmb_apply_false x k).symm.trans hi)
    rw [flipBlock_apply_of_notMem hnot, hi]

theorem embedZero_update_false {n : ℕ} (x : BitString n) (k : Fin (n - weight x)) :
    embedZero x (Function.update (fun _ ↦ false) k true) =
      Function.update x (zeroEmb x k) true := by
  have h1 : Function.update (fun _ ↦ false) k true = flipBlock {k} (fun _ ↦ false) := by
    rw [flipBlock_singleton]; rfl
  have h2 : Function.update x (zeroEmb x k) true = flipBlock {zeroEmb x k} x := by
    rw [flipBlock_singleton, zeroEmb_apply_false x k]; rfl
  rw [h1, h2, embedZero_flipBlock_false, Finset.map_singleton]

theorem exists_embedZero_eq_of_le {n : ℕ} {x y : BitString n} (hxy : x ≤ y) :
    ∃ u : BitString (n - weight x), embedZero x u = y := by
  refine ⟨fun k ↦ y (zeroEmb x k), ?_⟩
  funext i
  cases hi : x i
  · rw [embedZero_apply_of_false x _ hi]
    simp
  · rw [embedZero_apply_of_true x _ hi]
    cases hyi : y i
    · have h := hxy i
      rw [hi, hyi] at h
      exact absurd h (show ¬(true ≤ false) by decide)
    · rfl

/-- The restriction `f_x : {0, 1}^{n - |x|} → {0, 1}` obtained by setting all bits in
`supp(x)` to `1`. -/
def restrictOnSupport {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    BooleanFunction (n - weight x) :=
  fun u ↦ f (embedZero x u)

theorem restrictOnSupport_apply {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (u : BitString (n - weight x)) : restrictOnSupport f x u = f (embedZero x u) := by
  rfl

theorem restrictOnSupport_false {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    restrictOnSupport f x (fun _ ↦ false) = f x := by
  simp [restrictOnSupport, embedZero_false]

/-! ### Monotone predicates and multilinear polynomial sparsity -/

/-- A Boolean function is monotone (either monotonically increasing or monotonically decreasing). -/
@[expose] def IsMonotoneBool {n : ℕ} (f : BooleanFunction n) : Prop :=
  Monotone f ∨ Antitone f

/-- A Boolean function is non-monotone if it is neither monotonically increasing nor monotonically
decreasing. -/
@[expose] def IsNonMonotoneBool {n : ℕ} (f : BooleanFunction n) : Prop :=
  ¬Monotone f ∧ ¬Antitone f

theorem isNonMonotoneBool_iff_not_isMonotoneBool {n : ℕ} (f : BooleanFunction n) :
    IsNonMonotoneBool f ↔ ¬IsMonotoneBool f := by
  simp [IsNonMonotoneBool, IsMonotoneBool, not_or]

theorem isMonotoneBool_not {n : ℕ} {f : BooleanFunction n} :
    IsMonotoneBool (fun x ↦ !f x) ↔ IsMonotoneBool f := by
  have flip : ∀ {g : BooleanFunction n}, IsMonotoneBool g → IsMonotoneBool (fun x ↦ !g x) := by
    intro g hg
    rcases hg with h | h
    · exact Or.inr fun x y hxy ↦ by have := h hxy; cases hx : g x <;> cases hy : g y <;> simp_all
    · exact Or.inl fun x y hxy ↦ by have := h hxy; cases hx : g x <;> cases hy : g y <;> simp_all
  refine ⟨fun h ↦ ?_, flip⟩
  simpa [Bool.not_not] using flip h

/-- Semantic characterization of `IsSensitiveCoord`. -/
theorem isSensitiveCoord_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n} {i : Fin n} :
    IsSensitiveCoord f x i ↔ f (Function.update x i (!x i)) ≠ f x := by rfl

/-- Semantic characterization of `IsSensitiveBlock`. -/
theorem isSensitiveBlock_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n} {B : Block n} :
    IsSensitiveBlock f x B ↔ f (flipBlock B x) ≠ f x := by rfl

/-- Semantic characterization of `IsSensitiveFamily`. -/
theorem isSensitiveFamily_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {F : Finset (Block n)} :
    IsSensitiveFamily f x F ↔
      (∀ B ∈ F, IsSensitiveBlock f x B) ∧ (F : Set (Block n)).PairwiseDisjoint id := by rfl

/-- Semantic characterization of `IsCertificate`. -/
theorem isCertificate_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {S : Finset (Fin n)} :
    IsCertificate f x S ↔ ∀ y, (∀ i ∈ S, y i = x i) → f y = f x := by rfl

/-- `sensitivityAt f x` equals the cardinality of `sensitiveCoords f x`. -/
theorem sensitivityAt_eq_card_sensitiveCoords {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    sensitivityAt f x = (sensitiveCoords f x).card := by rfl

/-- `sensitiveCoords f x` is the filter of sensitive coordinates. -/
theorem sensitiveCoords_eq_filter {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    sensitiveCoords f x = Finset.univ.filter (IsSensitiveCoord f x) := by rfl

/-- `blockSensitivityAt f x` equals the supremum of cardinalities of sensitive families. -/
theorem blockSensitivityAt_eq_sup {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    blockSensitivityAt f x = (sensitiveFamilies f x).sup Finset.card := by rfl

/-- Coefficient `α_S` of the multilinear monomial `∏_{i ∈ S} x_i` in the real polynomial
representation of `f : {0, 1}^n → {0, 1}`. -/
noncomputable def monomialCoeff {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℝ :=
  subsetMobius (fun T ↦ bitVal ℝ (f fun i ↦ decide (i ∈ T))) S

/-- Multilinear polynomial expansion: `f(x) = ∑_{S ⊆ [n]} α_S ∏_{i ∈ S} x_i`. -/
theorem bitVal_eq_sum_monomialCoeff {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    bitVal ℝ (f x) = ∑ S : Finset (Fin n), monomialCoeff f S * monomial ℝ S x := by
  have h := congr_fun (eq_sum_subsetMobius_smul_monomial (R := ℝ) (fun y : BitString n ↦
    bitVal ℝ (f y))) x
  simpa [monomialCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

/-- Uniqueness of multilinear polynomial coefficients on `{0, 1}^n`. -/
theorem monomialCoeff_eq_of_eq_sum {n : ℕ} (f : BooleanFunction n) (c : Finset (Fin n) → ℝ)
    (hc : ∀ x : BitString n, bitVal ℝ (f x) = ∑ S : Finset (Fin n), c S * monomial ℝ S x)
    (S : Finset (Fin n)) : monomialCoeff f S = c S := by
  have hfun : (fun T : Finset (Fin n) ↦ bitVal ℝ (f fun i ↦ decide (i ∈ T))) =
      fun T ↦ ∑ U : Finset (Fin n), c U * monomial ℝ U (fun i ↦ decide (i ∈ T)) :=
    funext fun T ↦ hc _
  rw [monomialCoeff, hfun, subsetMobius_sum]
  calc ∑ U : Finset (Fin n),
        subsetMobius (fun T ↦ c U * monomial ℝ U (fun i ↦ decide (i ∈ T))) S
      = ∑ U : Finset (Fin n),
          c U * subsetMobius (fun T ↦ monomial ℝ U (fun i ↦ decide (i ∈ T))) S :=
        Finset.sum_congr rfl fun U _ ↦ subsetMobius_const_mul _ _ _
    _ = ∑ U : Finset (Fin n), c U * (if U = S then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun U _ ↦ by rw [subsetMobius_monomial]
    _ = c S := by simp

/-- The set of nonempty monomials with nonzero coefficient in the real polynomial of `f`. -/
noncomputable def monomialSupport {n : ℕ} (f : BooleanFunction n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S : Finset (Fin n) ↦ S.Nonempty ∧ monomialCoeff f S ≠ 0

/-- Membership characterization for `monomialSupport`. -/
theorem mem_monomialSupport {n : ℕ} {f : BooleanFunction n} {S : Finset (Fin n)} :
    S ∈ monomialSupport f ↔ S.Nonempty ∧ monomialCoeff f S ≠ 0 := by
  classical
  simp [monomialSupport]

/-- Sparsity `spar(f) := |{S ≠ ∅ : α_S ≠ 0}|` of `f : {0, 1}^n → {0, 1}`. -/
noncomputable def sparsity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (monomialSupport f).card

/-- Sparsity equals the cardinality of `monomialSupport`. -/
theorem sparsity_eq_card_monomialSupport {n : ℕ} (f : BooleanFunction n) :
    sparsity f = (monomialSupport f).card := by
  rfl

/-- The set of subsets with nonzero Fourier coefficient in the `{-1, 1}` representation of `f`. -/
noncomputable def fourierSupport {n : ℕ} (f : BooleanFunction n) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S : Finset (Fin n) ↦ fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0

/-- Membership characterization for `fourierSupport`. -/
theorem mem_fourierSupport {n : ℕ} {f : BooleanFunction n} {S : Finset (Fin n)} :
    S ∈ fourierSupport f ↔ fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0 := by
  classical
  simp [fourierSupport]

/-- Fourier sparsity `|{S ⊆ [n] : f̂(S) ≠ 0}|` of `f` read in `{-1, 1}`. -/
noncomputable def fourierSparsity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (fourierSupport f).card

/-- Fourier sparsity equals the cardinality of `fourierSupport`. -/
theorem fourierSparsity_eq_card_fourierSupport {n : ℕ} (f : BooleanFunction n) :
    fourierSparsity f = (fourierSupport f).card := by
  rfl

/-- Constant functions have sparsity `0`. -/
theorem sparsity_const {n : ℕ} (b : Bool) : sparsity (fun _ : BitString n ↦ b) = 0 := by
  have hc : ∀ S : Finset (Fin n), monomialCoeff (fun _ : BitString n ↦ b) S =
      if S = ∅ then bitVal ℝ b else 0 := fun S ↦ by
    apply monomialCoeff_eq_of_eq_sum (fun _ ↦ b) (fun U ↦ if U = ∅ then bitVal ℝ b else 0)
    intro x
    simp [monomial_empty]
  rw [sparsity_eq_card_monomialSupport, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨hne, hnz⟩ := mem_monomialSupport.mp hS
  simp [hc S, hne.ne_empty] at hnz

/-- `deg(f) ≤ D` iff every monomial coefficient of size `> D` vanishes. -/
theorem degree_le_iff_monomialCoeff_eq_zero {n : ℕ} {f : BooleanFunction n} {D : ℕ} :
    QueryComplexity.degree f ≤ D ↔ ∀ S : Finset (Fin n), D < S.card → monomialCoeff f S = 0 := by
  rw [degree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
  rfl

/-- Every nonzero monomial coefficient has cardinality at most `deg(f)`. -/
theorem card_le_degree_of_monomialCoeff_ne_zero {n : ℕ} {f : BooleanFunction n}
    {S : Finset (Fin n)} (hS : monomialCoeff f S ≠ 0) : S.card ≤ QueryComplexity.degree f := by
  by_contra hlt
  exact hS (degree_le_iff_monomialCoeff_eq_zero.mp le_rfl S (Nat.lt_of_not_le hlt))

/-- If `deg(f) > 0`, there is a monomial of size `deg(f)` with nonzero coefficient. -/
theorem exists_card_eq_degree_monomialCoeff_ne_zero {n : ℕ} {f : BooleanFunction n}
    (hd : 0 < QueryComplexity.degree f) :
    ∃ S : Finset (Fin n), S.card = QueryComplexity.degree f ∧ monomialCoeff f S ≠ 0 := by
  by_contra hall
  push Not at hall
  have hle : QueryComplexity.degree f ≤ QueryComplexity.degree f - 1 := by
    rw [degree_le_iff_monomialCoeff_eq_zero]
    intro S hS
    by_cases hgt : QueryComplexity.degree f < S.card
    · exact degree_le_iff_monomialCoeff_eq_zero.mp le_rfl S hgt
    · exact hall S (by omega)
  omega

/-- The sparsity of a nonconstant Boolean function is positive. -/
theorem sparsity_pos_of_nonconstant {n : ℕ} {f : BooleanFunction n}
    (hnc : ∃ x y, f x ≠ f y) : 0 < sparsity f := by
  classical
  have hd : 0 < QueryComplexity.degree f := by
    by_contra h0
    have hd0 : QueryComplexity.degree f = 0 := Nat.eq_zero_of_not_pos h0
    obtain ⟨x, y, hxy⟩ := hnc
    have hcoeff : ∀ S : Finset (Fin n), S.Nonempty → monomialCoeff f S = 0 := fun S hS ↦
      degree_le_iff_monomialCoeff_eq_zero.mp (le_of_eq hd0) S (Finset.card_pos.mpr hS)
    have hval : ∀ z : BitString n, bitVal ℝ (f z) = monomialCoeff f ∅ := fun z ↦ by
      rw [bitVal_eq_sum_monomialCoeff, Finset.sum_eq_single ∅]
      · simp [monomial_empty]
      · intro S _ hS
        rw [hcoeff S (Finset.nonempty_iff_ne_empty.mpr hS), zero_mul]
      · simp
    have hbit : bitVal ℝ (f x) = bitVal ℝ (f y) := by rw [hval x, hval y]
    cases hx : f x <;> cases hy : f y <;> simp_all
  obtain ⟨S, hScard, hSne⟩ := exists_card_eq_degree_monomialCoeff_ne_zero hd
  rw [sparsity_eq_card_monomialSupport]
  exact Finset.card_pos.mpr ⟨S, mem_monomialSupport.mpr
    ⟨Finset.card_pos.mp (hScard.symm ▸ hd), hSne⟩⟩

/-! ### Block composition and iterated composition -/

/-- Block composition `f ∘ g : {0, 1}^{n * m} → {0, 1}`. -/
def blockCompose {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    BooleanFunction (n * m) :=
  fun x ↦ f fun i ↦ g fun j ↦ x (finProdFinEquiv (i, j))

/-- Unpack an input of `blockCompose f g` into `n` blocks of length `m`. -/
def unpackBlocks {n m : ℕ} (x : BitString (n * m)) : Fin n → BitString m :=
  fun i j ↦ x (finProdFinEquiv (i, j))

/-- Evaluation of `unpackBlocks`. -/
theorem unpackBlocks_apply {n m : ℕ} (x : BitString (n * m)) (i : Fin n) (j : Fin m) :
    unpackBlocks x i j = x (finProdFinEquiv (i, j)) := by
  rfl

/-- Pack `n` blocks of length `m` into an input of `blockCompose f g`. -/
def packBlocks {n m : ℕ} (xs : Fin n → BitString m) : BitString (n * m) :=
  fun p ↦ xs (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Evaluation of `packBlocks`. -/
theorem packBlocks_apply {n m : ℕ} (xs : Fin n → BitString m) (p : Fin (n * m)) :
    packBlocks xs p = xs (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  rfl

@[simp]
theorem unpackBlocks_packBlocks {n m : ℕ} (xs : Fin n → BitString m) :
    unpackBlocks (packBlocks xs) = xs := by
  funext i j
  simp [unpackBlocks, packBlocks]

@[simp]
theorem packBlocks_unpackBlocks {n m : ℕ} (x : BitString (n * m)) :
    packBlocks (unpackBlocks x) = x := by
  funext p
  dsimp [unpackBlocks, packBlocks]
  rw [Equiv.apply_symm_apply]

/-- Evaluation of `blockCompose` on packed blocks. -/
theorem blockCompose_packBlocks {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    (xs : Fin n → BitString m) :
    blockCompose f g (packBlocks xs) = f fun i ↦ g (xs i) := by
  simp [blockCompose, packBlocks]

/-- Evaluation of `blockCompose` via `unpackBlocks`. -/
theorem blockCompose_apply {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    (x : BitString (n * m)) :
    blockCompose f g x = f fun i ↦ g (unpackBlocks x i) := by
  rfl

/-- `l`-fold iterated block composition `f^l : {0, 1}^{n^l} → {0, 1}`. -/
def iterComp {n : ℕ} (f : BooleanFunction n) : (l : ℕ) → BooleanFunction (n ^ l)
  | 0 => fun x ↦ x ⟨0, Nat.one_pos⟩
  | l + 1 =>
    reindexFun (finCongr (by rw [pow_succ, Nat.mul_comm])) (blockCompose f (iterComp f l))

/-- Evaluation of `iterComp f 0`. -/
theorem iterComp_zero {n : ℕ} (f : BooleanFunction n) (x : BitString (n ^ 0)) :
    iterComp f 0 x = x ⟨0, Nat.one_pos⟩ := by
  rfl

/-- `iterComp f 1` is `f` up to `finCongr (pow_one n)`. -/
theorem iterComp_one_eq_reindex {n : ℕ} (f : BooleanFunction n) :
    iterComp f 1 = reindexFun (finCongr (pow_one n)) f := by
  funext x
  simp only [iterComp, reindexFun_apply, blockCompose]
  congr 1
  funext i
  congr 1
  apply Fin.ext
  change (0 : ℕ) + 1 * i.1 = i.1
  omega

/-- `iterComp f (l + 1)` is `blockCompose f (iterComp f l)` up to `finCongr`. -/
theorem iterComp_succ_eq_reindex {n : ℕ} (f : BooleanFunction n) (l : ℕ) :
    iterComp f (l + 1) =
      reindexFun (finCongr (by rw [pow_succ, Nat.mul_comm])) (blockCompose f (iterComp f l)) := by
  rfl

/-- Cast lemma between `iterComp f a` and `iterComp f b` when `a = b`. -/
theorem iterComp_congr {n : ℕ} (f : BooleanFunction n) {a b : ℕ} (h : a = b) :
    iterComp f a = reindexFun (finCongr (by rw [h])) (iterComp f b) := by
  subst h
  funext x
  simp [reindexFun_apply]

/-! ### Fractional block sensitivity and fractional certificate complexity -/

/-- A feasible weight assignment `b : Block n → ℝ` for the fractional block sensitivity LP of `f`
at `x` (Definition 3 of `arXiv:2406.07859`). -/
@[expose] def IsFractionalBlockWeight {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (b : Block n → ℝ) : Prop :=
  (∀ B, 0 ≤ b B) ∧
  (∀ B, b B ≤ 1) ∧
  (∀ B, ¬IsSensitiveBlock f x B → b B = 0) ∧
  (∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1)

/-- Semantic characterization of `IsFractionalBlockWeight`. -/
theorem isFractionalBlockWeight_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {b : Block n → ℝ} :
    IsFractionalBlockWeight f x b ↔
      (∀ B, 0 ≤ b B) ∧ (∀ B, b B ≤ 1) ∧ (∀ B, ¬IsSensitiveBlock f x B → b B = 0) ∧
        (∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1) := by rfl

/-- The zero weight assignment is always feasible. -/
theorem isFractionalBlockWeight_zero {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    IsFractionalBlockWeight f x 0 := by
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- Automatic `b B ≤ 1` from nonnegativity, support on sensitive blocks, and coordinate caps. -/
theorem isFractionalBlockWeight_of_coord_le {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {b : Block n → ℝ} (h0 : ∀ B, 0 ≤ b B) (hsupp : ∀ B, ¬IsSensitiveBlock f x B → b B = 0)
    (hcap : ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1) :
    IsFractionalBlockWeight f x b := by
  refine ⟨h0, fun B ↦ ?_, hsupp, hcap⟩
  by_cases hB : IsSensitiveBlock f x B
  · obtain ⟨i, hi⟩ := hB.nonempty
    have hmem : B ∈ Finset.univ.filter (fun C : Block n ↦ i ∈ C) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact (Finset.single_le_sum (fun C _ ↦ h0 C) hmem).trans (hcap i)
  · rw [hsupp B hB]
    exact zero_le_one

/-- The feasible polytope of fractional block weights is compact. -/
theorem isCompact_isFractionalBlockWeight {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    IsCompact {b : Block n → ℝ | IsFractionalBlockWeight f x b} := by
  refine isCompact_Icc.of_isClosed_subset ?_ fun b hb ↦ ⟨hb.1, hb.2.1⟩
  have h1 : IsClosed {b : Block n → ℝ | ∀ B, 0 ≤ b B} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun B ↦ isClosed_le continuous_const (continuous_apply B)
  have h2 : IsClosed {b : Block n → ℝ | ∀ B, b B ≤ 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun B ↦ isClosed_le (continuous_apply B) continuous_const
  have h3 : IsClosed {b : Block n → ℝ | ∀ B, ¬IsSensitiveBlock f x B → b B = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun B ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply B) continuous_const
  have h4 : IsClosed {b : Block n → ℝ |
      ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- Fractional block sensitivity `fbs(f, x)` at a single input `x` (Definition 3). -/
noncomputable def fractionalBlockSensitivityAt {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) : ℝ :=
  sSup ((fun b : Block n → ℝ ↦ ∑ B, b B) '' {b | IsFractionalBlockWeight f x b})

/-- The LP defining `fbs(f, x)` attains its maximum at some feasible weight vector. -/
theorem exists_optimal_fractionalBlockWeight {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ∃ b : Block n → ℝ, IsFractionalBlockWeight f x b ∧
      ∑ B, b B = fractionalBlockSensitivityAt f x := by
  have hne : ({b : Block n → ℝ | IsFractionalBlockWeight f x b}).Nonempty :=
    ⟨0, isFractionalBlockWeight_zero f x⟩
  have hcont : ContinuousOn (fun b : Block n → ℝ ↦ ∑ B, b B)
      {b | IsFractionalBlockWeight f x b} :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨b, hb, hmax⟩ := (isCompact_isFractionalBlockWeight f x).exists_isMaxOn hne hcont
  refine ⟨b, hb, le_antisymm ?_ ?_⟩
  · apply le_csSup
    · exact ((isCompact_isFractionalBlockWeight f x).image_of_continuousOn hcont).bddAbove
    · exact ⟨b, hb, rfl⟩
  · apply csSup_le (hne.image _)
    rintro _ ⟨b', hb', rfl⟩
    exact hmax hb'

/-- Lower-bound rule for `fbs(f, x)`: exhibit any feasible fractional block weight assignment. -/
theorem sum_le_fractionalBlockSensitivityAt {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {b : Block n → ℝ} (hb : IsFractionalBlockWeight f x b) :
    ∑ B, b B ≤ fractionalBlockSensitivityAt f x := by
  have hcont : ContinuousOn (fun w : Block n → ℝ ↦ ∑ B, w B)
      {w | IsFractionalBlockWeight f x w} :=
    Continuous.continuousOn (by fun_prop)
  exact le_csSup (((isCompact_isFractionalBlockWeight f x).image_of_continuousOn hcont).bddAbove)
    ⟨b, hb, rfl⟩

/-- Upper-bound rule for `fbs(f, x)`: bound every feasible fractional block weight assignment. -/
theorem fractionalBlockSensitivityAt_le {n : ℕ} {f : BooleanFunction n} {x : BitString n} {M : ℝ}
    (hM : ∀ b, IsFractionalBlockWeight f x b → ∑ B, b B ≤ M) :
    fractionalBlockSensitivityAt f x ≤ M := by
  obtain ⟨b, hb, hopt⟩ := exists_optimal_fractionalBlockWeight f x
  exact hopt ▸ hM b hb

theorem fractionalBlockSensitivityAt_nonneg {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    0 ≤ fractionalBlockSensitivityAt f x := by
  have h := sum_le_fractionalBlockSensitivityAt (isFractionalBlockWeight_zero f x)
  simpa using h

/-- Fractional block sensitivity `fbs(f) := max_x fbs(f, x)` (Definition 3). -/
noncomputable def fractionalBlockSensitivity {n : ℕ} (f : BooleanFunction n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fractionalBlockSensitivityAt f)

/-- One-sided fractional block sensitivity `fbs^z(f) := max_{x ∈ f⁻¹(z)} fbs(f, x)`. -/
noncomputable def fractionalBlockSensitivityFor {n : ℕ} (f : BooleanFunction n) (z : Bool) : ℝ :=
  if h : (Finset.univ.filter fun x : BitString n ↦ f x = z).Nonempty then
    (Finset.univ.filter fun x : BitString n ↦ f x = z).sup' h (fractionalBlockSensitivityAt f)
  else 0

theorem fractionalBlockSensitivityAt_le_fractionalBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ fractionalBlockSensitivity f :=
  Finset.le_sup' (fractionalBlockSensitivityAt f) (Finset.mem_univ x)

theorem fractionalBlockSensitivity_le_iff {n : ℕ} {f : BooleanFunction n} {M : ℝ} :
    fractionalBlockSensitivity f ≤ M ↔ ∀ x, fractionalBlockSensitivityAt f x ≤ M := by
  simp [fractionalBlockSensitivity]

theorem exists_fractionalBlockSensitivityAt_eq {n : ℕ} (f : BooleanFunction n) :
    ∃ x : BitString n, fractionalBlockSensitivityAt f x = fractionalBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fractionalBlockSensitivityAt f)
  exact ⟨x, hx.symm⟩

theorem fractionalBlockSensitivity_nonneg {n : ℕ} (f : BooleanFunction n) :
    0 ≤ fractionalBlockSensitivity f :=
  (fractionalBlockSensitivityAt_nonneg f (fun _ ↦ false)).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f _)

theorem fractionalBlockSensitivityAt_le_fractionalBlockSensitivityFor {n : ℕ}
    {f : BooleanFunction n} {x : BitString n} {z : Bool} (hx : f x = z) :
    fractionalBlockSensitivityAt f x ≤ fractionalBlockSensitivityFor f z := by
  have hne : (Finset.univ.filter fun y : BitString n ↦ f y = z).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  simp only [fractionalBlockSensitivityFor, hne, ↓reduceDIte]
  exact Finset.le_sup' (fractionalBlockSensitivityAt f)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

theorem fractionalBlockSensitivityFor_le_fractionalBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) (z : Bool) :
    fractionalBlockSensitivityFor f z ≤ fractionalBlockSensitivity f := by
  unfold fractionalBlockSensitivityFor
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun x _ ↦
      fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x
  · exact fractionalBlockSensitivity_nonneg f

theorem fractionalBlockSensitivityFor_nonneg {n : ℕ} (f : BooleanFunction n) (z : Bool) :
    0 ≤ fractionalBlockSensitivityFor f z := by
  unfold fractionalBlockSensitivityFor
  split_ifs with hne
  · obtain ⟨x, hx⟩ := hne
    exact (fractionalBlockSensitivityAt_nonneg f x).trans (Finset.le_sup' _ hx)
  · exact le_rfl

/-- A feasible fractional certificate `c : Fin n → ℝ` for `f` at `x` (dual LP to `fbs(f, x)`). -/
@[expose] def IsFractionalCertificate {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (c : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≤ 1) ∧ (∀ B, IsSensitiveBlock f x B → 1 ≤ ∑ i ∈ B, c i)

/-- The all-ones vector is always a feasible fractional certificate. -/
theorem isFractionalCertificate_one {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    IsFractionalCertificate f x (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun B hB ↦ ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_pos.mpr hB.nonempty

/-- The feasible polytope of fractional certificates is compact. -/
theorem isCompact_isFractionalCertificate {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    IsCompact {c : Fin n → ℝ | IsFractionalCertificate f x c} := by
  refine isCompact_Icc.of_isClosed_subset ?_ fun c hc ↦ ⟨hc.1, hc.2.1⟩
  have h1 : IsClosed {c : Fin n → ℝ | ∀ i, 0 ≤ c i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {c : Fin n → ℝ | ∀ i, c i ≤ 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
  have h3 : IsClosed {c : Fin n → ℝ | ∀ B, IsSensitiveBlock f x B → 1 ≤ ∑ i ∈ B, c i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun B ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- Fractional certificate complexity `FC(f, x)` at `x` (Section 2). -/
noncomputable def fractionalCertificateAt {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) : ℝ :=
  sInf ((fun c : Fin n → ℝ ↦ ∑ i, c i) '' {c | IsFractionalCertificate f x c})

/-- The dual LP defining `FC(f, x)` attains its minimum at some feasible fractional certificate. -/
theorem exists_optimal_fractionalCertificate {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ∃ c : Fin n → ℝ, IsFractionalCertificate f x c ∧
      ∑ i, c i = fractionalCertificateAt f x := by
  have hne : ({c : Fin n → ℝ | IsFractionalCertificate f x c}).Nonempty :=
    ⟨fun _ ↦ 1, isFractionalCertificate_one f x⟩
  have hcont : ContinuousOn (fun c : Fin n → ℝ ↦ ∑ i, c i)
      {c | IsFractionalCertificate f x c} :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨c, hc, hmin⟩ := (isCompact_isFractionalCertificate f x).exists_isMinOn hne hcont
  refine ⟨c, hc, le_antisymm ?_ ?_⟩
  · apply le_csInf (hne.image _)
    rintro _ ⟨c', hc', rfl⟩
    exact hmin hc'
  · apply csInf_le
    · exact ((isCompact_isFractionalCertificate f x).image_of_continuousOn hcont).bddBelow
    · exact ⟨c, hc, rfl⟩

/-- Upper-bound rule for `FC(f, x)`: exhibit any feasible fractional certificate. -/
theorem fractionalCertificateAt_le_sum {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {c : Fin n → ℝ} (hc : IsFractionalCertificate f x c) :
    fractionalCertificateAt f x ≤ ∑ i, c i := by
  have hcont : ContinuousOn (fun w : Fin n → ℝ ↦ ∑ i, w i)
      {w | IsFractionalCertificate f x w} :=
    Continuous.continuousOn (by fun_prop)
  exact csInf_le (((isCompact_isFractionalCertificate f x).image_of_continuousOn hcont).bddBelow)
    ⟨c, hc, rfl⟩

/-- Weak LP duality: `fbs(f, x) ≤ FC(f, x)`. -/
theorem fractionalBlockSensitivityAt_le_fractionalCertificateAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ fractionalCertificateAt f x := by
  obtain ⟨b, hb, hopt_b⟩ := exists_optimal_fractionalBlockWeight f x
  obtain ⟨c, hc, hopt_c⟩ := exists_optimal_fractionalCertificate f x
  rw [← hopt_b, ← hopt_c]
  calc ∑ B, b B
      ≤ ∑ B, b B * ∑ i ∈ B, c i := by
        refine Finset.sum_le_sum fun B _ ↦ ?_
        by_cases hB : IsSensitiveBlock f x B
        · exact le_mul_of_one_le_right (hb.1 B) (hc.2.2 B hB)
        · rw [hb.2.2.1 B hB, zero_mul]
    _ = ∑ B : Block n, ∑ i : Fin n, if i ∈ B then b B * c i else 0 := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    _ = ∑ i : Fin n, ∑ B : Block n, if i ∈ B then b B * c i else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, c i * ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ ↦ mul_comm _ _
    _ ≤ ∑ i : Fin n, c i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb.2.2.2 i) (hc.1 i)
    _ = ∑ i : Fin n, c i := by simp

/-- Pointwise chain: `bs(f, x) ≤ fbs(f, x)`. -/
theorem blockSensitivityAt_le_fractionalBlockSensitivityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    (blockSensitivityAt f x : ℝ) ≤ fractionalBlockSensitivityAt f x := by
  classical
  have hne : (sensitiveFamilies f x).Nonempty :=
    ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
  obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup (sensitiveFamilies f x) hne Finset.card
  have hF : IsSensitiveFamily f x F := mem_sensitiveFamilies.mp hFmem
  let b : Block n → ℝ := fun B ↦ if B ∈ F then 1 else 0
  have hb : IsFractionalBlockWeight f x b := by
    refine ⟨fun B ↦ by dsimp [b]; split_ifs <;> norm_num,
      fun B ↦ by dsimp [b]; split_ifs <;> norm_num,
      fun B hB ↦ by
        have hnot : B ∉ F := fun hmem ↦ hB (hF.1 B hmem)
        simp [b, hnot],
      fun i ↦ ?_⟩
    simp only [b, Finset.sum_boole]
    have hle : (Finset.univ.filter (fun B : Block n ↦ i ∈ B) |>.filter
        (fun B ↦ B ∈ F)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro A hA B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      by_contra hneAB
      exact Finset.disjoint_left.mp (hF.2 hA.2 hB.2 hneAB) hA.1 hB.1
    exact_mod_cast hle
  have hsum : ∑ B, b B = (F.card : ℝ) := by simp [b]
  have hopt : blockSensitivityAt f x = F.card := hFcard
  rw [hopt, ← hsum]
  exact sum_le_fractionalBlockSensitivityAt hb

/-- Pointwise chain: `FC(f, x) ≤ C(f, x)`. -/
theorem fractionalCertificateAt_le_certificateComplexityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalCertificateAt f x ≤ (certificateComplexityAt f x : ℝ) := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f x
  let c : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have hc : IsFractionalCertificate f x c := by
    refine ⟨fun i ↦ by dsimp [c]; split_ifs <;> norm_num,
      fun i ↦ by dsimp [c]; split_ifs <;> norm_num,
      fun B hB ↦ ?_⟩
    obtain ⟨i, hi⟩ := sensitiveBlock_inter_nonempty hB hS
    rw [Finset.mem_inter] at hi
    calc (1 : ℝ) = c i := by simp [c, hi.2]
      _ ≤ ∑ j ∈ B, c j :=
          Finset.single_le_sum (fun j _ ↦ by dsimp [c]; split_ifs <;> norm_num) hi.1
  have hsum : ∑ i, c i = (S.card : ℝ) := by simp [c]
  rw [← hScard, ← hsum]
  exact fractionalCertificateAt_le_sum hc

/-- Pointwise chain: `fbs(f, x) ≤ C(f, x)`. -/
theorem fractionalBlockSensitivityAt_le_certificateComplexityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ (certificateComplexityAt f x : ℝ) :=
  (fractionalBlockSensitivityAt_le_fractionalCertificateAt f x).trans
    (fractionalCertificateAt_le_certificateComplexityAt f x)

/-- Global chain: `bs(f) ≤ fbs(f)`. -/
theorem blockSensitivity_le_fractionalBlockSensitivity {n : ℕ} (f : BooleanFunction n) :
    (blockSensitivity f : ℝ) ≤ fractionalBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (blockSensitivityAt f)
  have hbs : blockSensitivity f = blockSensitivityAt f x := hx
  rw [hbs]
  exact (blockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x)

/-- Global chain: `fbs(f) ≤ C(f)`. -/
theorem fractionalBlockSensitivity_le_certificateComplexity {n : ℕ} (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ (certificateComplexity f : ℝ) :=
  fractionalBlockSensitivity_le_iff.mpr fun x ↦
    (fractionalBlockSensitivityAt_le_certificateComplexityAt f x).trans
      (by exact_mod_cast certificateComplexityAt_le_certificateComplexity f x)

/-- `fbs(f, x) ≤ n`. -/
theorem fractionalBlockSensitivityAt_le_card {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ n :=
  (fractionalBlockSensitivityAt_le_certificateComplexityAt f x).trans
    (by exact_mod_cast certificateComplexityAt_le_card f x)

/-- `fbs(f) ≤ n`. -/
theorem fractionalBlockSensitivity_le_card {n : ℕ} (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ n :=
  fractionalBlockSensitivity_le_iff.mpr fun x ↦ fractionalBlockSensitivityAt_le_card f x

/-- Negating the output preserves `fbs(f, x)`. -/
theorem fractionalBlockSensitivityAt_not {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt (fun y ↦ !f y) x = fractionalBlockSensitivityAt f x := by
  have heq : {b : Block n → ℝ | IsFractionalBlockWeight (fun y ↦ !f y) x b} =
      {b : Block n → ℝ | IsFractionalBlockWeight f x b} := by
    ext b
    simp [IsFractionalBlockWeight, isSensitiveBlock_not]
  simp only [fractionalBlockSensitivityAt, heq]

/-- Negating the output preserves `fbs(f)`. -/
theorem fractionalBlockSensitivity_not {n : ℕ} (f : BooleanFunction n) :
    fractionalBlockSensitivity (fun y ↦ !f y) = fractionalBlockSensitivity f := by
  simp [fractionalBlockSensitivity, fractionalBlockSensitivityAt_not]

/-- Negating the output swaps one-sided `fbs^z`. -/
theorem fractionalBlockSensitivityFor_not {n : ℕ} (f : BooleanFunction n) (z : Bool) :
    fractionalBlockSensitivityFor (fun y ↦ !f y) z = fractionalBlockSensitivityFor f (!z) := by
  have hfilt : (Finset.univ.filter fun x : BitString n ↦ (!f x) = z) =
      Finset.univ.filter fun x : BitString n ↦ f x = !z := by
    ext x
    cases f x <;> cases z <;> simp
  unfold fractionalBlockSensitivityFor
  simp only [hfilt, fractionalBlockSensitivityAt_not]

/-! ### Monotone complexity measures (`ms`, `mbs`, `fmbs`, `MCC`) -/

/-- Monotone sensitivity at `x`: `ms(f, x) := s(f_x, 0^{n - |x|})` (Definition 5). -/
def monotoneSensitivityAt {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℕ :=
  sensitivityAt (restrictOnSupport f x) (fun _ ↦ false)

/-- Monotone sensitivity `ms(f) := max_x ms(f, x)` (Definition 5). -/
def monotoneSensitivity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (monotoneSensitivityAt f)

/-- One-sided monotone sensitivity `ms^z(f) := max_{x ∈ f⁻¹(z)} ms(f, x)`. -/
def monotoneSensitivityFor {n : ℕ} (f : BooleanFunction n) (z : Bool) : ℕ :=
  (Finset.univ.filter fun x : BitString n ↦ f x = z).sup (monotoneSensitivityAt f)

/-- Monotone block sensitivity at `x`: `mbs(f, x) := bs(f_x, 0^{n - |x|})` (Definition 6). -/
def monotoneBlockSensitivityAt {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℕ :=
  blockSensitivityAt (restrictOnSupport f x) (fun _ ↦ false)

/-- Monotone block sensitivity `mbs(f) := max_x mbs(f, x)` (Definition 6). -/
def monotoneBlockSensitivity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (monotoneBlockSensitivityAt f)

/-- One-sided monotone block sensitivity `mbs^z(f) := max_{x ∈ f⁻¹(z)} mbs(f, x)`. -/
def monotoneBlockSensitivityFor {n : ℕ} (f : BooleanFunction n) (z : Bool) : ℕ :=
  (Finset.univ.filter fun x : BitString n ↦ f x = z).sup (monotoneBlockSensitivityAt f)

/-- Fractional monotone block sensitivity at `x`: `fmbs(f, x) := fbs(f_x, 0^{n - |x|})`
(Definition 7). -/
noncomputable def fractionalMonotoneBlockSensitivityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) : ℝ :=
  fractionalBlockSensitivityAt (restrictOnSupport f x) (fun _ ↦ false)

/-- Fractional monotone block sensitivity `fmbs(f) := max_x fmbs(f, x)` (Definition 7). -/
noncomputable def fractionalMonotoneBlockSensitivity {n : ℕ} (f : BooleanFunction n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fractionalMonotoneBlockSensitivityAt f)

/-- One-sided fractional monotone block sensitivity `fmbs^z(f) := max_{x ∈ f⁻¹(z)} fmbs(f, x)`. -/
noncomputable def fractionalMonotoneBlockSensitivityFor {n : ℕ}
    (f : BooleanFunction n) (z : Bool) : ℝ :=
  if h : (Finset.univ.filter fun x : BitString n ↦ f x = z).Nonempty then
    (Finset.univ.filter fun x : BitString n ↦ f x = z).sup' h
      (fractionalMonotoneBlockSensitivityAt f)
  else 0

/-- Monotone certificate / hitting set complexity at `x`: `MCC(f, x) := C(f_x, 0^{n - |x|})`
(Definition 8). -/
def monotoneCertificateAt {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℕ :=
  certificateComplexityAt (restrictOnSupport f x) (fun _ ↦ false)

/-- Monotone certificate / hitting set complexity `MCC(f) := max_x MCC(f, x)` (Definition 8). -/
def monotoneCertificate {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (monotoneCertificateAt f)

/-- One-sided monotone certificate complexity `MCC^z(f) := max_{x ∈ f⁻¹(z)} MCC(f, x)`. -/
def monotoneCertificateFor {n : ℕ} (f : BooleanFunction n) (z : Bool) : ℕ :=
  (Finset.univ.filter fun x : BitString n ↦ f x = z).sup (monotoneCertificateAt f)

/-- Pointwise definition bridge for `ms(f, x)`. -/
theorem monotoneSensitivityAt_eq_sensitivityAt_restrict {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    monotoneSensitivityAt f x = sensitivityAt (restrictOnSupport f x) (fun _ ↦ false) := by
  rfl

/-- `ms(f, x) ≤ ms(f)`. -/
theorem monotoneSensitivityAt_le_monotoneSensitivity {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    monotoneSensitivityAt f x ≤ monotoneSensitivity f :=
  Finset.le_sup (Finset.mem_univ x)

/-- Upper-bound characterization of `ms(f)`. -/
theorem monotoneSensitivity_le_iff {n : ℕ} {f : BooleanFunction n} {M : ℕ} :
    monotoneSensitivity f ≤ M ↔ ∀ x, monotoneSensitivityAt f x ≤ M := by
  simp [monotoneSensitivity]

/-- `ms(f, x) ≤ ms^z(f)` when `f x = z`. -/
theorem monotoneSensitivityAt_le_monotoneSensitivityFor {n : ℕ} {f : BooleanFunction n}
    {x : BitString n} {z : Bool} (hx : f x = z) :
    monotoneSensitivityAt f x ≤ monotoneSensitivityFor f z :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- Upper-bound characterization of `ms^z(f)`. -/
theorem monotoneSensitivityFor_le_iff {n : ℕ} {f : BooleanFunction n} {z : Bool} {M : ℕ} :
    monotoneSensitivityFor f z ≤ M ↔ ∀ x, f x = z → monotoneSensitivityAt f x ≤ M := by
  simp [monotoneSensitivityFor]

/-- `ms^z(f) ≤ ms(f)`. -/
theorem monotoneSensitivityFor_le_monotoneSensitivity {n : ℕ}
    (f : BooleanFunction n) (z : Bool) :
    monotoneSensitivityFor f z ≤ monotoneSensitivity f :=
  Finset.sup_le fun x _ ↦ monotoneSensitivityAt_le_monotoneSensitivity f x

/-- Pointwise definition bridge for `mbs(f, x)`. -/
theorem monotoneBlockSensitivityAt_eq_blockSensitivityAt_restrict {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    monotoneBlockSensitivityAt f x =
      blockSensitivityAt (restrictOnSupport f x) (fun _ ↦ false) := by
  rfl

/-- `mbs(f, x) ≤ mbs(f)`. -/
theorem monotoneBlockSensitivityAt_le_monotoneBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    monotoneBlockSensitivityAt f x ≤ monotoneBlockSensitivity f :=
  Finset.le_sup (Finset.mem_univ x)

/-- Upper-bound characterization of `mbs(f)`. -/
theorem monotoneBlockSensitivity_le_iff {n : ℕ} {f : BooleanFunction n} {M : ℕ} :
    monotoneBlockSensitivity f ≤ M ↔ ∀ x, monotoneBlockSensitivityAt f x ≤ M := by
  simp [monotoneBlockSensitivity]

/-- Attainment of `mbs(f)` at some input. -/
theorem exists_monotoneBlockSensitivityAt_eq {n : ℕ} (f : BooleanFunction n) :
    ∃ x : BitString n, monotoneBlockSensitivityAt f x = monotoneBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (monotoneBlockSensitivityAt f)
  exact ⟨x, hx.symm⟩

/-- `mbs(f, x) ≤ mbs^z(f)` when `f x = z`. -/
theorem monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor {n : ℕ} {f : BooleanFunction n}
    {x : BitString n} {z : Bool} (hx : f x = z) :
    monotoneBlockSensitivityAt f x ≤ monotoneBlockSensitivityFor f z :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- Upper-bound characterization of `mbs^z(f)`. -/
theorem monotoneBlockSensitivityFor_le_iff {n : ℕ} {f : BooleanFunction n} {z : Bool} {M : ℕ} :
    monotoneBlockSensitivityFor f z ≤ M ↔ ∀ x, f x = z → monotoneBlockSensitivityAt f x ≤ M := by
  simp [monotoneBlockSensitivityFor]

/-- `mbs^z(f) ≤ mbs(f)`. -/
theorem monotoneBlockSensitivityFor_le_monotoneBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) (z : Bool) :
    monotoneBlockSensitivityFor f z ≤ monotoneBlockSensitivity f :=
  Finset.sup_le fun x _ ↦ monotoneBlockSensitivityAt_le_monotoneBlockSensitivity f x

/-- Attainment of `mbs^z(f)` when `f⁻¹(z)` is nonempty. -/
theorem exists_monotoneBlockSensitivityFor_eq {n : ℕ} {f : BooleanFunction n}
    {z : Bool} (hz : ∃ x, f x = z) :
    ∃ x : BitString n, f x = z ∧
      monotoneBlockSensitivityAt f x = monotoneBlockSensitivityFor f z := by
  obtain ⟨x₀, hx₀⟩ := hz
  have hne : (Finset.univ.filter fun y : BitString n ↦ f y = z).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  obtain ⟨x, hxmem, hxeq⟩ := Finset.exists_mem_eq_sup _ hne (monotoneBlockSensitivityAt f)
  exact ⟨x, (Finset.mem_filter.mp hxmem).2, hxeq.symm⟩

/-- `mbs^z(f) = 0` when `f` never takes value `z`. -/
theorem monotoneBlockSensitivityFor_eq_zero_of_forall_ne {n : ℕ} {f : BooleanFunction n} {z : Bool}
    (h : ∀ x, f x ≠ z) : monotoneBlockSensitivityFor f z = 0 :=
  Nat.eq_zero_of_le_zero (monotoneBlockSensitivityFor_le_iff.mpr fun x hx ↦ absurd hx (h x))

/-- Pointwise definition bridge for `fmbs(f, x)`. -/
theorem fractionalMonotoneBlockSensitivityAt_eq_fractionalBlockSensitivityAt_restrict {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalMonotoneBlockSensitivityAt f x =
      fractionalBlockSensitivityAt (restrictOnSupport f x) (fun _ ↦ false) := by
  rfl

/-- `0 ≤ fmbs(f, x)`. -/
theorem fractionalMonotoneBlockSensitivityAt_nonneg {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    0 ≤ fractionalMonotoneBlockSensitivityAt f x :=
  fractionalBlockSensitivityAt_nonneg _ _

/-- `fmbs(f, x) ≤ fmbs(f)`. -/
theorem fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalMonotoneBlockSensitivityAt f x ≤ fractionalMonotoneBlockSensitivity f :=
  Finset.le_sup' (fractionalMonotoneBlockSensitivityAt f) (Finset.mem_univ x)

/-- Upper-bound characterization of `fmbs(f)`. -/
theorem fractionalMonotoneBlockSensitivity_le_iff {n : ℕ} {f : BooleanFunction n} {M : ℝ} :
    fractionalMonotoneBlockSensitivity f ≤ M ↔
      ∀ x, fractionalMonotoneBlockSensitivityAt f x ≤ M := by
  simp [fractionalMonotoneBlockSensitivity]

/-- `0 ≤ fmbs(f)`. -/
theorem fractionalMonotoneBlockSensitivity_nonneg {n : ℕ} (f : BooleanFunction n) :
    0 ≤ fractionalMonotoneBlockSensitivity f :=
  (fractionalMonotoneBlockSensitivityAt_nonneg f (fun _ ↦ false)).trans
    (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f _)

/-- Attainment of `fmbs(f)` at some input. -/
theorem exists_fractionalMonotoneBlockSensitivityAt_eq {n : ℕ} (f : BooleanFunction n) :
    ∃ x : BitString n,
      fractionalMonotoneBlockSensitivityAt f x = fractionalMonotoneBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fractionalMonotoneBlockSensitivityAt f)
  exact ⟨x, hx.symm⟩

/-- `fmbs(f, x) ≤ fmbs^z(f)` when `f x = z`. -/
theorem fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor {n : ℕ}
    {f : BooleanFunction n} {x : BitString n} {z : Bool} (hx : f x = z) :
    fractionalMonotoneBlockSensitivityAt f x ≤ fractionalMonotoneBlockSensitivityFor f z := by
  have hne : (Finset.univ.filter fun y : BitString n ↦ f y = z).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  simp only [fractionalMonotoneBlockSensitivityFor, hne, ↓reduceDIte]
  exact Finset.le_sup' (fractionalMonotoneBlockSensitivityAt f)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- Upper-bound rule for `fmbs^z(f)`. -/
theorem fractionalMonotoneBlockSensitivityFor_le_of_nonneg {n : ℕ} {f : BooleanFunction n}
    {z : Bool} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, f x = z → fractionalMonotoneBlockSensitivityAt f x ≤ M) :
    fractionalMonotoneBlockSensitivityFor f z ≤ M := by
  unfold fractionalMonotoneBlockSensitivityFor
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun x hx ↦ hM x (Finset.mem_filter.mp hx).2
  · exact hM0

/-- `fmbs^z(f) ≤ fmbs(f)`. -/
theorem fractionalMonotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) (z : Bool) :
    fractionalMonotoneBlockSensitivityFor f z ≤ fractionalMonotoneBlockSensitivity f :=
  fractionalMonotoneBlockSensitivityFor_le_of_nonneg (fractionalMonotoneBlockSensitivity_nonneg f)
    fun x _ ↦ fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f x

/-- `0 ≤ fmbs^z(f)`. -/
theorem fractionalMonotoneBlockSensitivityFor_nonneg {n : ℕ}
    (f : BooleanFunction n) (z : Bool) :
    0 ≤ fractionalMonotoneBlockSensitivityFor f z := by
  unfold fractionalMonotoneBlockSensitivityFor
  split_ifs with hne
  · obtain ⟨x, hx⟩ := hne
    exact (fractionalMonotoneBlockSensitivityAt_nonneg f x).trans (Finset.le_sup' _ hx)
  · exact le_rfl

/-- Attainment of `fmbs^z(f)` when `f⁻¹(z)` is nonempty. -/
theorem exists_fractionalMonotoneBlockSensitivityFor_eq {n : ℕ} {f : BooleanFunction n}
    {z : Bool} (hz : ∃ x, f x = z) :
    ∃ x : BitString n, f x = z ∧
      fractionalMonotoneBlockSensitivityAt f x = fractionalMonotoneBlockSensitivityFor f z := by
  obtain ⟨x₀, hx₀⟩ := hz
  have hne : (Finset.univ.filter fun y : BitString n ↦ f y = z).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  simp only [fractionalMonotoneBlockSensitivityFor, hne, ↓reduceDIte]
  obtain ⟨x, hxmem, hxeq⟩ :=
    Finset.exists_mem_eq_sup' hne (fractionalMonotoneBlockSensitivityAt f)
  exact ⟨x, (Finset.mem_filter.mp hxmem).2, hxeq.symm⟩

/-- `fmbs^z(f) = 0` when `f` never takes value `z`. -/
theorem fractionalMonotoneBlockSensitivityFor_eq_zero_of_forall_ne {n : ℕ} {f : BooleanFunction n}
    {z : Bool} (h : ∀ x, f x ≠ z) : fractionalMonotoneBlockSensitivityFor f z = 0 :=
  le_antisymm
    (fractionalMonotoneBlockSensitivityFor_le_of_nonneg le_rfl fun x hx ↦ absurd hx (h x))
    (fractionalMonotoneBlockSensitivityFor_nonneg f z)

/-- Pointwise definition bridge for `MCC(f, x)`. -/
theorem monotoneCertificateAt_eq_certificateComplexityAt_restrict {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    monotoneCertificateAt f x =
      certificateComplexityAt (restrictOnSupport f x) (fun _ ↦ false) := by
  rfl

/-- `MCC(f, x) ≤ MCC(f)`. -/
theorem monotoneCertificateAt_le_monotoneCertificate {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    monotoneCertificateAt f x ≤ monotoneCertificate f :=
  Finset.le_sup (Finset.mem_univ x)

/-- Upper-bound characterization of `MCC(f)`. -/
theorem monotoneCertificate_le_iff {n : ℕ} {f : BooleanFunction n} {M : ℕ} :
    monotoneCertificate f ≤ M ↔ ∀ x, monotoneCertificateAt f x ≤ M := by
  simp [monotoneCertificate]

/-- `MCC(f, x) ≤ MCC^z(f)` when `f x = z`. -/
theorem monotoneCertificateAt_le_monotoneCertificateFor {n : ℕ} {f : BooleanFunction n}
    {x : BitString n} {z : Bool} (hx : f x = z) :
    monotoneCertificateAt f x ≤ monotoneCertificateFor f z :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- Upper-bound characterization of `MCC^z(f)`. -/
theorem monotoneCertificateFor_le_iff {n : ℕ} {f : BooleanFunction n} {z : Bool} {M : ℕ} :
    monotoneCertificateFor f z ≤ M ↔ ∀ x, f x = z → monotoneCertificateAt f x ≤ M := by
  simp [monotoneCertificateFor]

/-- `MCC^z(f) ≤ MCC(f)`. -/
theorem monotoneCertificateFor_le_monotoneCertificate {n : ℕ}
    (f : BooleanFunction n) (z : Bool) :
    monotoneCertificateFor f z ≤ monotoneCertificate f :=
  Finset.sup_le fun x _ ↦ monotoneCertificateAt_le_monotoneCertificate f x

/-! ### Direct `Fin n` predicates for monotone sensitivity, blocks, weights, and certificates -/

/-- Coordinate `i` is monotone-sensitive for `f` at `x` if `x_i = 0` and flipping bit `i` to `1`
flips `f`. -/
@[expose] def IsMonotoneSensitiveCoord {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (i : Fin n) : Prop :=
  x i = false ∧ IsSensitiveCoord f x i

/-- Block `B` is monotone-sensitive for `f` at `x` if all coordinates in `B` are `0` in `x` and
flipping `B` flips `f`. -/
@[expose] def IsMonotoneSensitiveBlock {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (B : Block n) : Prop :=
  (∀ i ∈ B, x i = false) ∧ IsSensitiveBlock f x B

/-- A monotone sensitive block `B` is minimal if no proper subset of `B` is monotone-sensitive. -/
@[expose] def IsMinimalMonotoneSensitiveBlock {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (B : Block n) : Prop :=
  IsMonotoneSensitiveBlock f x B ∧ ∀ C ⊂ B, ¬IsMonotoneSensitiveBlock f x C

/-- A family `F` of pairwise disjoint monotone-sensitive blocks for `f` at `x`. -/
@[expose] def IsMonotoneSensitiveFamily {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (F : Finset (Block n)) : Prop :=
  (∀ B ∈ F, IsMonotoneSensitiveBlock f x B) ∧ (F : Set (Block n)).PairwiseDisjoint id

/-- A feasible weight assignment on `Block n` supported on monotone-sensitive blocks at `x`. -/
@[expose] def IsFractionalMonotoneBlockWeight {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (b : Block n → ℝ) : Prop :=
  (∀ B, 0 ≤ b B) ∧
  (∀ B, b B ≤ 1) ∧
  (∀ B, ¬IsMonotoneSensitiveBlock f x B → b B = 0) ∧
  (∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B ≤ 1)

/-- A set `S ⊆ {i | x_i = 0}` certifying `f` on the upward cone `{y ≥ x}`. -/
@[expose] def IsMonotoneCertificate {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (S : Finset (Fin n)) : Prop :=
  (∀ i ∈ S, x i = false) ∧ ∀ y : BitString n, x ≤ y → (∀ i ∈ S, y i = false) → f y = f x

/-- Semantic characterization of `IsMonotoneSensitiveBlock`. -/
theorem isMonotoneSensitiveBlock_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {B : Block n} :
    IsMonotoneSensitiveBlock f x B ↔ (∀ i ∈ B, x i = false) ∧ IsSensitiveBlock f x B := by rfl

theorem isSensitiveCoord_restrictOnSupport_iff {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (k : Fin (n - weight x)) :
    IsSensitiveCoord (restrictOnSupport f x) (fun _ ↦ false) k ↔
      IsMonotoneSensitiveCoord f x (zeroEmb x k) := by
  simp only [isSensitiveCoord_iff, IsMonotoneSensitiveCoord, restrictOnSupport, Bool.not_false,
    embedZero_update_false, embedZero_false, zeroEmb_apply_false, true_and]

theorem isSensitiveBlock_restrictOnSupport_iff {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (B : Block (n - weight x)) :
    IsSensitiveBlock (restrictOnSupport f x) (fun _ ↦ false) B ↔
      IsMonotoneSensitiveBlock f x (B.map (zeroEmb x)) := by
  simp only [isSensitiveBlock_iff, IsMonotoneSensitiveBlock, restrictOnSupport,
    embedZero_flipBlock_false, embedZero_false]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, h⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
    exact zeroEmb_apply_false x k
  · exact And.right

/-- Pull back a subset `S ⊆ zeroCoords x` along `zeroEmb x`. -/
def pullbackZero {n : ℕ} (x : BitString n) (S : Finset (Fin n)) : Finset (Fin (n - weight x)) :=
  Finset.univ.filter fun k ↦ zeroEmb x k ∈ S

/-- Membership characterization for `pullbackZero`. -/
@[simp]
theorem mem_pullbackZero {n : ℕ} {x : BitString n} {S : Finset (Fin n)} {k : Fin (n - weight x)} :
    k ∈ pullbackZero x S ↔ zeroEmb x k ∈ S := by
  simp [pullbackZero]

theorem map_pullbackZero {n : ℕ} {x : BitString n} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, x i = false) :
    (pullbackZero x S).map (zeroEmb x) = S := by
  ext i
  simp only [Finset.mem_map, pullbackZero, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro hi
    obtain ⟨k, rfl⟩ := exists_zeroEmb_eq (hS i hi)
    exact ⟨k, hi, rfl⟩

theorem pullbackZero_map {n : ℕ} (x : BitString n) (B : Finset (Fin (n - weight x))) :
    pullbackZero x (B.map (zeroEmb x)) = B := by
  ext k
  simp [pullbackZero]

theorem card_pullbackZero {n : ℕ} {x : BitString n} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, x i = false) : (pullbackZero x S).card = S.card := by
  have h := congr_arg Finset.card (map_pullbackZero hS)
  simpa using h

theorem isCertificate_restrictOnSupport_iff {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (C : Finset (Fin (n - weight x))) :
    IsCertificate (restrictOnSupport f x) (fun _ ↦ false) C ↔
      IsMonotoneCertificate f x (C.map (zeroEmb x)) := by
  simp only [isCertificate_iff, IsMonotoneCertificate, restrictOnSupport, embedZero_false]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun y hxy hy ↦ ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
      exact zeroEmb_apply_false x k
    · obtain ⟨u, rfl⟩ := exists_embedZero_eq_of_le hxy
      apply h u
      intro k hk
      rw [← embedZero_apply_zeroEmb x u k]
      exact hy (zeroEmb x k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
  · rintro ⟨-, h⟩ u hu
    apply h (embedZero x u) (le_embedZero x u)
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    rw [embedZero_apply_zeroEmb]
    exact hu k hk

/-- Direct `Fin n` characterization of `ms(f, x)`. -/
theorem monotoneSensitivityAt_eq_card {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    monotoneSensitivityAt f x =
      (Finset.univ.filter fun i : Fin n ↦
        x i = false ∧ f (Function.update x i true) ≠ f x).card := by
  rw [monotoneSensitivityAt_eq_sensitivityAt_restrict, sensitivityAt_eq_card_sensitiveCoords,
    sensitiveCoords_eq_filter, ← Finset.card_map (zeroEmb x)]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h := (isSensitiveCoord_restrictOnSupport_iff f x k).mp hk
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [isSensitiveCoord_iff, h.1, Bool.not_false] at h2
    exact h2
  · rintro ⟨hi, hne⟩
    obtain ⟨k, rfl⟩ := exists_zeroEmb_eq hi
    refine ⟨k, (isSensitiveCoord_restrictOnSupport_iff f x k).mpr ⟨hi, ?_⟩, rfl⟩
    rw [isSensitiveCoord_iff, hi, Bool.not_false]
    exact hne

/-- Lower-bound rule for `ms(f, x)`. -/
theorem card_le_monotoneSensitivityAt {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, IsMonotoneSensitiveCoord f x i) :
    S.card ≤ monotoneSensitivityAt f x := by
  rw [monotoneSensitivityAt_eq_card]
  apply Finset.card_le_card
  intro i hi
  have h := hS i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h.1, by simpa [isSensitiveCoord_iff, h.1] using h.2⟩

/-- Lower-bound rule for `mbs(f, x)`: exhibit any family of disjoint monotone-sensitive blocks. -/
theorem card_le_monotoneBlockSensitivityAt {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {F : Finset (Block n)} (hF : IsMonotoneSensitiveFamily f x F) :
    F.card ≤ monotoneBlockSensitivityAt f x := by
  classical
  let F' : Finset (Block (n - weight x)) := F.image (pullbackZero x)
  have hF'_card : F'.card = F.card := by
    refine Finset.card_image_of_injOn fun A hA B hB hab ↦ ?_
    have hA0 := (hF.1 A hA).1
    have hB0 := (hF.1 B hB).1
    rw [← map_pullbackZero hA0, ← map_pullbackZero hB0, hab]
  have hF'_sens : IsSensitiveFamily (restrictOnSupport f x) (fun _ ↦ false) F' := by
    constructor
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      rw [isSensitiveBlock_restrictOnSupport_iff, map_pullbackZero (hF.1 B hB).1]
      exact hF.1 B hB
    · intro A' hA' B' hB' hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      have hneAB : A ≠ B := fun h ↦ hne (congrArg _ h)
      change Disjoint (pullbackZero x A) (pullbackZero x B)
      rw [Finset.disjoint_left]
      intro k hkA hkB
      simp only [pullbackZero, Finset.mem_filter, Finset.mem_univ, true_and] at hkA hkB
      exact Finset.disjoint_left.mp (hF.2 hA hB hneAB) hkA hkB
  rw [← hF'_card]
  exact card_le_blockSensitivityAt hF'_sens

/-- Attainment of `mbs(f, x)` by a family of pairwise disjoint monotone-sensitive blocks. -/
theorem exists_isMonotoneSensitiveFamily_card_eq {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    ∃ F : Finset (Block n), IsMonotoneSensitiveFamily f x F ∧
      F.card = monotoneBlockSensitivityAt f x := by
  classical
  have hne : (sensitiveFamilies (restrictOnSupport f x) (fun _ ↦ false)).Nonempty :=
    ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
  obtain ⟨F', hF'mem, hF'card⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have hF' := mem_sensitiveFamilies.mp hF'mem
  let mapEmb : Block (n - weight x) ↪ Block n :=
    ⟨fun B ↦ B.map (zeroEmb x), fun _ _ h ↦ Finset.map_injective (zeroEmb x) h⟩
  refine ⟨F'.map mapEmb, ⟨?_, ?_⟩, ?_⟩
  · intro B hB
    obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
    exact (isSensitiveBlock_restrictOnSupport_iff f x B').mp (hF'.1 B' hB')
  · intro A hA B hB hneAB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
    have hne' : A' ≠ B' := fun h ↦ hneAB (congrArg mapEmb h)
    change Disjoint (mapEmb A') (mapEmb B')
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_map.mp hiA
    obtain ⟨k2, hk2, heq⟩ := Finset.mem_map.mp hiB
    have hk : k2 = k1 := (zeroEmb x).injective heq
    exact Finset.disjoint_left.mp (hF'.2 hA' hB' hne') hk1 (hk ▸ hk2)
  · rw [Finset.card_map]
    exact hF'card.symm

/-- Every monotone-sensitive block contains a minimal monotone-sensitive block. -/
theorem exists_isMinimalMonotoneSensitiveBlock_subset {n : ℕ} {f : BooleanFunction n}
    {x : BitString n} {B : Block n} (hB : IsMonotoneSensitiveBlock f x B) :
    ∃ C ⊆ B, IsMinimalMonotoneSensitiveBlock f x C := by
  classical
  obtain ⟨C, hCmem, hCmin⟩ :=
    Finset.exists_min_image (B.powerset.filter (IsMonotoneSensitiveBlock f x)) Finset.card
      ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hB⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hCmem
  refine ⟨C, hCmem.1, hCmem.2, fun D hDC hD ↦ ?_⟩
  have hle := hCmin D (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hDC.subset.trans hCmem.1), hD⟩)
  exact not_lt_of_ge hle (Finset.card_lt_card hDC)

/-- Lower-bound rule for `fmbs(f, x)` on `Fin n`. -/
theorem sum_le_fractionalMonotoneBlockSensitivityAt {n : ℕ} {f : BooleanFunction n}
    {x : BitString n} {b : Block n → ℝ} (hb : IsFractionalMonotoneBlockWeight f x b) :
    ∑ B, b B ≤ fractionalMonotoneBlockSensitivityAt f x := by
  classical
  let b' : Block (n - weight x) → ℝ := fun B' ↦ b (B'.map (zeroEmb x))
  have hb' : IsFractionalBlockWeight (restrictOnSupport f x) (fun _ ↦ false) b' := by
    refine ⟨fun B' ↦ hb.1 _, fun B' ↦ hb.2.1 _, fun B' hB' ↦ ?_, fun k ↦ ?_⟩
    · apply hb.2.2.1
      rwa [← isSensitiveBlock_restrictOnSupport_iff]
    · calc ∑ B' ∈ Finset.univ.filter (fun B' : Block (n - weight x) ↦ k ∈ B'), b' B'
          = ∑ B ∈ (Finset.univ.filter (fun B' : Block (n - weight x) ↦ k ∈ B')).map
              ⟨fun B' ↦ B'.map (zeroEmb x), fun _ _ h ↦ Finset.map_injective _ h⟩, b B := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ zeroEmb x k ∈ B), b B := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun B _ _ ↦ hb.1 B
            intro B hB
            obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
            rw [Finset.mem_filter] at hB' ⊢
            exact ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨k, hB'.2, rfl⟩⟩
        _ ≤ 1 := hb.2.2.2 (zeroEmb x k)
  have hsum : ∑ B : Block n, b B = ∑ B' : Block (n - weight x), b' B' := by
    let mapEmb : Block (n - weight x) ↪ Block n :=
      ⟨fun B' ↦ B'.map (zeroEmb x), fun _ _ h ↦ Finset.map_injective _ h⟩
    have hsub : Finset.univ.map mapEmb ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]; rfl
    · intro B _ hBnot
      apply hb.2.2.1
      intro hBmon
      apply hBnot
      rw [Finset.mem_map]
      exact ⟨pullbackZero x B, Finset.mem_univ _, map_pullbackZero hBmon.1⟩
  rw [hsum]
  exact sum_le_fractionalBlockSensitivityAt hb'

/-- Attainment of `fmbs(f, x)` by a `Fin n`-level fractional monotone block weight assignment. -/
theorem exists_optimal_fractionalMonotoneBlockWeight {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) :
    ∃ b : Block n → ℝ, IsFractionalMonotoneBlockWeight f x b ∧
      ∑ B, b B = fractionalMonotoneBlockSensitivityAt f x := by
  classical
  obtain ⟨b', hb', hopt⟩ :=
    exists_optimal_fractionalBlockWeight (restrictOnSupport f x) (fun _ ↦ false)
  let b : Block n → ℝ := fun B ↦
    if ∀ i ∈ B, x i = false then b' (pullbackZero x B) else 0
  have hb_map : ∀ B' : Block (n - weight x), b (B'.map (zeroEmb x)) = b' B' := fun B' ↦ by
    have h0 : ∀ j ∈ B'.map (zeroEmb x), x j = false := fun j hj ↦ by
      obtain ⟨k', -, rfl⟩ := Finset.mem_map.mp hj
      exact zeroEmb_apply_false x k'
    dsimp [b]
    split_ifs with h
    · rw [pullbackZero_map]
    · exact absurd h0 h
  have hb : IsFractionalMonotoneBlockWeight f x b := by
    refine ⟨fun B ↦ by dsimp [b]; split_ifs; exacts [hb'.1 _, le_rfl],
      fun B ↦ by dsimp [b]; split_ifs; exacts [hb'.2.1 _, zero_le_one],
      fun B hB ↦ ?_, fun i ↦ ?_⟩
    · dsimp [b]
      split_ifs with h0
      · apply hb'.2.2.1
        rw [isSensitiveBlock_restrictOnSupport_iff, map_pullbackZero h0]
        exact hB
      · rfl
    · by_cases hi : x i = false
      · obtain ⟨k, rfl⟩ := exists_zeroEmb_eq hi
        let mapEmb : Block (n - weight x) ↪ Block n :=
          ⟨fun B' ↦ B'.map (zeroEmb x), fun _ _ h ↦ Finset.map_injective _ h⟩
        have hsub : (Finset.univ.filter fun B' : Block (n - weight x) ↦ k ∈ B').map mapEmb ⊆
            Finset.univ.filter fun B : Block n ↦ zeroEmb x k ∈ B := by
          intro B hB
          obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
          rw [Finset.mem_filter] at hB' ⊢
          exact ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨k, hB'.2, rfl⟩⟩
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_map]
          have hcongr : ∑ B' ∈ Finset.univ.filter (fun B' : Block (n - weight x) ↦ k ∈ B'),
              b (mapEmb B') =
              ∑ B' ∈ Finset.univ.filter (fun B' : Block (n - weight x) ↦ k ∈ B'), b' B' :=
            Finset.sum_congr rfl fun B' _ ↦ hb_map B'
          rw [hcongr]
          exact hb'.2.2.2 k
        · intro B hB hBnot
          dsimp [b]
          split_ifs with h0
          · exfalso
            apply hBnot
            rw [Finset.mem_map]
            refine ⟨pullbackZero x B, ?_, map_pullbackZero h0⟩
            rw [Finset.mem_filter] at hB ⊢
            exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.2⟩⟩
          · rfl
      · have hzero : ∀ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B = 0 := by
          intro B hB
          rw [Finset.mem_filter] at hB
          have hnot : ¬∀ j ∈ B, x j = false := fun h0 ↦ hi (h0 i hB.2)
          simp only [b, hnot, ↓reduceIte]
        rw [Finset.sum_eq_zero hzero]
        exact zero_le_one
  have hsum : ∑ B : Block n, b B = ∑ B' : Block (n - weight x), b' B' := by
    let mapEmb : Block (n - weight x) ↪ Block n :=
      ⟨fun B' ↦ B'.map (zeroEmb x), fun _ _ h ↦ Finset.map_injective _ h⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map mapEmb))]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun B' _ ↦ hb_map B'
    · intro B _ hBnot
      dsimp [b]
      split_ifs with h0
      · exfalso
        exact hBnot (Finset.mem_map.mpr
          ⟨pullbackZero x B, Finset.mem_univ _, map_pullbackZero h0⟩)
      · rfl
  exact ⟨b, hb, hsum.trans hopt⟩

/-- Upper-bound rule for `MCC(f, x)`: exhibit any monotone certificate `S ⊆ {i | x_i = 0}`. -/
theorem monotoneCertificateAt_le {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {S : Finset (Fin n)} (hS : IsMonotoneCertificate f x S) :
    monotoneCertificateAt f x ≤ S.card := by
  have hC : IsCertificate (restrictOnSupport f x) (fun _ ↦ false) (pullbackZero x S) := by
    rw [isCertificate_restrictOnSupport_iff, map_pullbackZero hS.1]
    exact hS
  exact (certificateComplexityAt_le hC).trans_eq (card_pullbackZero hS.1)

/-- Attainment of `MCC(f, x)` by a monotone certificate `S ⊆ {i | x_i = 0}`. -/
theorem exists_isMonotoneCertificate_card_eq {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ∃ S : Finset (Fin n), IsMonotoneCertificate f x S ∧
      S.card = monotoneCertificateAt f x := by
  obtain ⟨C, hC, hCcard⟩ :=
    exists_isCertificate_card_eq (restrictOnSupport f x) (fun _ ↦ false)
  refine ⟨C.map (zeroEmb x), (isCertificate_restrictOnSupport_iff f x C).mp hC, ?_⟩
  rw [Finset.card_map]
  exact hCcard

end Papers.arxiv_2406_07859
