module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Azodi, Benjamin Lienhard, Herschel
   A. Rabitz, "Measuring Entanglement by Exploiting its Anti-symmetric Nature", arXiv:2409.17236
   (v1), https://arxiv.org/abs/2409.17236v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Papers.arxiv_2409_17236.HigherOrderVolumes

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Symmetric Entanglement Measures via Elementary Symmetric Polynomials and Higher-Order Volumes

This module formalizes the representation of symmetric bipartite entanglement measures in terms of
elementary symmetric polynomials (ESPs) and collective higher-order squared volumes `|v_r|^2`,
including bounded-order representations up to order `r`, the Girard--Newton and ordinary Bell
polynomial expressions for higher-order purities `Tr(ρ_M^k)`, and the infinite Waring series
expansion of the von Neumann entropy `S_vN(ρ_M)`.

## Main declarations

- `esymm_volumes_algebraically_independent`, `symmetricPoly_exists_unique_esymm`,
  `symmetricMeasure_exists_unique_volume_poly`, `symmetricPoly_esymm_weightedDegree_le`,
  `symmetricPoly_exists_unique_esymm_of_totalDegree_le`,
  `symmetricMeasure_exists_unique_volume_poly_of_totalDegree_le`: algebraic independence of ESPs,
  unique polynomial representation of symmetric measures via higher-order squared volumes
  `|v_l|^2`, and order-`r` weighted-degree preservation (`MainV3.tex:365, 368`).
- `sum_waringTuples_eq_sum_waringTuplesUpTo`, `re_trace_pow_eq_girardWaring_esymm`,
  `re_trace_pow_eq_girardWaring_esymm_upTo`,
  `re_trace_pow_reducedDensityMatrix_eq_girardWaring_volumes`,
  `re_trace_pow_reducedDensityMatrix_eq_girardWaring_volumes_upTo`: Girard--Newton higher-order
  purity formulas in terms of `e_l` and `higherOrderVolumeSq`.
- `ordBellPoly_eq_sum_waringTuples_filter`, `sum_waringTuples_eq_sum_ordBellPoly`,
  `re_trace_pow_eq_ordBellPoly_esymm`, `re_trace_pow_reducedDensityMatrix_eq_ordBellPoly_volumes`:
  ordinary Bell polynomial formulation of higher-order purities (`MainV3.tex:374`).
- `vonNeumannWaringTerm`, `inv_mul_sum_mul_one_sub_pow_eq_waring`,
  `vonNeumannWaringTerm_eq_inv_mul_sum_eigenvalues`, `hasSum_vonNeumannEntropy_waring`,
  `vonNeumannEntropy_eq_tsum_waring`,
  `hasSum_vonNeumannEntropy_reducedDensityMatrix_volumes`,
  `vonNeumannEntropy_reducedDensityMatrix_eq_tsum_volumes`: infinite Waring series for
  von Neumann entropy (`Eq.`).

## Source correspondence

- `MainV3.tex` (`arXiv:2409.17236v1`, lines 365–381):
  - Lines 365, 368 (ESP algebraic basis & order-`r` representation):
    `esymm_volumes_algebraically_independent`, `symmetricPoly_exists_unique_esymm`,
    `symmetricMeasure_exists_unique_volume_poly`,
    `symmetricPoly_exists_unique_esymm_of_totalDegree_le`,
    `symmetricMeasure_exists_unique_volume_poly_of_totalDegree_le`.
  - Eq. (, lines 372–374): `re_trace_pow_eq_girardWaring_esymm`,
    `re_trace_pow_eq_girardWaring_esymm_upTo`,
    `re_trace_pow_reducedDensityMatrix_eq_girardWaring_volumes`,
    `re_trace_pow_reducedDensityMatrix_eq_girardWaring_volumes_upTo`,
    `sum_waringTuples_eq_sum_ordBellPoly`, `re_trace_pow_eq_ordBellPoly_esymm`,
    `re_trace_pow_reducedDensityMatrix_eq_ordBellPoly_volumes`.
  - Eq. (, line 379): `vonNeumannWaringTerm`,
    `vonNeumannWaringTerm_eq_inv_mul_sum_eigenvalues`, `hasSum_vonNeumannEntropy_waring`,
    `vonNeumannEntropy_eq_tsum_waring`,
    `hasSum_vonNeumannEntropy_reducedDensityMatrix_volumes`,
    `vonNeumannEntropy_reducedDensityMatrix_eq_tsum_volumes`.

## Formalization Notes

None.
-/

public section

namespace Finset

/-- The finite set of Girard--Waring partition multiplicity tuples `p : ℕ →₀ ℕ` supported in
`Icc 1 k` satisfying `∑ l ∈ Icc 1 k, l * p l = k`. -/
@[expose] noncomputable def waringTuples (k : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).image
    (fun f ↦ ∑ i : Fin k, Finsupp.single (i.1 + 1) (f i))).filter
    (fun p ↦ ∑ l ∈ Finset.Icc 1 k, l * p l = k)

private lemma sum_finsupp_single_shift1_apply {k : ℕ} (f : Fin k → ℕ) (l : ℕ) :
    (∑ i : Fin k, Finsupp.single (i.1 + 1) (f i)) l =
      if h : 1 ≤ l ∧ l ≤ k then f ⟨l - 1, by omega⟩ else 0 := by
  classical
  have haux : ∀ (s : Finset (Fin k)) (g : Fin k → ℕ),
      (∑ i ∈ s, Finsupp.single (i.1 + 1) (g i)) l =
        ∑ i ∈ s, (Finsupp.single (i.1 + 1) (g i)) l := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [haux]
  split_ifs with hl
  · have hi : ∀ i : Fin k,
        (Finsupp.single (i.1 + 1) (f i)) l =
          if i = ⟨l - 1, by omega⟩ then f ⟨l - 1, by omega⟩ else 0 := by
      intro i
      rw [Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exfalso; apply h2; ext; dsimp; omega
      · exfalso; apply h1; have := congrArg Fin.val h2; dsimp at this; omega
      · rfl
    simp [hi]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right_iff]
    intro heq
    exfalso
    apply hl
    have hi := i.isLt
    omega

/-- Membership characterization for `Finset.waringTuples`. -/
theorem mem_waringTuples {k : ℕ} {p : ℕ →₀ ℕ} :
    p ∈ Finset.waringTuples k ↔
      p.support ⊆ Finset.Icc 1 k ∧ ∑ l ∈ Finset.Icc 1 k, l * p l = k := by
  rw [waringTuples, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hsum⟩
    refine ⟨?_, hsum⟩
    intro l hl
    rw [Finsupp.mem_support_iff, sum_finsupp_single_shift1_apply] at hl
    split_ifs at hl with h
    · exact Finset.mem_Icc.mpr h
    · exact (hl rfl).elim
  · rintro ⟨hsupp, hsum⟩
    refine ⟨⟨fun i ↦ p (i.1 + 1), ?_, ?_⟩, hsum⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hi : i.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hterm : (i.1 + 1) * p (i.1 + 1) ≤ ∑ l ∈ Finset.Icc 1 k, l * p l :=
        Finset.single_le_sum (f := fun l ↦ l * p l) (fun _ _ ↦ Nat.zero_le _) hi
      nlinarith [show 1 ≤ i.1 + 1 by omega]
    · ext l
      rw [sum_finsupp_single_shift1_apply]
      split_ifs with hl
      · exact congrArg p (by dsimp; omega)
      · by_contra hne
        exact hl (Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr (Ne.symm hne))))

/-- The finite set of Girard--Waring partition multiplicity tuples of weight `k` supported in
`Icc 1 n`. -/
@[expose] noncomputable def waringTuplesUpTo (n k : ℕ) : Finset (ℕ →₀ ℕ) :=
  (Finset.waringTuples k).filter (fun p ↦ p.support ⊆ Finset.Icc 1 n)

/-- Definitional characterization of `Finset.waringTuplesUpTo` as a filter of
`Finset.waringTuples`. -/
theorem waringTuplesUpTo_eq_filter_waringTuples (n k : ℕ) :
    Finset.waringTuplesUpTo n k =
      (Finset.waringTuples k).filter (fun p ↦ p.support ⊆ Finset.Icc 1 n) :=
  rfl

/-- Membership characterization for `Finset.waringTuplesUpTo`. -/
theorem mem_waringTuplesUpTo {n k : ℕ} {p : ℕ →₀ ℕ} :
    p ∈ Finset.waringTuplesUpTo n k ↔
      p.support ⊆ Finset.Icc 1 n ∧ ∑ l ∈ Finset.Icc 1 n, l * p l = k := by
  rw [waringTuplesUpTo, Finset.mem_filter, mem_waringTuples]
  constructor
  · rintro ⟨⟨hsupp_k, hsum_k⟩, hsupp_n⟩
    refine ⟨hsupp_n, ?_⟩
    have hk : ∑ l ∈ Finset.Icc 1 k, l * p l = ∑ l ∈ p.support, l * p l :=
      (Finset.sum_subset hsupp_k fun l _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]).symm
    have hn : ∑ l ∈ Finset.Icc 1 n, l * p l = ∑ l ∈ p.support, l * p l :=
      (Finset.sum_subset hsupp_n fun l _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]).symm
    rw [hn, ← hk, hsum_k]
  · rintro ⟨hsupp_n, hsum_n⟩
    have hsupp_k : p.support ⊆ Finset.Icc 1 k := by
      intro l hl
      have hln := Finset.mem_Icc.mp (hsupp_n hl)
      have hpl : 1 ≤ p l := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl)
      have hterm : l * p l ≤ ∑ m ∈ Finset.Icc 1 n, m * p m :=
        Finset.single_le_sum (f := fun m ↦ m * p m) (fun _ _ ↦ Nat.zero_le _) (hsupp_n hl)
      exact Finset.mem_Icc.mpr ⟨hln.1, by nlinarith⟩
    have hk : ∑ l ∈ Finset.Icc 1 k, l * p l = ∑ l ∈ p.support, l * p l :=
      (Finset.sum_subset hsupp_k fun l _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]).symm
    have hn : ∑ l ∈ Finset.Icc 1 n, l * p l = ∑ l ∈ p.support, l * p l :=
      (Finset.sum_subset hsupp_n fun l _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]).symm
    exact ⟨⟨hsupp_k, by rw [hk, ← hn, hsum_n]⟩, hsupp_n⟩

end Finset

namespace Papers.arxiv_2409_17236

open scoped InnerProductSpace ComplexOrder TensorProduct Matrix

/-! ### Elementary Symmetric Polynomial Basis and Higher-Order Volumes -/

section ESPBasis

/-- The elementary symmetric polynomials `e_1, ..., e_n` on `MIdx` are algebraically
independent over `ℝ`, so evaluation of polynomials in `(e_1, ..., e_n)` is injective. -/
theorem esymm_volumes_algebraically_independent (MIdx : Type*) [Fintype MIdx] :
    Function.Injective (fun Q : MvPolynomial (Fin (Fintype.card MIdx)) ℝ ↦
      MvPolynomial.aeval
        (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q) := by
  intro Q₁ Q₂ hQ
  have heq : MvPolynomial.esymmAlgEquiv MIdx ℝ rfl Q₁ =
      MvPolynomial.esymmAlgEquiv MIdx ℝ rfl Q₂ := by
    apply Subtype.ext
    simpa only [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] using hQ
  exact (MvPolynomial.esymmAlgEquiv MIdx ℝ rfl).injective heq

/-- Every symmetric multivariate polynomial on `MIdx` over `ℝ` has a unique representation as
a polynomial in the first `card MIdx` elementary symmetric polynomials. -/
theorem symmetricPoly_exists_unique_esymm {MIdx : Type*} [Fintype MIdx]
    (P : MvPolynomial.symmetricSubalgebra MIdx ℝ) :
    ∃! Q : MvPolynomial (Fin (Fintype.card MIdx)) ℝ,
      P.val = MvPolynomial.aeval
        (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q := by
  refine ⟨(MvPolynomial.esymmAlgEquiv MIdx ℝ rfl).symm P, ?_, ?_⟩
  · have h := congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv MIdx ℝ rfl).apply_symm_apply P)
    simpa only [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] using h.symm
  · intro Q hQ
    apply esymm_volumes_algebraically_independent MIdx
    have h := congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv MIdx ℝ rfl).apply_symm_apply P)
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at h
    exact hQ.symm.trans h.symm

private lemma aeval_comp_esymm {MIdx : Type*} [Fintype MIdx] (f : MIdx → ℝ)
    (Q : MvPolynomial (Fin (Fintype.card MIdx)) ℝ) :
    MvPolynomial.aeval f
      (MvPolynomial.aeval
        (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q) =
      MvPolynomial.aeval
        (fun l : Fin (Fintype.card MIdx) ↦ (Finset.univ.val.map f).esymm (l.1 + 1)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p l hp =>
    simp [map_mul, hp, MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- Every symmetric polynomial of the reduced density matrix eigenvalues admits a unique
polynomial representation in the collective higher-order squared volumes `|v_l|^2`. -/
theorem symmetricMeasure_exists_unique_volume_poly
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (P : MvPolynomial.symmetricSubalgebra MIdx ℝ) :
    ∃! Q : MvPolynomial (Fin (Fintype.card MIdx)) ℝ,
      P.val = MvPolynomial.aeval
        (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q ∧
      ∀ ψ : HM ⊗[ℂ] HR,
        MvPolynomial.aeval (isHermitian_reducedDensityMatrix bM bR ψ).eigenvalues P.val =
          MvPolynomial.aeval
            (fun l : Fin (Fintype.card MIdx) ↦ higherOrderVolumeSq bM ψ (l.1 + 1)) Q := by
  obtain ⟨Q, hQ, huniq⟩ := symmetricPoly_exists_unique_esymm P
  refine ⟨Q, ⟨hQ, fun ψ ↦ ?_⟩, fun Q' hQ' ↦ huniq Q' hQ'.1⟩
  rw [hQ, aeval_comp_esymm]
  simp_rw [← higherOrderVolumeSq_eq_esymm bM bR ψ]

private lemma isHomogeneous_esymm (MIdx : Type*) [Fintype MIdx] (R : Type*) [CommSemiring R]
    (k : ℕ) : (MvPolynomial.esymm MIdx R k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht ↦ ?_
  have hcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
  have hsum : ∑ _ ∈ t, (1 : ℕ) = k := by simp [hcard]
  rw [← hsum]
  exact MvPolynomial.IsHomogeneous.prod t _ (fun _ ↦ 1) fun i _ ↦ MvPolynomial.isHomogeneous_X R i

/-- If a symmetric polynomial `P` of total degree at most `r` is represented as `aeval` of a
polynomial `Q` in the elementary symmetric polynomials `e_1, ..., e_n`, then every monomial in `Q`
has weighted degree `∑ l, (l.1 + 1) * d l ≤ r`, and every variable `l ∈ Q.vars` satisfies
`l.1 + 1 ≤ r`. -/
theorem symmetricPoly_esymm_weightedDegree_le {MIdx : Type*} [Fintype MIdx]
    (P : MvPolynomial.symmetricSubalgebra MIdx ℝ) {r : ℕ} (hdeg : P.val.totalDegree ≤ r)
    {Q : MvPolynomial (Fin (Fintype.card MIdx)) ℝ}
    (hQ : P.val = MvPolynomial.aeval
      (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q) :
    (∀ d ∈ Q.support, ∑ l : Fin (Fintype.card MIdx), (l.1 + 1) * d l ≤ r) ∧
      (∀ l ∈ Q.vars, l.1 + 1 ≤ r) := by
  let Φ : MvPolynomial (Fin (Fintype.card MIdx)) ℝ →ₐ[ℝ] MvPolynomial MIdx ℝ :=
    MvPolynomial.aeval (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1))
  let w : (Fin (Fintype.card MIdx) →₀ ℕ) → ℕ :=
    fun d ↦ ∑ l : Fin (Fintype.card MIdx), (l.1 + 1) * d l
  have hhom_mono : ∀ (d : Fin (Fintype.card MIdx) →₀ ℕ) (c : ℝ),
      (Φ (MvPolynomial.monomial d c)).IsHomogeneous (w d) := by
    intro d c
    rw [show Φ (MvPolynomial.monomial d c) =
        MvPolynomial.C c * d.prod fun l k ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1) ^ k from by
      simpa [Φ, MvPolynomial.algebraMap_eq] using MvPolynomial.aeval_monomial
        (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) d c]
    have hprod_hom :
        (d.prod fun l k ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1) ^ k).IsHomogeneous (w d) := by
      have hsub : ∑ l ∈ d.support, (l.1 + 1) * d l = w d :=
        Finset.sum_subset (Finset.subset_univ d.support) fun l _ hnot ↦ by
          simp [Finsupp.notMem_support_iff.mp hnot]
      rw [← hsub]
      refine MvPolynomial.IsHomogeneous.prod d.support _ (fun l ↦ (l.1 + 1) * d l) fun l _ ↦ ?_
      exact (isHomogeneous_esymm MIdx ℝ (l.1 + 1)).pow (d l)
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C MIdx c).mul hprod_hom
  let Qcomp : ℕ → MvPolynomial (Fin (Fintype.card MIdx)) ℝ :=
    fun m ↦ ∑ d ∈ Q.support with w d = m, MvPolynomial.monomial d (Q.coeff d)
  have hhom_comp : ∀ m : ℕ, (Φ (Qcomp m)).IsHomogeneous m := by
    intro m
    dsimp [Qcomp]
    rw [map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ m fun d hd ↦ ?_
    rw [Finset.mem_filter] at hd
    rw [← hd.2]
    exact hhom_mono d (Q.coeff d)
  let M : ℕ := Q.support.sup w
  have hQ_decomp : Q = ∑ m ∈ Finset.range (M + 1), Qcomp m := by
    have hmap : ∀ d ∈ Q.support, w d ∈ Finset.range (M + 1) := fun d hd ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := w) hd))
    have hfib := Finset.sum_fiberwise_of_maps_to hmap fun d ↦ MvPolynomial.monomial d (Q.coeff d)
    have hsum_q : ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d) = Q := by
      ext d
      rw [MvPolynomial.coeff_sum]
      by_cases hd : d ∈ Q.support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro c _ hcd; simp [MvPolynomial.coeff_monomial, hcd]
        · intro hnot; exact (hnot hd).elim
      · have hc0 : Q.coeff d = 0 := Finsupp.notMem_support_iff.mp (by simpa using hd)
        rw [hc0, Finset.sum_eq_zero]
        intro c hc
        have hcd : c ≠ d := fun h ↦ hd (h ▸ hc)
        simp [MvPolynomial.coeff_monomial, hcd]
    exact (hfib.trans hsum_q).symm
  have hw_le : ∀ d ∈ Q.support, w d ≤ r := by
    intro d₀ hd₀
    by_contra hnot
    have hw_lt : r < w d₀ := Nat.lt_of_not_ge hnot
    have hcomp_eq : MvPolynomial.homogeneousComponent (w d₀) P.val = Φ (Qcomp (w d₀)) := by
      conv_lhs => rw [hQ, hQ_decomp, map_sum, map_sum]
      have hmem : w d₀ ∈ Finset.range (M + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := w) hd₀))
      rw [Finset.sum_eq_single (w d₀)]
      · exact MvPolynomial.homogeneousComponent_eq_self (hhom_comp (w d₀))
      · intro m _ hm
        rw [MvPolynomial.homogeneousComponent_of_mem
            ((MvPolynomial.mem_homogeneousSubmodule m _).mpr (hhom_comp m)),
          ite_eq_right (Ne.symm hm)]
      · intro hmiss; exact (hmiss hmem).elim
    have hzero_lhs : MvPolynomial.homogeneousComponent (w d₀) P.val = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero (w d₀) P.val (lt_of_le_of_lt hdeg hw_lt)
    have hΦ0 : Φ (Qcomp (w d₀)) = Φ 0 := by
      rw [← hcomp_eq, hzero_lhs, map_zero]
    have hQ0 : Qcomp (w d₀) = 0 := esymm_volumes_algebraically_independent MIdx hΦ0
    have hcoeff0 : (Qcomp (w d₀)).coeff d₀ = 0 := by
      rw [hQ0]
      rfl
    have hcoeff_eq : (Qcomp (w d₀)).coeff d₀ = Q.coeff d₀ := by
      dsimp [Qcomp]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d₀]
      · simp
      · intro c _ hcd; simp [MvPolynomial.coeff_monomial, hcd]
      · intro hmiss
        exfalso
        exact hmiss (Finset.mem_filter.mpr ⟨hd₀, rfl⟩)
    rw [hcoeff_eq] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hd₀) hcoeff0
  refine ⟨hw_le, fun l hl ↦ ?_⟩
  rcases (MvPolynomial.mem_vars_iff_mem_support (R := ℝ) (p := Q) l).mp hl with ⟨d, hd, hld⟩
  have hdl_pos : 1 ≤ d l := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hld)
  have hterm_le : (l.1 + 1) * d l ≤ w d :=
    Finset.single_le_sum (f := fun i : Fin (Fintype.card MIdx) ↦ (i.1 + 1) * d i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  have hmul_le : l.1 + 1 ≤ (l.1 + 1) * d l := Nat.le_mul_of_pos_right _ hdl_pos
  exact hmul_le.trans (hterm_le.trans (hw_le d hd))

/-- Every symmetric polynomial `P` on `MIdx` of total degree at most `r` has a unique
representation as a polynomial in the first `min r (card MIdx)` elementary symmetric polynomials
`e_1, ..., e_{min r n}`. -/
theorem symmetricPoly_exists_unique_esymm_of_totalDegree_le {MIdx : Type*} [Fintype MIdx]
    (P : MvPolynomial.symmetricSubalgebra MIdx ℝ) {r : ℕ} (hdeg : P.val.totalDegree ≤ r) :
    ∃! Q₀ : MvPolynomial (Fin (min r (Fintype.card MIdx))) ℝ,
      P.val = MvPolynomial.aeval
        (fun l : Fin (min r (Fintype.card MIdx)) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q₀ := by
  let k : ℕ := min r (Fintype.card MIdx)
  let f : Fin k → Fin (Fintype.card MIdx) := Fin.castLE (min_le_right r (Fintype.card MIdx))
  have hf_inj : Function.Injective f := Fin.castLE_injective (min_le_right r (Fintype.card MIdx))
  obtain ⟨Q, hQ, _⟩ := symmetricPoly_exists_unique_esymm P
  have hvars : ∀ l ∈ Q.vars, l.1 + 1 ≤ r :=
    (symmetricPoly_esymm_weightedDegree_le P hdeg hQ).2
  let g : Fin (Fintype.card MIdx) → MvPolynomial (Fin k) ℝ :=
    fun l ↦ if h : l.1 < k then MvPolynomial.X ⟨l.1, h⟩ else 0
  let Q₀ : MvPolynomial (Fin k) ℝ := MvPolynomial.aeval g Q
  have hrename : MvPolynomial.rename f Q₀ = Q := by
    have hQsum : Q = ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d) := by
      ext d
      rw [MvPolynomial.coeff_sum]
      by_cases hd : d ∈ Q.support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro c _ hcd; simp [MvPolynomial.coeff_monomial, hcd]
        · intro hnot; exact (hnot hd).elim
      · have hc0 : Q.coeff d = 0 := Finsupp.notMem_support_iff.mp (by simpa using hd)
        rw [hc0, Finset.sum_eq_zero]
        intro c hc
        have hcd : c ≠ d := fun h ↦ hd (h ▸ hc)
        simp [MvPolynomial.coeff_monomial, hcd]
    conv_lhs => rw [show Q₀ = MvPolynomial.aeval g Q from rfl, hQsum, map_sum, map_sum]
    conv_rhs => rw [hQsum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.aeval_monomial, map_mul, MvPolynomial.rename_eq_aeval,
      AlgHom.commutes]
    have hprod : (MvPolynomial.aeval (MvPolynomial.X ∘ f) :
          MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin (Fintype.card MIdx)) ℝ)
        (d.prod fun l m ↦ g l ^ m) = d.prod fun l m ↦ MvPolynomial.X l ^ m := by
      rw [Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl_vars : l ∈ Q.vars :=
        (MvPolynomial.mem_vars_iff_mem_support (R := ℝ) (p := Q) l).mpr ⟨d, hd, hl⟩
      have hlr : l.1 + 1 ≤ r := hvars l hl_vars
      have hlk : l.1 < k := Nat.lt_min.mpr ⟨by omega, l.isLt⟩
      have hcast : f ⟨l.1, hlk⟩ = l := Fin.ext rfl
      dsimp only [g]
      rw [dite_eq_left hlk, map_pow, MvPolynomial.aeval_X, Function.comp_apply, hcast]
    rw [hprod, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  refine ⟨Q₀, ?_, fun Q₁ hQ₁ ↦ ?_⟩
  · dsimp only
    have hae :
        MvPolynomial.aeval (fun l : Fin k ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q₀ =
          MvPolynomial.aeval
            (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1))
            (MvPolynomial.rename f Q₀) := by
      rw [MvPolynomial.aeval_rename]
      rfl
    rw [hae, hrename, ← hQ]
  · dsimp only at hQ₁
    have hQ₀_eq :
        P.val = MvPolynomial.aeval
          (fun l : Fin k ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q₀ := by
      have hae :
          MvPolynomial.aeval (fun l : Fin k ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q₀ =
            MvPolynomial.aeval
              (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1))
              (MvPolynomial.rename f Q₀) := by
        rw [MvPolynomial.aeval_rename]
        rfl
      rw [hae, hrename, ← hQ]
    have heq_ren : MvPolynomial.rename f Q₁ = MvPolynomial.rename f Q₀ := by
      apply esymm_volumes_algebraically_independent MIdx
      change MvPolynomial.aeval
          (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1))
          (MvPolynomial.rename f Q₁) =
        MvPolynomial.aeval
          (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1))
          (MvPolynomial.rename f Q₀)
      rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
      change MvPolynomial.aeval (fun l : Fin k ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q₁ =
        MvPolynomial.aeval (fun l : Fin k ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q₀
      exact hQ₁.symm.trans hQ₀_eq
    exact MvPolynomial.rename_injective f hf_inj heq_ren

/-- Order-`r` ESP representation when `r ≤ Fintype.card MIdx`: every symmetric polynomial `P` of
total degree at most `r` has a unique representation as a polynomial in `e_1, ..., e_r`. -/
theorem symmetricPoly_exists_unique_esymm_of_totalDegree_le_of_le {MIdx : Type*} [Fintype MIdx]
    (P : MvPolynomial.symmetricSubalgebra MIdx ℝ) {r : ℕ} (hdeg : P.val.totalDegree ≤ r)
    (hr : r ≤ Fintype.card MIdx) :
    ∃! Q : MvPolynomial (Fin r) ℝ,
      P.val = MvPolynomial.aeval
        (fun l : Fin r ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q := by
  have heq : min r (Fintype.card MIdx) = r := min_eq_left hr
  let e : Fin r ≃ Fin (min r (Fintype.card MIdx)) := Fin.castOrderIso heq.symm |>.toEquiv
  obtain ⟨Q₀, hQ₀, huniq⟩ := symmetricPoly_exists_unique_esymm_of_totalDegree_le P hdeg
  refine ⟨MvPolynomial.rename e.symm Q₀, ?_, fun Q₁ hQ₁ ↦ ?_⟩
  · dsimp only
    rw [MvPolynomial.aeval_rename]
    convert hQ₀ using 2
    ext l
    simp [e]
  · dsimp only at hQ₁
    have hQ₁' : P.val = MvPolynomial.aeval
        (fun l : Fin (min r (Fintype.card MIdx)) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1))
        (MvPolynomial.rename e Q₁) := by
      rw [MvPolynomial.aeval_rename]
      convert hQ₁ using 2
      ext l
      simp [e]
    have hren : MvPolynomial.rename e Q₁ = Q₀ := huniq _ hQ₁'
    rw [← hren, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id]
    rfl

/-- Every symmetric polynomial entanglement measure of total degree at most `r` has a unique
polynomial representation in the first `min r (card MIdx)` collective higher-order squared
volumes `|v_1|^2, ..., |v_{min r n}|^2`. -/
theorem symmetricMeasure_exists_unique_volume_poly_of_totalDegree_le
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (P : MvPolynomial.symmetricSubalgebra MIdx ℝ) {r : ℕ} (hdeg : P.val.totalDegree ≤ r) :
    ∃! Q : MvPolynomial (Fin (min r (Fintype.card MIdx))) ℝ,
      P.val = MvPolynomial.aeval
        (fun l : Fin (min r (Fintype.card MIdx)) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1)) Q ∧
      ∀ ψ : HM ⊗[ℂ] HR,
        MvPolynomial.aeval (isHermitian_reducedDensityMatrix bM bR ψ).eigenvalues P.val =
          MvPolynomial.aeval
            (fun l : Fin (min r (Fintype.card MIdx)) ↦ higherOrderVolumeSq bM ψ (l.1 + 1)) Q := by
  let f : Fin (min r (Fintype.card MIdx)) → Fin (Fintype.card MIdx) :=
    Fin.castLE (min_le_right r (Fintype.card MIdx))
  obtain ⟨Q, hQ, huniq⟩ := symmetricPoly_exists_unique_esymm_of_totalDegree_le P hdeg
  refine ⟨Q, ⟨hQ, fun ψ ↦ ?_⟩, fun Q' hQ' ↦ huniq Q' hQ'.1⟩
  have hae : P.val = MvPolynomial.aeval
      (fun l : Fin (Fintype.card MIdx) ↦ MvPolynomial.esymm MIdx ℝ (l.1 + 1))
      (MvPolynomial.rename f Q) := by
    rw [MvPolynomial.aeval_rename]
    exact hQ
  rw [hae, aeval_comp_esymm, MvPolynomial.aeval_rename]
  exact congrArg (fun g ↦ MvPolynomial.aeval g Q)
    (funext fun l ↦ (higherOrderVolumeSq_eq_esymm bM bR ψ (l.1 + 1)).symm)

end ESPBasis

/-! ### Girard--Newton Higher-Order Purities -/

section GirardNewtonPurities

open scoped Nat

/-- Restricting a Girard--Waring partition sum to partitions supported in `Icc 1 n` when
`e l = 0` for `l > n`. -/
theorem sum_waringTuples_eq_sum_waringTuplesUpTo {K : Type*} [Field K] [CharZero K]
    (e : ℕ → K) (n k : ℕ) (he : ∀ l, n < l → e l = 0) :
    ∑ p ∈ Finset.waringTuples k,
      (((∑ l ∈ Finset.Icc 1 k, p l - 1)! : K) *
        ∏ l ∈ Finset.Icc 1 k, (-e l) ^ p l / ((p l)! : K)) =
    ∑ p ∈ Finset.waringTuplesUpTo n k,
      (((∑ l ∈ Finset.Icc 1 n, p l - 1)! : K) *
        ∏ l ∈ Finset.Icc 1 n, (-e l) ^ p l / ((p l)! : K)) := by
  rw [Finset.waringTuplesUpTo_eq_filter_waringTuples, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_supp : p.support ⊆ Finset.Icc 1 k := (Finset.mem_waringTuples.mp hp).1
  by_cases hsub : p.support ⊆ Finset.Icc 1 n
  · rw [ite_eq_left hsub]
    have hsum_k : ∑ l ∈ Finset.Icc 1 k, p l = ∑ l ∈ p.support, p l :=
      (Finset.sum_subset hp_supp fun l _ hnot ↦ Finsupp.notMem_support_iff.mp hnot).symm
    have hsum_n : ∑ l ∈ Finset.Icc 1 n, p l = ∑ l ∈ p.support, p l :=
      (Finset.sum_subset hsub fun l _ hnot ↦ Finsupp.notMem_support_iff.mp hnot).symm
    have hprod_k :
        ∏ l ∈ Finset.Icc 1 k, (-e l) ^ p l / ((p l)! : K) =
          ∏ l ∈ p.support, (-e l) ^ p l / ((p l)! : K) :=
      (Finset.prod_subset hp_supp fun l _ hnot ↦ by
        simp [Finsupp.notMem_support_iff.mp hnot]).symm
    have hprod_n :
        ∏ l ∈ Finset.Icc 1 n, (-e l) ^ p l / ((p l)! : K) =
          ∏ l ∈ p.support, (-e l) ^ p l / ((p l)! : K) :=
      (Finset.prod_subset hsub fun l _ hnot ↦ by
        simp [Finsupp.notMem_support_iff.mp hnot]).symm
    rw [hsum_k, hsum_n, hprod_k, hprod_n]
  · rw [ite_eq_right hsub]
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨l, hl_supp, hl_not⟩
    have hl_k : l ∈ Finset.Icc 1 k := hp_supp hl_supp
    have hlt : n < l := by
      rw [Finset.mem_Icc] at hl_k hl_not
      omega
    have hpl : p l ≠ 0 := Finsupp.mem_support_iff.mp hl_supp
    have hzero : (-e l) ^ p l / ((p l)! : K) = 0 := by
      rw [he l hlt, neg_zero, zero_pow hpl, zero_div]
    rw [Finset.prod_eq_zero hl_k hzero, mul_zero]

private lemma sum_finsupp_single_nat_apply (s : Finset ℕ) (f : ℕ → ℕ) (l : ℕ) :
    (∑ m ∈ s, Finsupp.single m (f m)) l = if l ∈ s then f l else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
    rcases eq_or_ne a l with rfl | hne
    · simp [ha]
    · simp [Finset.mem_insert, hne, hne.symm]

/-- Ordinary Bell polynomial identity (`MainV3.tex:374`): over a characteristic-zero field `K`,
`ordBellPoly k j x` equals the sum over Waring partition tuples `p ∈ waringTuples k` of fixed
length `∑ l ∈ Icc 1 k, p l = j` of `(j! : K) * ∏ l ∈ Icc 1 k, x l ^ p l / ((p l)! : K)`. -/
theorem ordBellPoly_eq_sum_waringTuples_filter {K : Type*} [Field K] [CharZero K]
    (x : ℕ → K) (k j : ℕ) :
    ordBellPoly k j x =
      ∑ p ∈ (Finset.waringTuples k).filter (fun p ↦ ∑ l ∈ Finset.Icc 1 k, p l = j),
        (j ! : K) * ∏ l ∈ Finset.Icc 1 k, x l ^ p l / ((p l)! : K) := by
  rw [← Polynomial.coeff_pow_sum_Icc_of_le x (le_rfl : k ≤ k) j, Finset.sum_pow_eq_sum_piAntidiag]
  have hterm : ∀ f : ℕ → ℕ,
      (Nat.multinomial (Finset.Icc 1 k) f : Polynomial K) *
          ∏ m ∈ Finset.Icc 1 k, (Polynomial.C (x m) * Polynomial.X ^ m) ^ f m =
        Polynomial.C
            ((Nat.multinomial (Finset.Icc 1 k) f : K) * ∏ m ∈ Finset.Icc 1 k, x m ^ f m) *
          Polynomial.X ^ (∑ m ∈ Finset.Icc 1 k, m * f m) := by
    intro f
    have hprod :
        ∏ m ∈ Finset.Icc 1 k, (Polynomial.C (x m) * Polynomial.X ^ m) ^ f m =
          Polynomial.C (∏ m ∈ Finset.Icc 1 k, x m ^ f m) *
            Polynomial.X ^ (∑ m ∈ Finset.Icc 1 k, m * f m) := by
      have h1 :
          ∏ m ∈ Finset.Icc 1 k, (Polynomial.C (x m) * Polynomial.X ^ m) ^ f m =
            ∏ m ∈ Finset.Icc 1 k, Polynomial.C (x m ^ f m) * Polynomial.X ^ (m * f m) := by
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        rw [mul_pow, ← map_pow, ← pow_mul]
      rw [h1, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul]
  calc
    (∑ f ∈ (Finset.Icc 1 k).piAntidiag j,
        (Nat.multinomial (Finset.Icc 1 k) f : Polynomial K) *
          ∏ m ∈ Finset.Icc 1 k, (Polynomial.C (x m) * Polynomial.X ^ m) ^ f m).coeff k
      = ∑ f ∈ (Finset.Icc 1 k).piAntidiag j,
          (Polynomial.C
              ((Nat.multinomial (Finset.Icc 1 k) f : K) * ∏ m ∈ Finset.Icc 1 k, x m ^ f m) *
            Polynomial.X ^ (∑ m ∈ Finset.Icc 1 k, m * f m)).coeff k := by
          rw [← Polynomial.lcoeff_apply, map_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Polynomial.lcoeff_apply, hterm f]
    _ = ∑ f ∈ (Finset.Icc 1 k).piAntidiag j,
          if k = ∑ m ∈ Finset.Icc 1 k, m * f m then
            (Nat.multinomial (Finset.Icc 1 k) f : K) * ∏ m ∈ Finset.Icc 1 k, x m ^ f m
          else 0 := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          exact Polynomial.coeff_C_mul_X_pow _ _ _
    _ = ∑ f ∈ ((Finset.Icc 1 k).piAntidiag j).filter (fun f ↦ ∑ m ∈ Finset.Icc 1 k, m * f m = k),
          (Nat.multinomial (Finset.Icc 1 k) f : K) * ∏ m ∈ Finset.Icc 1 k, x m ^ f m := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · rfl
    _ = ∑ p ∈ (Finset.waringTuples k).filter (fun p ↦ ∑ l ∈ Finset.Icc 1 k, p l = j),
          (j ! : K) * ∏ l ∈ Finset.Icc 1 k, x l ^ p l / ((p l)! : K) := by
          refine Finset.sum_bij' (fun f _ ↦ ∑ l ∈ Finset.Icc 1 k, Finsupp.single l (f l))
            (fun p _ ↦ (p : ℕ → ℕ)) ?_ ?_ ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hf
            rcases hf with ⟨⟨hsum_j, _⟩, hsum_k⟩
            have hval : ∀ l ∈ Finset.Icc 1 k,
                (∑ m ∈ Finset.Icc 1 k, Finsupp.single m (f m)) l = f l := fun l hl ↦ by
              rw [sum_finsupp_single_nat_apply, ite_eq_left hl]
            have hsupp : (∑ m ∈ Finset.Icc 1 k, Finsupp.single m (f m)).support ⊆
                Finset.Icc 1 k := by
              intro l hl
              rw [Finsupp.mem_support_iff, sum_finsupp_single_nat_apply] at hl
              by_contra hnot
              rw [ite_eq_right hnot] at hl
              exact hl rfl
            rw [Finset.mem_filter, Finset.mem_waringTuples]
            refine ⟨⟨hsupp, ?_⟩, ?_⟩
            · rw [Finset.sum_congr rfl fun l hl ↦ by rw [hval l hl]]
              exact hsum_k
            · rw [Finset.sum_congr rfl fun l hl ↦ hval l hl]
              exact hsum_j
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_waringTuples, Finset.mem_piAntidiag] at hp ⊢
            rcases hp with ⟨⟨hsupp, hsum_k⟩, hsum_j⟩
            refine ⟨⟨hsum_j, fun l hl ↦ hsupp (Finsupp.mem_support_iff.mpr hl)⟩, hsum_k⟩
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hf
            ext l
            change (∑ m ∈ Finset.Icc 1 k, Finsupp.single m (f m)) l = f l
            rw [sum_finsupp_single_nat_apply]
            split_ifs with hl
            · rfl
            · symm
              by_contra hne
              exact hl (hf.1.2 l hne)
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_waringTuples] at hp
            ext l
            rw [sum_finsupp_single_nat_apply]
            split_ifs with hl
            · rfl
            · symm
              by_contra hne
              exact hl (hp.1.1 (Finsupp.mem_support_iff.mpr hne))
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hf
            have hval : ∀ l ∈ Finset.Icc 1 k,
                (∑ m ∈ Finset.Icc 1 k, Finsupp.single m (f m)) l = f l := fun l hl ↦ by
              rw [sum_finsupp_single_nat_apply, ite_eq_left hl]
            have hprod_eq :
                ∏ l ∈ Finset.Icc 1 k,
                    x l ^ (∑ m ∈ Finset.Icc 1 k, Finsupp.single m (f m)) l /
                      (((∑ m ∈ Finset.Icc 1 k, Finsupp.single m (f m)) l)! : K) =
                  (∏ l ∈ Finset.Icc 1 k, x l ^ f l) /
                    (∏ l ∈ Finset.Icc 1 k, ((f l)! : K)) := by
              rw [← Finset.prod_div_distrib]
              refine Finset.prod_congr rfl fun l hl ↦ ?_
              rw [hval l hl]
            rw [hprod_eq]
            have hspec : (∏ l ∈ Finset.Icc 1 k, ((f l)! : K)) *
                (Nat.multinomial (Finset.Icc 1 k) f : K) = (j ! : K) := by
              exact_mod_cast (Nat.multinomial_spec (Finset.Icc 1 k) f).trans (by rw [hf.1.1])
            have hden : (∏ l ∈ Finset.Icc 1 k, ((f l)! : K)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hden]
            rw [← hspec]
            ring

/-- Reindexing the Girard--Waring partition sum as a sum over partition lengths `j ∈ Icc 1 k` of
`(j : K)⁻¹ * ordBellPoly k j (fun l ↦ -e l)`. -/
theorem sum_waringTuples_eq_sum_ordBellPoly {K : Type*} [Field K] [CharZero K]
    (e : ℕ → K) {k : ℕ} (hk : 1 ≤ k) :
    ∑ p ∈ Finset.waringTuples k,
      (((∑ l ∈ Finset.Icc 1 k, p l - 1)! : K) *
        ∏ l ∈ Finset.Icc 1 k, (-e l) ^ p l / ((p l)! : K)) =
    ∑ j ∈ Finset.Icc 1 k, (j : K)⁻¹ * ordBellPoly k j (fun l ↦ -e l) := by
  have hmaps : ∀ p ∈ Finset.waringTuples k,
      (∑ l ∈ Finset.Icc 1 k, p l) ∈ Finset.Icc 1 k := by
    intro p hp
    rw [Finset.mem_waringTuples] at hp
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have h0 : ∑ l ∈ Finset.Icc 1 k, p l = 0 := by omega
      have hp0 : ∀ l ∈ Finset.Icc 1 k, p l = 0 := fun l hl ↦
        Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl)
      have hsum0 : ∑ l ∈ Finset.Icc 1 k, l * p l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by rw [hp0 l hl, mul_zero]
      omega
    · calc ∑ l ∈ Finset.Icc 1 k, p l
          ≤ ∑ l ∈ Finset.Icc 1 k, l * p l := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            exact Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hl).1
        _ = k := hp.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj_ne : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : ((j - 1)! : K) = (j : K)⁻¹ * (j ! : K) := by
    have hnat : (j ! : K) = (j : K) * ((j - 1)! : K) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : j ≠ 0)).symm
    field_simp [hj_ne]
    rw [mul_comm, ← hnat]
  rw [ordBellPoly_eq_sum_waringTuples_filter (fun l ↦ -e l) k j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  rw [hp.2, hfac, mul_assoc]

private lemma ordBellPoly_neg_one_pow_mul {K : Type*} [CommRing K] (x : ℕ → K) (k j : ℕ) :
    ordBellPoly k j (fun l ↦ (-1 : K) ^ l * x l) = (-1 : K) ^ k * ordBellPoly k j x := by
  induction j generalizing k with
  | zero => cases k <;> simp
  | succ j ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ k + 1 := (Finset.mem_Icc.mp hm).2
      rw [ih (k + 1 - m)]
      have hpow : (-1 : K) ^ m * (-1 : K) ^ (k + 1 - m) = (-1 : K) ^ (k + 1) := by
        rw [← pow_add, Nat.add_sub_of_le hm_le]
      calc (-1 : K) ^ m * x m * ((-1 : K) ^ (k + 1 - m) * ordBellPoly (k + 1 - m) j x)
          = ((-1 : K) ^ m * (-1 : K) ^ (k + 1 - m)) * (x m * ordBellPoly (k + 1 - m) j x) := by
            ring
        _ = (-1 : K) ^ (k + 1) * (x m * ordBellPoly (k + 1 - m) j x) := by rw [hpow]

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    (1 - a) * ∑ i ∈ Finset.range n, a ^ i = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma ordBellPoly_logDeriv_recurrence {K : Type*} [Field K] [CharZero K]
    (z : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * ∑ j ∈ Finset.Icc 1 n, (j : K)⁻¹ * ordBellPoly n j z =
      (n : K) * z n +
        ∑ m ∈ Finset.Icc 1 (n - 1),
          z m * (((n - m : ℕ) : K) *
            ∑ j ∈ Finset.Icc 1 (n - m), (j : K)⁻¹ * ordBellPoly (n - m) j z) := by
  let A : Polynomial K := ∑ m ∈ Finset.Icc 1 n, Polynomial.C (z m) * Polynomial.X ^ m
  let L : Polynomial K := ∑ j ∈ Finset.Icc 1 n, Polynomial.C ((j : K)⁻¹) * A ^ j
  have hA_coeff : ∀ r : ℕ, A.coeff r = if r ∈ Finset.Icc 1 n then z r else 0 := by
    intro r
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hr : r ∈ Finset.Icc 1 n
    · rw [ite_eq_left hr, Finset.sum_eq_single r]
      · simp
      · intro m _ hmr; simp [Ne.symm hmr]
      · intro hnot; exact (hnot hr).elim
    · rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : r ≠ m := fun h ↦ hr (h ▸ hm)
      simp [hne]
  have hA_dvd : Polynomial.X ∣ A := by
    rw [Polynomial.X_dvd_iff, hA_coeff 0]
    simp
  have hL_deriv : Polynomial.derivative L =
      Polynomial.derivative A * ∑ i ∈ Finset.range n, A ^ i := by
    have hstep : Polynomial.derivative L =
        ∑ j ∈ Finset.Icc 1 n, Polynomial.derivative A * A ^ (j - 1) := by
      simp only [L, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hj_ne,
        map_one, one_mul, mul_comm (A ^ (j - 1))]
    rw [hstep, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij' (fun j ↦ j - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro j hj; exact Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1
    · intro i _; exact Nat.add_sub_cancel i 1
    · intro _ _; rfl
  have hpoly : (1 - A) * Polynomial.derivative L =
      Polynomial.derivative A - Polynomial.derivative A * A ^ n := by
    rw [hL_deriv]
    calc (1 - A) * (Polynomial.derivative A * ∑ i ∈ Finset.range n, A ^ i)
        = Polynomial.derivative A * ((1 - A) * ∑ i ∈ Finset.range n, A ^ i) := by ring
      _ = Polynomial.derivative A * (1 - A ^ n) := by rw [one_sub_mul_geom_sum]
      _ = Polynomial.derivative A - Polynomial.derivative A * A ^ n := by ring
  have hcoeff_eq := congrArg (fun p : Polynomial K ↦ p.coeff (n - 1)) hpoly
  have hrem : (Polynomial.derivative A * A ^ n).coeff (n - 1) = 0 := by
    have hdvd : Polynomial.X ^ n ∣ Polynomial.derivative A * A ^ n :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA_dvd n) _
    exact (Polynomial.X_pow_dvd_iff.mp hdvd) (n - 1) (by omega)
  have hA'_coeff : (Polynomial.derivative A).coeff (n - 1) = (n : K) * z n := by
    have hcast : ((n - 1 : ℕ) : K) + 1 = (n : K) := by
      exact_mod_cast Nat.sub_add_cancel hn
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hA_coeff n,
      ite_eq_left (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩), mul_comm, hcast]
  have hL'_coeff : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      (Polynomial.derivative L).coeff (r - 1) =
        (r : K) * ∑ j ∈ Finset.Icc 1 r, (j : K)⁻¹ * ordBellPoly r j z := by
    intro r hr1 hrn
    have hcast : ((r - 1 : ℕ) : K) + 1 = (r : K) := by
      exact_mod_cast Nat.sub_add_cancel hr1
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hr1, mul_comm, hcast]
    congr 1
    rw [← Polynomial.lcoeff_apply, map_sum]
    have hterm : ∑ j ∈ Finset.Icc 1 n,
        (Polynomial.C ((j : K)⁻¹) * A ^ j).coeff r =
        ∑ j ∈ Finset.Icc 1 n, (j : K)⁻¹ * ordBellPoly r j z := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_pow_sum_Icc_of_le z hrn j]
    simp_rw [Polynomial.lcoeff_apply]
    rw [hterm]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hrn) fun j hj hnot ↦ ?_
    have hj_gt : r < j := by
      rw [Finset.mem_Icc] at hj hnot
      omega
    rw [ordBellPoly_eq_zero_of_lt hj_gt, mul_zero]
  have hmul_coeff : (A * Polynomial.derivative L).coeff (n - 1) =
      ∑ m ∈ Finset.Icc 1 (n - 1),
        z m * (((n - m : ℕ) : K) *
          ∑ j ∈ Finset.Icc 1 (n - m), (j : K)⁻¹ * ordBellPoly (n - m) j z) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m r ↦ A.coeff m * (Polynomial.derivative L).coeff r) (n - 1)]
    rw [Finset.sum_range_succ', hA_coeff 0]
    simp only [Finset.mem_Icc, nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, zero_mul,
      add_zero]
    refine Finset.sum_nbij' (fun i ↦ i + 1) (fun m ↦ m - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro i _; exact Nat.add_sub_cancel i 1
    · intro m hm; exact Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1
    · intro i hi
      rw [Finset.mem_range] at hi
      have hmem : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hA_coeff (i + 1), ite_eq_left hmem]
      have hsub : n - 1 - (i + 1) = n - (i + 1) - 1 := by omega
      rw [hsub, hL'_coeff (n - (i + 1)) (by omega) (by omega)]
  rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_sub, hrem, sub_zero,
    hA'_coeff, hL'_coeff n hn le_rfl, hmul_coeff] at hcoeff_eq
  exact eq_add_of_sub_eq hcoeff_eq

private lemma sum_pow_eq_ordBellPoly_logDeriv {σ K : Type*} [Fintype σ] [Field K]
    [CharZero K] (x : σ → K) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : σ, x j ^ k =
      (k : K) * ∑ j ∈ Finset.Icc 1 k, (j : K)⁻¹ *
        ordBellPoly k j (fun l ↦ (-1 : K) ^ (l - 1) * (Finset.univ.val.map x).esymm l) := by
  let s : Multiset K := Finset.univ.val.map x
  let e : ℕ → K := fun l ↦ s.esymm l
  let z : ℕ → K := fun l ↦ (-1 : K) ^ (l - 1) * e l
  change ∑ j : σ, x j ^ k = (k : K) * ∑ j ∈ Finset.Icc 1 k, (j : K)⁻¹ * ordBellPoly k j z
  revert hk
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hQ := ordBellPoly_logDeriv_recurrence z hn
    have hnewt := Multiset.mul_esymm_eq_sum s n
    have hpow_sum : ∀ r : ℕ, (s.map (· ^ r)).sum = ∑ j : σ, x j ^ r := by
      intro r
      simp only [s, Multiset.map_map, Function.comp_def]
      rfl
    have hfilt : (Finset.antidiagonal n).filter (fun a ↦ a.1 < n) =
        insert (0, n) ((Finset.Icc 1 (n - 1)).image (fun m ↦ (m, n - m))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert, Prod.mk.injEq,
        Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨hab, ha⟩
        rcases Nat.eq_zero_or_pos a with rfl | ha_pos
        · exact Or.inl ⟨rfl, by omega⟩
        · exact Or.inr ⟨a, ⟨ha_pos, by omega⟩, rfl, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨m, ⟨hm1, hmn⟩, rfl, rfl⟩)
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
    have hnot : (0, n) ∉ (Finset.Icc 1 (n - 1)).image (fun m ↦ (m, n - m)) := by
      simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, not_exists, not_and]
      intro m hm h0 _
      omega
    have hsum_split :
        ∑ a ∈ (Finset.antidiagonal n).filter (fun a ↦ a.1 < n),
            (-1 : K) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum =
          (∑ j : σ, x j ^ n) -
            ∑ m ∈ Finset.Icc 1 (n - 1), z m * (∑ j : σ, x j ^ (n - m)) := by
      rw [hfilt, Finset.sum_insert hnot, pow_zero, Multiset.esymm_zero, one_mul, one_mul,
        hpow_sum n, Finset.sum_image (fun m₁ _ m₂ _ h ↦ (Prod.mk.inj h).1)]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [hpow_sum (n - m)]
      have hsign : (-1 : K) ^ m = -((-1 : K) ^ (m - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
        ring
      simp only [z, e, hsign]
      ring
    rw [hsum_split] at hnewt
    have hmul_sign : (-1 : K) ^ (n - 1) * (-1 : K) ^ (n + 1) = 1 := by
      rw [← pow_add]
      have heven : n - 1 + (n + 1) = 2 * n := by omega
      rw [heven, pow_mul]
      norm_num
    have hrec : ∑ j : σ, x j ^ n =
        (n : K) * z n + ∑ m ∈ Finset.Icc 1 (n - 1), z m * ∑ j : σ, x j ^ (n - m) := by
      have h1 := congrArg (fun v : K ↦ (-1 : K) ^ (n - 1) * v) hnewt
      rw [← mul_assoc ((-1 : K) ^ (n - 1)) ((-1 : K) ^ (n + 1)), hmul_sign, one_mul] at h1
      have h2 : (-1 : K) ^ (n - 1) * ((n : K) * s.esymm n) = (n : K) * z n := by
        simp only [z, e]; ring
      rw [h2] at h1
      exact eq_add_of_sub_eq h1.symm
    rw [hrec, hQ]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [ih (n - m) (by omega) (by omega)]

private lemma sum_pow_eq_sum_waringTuples_div_aux {σ K : Type*} [Fintype σ] [Field K]
    [CharZero K] (x : σ → K) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j : σ, x j ^ k = (k : K) * (-1 : K) ^ k *
      ∑ p ∈ Finset.waringTuples k,
        (((∑ l ∈ Finset.Icc 1 k, p l - 1)! : K) *
          ∏ l ∈ Finset.Icc 1 k, (-(Finset.univ.val.map x).esymm l) ^ p l / ((p l)! : K)) := by
  rw [sum_pow_eq_ordBellPoly_logDeriv x hk,
    sum_waringTuples_eq_sum_ordBellPoly (fun l ↦ (Finset.univ.val.map x).esymm l) hk]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr :
      ordBellPoly k j (fun l ↦ (-1 : K) ^ (l - 1) * (Finset.univ.val.map x).esymm l) =
        ordBellPoly k j (fun l ↦ (-1 : K) ^ l * -(Finset.univ.val.map x).esymm l) := by
    refine ordBellPoly_congr fun m hm1 _ ↦ ?_
    have hsign : (-1 : K) ^ m * (-1 : K) = (-1 : K) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
      ring
    calc (-1 : K) ^ (m - 1) * (Finset.univ.val.map x).esymm m
        = ((-1 : K) ^ m * (-1 : K)) * (Finset.univ.val.map x).esymm m := by rw [hsign]
      _ = (-1 : K) ^ m * -(Finset.univ.val.map x).esymm m := by ring
  rw [hcongr, ordBellPoly_neg_one_pow_mul]
  ring

/-- Girard--Newton formula expressing `Re Tr(A^k)` (`1 ≤ k`) of a Hermitian matrix `A` in terms
of the elementary symmetric polynomials of its eigenvalues. -/
theorem re_trace_pow_eq_girardWaring_esymm {MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    {A : Matrix MIdx MIdx ℂ} (hA : A.IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    RCLike.re (A ^ k).trace = (k : ℝ) * (-1 : ℝ) ^ k *
      ∑ p ∈ Finset.waringTuples k,
        (((∑ l ∈ Finset.Icc 1 k, p l - 1)! : ℝ) *
          ∏ l ∈ Finset.Icc 1 k,
            (-(Finset.univ.val.map hA.eigenvalues).esymm l) ^ p l / ((p l)! : ℝ)) := by
  have htr : RCLike.re (A ^ k).trace = ∑ j : MIdx, hA.eigenvalues j ^ k := by
    rw [hA.trace_pow_eq_sum_eigenvalues_pow k, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.re_to_complex, ← map_pow (algebraMap ℝ ℂ), Complex.coe_algebraMap,
      Complex.ofReal_re]
  rw [htr, sum_pow_eq_sum_waringTuples_div_aux hA.eigenvalues hk]

/-- Truncated-support Girard--Newton formula for `Re Tr(A^k)` (`1 ≤ k`) restricted to Waring
partition tuples supported in `Icc 1 (card MIdx)`. -/
theorem re_trace_pow_eq_girardWaring_esymm_upTo {MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    {A : Matrix MIdx MIdx ℂ} (hA : A.IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    RCLike.re (A ^ k).trace = (k : ℝ) * (-1 : ℝ) ^ k *
      ∑ p ∈ Finset.waringTuplesUpTo (Fintype.card MIdx) k,
        (((∑ l ∈ Finset.Icc 1 (Fintype.card MIdx), p l - 1)! : ℝ) *
          ∏ l ∈ Finset.Icc 1 (Fintype.card MIdx),
            (-(Finset.univ.val.map hA.eigenvalues).esymm l) ^ p l / ((p l)! : ℝ)) := by
  rw [re_trace_pow_eq_girardWaring_esymm hA hk]
  congr 1
  exact sum_waringTuples_eq_sum_waringTuplesUpTo _ (Fintype.card MIdx) k fun l hl ↦
    Multiset.esymm_of_card_lt (by simpa using hl)

/-- Girard--Newton formula expressing the higher-order purity `Re Tr(ρ_M^k)` (`1 ≤ k`) of a
reduced density matrix in terms of the higher-order squared volumes `|v_l|^2`. -/
theorem re_trace_pow_reducedDensityMatrix_eq_girardWaring_volumes
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) {k : ℕ} (hk : 1 ≤ k) :
    RCLike.re ((reducedDensityMatrix bM bR ψ) ^ k).trace = (k : ℝ) * (-1 : ℝ) ^ k *
      ∑ p ∈ Finset.waringTuples k,
        (((∑ l ∈ Finset.Icc 1 k, p l - 1)! : ℝ) *
          ∏ l ∈ Finset.Icc 1 k, (-higherOrderVolumeSq bM ψ l) ^ p l / ((p l)! : ℝ)) := by
  rw [re_trace_pow_eq_girardWaring_esymm (isHermitian_reducedDensityMatrix bM bR ψ) hk]
  simp_rw [← higherOrderVolumeSq_eq_esymm bM bR ψ]

/-- Truncated-support Girard--Newton formula for `Re Tr(ρ_M^k)` (`1 ≤ k`) restricted to Waring
partition tuples supported in `Icc 1 (card MIdx)`, using the higher-order squared volumes. -/
theorem re_trace_pow_reducedDensityMatrix_eq_girardWaring_volumes_upTo
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) {k : ℕ} (hk : 1 ≤ k) :
    RCLike.re ((reducedDensityMatrix bM bR ψ) ^ k).trace = (k : ℝ) * (-1 : ℝ) ^ k *
      ∑ p ∈ Finset.waringTuplesUpTo (Fintype.card MIdx) k,
        (((∑ l ∈ Finset.Icc 1 (Fintype.card MIdx), p l - 1)! : ℝ) *
          ∏ l ∈ Finset.Icc 1 (Fintype.card MIdx),
            (-higherOrderVolumeSq bM ψ l) ^ p l / ((p l)! : ℝ)) := by
  rw [re_trace_pow_eq_girardWaring_esymm_upTo (isHermitian_reducedDensityMatrix bM bR ψ) hk]
  simp_rw [← higherOrderVolumeSq_eq_esymm bM bR ψ]

/-- Ordinary Bell polynomial formula (`MainV3.tex:374`) for higher-order purity `Re Tr(A^k)`
(`1 ≤ k`) of a Hermitian matrix `A` in terms of eigenvalue ESPs. -/
theorem re_trace_pow_eq_ordBellPoly_esymm {MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    {A : Matrix MIdx MIdx ℂ} (hA : A.IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    RCLike.re (A ^ k).trace = (k : ℝ) * (-1 : ℝ) ^ k *
      ∑ j ∈ Finset.Icc 1 k, (j : ℝ)⁻¹ *
        ordBellPoly k j (fun l ↦ -(Finset.univ.val.map hA.eigenvalues).esymm l) := by
  rw [re_trace_pow_eq_girardWaring_esymm hA hk, sum_waringTuples_eq_sum_ordBellPoly _ hk]

/-- Ordinary Bell polynomial formula (`MainV3.tex:374`) for higher-order purity `Re Tr(ρ_M^k)`
(`1 ≤ k`) of a reduced density matrix in terms of higher-order squared volumes `|v_l|^2`. -/
theorem re_trace_pow_reducedDensityMatrix_eq_ordBellPoly_volumes
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) {k : ℕ} (hk : 1 ≤ k) :
    RCLike.re ((reducedDensityMatrix bM bR ψ) ^ k).trace = (k : ℝ) * (-1 : ℝ) ^ k *
      ∑ j ∈ Finset.Icc 1 k, (j : ℝ)⁻¹ *
        ordBellPoly k j (fun l ↦ -higherOrderVolumeSq bM ψ l) := by
  rw [re_trace_pow_reducedDensityMatrix_eq_girardWaring_volumes bM bR ψ hk,
    sum_waringTuples_eq_sum_ordBellPoly _ hk]

end GirardNewtonPurities

/-! ### Infinite Waring Series for von Neumann Entropy -/

section VonNeumannWaringSeries

open scoped Nat

/-- The `m`-th summand in the Waring-series expansion of the von Neumann entropy from a sequence
`e` of elementary symmetric polynomials up to order `n` (with value `0` at `m = 0`). -/
noncomputable def vonNeumannWaringTerm (e : ℕ → ℝ) (n m : ℕ) : ℝ :=
  if m = 0 then 0
  else
    -(m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (m + 1),
      (k : ℝ) * (m.choose (k - 1) : ℝ) *
        ∑ p ∈ Finset.waringTuplesUpTo n k,
          ((∑ l ∈ Finset.Icc 1 n, p l - 1)! : ℝ) *
            ∏ l ∈ Finset.Icc 1 n, (-e l) ^ p l / ((p l)! : ℝ)

/-- Definitional unfolding of `vonNeumannWaringTerm`. -/
theorem vonNeumannWaringTerm_def (e : ℕ → ℝ) (n m : ℕ) :
    vonNeumannWaringTerm e n m =
      if m = 0 then 0
      else
        -(m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (m + 1),
          (k : ℝ) * (m.choose (k - 1) : ℝ) *
            ∑ p ∈ Finset.waringTuplesUpTo n k,
              ((∑ l ∈ Finset.Icc 1 n, p l - 1)! : ℝ) *
                ∏ l ∈ Finset.Icc 1 n, (-e l) ^ p l / ((p l)! : ℝ) := by
  rfl

/-- At `m = 0`, `vonNeumannWaringTerm` vanishes. -/
@[simp]
theorem vonNeumannWaringTerm_zero (e : ℕ → ℝ) (n : ℕ) :
    vonNeumannWaringTerm e n 0 = 0 := by
  rw [vonNeumannWaringTerm_def, ite_eq_left rfl]

/-- Formula for `vonNeumannWaringTerm` at positive indices `1 ≤ m`. -/
theorem vonNeumannWaringTerm_of_pos (e : ℕ → ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    vonNeumannWaringTerm e n m =
      -(m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (m + 1),
        (k : ℝ) * (m.choose (k - 1) : ℝ) *
          ∑ p ∈ Finset.waringTuplesUpTo n k,
            ((∑ l ∈ Finset.Icc 1 n, p l - 1)! : ℝ) *
              ∏ l ∈ Finset.Icc 1 n, (-e l) ^ p l / ((p l)! : ℝ) := by
  rw [vonNeumannWaringTerm_def, ite_eq_right (by omega)]

/-- Formula for `vonNeumannWaringTerm` at successor indices `m + 1`. -/
theorem vonNeumannWaringTerm_succ (e : ℕ → ℝ) (n m : ℕ) :
    vonNeumannWaringTerm e n (m + 1) =
      -((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (m + 2),
        (k : ℝ) * ((m + 1).choose (k - 1) : ℝ) *
          ∑ p ∈ Finset.waringTuplesUpTo n k,
            ((∑ l ∈ Finset.Icc 1 n, p l - 1)! : ℝ) *
              ∏ l ∈ Finset.Icc 1 n, (-e l) ^ p l / ((p l)! : ℝ) :=
  vonNeumannWaringTerm_of_pos e n (Nat.succ_pos m)

/-- Binomial-and-Waring identity rewriting `(m : K)⁻¹ * ∑ j, x j * (1 - x j)^m` as the `m`-th
Waring series summand in the elementary symmetric polynomials of `x`. -/
theorem inv_mul_sum_mul_one_sub_pow_eq_waring {σ K : Type*} [Fintype σ] [Field K]
    [CharZero K] (x : σ → K) (m : ℕ) :
    (m : K)⁻¹ * ∑ j : σ, x j * (1 - x j) ^ m =
      -(m : K)⁻¹ * ∑ k ∈ Finset.Icc 1 (m + 1),
        (k : K) * (m.choose (k - 1) : K) *
          ∑ p ∈ Finset.waringTuplesUpTo (Fintype.card σ) k,
            ((∑ l ∈ Finset.Icc 1 (Fintype.card σ), p l - 1)! : K) *
              ∏ l ∈ Finset.Icc 1 (Fintype.card σ),
                (-(Finset.univ.val.map x).esymm l) ^ p l / ((p l)! : K) := by
  have hbinom : ∀ j : σ,
      x j * (1 - x j) ^ m =
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (-1 : K) ^ (k - 1) * (m.choose (k - 1) : K) * x j ^ k := by
    intro j
    rw [sub_eq_add_neg, add_comm, add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_nbij' (fun i ↦ i + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro i _; exact Nat.add_sub_cancel i 1
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Nat.sub_add_cancel hk.1
    · intro i _
      rw [Nat.add_sub_cancel, neg_eq_neg_one_mul, mul_pow, pow_succ']
      ring
  have hsum :
      ∑ j : σ, x j * (1 - x j) ^ m =
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (-1 : K) ^ (k - 1) * (m.choose (k - 1) : K) * ∑ j : σ, x j ^ k := by
    simp_rw [hbinom]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hsum]
  have hinner :
      ∑ k ∈ Finset.Icc 1 (m + 1),
          (-1 : K) ^ (k - 1) * (m.choose (k - 1) : K) * ∑ j : σ, x j ^ k =
        -∑ k ∈ Finset.Icc 1 (m + 1),
          (k : K) * (m.choose (k - 1) : K) *
            ∑ p ∈ Finset.waringTuplesUpTo (Fintype.card σ) k,
              ((∑ l ∈ Finset.Icc 1 (Fintype.card σ), p l - 1)! : K) *
                ∏ l ∈ Finset.Icc 1 (Fintype.card σ),
                  (-(Finset.univ.val.map x).esymm l) ^ p l / ((p l)! : K) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [sum_pow_eq_sum_waringTuples_div_aux x hk1,
      sum_waringTuples_eq_sum_waringTuplesUpTo _ (Fintype.card σ) k
        (fun l hl ↦ Multiset.esymm_of_card_lt (by simpa using hl))]
    have hsign : (-1 : K) ^ (k - 1) * (-1 : K) ^ k = -1 := by
      calc (-1 : K) ^ (k - 1) * (-1 : K) ^ k
          = (-1 : K) ^ (k - 1) * ((-1 : K) ^ (k - 1) * (-1 : K)) := by
            congr 1
            conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        _ = ((-1 : K) * (-1 : K)) ^ (k - 1) * (-1 : K) := by
            rw [← mul_assoc, ← mul_pow]
        _ = -1 := by norm_num
    calc (-1 : K) ^ (k - 1) * (m.choose (k - 1) : K) *
          ((k : K) * (-1 : K) ^ k *
            ∑ p ∈ Finset.waringTuplesUpTo (Fintype.card σ) k,
              ((∑ l ∈ Finset.Icc 1 (Fintype.card σ), p l - 1)! : K) *
                ∏ l ∈ Finset.Icc 1 (Fintype.card σ),
                  (-(Finset.univ.val.map x).esymm l) ^ p l / ((p l)! : K))
        = ((-1 : K) ^ (k - 1) * (-1 : K) ^ k) *
            ((k : K) * (m.choose (k - 1) : K) *
              ∑ p ∈ Finset.waringTuplesUpTo (Fintype.card σ) k,
                ((∑ l ∈ Finset.Icc 1 (Fintype.card σ), p l - 1)! : K) *
                  ∏ l ∈ Finset.Icc 1 (Fintype.card σ),
                    (-(Finset.univ.val.map x).esymm l) ^ p l / ((p l)! : K)) := by ring
      _ = -((k : K) * (m.choose (k - 1) : K) *
            ∑ p ∈ Finset.waringTuplesUpTo (Fintype.card σ) k,
              ((∑ l ∈ Finset.Icc 1 (Fintype.card σ), p l - 1)! : K) *
                ∏ l ∈ Finset.Icc 1 (Fintype.card σ),
                  (-(Finset.univ.val.map x).esymm l) ^ p l / ((p l)! : K)) := by
          rw [hsign, neg_one_mul]
  rw [hinner, mul_neg, neg_mul]

/-- For any Hermitian matrix `A` and `1 ≤ m`, `vonNeumannWaringTerm` evaluated at the eigenvalue
ESPs equals `(m : ℝ)⁻¹ * ∑ j, λ_j * (1 - λ_j) ^ m`. -/
theorem vonNeumannWaringTerm_eq_inv_mul_sum_eigenvalues
    {MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx] {A : Matrix MIdx MIdx ℂ}
    (hA : A.IsHermitian) {m : ℕ} (hm : 1 ≤ m) :
    vonNeumannWaringTerm (fun l ↦ (Finset.univ.val.map hA.eigenvalues).esymm l)
        (Fintype.card MIdx) m =
      (m : ℝ)⁻¹ * ∑ j : MIdx, hA.eigenvalues j * (1 - hA.eigenvalues j) ^ m := by
  rw [vonNeumannWaringTerm_of_pos _ _ hm,
    ← inv_mul_sum_mul_one_sub_pow_eq_waring hA.eigenvalues m]

/-- Taylor series for `Real.negMulLog x = -x ln x` on `[0, 1]`. -/
theorem hasSum_negMulLog_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else (m : ℝ)⁻¹ * x * (1 - x) ^ m)
      (Real.negMulLog x) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [Real.negMulLog_zero]
  rcases hx1.eq_or_lt with rfl | hx_lt
  · have hzero :
        (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else (m : ℝ)⁻¹ * 1 * (1 - 1 : ℝ) ^ m) =
          fun _ ↦ 0 := by
      ext m
      by_cases hm : m = 0 <;> simp [hm]
    rw [hzero, Real.negMulLog_one]
    exact hasSum_zero
  have habs : |1 - x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left x
  have hlim : x * (-Real.log (1 - (1 - x))) = Real.negMulLog x := by
    rw [sub_sub_cancel, Real.negMulLog]
    ring
  rw [hlim] at hlog
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one, ite_true, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ite_false]
  convert hlog using 1
  ext m
  push_cast
  ring

private lemma eigenvalues_mem_Icc_of_isDensityMatrix {MIdx : Type*} [Fintype MIdx]
    [DecidableEq MIdx] {ρ : Matrix MIdx MIdx ℂ} (hρ : ρ.IsDensityMatrix) (j : MIdx) :
    0 ≤ hρ.isHermitian.eigenvalues j ∧ hρ.isHermitian.eigenvalues j ≤ 1 := by
  have h0 : 0 ≤ hρ.isHermitian.eigenvalues j := hρ.posSemidef.eigenvalues_nonneg j
  have htr : ∑ i : MIdx, hρ.isHermitian.eigenvalues i = 1 := by
    have h := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.re_trace, map_sum] at h
    simpa only [RCLike.ofReal_re] using h.symm
  have hle : hρ.isHermitian.eigenvalues j ≤ ∑ i : MIdx, hρ.isHermitian.eigenvalues i :=
    Finset.single_le_sum (fun i _ ↦ hρ.posSemidef.eigenvalues_nonneg i) (Finset.mem_univ j)
  exact ⟨h0, hle.trans_eq htr⟩

/-- For any density matrix `ρ`, the infinite series `∑' m, vonNeumannWaringTerm e (card MIdx) m`
converges unconditionally to `ρ.vonNeumannEntropy`. -/
theorem hasSum_vonNeumannEntropy_waring {MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    {ρ : Matrix MIdx MIdx ℂ} (hρ : ρ.IsDensityMatrix) :
    HasSum
      (fun m : ℕ ↦
        vonNeumannWaringTerm
          (fun l ↦ (Finset.univ.val.map hρ.isHermitian.eigenvalues).esymm l)
          (Fintype.card MIdx) m)
      ρ.vonNeumannEntropy := by
  have hsum_j := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
    hasSum_negMulLog_of_mem_Icc (eigenvalues_mem_Icc_of_isDensityMatrix hρ j).1
      (eigenvalues_mem_Icc_of_isDensityMatrix hρ j).2
  rw [← hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog] at hsum_j
  refine hsum_j.congr_fun fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ite_false]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [vonNeumannWaringTerm_eq_inv_mul_sum_eigenvalues hρ.isHermitian hm1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- `tsum` form of `hasSum_vonNeumannEntropy_waring`. -/
theorem vonNeumannEntropy_eq_tsum_waring {MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    {ρ : Matrix MIdx MIdx ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy =
      ∑' m : ℕ,
        vonNeumannWaringTerm
          (fun l ↦ (Finset.univ.val.map hρ.isHermitian.eigenvalues).esymm l)
          (Fintype.card MIdx) m :=
  (hasSum_vonNeumannEntropy_waring hρ).tsum_eq.symm

/-- For a normalized bipartite pure state `ψ`, the Waring series formed from the collective
higher-order squared volumes `higherOrderVolumeSq bM ψ l` sums to the von Neumann entanglement
entropy `(reducedDensityMatrix bM bR ψ).vonNeumannEntropy`. -/
theorem hasSum_vonNeumannEntropy_reducedDensityMatrix_volumes
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    HasSum
      (fun m : ℕ ↦
        vonNeumannWaringTerm (fun l ↦ higherOrderVolumeSq bM ψ l) (Fintype.card MIdx) m)
      (reducedDensityMatrix bM bR ψ).vonNeumannEntropy := by
  have h := hasSum_vonNeumannEntropy_waring (isDensityMatrix_reducedDensityMatrix bM bR hψ)
  refine h.congr_fun fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    simp_rw [vonNeumannWaringTerm_of_pos _ _ hm1, ← higherOrderVolumeSq_eq_esymm bM bR ψ]

/-- `tsum` form of `hasSum_vonNeumannEntropy_reducedDensityMatrix_volumes`. -/
theorem vonNeumannEntropy_reducedDensityMatrix_eq_tsum_volumes
    {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
    {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx] [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    (reducedDensityMatrix bM bR ψ).vonNeumannEntropy =
      ∑' m : ℕ,
        vonNeumannWaringTerm (fun l ↦ higherOrderVolumeSq bM ψ l) (Fintype.card MIdx) m :=
  (hasSum_vonNeumannEntropy_reducedDensityMatrix_volumes bM bR hψ).tsum_eq.symm

end VonNeumannWaringSeries

end Papers.arxiv_2409_17236
