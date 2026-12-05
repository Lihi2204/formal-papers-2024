module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Bakrani, Narcicegi Kiran, Deniz
   Eroglu, Tiago Pereira, "Cycle-Star Motifs: Network Response to Link Modifications",
   arXiv:2409.01244 (v1), https://arxiv.org/abs/2409.01244, DOI:
   https://doi.org/10.1007/s00332-024-10034-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Unilateral
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Cycle-Star Network Motifs, Weighted Digraph Laplacians, and Spectral Gap Definitions

Foundational definitions and structural spectral lemmas for `arXiv:2409.01244v1`
(`main.tex`, Sections 1.1, 2, 3, and 4), under standard Lean axioms.

## Main declarations

- `edgeDigraph`, `spectrumComplex`, `hasRealSpectrum`, `complexReImLe`, `sortedEigenvalues`,
  `spectralGap`, `spectralGapRe`, `re_pos_of_mem_spectrumComplex_outLaplacian`,
  `outLaplacian_mulVec_eq_zero_iff_const_of_isUnilateral`,
  `rootMultiplicity_zero_outLaplacian_eq_one_of_isUnilateral`, `spectralGapRe_characterizations`.
- `alpha`, `betaMinus`, `betaPlus`, `starQuad`, `starDiscr_pos`, `cutsetSum`, `modSum`,
  `unitCutset`, `hubMod`, `secularSlopeS`.
- `starSimpleGraph`, `cycleLaplacian`, `starLaplacian`, `cutsetMatrix`, `cutsetDiag`, `modMatrix`,
  `modDiag`, `unmodifiedWeightMatrix`, `modifiedWeightMatrix`, `unmodifiedLaplacian`,
  `modifiedLaplacian`, `modelIIUnmodifiedLaplacian`, `modelIIModifiedLaplacian`,
  `modelIModifiedLaplacian`.
- `CoupledOscillatorNetwork`, `coupledVectorField`, `synchronizationManifold`,
  `criticalCouplingStrength`, `IsMoreSynchronizable`, `isMoreSynchronizable_iff_spectralGapRe_gt`.

## Source correspondence

- §1.1.1 & §3 (line 236, lines 396–401): weighted digraph Laplacians, Gershgorin positivity,
  unilateral simple-zero eigenvalue theorem, and spectral-gap characterizations.
- §2 (lines 307–335, Eqs. 2.1–2.3, Definition 1): oscillator networks and synchronizability.
- §3 (Definitions 2–4, Eq. 3.4, Remark 6): `alpha`, `betaMinus`, `betaPlus`, `starQuad`,
  `starDiscr_pos`, `cutsetSum`, `modSum`, `unitCutset`, `hubMod`, `secularSlopeS`.
- §4.1 & §4.2 (Eqs. 4.1–4.7): block forms of `L_G` and `L_{G_p}` on `Fin n ⊕ Fin m`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01244

open Finset Matrix Polynomial

/-! ### 1. Weighted Digraphs, Eigenvalue Ordering, Spectral Gap, Gershgorin, and Simple Zero -/

section WeightedDigraphSpectrum

/-- Directed graph of positive-weight edges where `0 < A i j` represents an arc `j → i`. -/
def edgeDigraph {V : Type*} (A : Matrix V V ℝ) : Digraph V := A.supportDigraph.reverse
@[simp, grind =] theorem edgeDigraph_adj {V : Type*} (A : Matrix V V ℝ) (j i : V) :
    (edgeDigraph A).Adj j i ↔ 0 < A i j := Iff.rfl
@[simp, grind =] theorem isUnilateral_edgeDigraph_iff {V : Type*} (A : Matrix V V ℝ) :
    (edgeDigraph A).IsUnilateral ↔ A.supportDigraph.IsUnilateral := Digraph.isUnilateral_reverse_iff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complex eigenvalue set of a real square matrix `M`, defined as `M.charpoly.rootSet ℂ`. -/
noncomputable def spectrumComplex (M : Matrix V V ℝ) : Set ℂ := M.charpoly.rootSet ℂ
lemma spectrumComplex_def (M : Matrix V V ℝ) : spectrumComplex M = M.charpoly.rootSet ℂ := rfl
@[simp, grind =] theorem mem_spectrumComplex_iff {M : Matrix V V ℝ} {z : ℂ} :
    z ∈ spectrumComplex M ↔ (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z := by
  rw [spectrumComplex_def, mem_rootSet_of_ne M.charpoly_monic.ne_zero, IsRoot.def,
    eval_map_algebraMap]
theorem mem_spectrumComplex_iff_mem_aroots {M : Matrix V V ℝ} {z : ℂ} :
    z ∈ spectrumComplex M ↔ z ∈ M.charpoly.aroots ℂ := by
  rw [mem_spectrumComplex_iff, aroots_def, mem_roots (M.charpoly_monic.map _).ne_zero]
theorem mem_spectrumComplex_iff_det_eq_zero {M : Matrix V V ℝ} {z : ℂ} :
    z ∈ spectrumComplex M ↔ (M.map (algebraMap ℝ ℂ) - z • 1).det = 0 := by
  rw [mem_spectrumComplex_iff, ← charpoly_map, IsRoot.def, eval_charpoly]
  have hneg : M.map (algebraMap ℝ ℂ) - z • (1 : Matrix V V ℂ) =
      -(scalar V z - M.map (algebraMap ℝ ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [scalar_apply, hij, sub_eq_add_neg, add_comm]
  rw [hneg, det_neg, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))]
theorem mem_spectrumComplex_iff_not_isUnit {M : Matrix V V ℝ} {z : ℂ} :
    z ∈ spectrumComplex M ↔ ¬ IsUnit (M.map (algebraMap ℝ ℂ) - z • 1) := by
  rw [mem_spectrumComplex_iff_det_eq_zero, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
theorem ofReal_mem_spectrumComplex_iff {M : Matrix V V ℝ} {r : ℝ} :
    (r : ℂ) ∈ spectrumComplex M ↔ M.charpoly.IsRoot r := by
  rw [spectrumComplex_def, mem_rootSet_of_ne M.charpoly_monic.ne_zero, IsRoot.def]
  change aeval (algebraMap ℝ ℂ r) M.charpoly = 0 ↔ _
  rw [aeval_algebraMap_apply_eq_algebraMap_eval]
  exact ⟨fun h ↦ (algebraMap ℝ ℂ).injective (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

/-- Predicate asserting that all complex eigenvalues of `M` lie on the real axis. -/
def hasRealSpectrum (M : Matrix V V ℝ) : Prop := ∀ z ∈ spectrumComplex M, z.im = 0
lemma hasRealSpectrum_def (M : Matrix V V ℝ) :
    hasRealSpectrum M = (∀ z ∈ spectrumComplex M, z.im = 0) := rfl
@[grind =] theorem hasRealSpectrum_iff {M : Matrix V V ℝ} :
    hasRealSpectrum M ↔ ∀ z ∈ spectrumComplex M, z.im = 0 := Iff.rfl

private lemma card_aroots_charpoly_complex (M : Matrix V V ℝ) :
    (M.charpoly.aroots ℂ).card = Fintype.card V := by
  rw [aroots_def, ← (IsAlgClosed.splits (M.charpoly.map (algebraMap ℝ ℂ))).natDegree_eq_card_roots,
    M.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim]

private lemma count_map_roots_charpoly (M : Matrix V V ℝ) (z : ℂ) :
    Multiset.count z (M.charpoly.roots.map Complex.ofReal) =
      if z.im = 0 then Multiset.count z (M.charpoly.aroots ℂ) else 0 := by
  split_ifs with hz
  · rw [← (Complex.ext rfl hz.symm : (z.re : ℂ) = z),
      Multiset.count_map_eq_count' _ _ Complex.ofReal_injective, count_roots, aroots_def,
      count_roots]
    exact eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective z.re
  · exact Multiset.count_eq_zero.mpr fun h ↦ by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp h; exact hz (Complex.ofReal_im r)

theorem hasRealSpectrum_iff_card_roots {M : Matrix V V ℝ} :
    hasRealSpectrum M ↔ M.charpoly.roots.card = Fintype.card V := by
  have hle : M.charpoly.roots.map Complex.ofReal ≤ M.charpoly.aroots ℂ :=
    Multiset.le_iff_count.mpr fun z ↦ by rw [count_map_roots_charpoly]; split_ifs <;> omega
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
  have hcard_u : Fintype.card V = M.charpoly.roots.card + u.card := by
    simpa [card_aroots_charpoly_complex] using congrArg Multiset.card hu
  refine ⟨fun hreal ↦ ?_, fun hcard z hz ↦ ?_⟩
  · have hu0 : u = 0 := Multiset.eq_zero_of_forall_notMem fun z hzu ↦ by
      have hzim := hreal z (mem_spectrumComplex_iff_mem_aroots.mpr (hu ▸ Multiset.mem_add.mpr
        (.inr hzu)))
      have hcnt := congrArg (Multiset.count z) hu
      simp only [Multiset.count_add, count_map_roots_charpoly, hzim, ↓reduceIte] at hcnt
      exact (Multiset.count_pos.mpr hzu).ne (by omega)
    subst hu0; simpa using hcard_u.symm
  · have hu0 : u = 0 := Multiset.card_eq_zero.mp (by omega)
    have hmem : z ∈ M.charpoly.roots.map Complex.ofReal := by
      simpa [hu, hu0] using mem_spectrumComplex_iff_mem_aroots.mp hz
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hmem; exact Complex.ofReal_im r

theorem hasRealSpectrum_iff_splits {M : Matrix V V ℝ} : hasRealSpectrum M ↔ M.charpoly.Splits := by
  rw [hasRealSpectrum_iff_card_roots, splits_iff_card_roots, charpoly_natDegree_eq_dim]

/-- Lexicographic order on `ℂ` comparing real parts first and imaginary parts second. -/
def complexReImLe (z w : ℂ) : Prop := z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im)
theorem complexReImLe_re_le {z w : ℂ} (h : complexReImLe z w) : z.re ≤ w.re :=
  h.elim le_of_lt fun h' ↦ h'.1.le
noncomputable instance instDecidableRelComplexReImLe : DecidableRel complexReImLe :=
  Classical.decRel _
instance instIsTransComplexReImLe : IsTrans ℂ complexReImLe where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    exacts [.inl (h1.trans h3), .inl (h3 ▸ h1), .inl (h1.symm ▸ h3),
      .inr ⟨h1.trans h3, h2.trans h4⟩]
instance instAntisymmComplexReImLe : Std.Antisymm complexReImLe where
  antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    exacts [(lt_asymm h1 h3).elim, by linarith, by linarith, Complex.ext h1 (le_antisymm h2 h4)]
instance instTotalComplexReImLe : Std.Total complexReImLe where
  total z w := (lt_trichotomy z.re w.re).elim (.inl ∘ .inl) fun h ↦ h.elim
    (fun heq ↦ (le_total z.im w.im).imp (fun hi ↦ .inr ⟨heq, hi⟩) fun hi ↦ .inr ⟨heq.symm, hi⟩)
    (.inr ∘ .inl)

/-- Complex eigenvalues of `M` with multiplicity, sorted in nondecreasing real-part order. -/
noncomputable def sortedEigenvalues (M : Matrix V V ℝ) : List ℂ :=
  (M.charpoly.aroots ℂ).sort complexReImLe
@[simp] theorem coe_sortedEigenvalues (M : Matrix V V ℝ) :
    (↑(sortedEigenvalues M) : Multiset ℂ) = M.charpoly.aroots ℂ := Multiset.sort_eq _ _
@[simp] theorem length_sortedEigenvalues (M : Matrix V V ℝ) :
    (sortedEigenvalues M).length = Fintype.card V := by
  rw [sortedEigenvalues, Multiset.length_sort, card_aroots_charpoly_complex]
@[simp] theorem mem_sortedEigenvalues_iff {M : Matrix V V ℝ} {z : ℂ} :
    z ∈ sortedEigenvalues M ↔ z ∈ spectrumComplex M := by
  rw [sortedEigenvalues, Multiset.mem_sort, mem_spectrumComplex_iff_mem_aroots]
theorem pairwise_re_le_sortedEigenvalues (M : Matrix V V ℝ) :
    (sortedEigenvalues M).Pairwise (fun z w ↦ z.re ≤ w.re) :=
  (Multiset.pairwise_sort _ _).imp complexReImLe_re_le

/-- Second complex eigenvalue `λ₂(M)` and its real part `Re(λ₂(M))`. -/
noncomputable def spectralGap (M : Matrix V V ℝ) : ℂ := (sortedEigenvalues M).getD 1 0
lemma spectralGap_def (M : Matrix V V ℝ) : spectralGap M = (sortedEigenvalues M).getD 1 0 := rfl
/-- Real part `Re(λ₂(M))` of the second complex eigenvalue of `M`. -/
noncomputable def spectralGapRe (M : Matrix V V ℝ) : ℝ := (spectralGap M).re
lemma spectralGapRe_def (M : Matrix V V ℝ) : spectralGapRe M = (spectralGap M).re := rfl

theorem spectralGap_eq_of_hasRealSpectrum {M : Matrix V V ℝ} (h : hasRealSpectrum M) :
    (spectralGap M).im = 0 ∧ spectralGap M = (spectralGapRe M : ℂ) ∧
      (2 ≤ Fintype.card V → spectralGapRe M ∈ M.charpoly.rootSet ℝ) := by
  have hlen := length_sortedEigenvalues M
  rcases hlist : sortedEigenvalues M with _ | ⟨_, _ | ⟨z₂, _⟩⟩ <;>
    try (simp [spectralGap_def, spectralGapRe_def, hlist] at hlen ⊢; omega)
  have hmem : z₂ ∈ spectrumComplex M := mem_sortedEigenvalues_iff.mp (by simp [hlist])
  have him : z₂.im = 0 := h z₂ hmem
  have heq : z₂ = (z₂.re : ℂ) := Complex.ext rfl (by simp [him])
  refine ⟨by simpa [spectralGap_def, hlist] using him,
    by simpa [spectralGap_def, spectralGapRe_def, hlist] using heq, fun _ ↦ ?_⟩
  rw [heq, ofReal_mem_spectrumComplex_iff] at hmem
  simpa [spectralGapRe_def, spectralGap_def, hlist,
    mem_rootSet_of_ne M.charpoly_monic.ne_zero] using hmem

/-- Gershgorin positivity: nonzero complex eigenvalues of `A.outLaplacian` have positive real
part. -/
theorem re_pos_of_mem_spectrumComplex_outLaplacian {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) {z : ℂ} (hz : z ∈ spectrumComplex A.outLaplacian)
    (hne : z ≠ 0) : 0 < z.re := by
  let LC : Matrix V V ℂ := A.outLaplacian.map (algebraMap ℝ ℂ)
  obtain ⟨i, hi⟩ := exists_mem_gershgorinDisc_of_isRoot_charpoly (A := LC)
    (by rw [charpoly_map]; exact mem_spectrumComplex_iff.mp hz)
  rw [mem_gershgorinDisc_iff] at hi
  set d : ℝ := A.outLaplacian i i
  have herase : ∑ j ∈ univ.erase i, A i j = d := by
    have h := add_sum_erase univ (fun j ↦ A i j) (mem_univ i)
    simp only [d, outLaplacian_diag, outWeight_def]; linarith
  have hrad : LC.offDiagRowSum i = d := by
    rw [offDiagRowSum_def, ← herase]
    exact sum_congr rfl fun j hj ↦ by
      simp [LC, (mem_erase.mp hj).1.symm, Complex.norm_real, abs_of_nonneg (hA i j)]
  rw [show LC i i = (d : ℂ) from rfl, hrad] at hi
  have hsq : Complex.normSq (z - (d : ℂ)) ≤ d ^ 2 :=
    Complex.normSq_eq_norm_sq _ ▸ pow_le_pow_left₀ (norm_nonneg _) hi 2
  have hexp : Complex.normSq (z - (d : ℂ)) = (z.re - d) ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have hnz : 0 < z.re ^ 2 + z.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hne
  nlinarith [herase ▸ sum_nonneg fun j _ ↦ hA i j]

private lemma eq_on_reflTransGen_of_isMax {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix)
    {x : V → ℝ} (hx : A.outLaplacian *ᵥ x = 0) {u v : V} (hmax : ∀ k, x k ≤ x u)
    (hreach : Relation.ReflTransGen A.supportDigraph.Adj u v) : x v = x u := by
  induction hreach with
  | refl => rfl
  | @tail w y _ hwy ih =>
    have hw_max : ∀ k, x k ≤ x w := fun k ↦ (hmax k).trans ih.symm.le
    have hrow : ∑ k, A w k * (x w - x k) = 0 := by
      simpa [outLaplacian_mulVec_apply] using congrFun hx w
    have hterm := (sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hA w k) (sub_nonneg.mpr (hw_max k))).mp hrow y (mem_univ y)
    linarith [(mul_eq_zero.mp hterm).resolve_left hwy.ne']

/-- Right-kernel characterization for unilaterally connected nonnegative weight matrices. -/
theorem outLaplacian_mulVec_eq_zero_iff_const_of_isUnilateral [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (huni : (edgeDigraph A).IsUnilateral) {x : V → ℝ} :
    A.outLaplacian *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ A.outLaplacian_mulVec_const c⟩
  obtain ⟨u, -, hu⟩ := exists_max_image univ x univ_nonempty
  obtain ⟨v, -, hv⟩ := exists_min_image univ x univ_nonempty
  have hnx : A.outLaplacian *ᵥ (-x) = 0 := by rw [mulVec_neg, hx, neg_zero]
  have huv_eq : x v = x u := by
    rcases ((isUnilateral_edgeDigraph_iff A).mp huni).reflTransGen_or_reflTransGen u v with h | h
    · exact eq_on_reflTransGen_of_isMax hA hx (fun k ↦ hu k (mem_univ k)) h
    · have hneg := eq_on_reflTransGen_of_isMax hA hnx (fun k ↦ neg_le_neg (hv k (mem_univ k))) h
      simp only [Pi.neg_apply] at hneg; linarith
  exact ⟨x u, funext fun k ↦ le_antisymm (hu k (mem_univ k)) (huv_eq ▸ hv k (mem_univ k))⟩

private lemma nonneg_of_outLaplacian_mulVec_eq_const [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) {y : V → ℝ} {c : ℝ}
    (hy : A.outLaplacian *ᵥ y = fun _ ↦ c) : 0 ≤ c := by
  obtain ⟨u, -, hu⟩ := exists_max_image univ y univ_nonempty
  have h := congrFun hy u; rw [outLaplacian_mulVec_apply] at h
  exact h ▸ sum_nonneg fun k _ ↦ mul_nonneg (hA u k) (sub_nonneg.mpr (hu k (mem_univ k)))

theorem rootMultiplicity_zero_map_charpoly_complex (M : Matrix V V ℝ) :
    rootMultiplicity 0 (M.charpoly.map (algebraMap ℝ ℂ)) = rootMultiplicity 0 M.charpoly := by
  simpa using (eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective (0 : ℝ)).symm

/-- Simple zero eigenvalue theorem for unilaterally connected nonnegative weight matrices. -/
theorem rootMultiplicity_zero_outLaplacian_eq_one_of_isUnilateral [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (huni : (edgeDigraph A).IsUnilateral) :
    rootMultiplicity 0 A.outLaplacian.charpoly = 1 := by
  let f : Module.End ℝ (V → ℝ) := toLin' A.outLaplacian
  let W : Submodule ℝ (V → ℝ) := LinearMap.ker f
  have hW_eq : W = ℝ ∙ (fun _ : V ↦ (1 : ℝ)) := by
    ext x; rw [LinearMap.mem_ker, toLin'_apply, Submodule.mem_span_singleton,
      outLaplacian_mulVec_eq_zero_iff_const_of_isUnilateral hA huni]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by ext i; simp [hc]⟩, fun ⟨c, hc⟩ ↦ ⟨c, by ext i; simp [← hc]⟩⟩
  have hfinW : Module.finrank ℝ W = 1 :=
    hW_eq ▸ finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have hfW : ∀ x ∈ W, f x ∈ W := fun x hx ↦ by rw [LinearMap.mem_ker.mp hx]; exact W.zero_mem
  have hres_zero : f.restrict hfW = 0 := by
    ext ⟨x, hx⟩ i; exact congrFun (LinearMap.mem_ker.mp hx) i
  let φ : Module.End ℝ ((V → ℝ) ⧸ W) := W.mapQ W f hfW
  have hφ_not_root : ¬ φ.charpoly.IsRoot 0 := by
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, ← constantCoeff_apply,
      LinearMap.charpoly_constantCoeff_eq_zero_iff]
    rintro ⟨m, hm_ne, hm0⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W m
    obtain ⟨c, hc⟩ := (outLaplacian_mulVec_eq_zero_iff_const_of_isUnilateral hA huni).mp
      (LinearMap.mem_ker.mp (by simpa [φ] using hm0 : f y ∈ W))
    have hc' : A.outLaplacian *ᵥ y = fun _ ↦ c := hc
    have hnc : A.outLaplacian *ᵥ (-y) = fun _ ↦ -c := by rw [mulVec_neg, hc']; rfl
    have hc0 : c = 0 := by linarith [nonneg_of_outLaplacian_mulVec_eq_const hA hc',
      nonneg_of_outLaplacian_mulVec_eq_const hA hnc]
    exact hm_ne ((Submodule.Quotient.mk_eq_zero W).mpr
      (LinearMap.mem_ker.mpr (by change A.outLaplacian *ᵥ y = 0; rw [hc', hc0]; rfl)))
  have hf_char : A.outLaplacian.charpoly = (X - C 0) * φ.charpoly := by
    rw [show A.outLaplacian.charpoly = f.charpoly by simp [f],
      LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hfW, hres_zero,
      LinearMap.charpoly_zero, hfinW, pow_one, C_0, sub_zero]
  rw [hf_char, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero 0) φ.charpoly_monic.ne_zero),
    rootMultiplicity_X_sub_C, rootMultiplicity_eq_zero hφ_not_root]; simp

theorem rootMultiplicity_zero_map_charpoly_outLaplacian_eq_one_of_isUnilateral [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (huni : (edgeDigraph A).IsUnilateral) :
    rootMultiplicity 0 (A.outLaplacian.charpoly.map (algebraMap ℝ ℂ)) = 1 := by
  rw [rootMultiplicity_zero_map_charpoly_complex,
    rootMultiplicity_zero_outLaplacian_eq_one_of_isUnilateral hA huni]

/-- Complete characterization of `spectralGapRe M` when `0` is a simple eigenvalue and all nonzero
eigenvalues have strictly positive real part. -/
theorem spectralGapRe_characterizations {M : Matrix V V ℝ} (hcard : 2 ≤ Fintype.card V)
    (hmult : rootMultiplicity 0 M.charpoly = 1)
    (hpos : ∀ z ∈ spectrumComplex M, z ≠ 0 → 0 < z.re) :
    (sortedEigenvalues M).head? = some 0 ∧ 0 < spectralGapRe M ∧
      spectralGapRe M ∈ Complex.re '' (spectrumComplex M \ {0}) ∧
      (∀ z ∈ spectrumComplex M, z ≠ 0 → spectralGapRe M ≤ z.re) ∧
      spectralGapRe M = sInf (Complex.re '' (spectrumComplex M \ {0})) ∧
      (∀ b : ℝ, spectralGapRe M < b ↔ ∃ z ∈ spectrumComplex M, z ≠ 0 ∧ z.re < b) ∧
      (∀ b : ℝ, b < spectralGapRe M ↔ ∀ z ∈ spectrumComplex M, z ≠ 0 → b < z.re) ∧
      (∀ b : ℝ, spectralGapRe M ≤ b ↔ ∃ z ∈ spectrumComplex M, z ≠ 0 ∧ z.re ≤ b) := by
  have hcnt0 : Multiset.count (0 : ℂ) (M.charpoly.aroots ℂ) = 1 := by
    rw [aroots_def, count_roots]; simpa [rootMultiplicity_zero_map_charpoly_complex] using hmult
  let s : Multiset ℂ := (M.charpoly.aroots ℂ).erase 0
  have hcons : (0 : ℂ) ::ₘ s = M.charpoly.aroots ℂ :=
    Multiset.cons_erase (Multiset.count_pos.mp (by omega))
  have h0_not_s : (0 : ℂ) ∉ s := Multiset.count_eq_zero.mp (by
    have h := congrArg (Multiset.count (0 : ℂ)) hcons
    rw [Multiset.count_cons_self, hcnt0] at h; omega)
  have hs_spec : ∀ z ∈ s, z ∈ spectrumComplex M ∧ z ≠ 0 := fun z hz ↦
    ⟨mem_spectrumComplex_iff_mem_aroots.mpr (Multiset.mem_of_mem_erase hz),
      fun hz0 ↦ h0_not_s (hz0 ▸ hz)⟩
  have hsort_cons : sortedEigenvalues M = 0 :: s.sort complexReImLe :=
    (congrArg _ hcons.symm).trans <| Multiset.sort_cons 0 s complexReImLe fun z hz ↦
      .inl (Complex.zero_re.symm ▸ hpos z (hs_spec z hz).1 (hs_spec z hz).2)
  have hslen : 1 ≤ (s.sort complexReImLe).length := by
    have hl := length_sortedEigenvalues M; rw [hsort_cons, List.length_cons] at hl; omega
  rcases hlist : s.sort complexReImLe with _ | ⟨z₂, rest⟩
  · simp [hlist] at hslen
  have hsorted_eq : sortedEigenvalues M = 0 :: z₂ :: rest := by rw [hsort_cons, hlist]
  have hgapRe : spectralGapRe M = z₂.re := by simp [spectralGapRe_def, spectralGap_def, hsorted_eq]
  obtain ⟨hz₂_mem, hz₂_ne⟩ := hs_spec z₂ ((Multiset.mem_sort complexReImLe).mp (by simp [hlist]))
  have hpair : (z₂ :: rest).Pairwise (fun z w ↦ z.re ≤ w.re) :=
    hlist ▸ (Multiset.pairwise_sort _ _).imp complexReImLe_re_le
  have hle_all : ∀ z ∈ spectrumComplex M, z ≠ 0 → spectralGapRe M ≤ z.re := fun z hz hzne ↦ by
    rw [hgapRe]
    have hza : z ∈ (0 : ℂ) ::ₘ s := hcons.symm ▸ mem_spectrumComplex_iff_mem_aroots.mp hz
    have hzs : z ∈ z₂ :: rest :=
      hlist ▸ (Multiset.mem_sort complexReImLe).mpr ((Multiset.mem_cons.mp hza).resolve_left hzne)
    exact (List.mem_cons.mp hzs).elim (fun h ↦ h ▸ le_rfl) ((List.pairwise_cons.mp hpair).1 z)
  have himg_mem : spectralGapRe M ∈ Complex.re '' (spectrumComplex M \ {0}) :=
    ⟨z₂, ⟨hz₂_mem, hz₂_ne⟩, hgapRe.symm⟩
  refine ⟨by simp [hsorted_eq], hgapRe ▸ hpos z₂ hz₂_mem hz₂_ne, himg_mem, hle_all,
    le_antisymm (le_csInf ⟨_, himg_mem⟩ fun _ ⟨z, ⟨hz, hzne⟩, hzr⟩ ↦ hzr ▸ hle_all z hz hzne)
      (csInf_le ⟨0, fun _ ⟨z, ⟨hz, hzne⟩, hzr⟩ ↦ hzr ▸ (hpos z hz hzne).le⟩ himg_mem),
    fun b ↦ ⟨fun hb ↦ ⟨z₂, hz₂_mem, hz₂_ne, hgapRe ▸ hb⟩,
      fun ⟨z, hz, hzne, hzb⟩ ↦ (hle_all z hz hzne).trans_lt hzb⟩,
    fun b ↦ ⟨fun hb z hz hzne ↦ hb.trans_le (hle_all z hz hzne),
      fun hb ↦ hgapRe.symm ▸ hb z₂ hz₂_mem hz₂_ne⟩,
    fun b ↦ ⟨fun hb ↦ ⟨z₂, hz₂_mem, hz₂_ne, hgapRe ▸ hb⟩,
      fun ⟨z, hz, hzne, hzb⟩ ↦ (hle_all z hz hzne).trans hzb⟩⟩

end WeightedDigraphSpectrum

/-! ### 2. Spectral Quantities `alpha`, `betaMinus`, `betaPlus`, `starQuad`, and `secularSlopeS` -/
section SpectralQuantities

/-- Cycle spectral sequence `α_l = 2 (1 - cos(l π / n))`. -/
noncomputable def alpha (n : ℕ) (l : ℕ) : ℝ := 2 * (1 - Real.cos ((l : ℝ) * Real.pi / (n : ℝ)))
lemma alpha_def (n l : ℕ) : alpha n l = 2 * (1 - Real.cos ((l : ℝ) * Real.pi / (n : ℝ))) := rfl
@[simp] theorem alpha_zero (n : ℕ) : alpha n 0 = 0 := by simp [alpha_def]
theorem alpha_self {n : ℕ} (hn : n ≠ 0) : alpha n n = 4 := by
  rw [alpha_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn), Real.cos_pi]; norm_num
theorem alpha_nonneg (n l : ℕ) : 0 ≤ alpha n l := by
  rw [alpha_def]; linarith [Real.cos_le_one ((l : ℝ) * Real.pi / (n : ℝ))]
theorem alpha_le_four (n l : ℕ) : alpha n l ≤ 4 := by
  rw [alpha_def]; linarith [Real.neg_one_le_cos ((l : ℝ) * Real.pi / (n : ℝ))]

theorem alpha_strictMonoOn {n : ℕ} (hn : n ≠ 0) : StrictMonoOn (alpha n) {l : ℕ | l ≤ n} := by
  intro l₁ hl₁ l₂ hl₂ hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hIcc {l : ℕ} (hl : l ≤ n) : (l : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hn_pos).mpr
      (by nlinarith [Real.pi_pos, (Nat.cast_le (α := ℝ)).mpr hl])⟩
  have hcos := Real.strictAntiOn_cos (hIcc hl₁) (hIcc hl₂)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) Real.pi_pos) hn_pos)
  rw [alpha_def, alpha_def]; linarith

theorem alpha_lt_four {n l : ℕ} (hn : 0 < n) (hl : l < n) : alpha n l < 4 :=
  alpha_self hn.ne' ▸ alpha_strictMonoOn hn.ne' hl.le (show n ≤ n from le_rfl) hl
theorem alpha_pos {n l : ℕ} (hl0 : 0 < l) (hln : l ≤ n) : 0 < alpha n l :=
  alpha_zero n ▸ alpha_strictMonoOn (by omega) (Nat.zero_le n) hln hl0

theorem alpha_one_le_one {n : ℕ} (hn : 3 ≤ n) : alpha n 1 ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : (1 : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi / 3 := by
    rw [one_mul, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [Real.pi_pos, Nat.ofNat_le_cast (α := ℝ).mpr hn]
  have hcos := Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, hle.trans (by linarith [Real.pi_pos])⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
  rw [Real.cos_pi_div_three] at hcos; rw [alpha_def]; linarith

theorem alpha_two_lt_one_iff {n : ℕ} (hn : 3 ≤ n) : alpha n 2 < 1 ↔ 7 ≤ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hx : (2 : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := ⟨by positivity,
    (div_le_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos, Nat.ofNat_le_cast (α := ℝ).mpr hn])⟩
  have h1 : alpha n 2 < 1 ↔ Real.cos (Real.pi / 3) < Real.cos ((2 : ℝ) * Real.pi / (n : ℝ)) := by
    rw [alpha_def, Real.cos_pi_div_three]; constructor <;> intro h <;> linarith
  rw [h1, Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩ hx,
    div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3)]
  refine ⟨fun h ↦ ?_, fun h7 ↦ by nlinarith [Real.pi_pos, Nat.ofNat_le_cast (α := ℝ).mpr h7]⟩
  have h6 : 6 < n := by exact_mod_cast (show (6 : ℝ) < (n : ℝ) by nlinarith [Real.pi_pos])
  omega

/-- Roots `β⁻_{m, w}`, `β⁺_{m, w}` and quadratic `starQuad m w λ = λ^2 - (m + w) λ + w`. -/
noncomputable def betaMinus (m : ℕ) (w : ℝ) : ℝ :=
  ((m : ℝ) + w - Real.sqrt (((m : ℝ) + w) ^ 2 - 4 * w)) / 2
lemma betaMinus_def (m : ℕ) (w : ℝ) :
    betaMinus m w = ((m : ℝ) + w - Real.sqrt (((m : ℝ) + w) ^ 2 - 4 * w)) / 2 := rfl
/-- Larger root `β⁺_{m, w}` of `λ^2 - (m + w) λ + w`. -/
noncomputable def betaPlus (m : ℕ) (w : ℝ) : ℝ :=
  ((m : ℝ) + w + Real.sqrt (((m : ℝ) + w) ^ 2 - 4 * w)) / 2
lemma betaPlus_def (m : ℕ) (w : ℝ) :
    betaPlus m w = ((m : ℝ) + w + Real.sqrt (((m : ℝ) + w) ^ 2 - 4 * w)) / 2 := rfl
/-- Star characteristic quadratic `λ^2 - (m + w) λ + w`. -/
def starQuad (m : ℕ) (w lam : ℝ) : ℝ := lam ^ 2 - ((m : ℝ) + w) * lam + w
lemma starQuad_def (m : ℕ) (w lam : ℝ) : starQuad m w lam = lam ^ 2 - ((m : ℝ) + w) * lam + w := rfl

theorem starDiscr_pos {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) :
    0 < ((m : ℝ) + w) ^ 2 - 4 * w := by nlinarith [hw, Nat.ofNat_le_cast (α := ℝ).mpr hm]
theorem betaMinus_add_betaPlus (m : ℕ) (w : ℝ) : betaMinus m w + betaPlus m w = (m : ℝ) + w := by
  rw [betaMinus_def, betaPlus_def]; ring
theorem betaMinus_mul_betaPlus {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) :
    betaMinus m w * betaPlus m w = w := by
  rw [betaMinus_def, betaPlus_def]; nlinarith [Real.sq_sqrt (starDiscr_pos hm hw).le]
theorem betaMinus_lt_betaPlus {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) :
    betaMinus m w < betaPlus m w := by
  rw [betaMinus_def, betaPlus_def]; linarith [Real.sqrt_pos.mpr (starDiscr_pos hm hw)]
theorem starQuad_eq_mul_sub {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) (lam : ℝ) :
    starQuad m w lam = (lam - betaMinus m w) * (lam - betaPlus m w) := by
  rw [starQuad_def]
  linear_combination betaMinus_add_betaPlus m w * lam - betaMinus_mul_betaPlus hm hw
theorem starQuad_eq_zero_iff {m : ℕ} {w lam : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) :
    starQuad m w lam = 0 ↔ lam = betaMinus m w ∨ lam = betaPlus m w := by
  rw [starQuad_eq_mul_sub hm hw, mul_eq_zero, sub_eq_zero, sub_eq_zero]
theorem starQuad_lt_zero_iff {m : ℕ} {w lam : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) :
    starQuad m w lam < 0 ↔ betaMinus m w < lam ∧ lam < betaPlus m w := by
  have hlt := betaMinus_lt_betaPlus hm hw; rw [starQuad_eq_mul_sub hm hw]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨by linarith, by linarith⟩; linarith]
theorem betaMinus_lt_one {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 ≤ w) : betaMinus m w < 1 :=
  ((starQuad_lt_zero_iff hm hw).mp
    (by rw [starQuad_def]; linarith [Nat.ofNat_le_cast (α := ℝ).mpr hm])).1
theorem four_lt_betaPlus {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 < w) : 4 < betaPlus m w :=
  ((starQuad_lt_zero_iff hm hw.le).mp
    (by rw [starQuad_def]; nlinarith [Nat.ofNat_le_cast (α := ℝ).mpr hm])).2
theorem natCast_lt_betaPlus {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 < w) : (m : ℝ) < betaPlus m w :=
  ((starQuad_lt_zero_iff hm hw.le).mp
    (by rw [starQuad_def]; nlinarith [Nat.ofNat_le_cast (α := ℝ).mpr hm])).2
theorem betaMinus_pos {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 < w) : 0 < betaMinus m w := by
  nlinarith [four_lt_betaPlus hm hw, betaMinus_mul_betaPlus hm hw.le]
theorem betaMinus_four_one_lt : betaMinus 4 1 < 0.21 :=
  ((starQuad_lt_zero_iff (by omega) (by positivity)).mp (by rw [starQuad_def]; norm_num)).1

/-- Cutset weight sum `cutsetSum`, modification weight sum `modSum`, unit cutset, hub modification,
and secular slope `secularSlopeS`. -/
def cutsetSum {n : ℕ} (wVec : Fin n → ℝ) : ℝ := ∑ i, wVec i
lemma cutsetSum_def {n : ℕ} (wVec : Fin n → ℝ) : cutsetSum wVec = ∑ i, wVec i := rfl
/-- Total modification weight `δ = ∑_{i=0}^{m-1} δ_i`. -/
def modSum {m : ℕ} (deltaVec : Fin m → ℝ) : ℝ := ∑ i, deltaVec i
lemma modSum_def {m : ℕ} (deltaVec : Fin m → ℝ) : modSum deltaVec = ∑ i, deltaVec i := rfl
@[simp] theorem modSum_zero (m : ℕ) : modSum (0 : Fin m → ℝ) = 0 := by simp [modSum_def]
theorem modSum_eq_zero_iff {m : ℕ} {deltaVec : Fin m → ℝ} (h : ∀ i, 0 ≤ deltaVec i) :
    modSum deltaVec = 0 ↔ deltaVec = 0 := by
  rw [modSum_def, sum_eq_zero_iff_of_nonneg fun i _ ↦ h i, funext_iff]; simp

/-- Unit cutset vector `(1, 0, …, 0)` for Models I and II (`w_0 = 1`). -/
def unitCutset (n : ℕ) : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
@[simp, grind =] theorem unitCutset_apply (n : ℕ) (i : Fin n) :
    unitCutset n i = if i.1 = 0 then 1 else 0 := rfl
theorem unitCutset_nonneg (n : ℕ) (i : Fin n) : 0 ≤ unitCutset n i := by
  simp only [unitCutset_apply]; split_ifs <;> norm_num
@[simp] theorem cutsetSum_unitCutset {n : ℕ} (hn : 0 < n) : cutsetSum (unitCutset n) = 1 := by
  rw [cutsetSum_def, sum_eq_single (⟨0, hn⟩ : Fin n)]
  exacts [by simp, fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)],
    fun h ↦ (h (mem_univ _)).elim]

/-- Single-hub modification vector `(δ₀, 0, …, 0)` for Model I. -/
def hubMod (m : ℕ) (delta0 : ℝ) : Fin m → ℝ := fun i ↦ if i.1 = 0 then delta0 else 0
@[simp, grind =] theorem hubMod_apply (m : ℕ) (delta0 : ℝ) (i : Fin m) :
    hubMod m delta0 i = if i.1 = 0 then delta0 else 0 := rfl
theorem hubMod_nonneg {m : ℕ} {delta0 : ℝ} (h : 0 ≤ delta0) (i : Fin m) :
    0 ≤ hubMod m delta0 i := by simp only [hubMod_apply]; split_ifs <;> linarith
@[simp] theorem modSum_hubMod {m : ℕ} (hm : 0 < m) (delta0 : ℝ) :
    modSum (hubMod m delta0) = delta0 := by
  rw [modSum_def, sum_eq_single (⟨0, hm⟩ : Fin m)]
  exacts [by simp, fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)],
    fun h ↦ (h (mem_univ _)).elim]

/-- Secular slope parameter `S(m, n, w̄, δ₀, δ)` governing `p'(2π / n)` in Model III. -/
noncomputable def secularSlopeS (m n : ℕ) (wVec : Fin n → ℝ) (delta0 delta : ℝ) : ℝ :=
  delta - (delta - delta0 * alpha n 2) / starQuad m (cutsetSum wVec) (alpha n 2) *
    ∑ i : Fin n, wVec i * Real.cos (2 * (i.1 : ℝ) * Real.pi / (n : ℝ))
lemma secularSlopeS_def (m n : ℕ) (wVec : Fin n → ℝ) (delta0 delta : ℝ) :
    secularSlopeS m n wVec delta0 delta =
      delta - (delta - delta0 * alpha n 2) / starQuad m (cutsetSum wVec) (alpha n 2) *
        ∑ i : Fin n, wVec i * Real.cos (2 * (i.1 : ℝ) * Real.pi / (n : ℝ)) := rfl

end SpectralQuantities

/-! ### 3. Cycle-Star Graph Weight Matrices and Laplacians on `Fin n ⊕ Fin m` -/
section CycleStarMatrices

/-- Star simple graph on `Fin m` with hub at vertex `0` (`i.1 = 0`), defined for all `m : ℕ`. -/
def starSimpleGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelStarSimpleGraphAdj (m : ℕ) : DecidableRel (starSimpleGraph m).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0)))
@[simp, grind =] theorem starSimpleGraph_adj {m : ℕ} (i j : Fin m) :
    (starSimpleGraph m).Adj i j ↔ i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0) := Iff.rfl
@[simp] theorem starSimpleGraph_eq_starGraph (m : ℕ) [NeZero m] :
    starSimpleGraph m = SimpleGraph.starGraph (0 : Fin m) := by
  ext i j; simp only [starSimpleGraph_adj, SimpleGraph.starGraph_adj]
  refine and_congr_right' (or_congr ?_ ?_) <;>
    exact ⟨fun h ↦ Fin.ext (h.trans (Fin.val_zero m).symm), fun h ↦ h ▸ Fin.val_zero m⟩

theorem preconnected_starSimpleGraph (m : ℕ) : (starSimpleGraph m).Preconnected := fun i j ↦ by
  let hub : Fin m := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hi : (starSimpleGraph m).Reachable i hub :=
    if h : i = hub then h ▸ .refl _ else SimpleGraph.Adj.reachable ⟨h, .inr rfl⟩
  have hj : (starSimpleGraph m).Reachable hub j :=
    if h : hub = j then h ▸ .refl _ else SimpleGraph.Adj.reachable ⟨h, .inl rfl⟩
  exact hi.trans hj

/-- Cycle and star undirected Laplacian matrices `L_{C_n}` and `L_{S_m}`. -/
def cycleLaplacian (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (SimpleGraph.cycleGraph n).lapMatrix ℝ
/-- Undirected star Laplacian matrix `L_{S_m}` on `Fin m`. -/
def starLaplacian (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := (starSimpleGraph m).lapMatrix ℝ

theorem cycleLaplacian_diag {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cycleLaplacian n i i = 2 := by
  match n, hn with
  | k + 3, _ => simp [cycleLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.cycleGraph_degree_three_le]
theorem cycleLaplacian_apply_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    cycleLaplacian n i j = if (SimpleGraph.cycleGraph n).Adj i j then -1 else 0 := by
  simp only [cycleLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply_ne _ hij, zero_sub, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
theorem cycleLaplacian_apply_of_adj {n : ℕ} {i j : Fin n}
    (h : (SimpleGraph.cycleGraph n).Adj i j) : cycleLaplacian n i j = -1 := by
  rw [cycleLaplacian_apply_of_ne h.ne, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]

theorem starLaplacian_diag_hub {m : ℕ} (hm : 1 ≤ m) {i : Fin m} (hi : i.1 = 0) :
    starLaplacian m i i = (m : ℝ) - 1 := by
  have hnb : (starSimpleGraph m).neighborFinset i = univ.erase i := by ext j; simp [hi, ne_comm]
  have hdeg : (starSimpleGraph m).degree i = m - 1 := by
    rw [SimpleGraph.degree, hnb, card_erase_of_mem (mem_univ i), card_fin]
  simp [starLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hdeg, Nat.cast_sub hm]
theorem starLaplacian_diag_leaf {m : ℕ} {i : Fin m} (hi : i.1 ≠ 0) :
    starLaplacian m i i = 1 := by
  let hub : Fin m := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hnb : (starSimpleGraph m).neighborFinset i = {hub} := by
    ext j; simp only [SimpleGraph.mem_neighborFinset, starSimpleGraph_adj, ne_eq, mem_singleton]
    exact ⟨fun ⟨_, hj0⟩ ↦ Fin.ext (hj0.resolve_left hi),
      fun hj ↦ ⟨fun hij ↦ hi (hij ▸ hj ▸ rfl), .inr (hj ▸ rfl)⟩⟩
  have hdeg : (starSimpleGraph m).degree i = 1 := by simp [SimpleGraph.degree, hnb]
  simp [starLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hdeg]
theorem starLaplacian_apply_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    starLaplacian m i j = if i.1 = 0 ∨ j.1 = 0 then -1 else 0 := by
  simp only [starLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply_ne _ hij, zero_sub, SimpleGraph.adjMatrix_apply, starSimpleGraph_adj]
  split_ifs with h1 h2 <;> simp_all

/-- Cutset and modification off-diagonal and diagonal degree blocks. -/
def cutsetMatrix (m : ℕ) {n : ℕ} (wVec : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  of fun i j ↦ if i.1 = 0 then wVec j else 0
@[simp, grind =] theorem cutsetMatrix_apply (m : ℕ) {n : ℕ} (wVec : Fin n → ℝ) (i : Fin m)
    (j : Fin n) : cutsetMatrix m wVec i j = if i.1 = 0 then wVec j else 0 := rfl
/-- Diagonal cutset in-degree matrix `D_C = diag(w, 0, …, 0)` on the star vertices. -/
def cutsetDiag (m : ℕ) (w : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun i : Fin m ↦ if i.1 = 0 then w else 0
@[simp, grind =] theorem cutsetDiag_apply (m : ℕ) (w : ℝ) (i j : Fin m) :
    cutsetDiag m w i j = if i = j then (if i.1 = 0 then w else 0) else 0 := by
  simp [cutsetDiag, diagonal_apply]
/-- Modification edge matrix `Δ` from star vertices to cycle vertex `0`. -/
def modMatrix (n : ℕ) {m : ℕ} (deltaVec : Fin m → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  of fun i j ↦ if i.1 = 0 then deltaVec j else 0
@[simp, grind =] theorem modMatrix_apply (n : ℕ) {m : ℕ} (deltaVec : Fin m → ℝ) (i : Fin n)
    (j : Fin m) : modMatrix n deltaVec i j = if i.1 = 0 then deltaVec j else 0 := rfl
@[simp] theorem modMatrix_zero (n m : ℕ) : modMatrix n (0 : Fin m → ℝ) = 0 := by ext i j; simp
/-- Diagonal modification in-degree matrix `D_Δ = diag(δ, 0, …, 0)` on the cycle vertices. -/
def modDiag (n : ℕ) (delta : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i : Fin n ↦ if i.1 = 0 then delta else 0
@[simp, grind =] theorem modDiag_apply (n : ℕ) (delta : ℝ) (i j : Fin n) :
    modDiag n delta i j = if i = j then (if i.1 = 0 then delta else 0) else 0 := by
  simp [modDiag, diagonal_apply]
@[simp] theorem modDiag_zero (n : ℕ) : modDiag n 0 = 0 := by ext i j; simp

/-- Unmodified and modified cycle-star weight matrices and Laplacians on `Fin n ⊕ Fin m`. -/
def unmodifiedWeightMatrix (n m : ℕ) (wVec : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  fromBlocks ((SimpleGraph.cycleGraph n).adjMatrix ℝ) 0
    (cutsetMatrix m wVec) ((starSimpleGraph m).adjMatrix ℝ)
/-- Modified cycle-star weighted adjacency matrix `A_{G_p}` on `Fin n ⊕ Fin m`. -/
def modifiedWeightMatrix (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  fromBlocks ((SimpleGraph.cycleGraph n).adjMatrix ℝ) (modMatrix n deltaVec)
    (cutsetMatrix m wVec) ((starSimpleGraph m).adjMatrix ℝ)
@[simp] theorem modifiedWeightMatrix_zero (n m : ℕ) (wVec : Fin n → ℝ) :
    modifiedWeightMatrix n m wVec 0 = unmodifiedWeightMatrix n m wVec := by
  simp [modifiedWeightMatrix, unmodifiedWeightMatrix]

/-- Unmodified cycle-star Laplacian `L_G` on `Fin n ⊕ Fin m`. -/
def unmodifiedLaplacian (n m : ℕ) (wVec : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := (unmodifiedWeightMatrix n m wVec).outLaplacian
/-- Modified cycle-star Laplacian `L_{G_p}` on `Fin n ⊕ Fin m`. -/
def modifiedLaplacian (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  (modifiedWeightMatrix n m wVec deltaVec).outLaplacian
@[simp] theorem modifiedLaplacian_zero (n m : ℕ) (wVec : Fin n → ℝ) :
    modifiedLaplacian n m wVec 0 = unmodifiedLaplacian n m wVec := by
  simp [modifiedLaplacian, unmodifiedLaplacian]

private lemma sum_adjMatrix_row {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (i : W) : ∑ j, G.adjMatrix ℝ i j = (G.degree i : ℝ) := by
  simp only [SimpleGraph.adjMatrix_apply, sum_boole]
  congr 1; rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext j; simp

theorem modifiedLaplacian_eq_fromBlocks (n m : ℕ) (wVec : Fin n → ℝ) (deltaVec : Fin m → ℝ) :
    modifiedLaplacian n m wVec deltaVec =
      fromBlocks (cycleLaplacian n + modDiag n (modSum deltaVec)) (-modMatrix n deltaVec)
        (-cutsetMatrix m wVec) (starLaplacian m + cutsetDiag m (cutsetSum wVec)) := by
  ext (i | i) (j | j)
  · by_cases hij : i = j
    · subst hij; rw [modifiedLaplacian, modifiedWeightMatrix, outLaplacian_diag, outWeight_def,
        Fintype.sum_sum_type]; simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, sum_adjMatrix_row]
      by_cases hi0 : i.1 = 0 <;> simp [cycleLaplacian, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, modSum_def, hi0]
    · simp [modifiedLaplacian, modifiedWeightMatrix, cycleLaplacian, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, hij]
  · simp [modifiedLaplacian, modifiedWeightMatrix]
  · simp [modifiedLaplacian, modifiedWeightMatrix]
  · by_cases hij : i = j
    · subst hij; rw [modifiedLaplacian, modifiedWeightMatrix, outLaplacian_diag, outWeight_def,
        Fintype.sum_sum_type]; simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, sum_adjMatrix_row]
      by_cases hi0 : i.1 = 0 <;> simp [starLaplacian, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, cutsetSum_def, hi0, add_comm]
    · simp [modifiedLaplacian, modifiedWeightMatrix, starLaplacian, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, hij]

theorem unmodifiedLaplacian_eq_fromBlocks (n m : ℕ) (wVec : Fin n → ℝ) :
    unmodifiedLaplacian n m wVec = fromBlocks (cycleLaplacian n) 0 (-cutsetMatrix m wVec)
      (starLaplacian m + cutsetDiag m (cutsetSum wVec)) := by
  simpa using modifiedLaplacian_eq_fromBlocks n m wVec 0

/-- Unmodified Laplacian `L_G` for Models I and II (`w = unitCutset n`). -/
def modelIIUnmodifiedLaplacian (n m : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  unmodifiedLaplacian n m (unitCutset n)
/-- Modified Laplacian `L_{G_p}` for Model II (`w = unitCutset n`). -/
def modelIIModifiedLaplacian (n m : ℕ) (deltaVec : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := modifiedLaplacian n m (unitCutset n) deltaVec
/-- Modified Laplacian `L_{G_p}` for Model I (`w = unitCutset n`, `δ = hubMod m delta0`). -/
def modelIModifiedLaplacian (n m : ℕ) (delta0 : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  modifiedLaplacian n m (unitCutset n) (hubMod m delta0)

theorem isNonnegWeightMatrix_modifiedWeightMatrix {n m : ℕ} {wVec : Fin n → ℝ}
    {deltaVec : Fin m → ℝ} (hw : ∀ i, 0 ≤ wVec i) (hdelta : ∀ j, 0 ≤ deltaVec j) :
    (modifiedWeightMatrix n m wVec deltaVec).IsNonnegWeightMatrix := by
  rintro (i | i) (j | j) <;> simp only [modifiedWeightMatrix, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, SimpleGraph.adjMatrix_apply,
    modMatrix_apply, cutsetMatrix_apply] <;> split_ifs <;>
    first | exact hw j | exact hdelta j | norm_num

theorem isNonnegWeightMatrix_unmodifiedWeightMatrix {n m : ℕ} {wVec : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ wVec i) : (unmodifiedWeightMatrix n m wVec).IsNonnegWeightMatrix :=
  modifiedWeightMatrix_zero n m wVec ▸ isNonnegWeightMatrix_modifiedWeightMatrix hw fun _ ↦ le_rfl

private lemma reach_of_preconnected {U W : Type*} {G : SimpleGraph W} {A : Matrix U U ℝ}
    (hp : G.Preconnected) (f : W → U) (hf : ∀ a b, G.Adj a b → 0 < A (f b) (f a)) (i j : W) :
    Relation.ReflTransGen (edgeDigraph A).Adj (f i) (f j) := by
  obtain ⟨p⟩ := hp i j
  induction p with
  | nil => exact .refl
  | @cons a b _ hab _ ih => exact Relation.ReflTransGen.head (hf a b hab) ih

private lemma reach_cycle {n m : ℕ} {wVec : Fin n → ℝ} {deltaVec : Fin m → ℝ} (i j : Fin n) :
    Relation.ReflTransGen (edgeDigraph (modifiedWeightMatrix n m wVec deltaVec)).Adj
      (.inl i) (.inl j) :=
  reach_of_preconnected SimpleGraph.preconnected_cycleGraph Sum.inl
    (fun _ _ hab ↦ by simp [modifiedWeightMatrix, SimpleGraph.adjMatrix_apply, hab.symm]) i j

private lemma reach_star {n m : ℕ} {wVec : Fin n → ℝ} {deltaVec : Fin m → ℝ} (i j : Fin m) :
    Relation.ReflTransGen (edgeDigraph (modifiedWeightMatrix n m wVec deltaVec)).Adj
      (.inr i) (.inr j) :=
  reach_of_preconnected (preconnected_starSimpleGraph m) Sum.inr (fun _ _ hab ↦ by
    simp only [modifiedWeightMatrix, fromBlocks_apply₂₂, SimpleGraph.adjMatrix_apply, hab.symm,
      ↓reduceIte, zero_lt_one]) i j

private lemma exists_pos_of_sum_pos {k : ℕ} {v : Fin k → ℝ} (h : 0 < ∑ i, v i) :
    ∃ i : Fin k, 0 < v i := by
  by_contra hall; push Not at hall; linarith [sum_nonpos fun i (_ : i ∈ univ) ↦ hall i]

theorem isUnilateral_edgeDigraph_modifiedWeightMatrix {n m : ℕ} {wVec : Fin n → ℝ}
    (deltaVec : Fin m → ℝ) (hm : 0 < m) (hw_pos : 0 < cutsetSum wVec) :
    (edgeDigraph (modifiedWeightMatrix n m wVec deltaVec)).IsUnilateral := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_sum_pos hw_pos
  let hub : Fin m := ⟨0, hm⟩
  have hcut : (edgeDigraph (modifiedWeightMatrix n m wVec deltaVec)).Adj (.inl j₀) (.inr hub) := by
    simpa [edgeDigraph_adj, modifiedWeightMatrix, hub] using hj₀
  refine Digraph.isUnilateral_iff_forall_reflTransGen.mpr ?_; rintro (i | i) (j | j)
  exacts [.inl (reach_cycle i j),
    .inl ((reach_cycle i j₀).trans ((Relation.ReflTransGen.single hcut).trans (reach_star hub j))),
    .inr ((reach_cycle j j₀).trans ((Relation.ReflTransGen.single hcut).trans (reach_star hub i))),
    .inl (reach_star i j)]

theorem isUnilateral_edgeDigraph_unmodifiedWeightMatrix {n m : ℕ} {wVec : Fin n → ℝ}
    (hm : 0 < m) (hw_pos : 0 < cutsetSum wVec) :
    (edgeDigraph (unmodifiedWeightMatrix n m wVec)).IsUnilateral := by
  simpa using isUnilateral_edgeDigraph_modifiedWeightMatrix 0 hm hw_pos

theorem isStronglyConnected_modifiedWeightMatrix {n m : ℕ} {wVec : Fin n → ℝ}
    {deltaVec : Fin m → ℝ} (hw_pos : 0 < cutsetSum wVec) (hdelta_pos : 0 < modSum deltaVec) :
    (modifiedWeightMatrix n m wVec deltaVec).IsStronglyConnected := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_sum_pos hw_pos
  obtain ⟨k₀, hk₀⟩ := exists_pos_of_sum_pos hdelta_pos
  let c0 : Fin n := ⟨0, Nat.zero_lt_of_lt j₀.isLt⟩
  let hub : Fin m := ⟨0, Nat.zero_lt_of_lt k₀.isLt⟩
  have hcut : (edgeDigraph (modifiedWeightMatrix n m wVec deltaVec)).Adj (.inl j₀) (.inr hub) := by
    simpa [edgeDigraph_adj, modifiedWeightMatrix, hub] using hj₀
  have hmod : (edgeDigraph (modifiedWeightMatrix n m wVec deltaVec)).Adj (.inr k₀) (.inl c0) := by
    simpa [edgeDigraph_adj, modifiedWeightMatrix, c0] using hk₀
  intro u v; rw [← Digraph.reflTransGen_reverse_iff]
  change Relation.ReflTransGen (edgeDigraph (modifiedWeightMatrix n m wVec deltaVec)).Adj v u
  rcases v with v | v <;> rcases u with u | u
  exacts [reach_cycle v u,
    (reach_cycle v j₀).trans ((Relation.ReflTransGen.single hcut).trans (reach_star hub u)),
    (reach_star v k₀).trans ((Relation.ReflTransGen.single hmod).trans (reach_cycle c0 u)),
    reach_star v u]

theorem modifiedLaplacian_simple_zero_and_pos_gap {n m : ℕ} {wVec : Fin n → ℝ}
    {deltaVec : Fin m → ℝ} (hm : 0 < m) (hw : ∀ i, 0 ≤ wVec i) (hw_pos : 0 < cutsetSum wVec)
    (hdelta : ∀ j, 0 ≤ deltaVec j) :
    rootMultiplicity 0 (modifiedLaplacian n m wVec deltaVec).charpoly = 1 ∧
      (∀ z ∈ spectrumComplex (modifiedLaplacian n m wVec deltaVec), z ≠ 0 → 0 < z.re) ∧
      0 < spectralGapRe (modifiedLaplacian n m wVec deltaVec) := by
  obtain ⟨j₀, -⟩ := exists_pos_of_sum_pos hw_pos
  have hn : 0 < n := Nat.zero_lt_of_lt j₀.isLt
  have hne : Nonempty (Fin n ⊕ Fin m) := ⟨.inl j₀⟩
  have hcard : 2 ≤ Fintype.card (Fin n ⊕ Fin m) := by simp [Fintype.card_sum]; omega
  have hnn := isNonnegWeightMatrix_modifiedWeightMatrix hw hdelta
  have hmult := rootMultiplicity_zero_outLaplacian_eq_one_of_isUnilateral hnn
    (isUnilateral_edgeDigraph_modifiedWeightMatrix deltaVec hm hw_pos)
  have hre : ∀ z ∈ spectrumComplex (modifiedLaplacian n m wVec deltaVec), z ≠ 0 → 0 < z.re :=
    fun _ hz hzne ↦ re_pos_of_mem_spectrumComplex_outLaplacian hnn hz hzne
  exact ⟨hmult, hre, (spectralGapRe_characterizations hcard hmult hre).2.1⟩

theorem unmodifiedLaplacian_simple_zero_and_pos_gap {n m : ℕ} {wVec : Fin n → ℝ} (hm : 0 < m)
    (hw : ∀ i, 0 ≤ wVec i) (hw_pos : 0 < cutsetSum wVec) :
    rootMultiplicity 0 (unmodifiedLaplacian n m wVec).charpoly = 1 ∧
      (∀ z ∈ spectrumComplex (unmodifiedLaplacian n m wVec), z ≠ 0 → 0 < z.re) ∧
      0 < spectralGapRe (unmodifiedLaplacian n m wVec) :=
  modifiedLaplacian_zero n m wVec ▸
    modifiedLaplacian_simple_zero_and_pos_gap hm hw hw_pos fun _ ↦ le_rfl

end CycleStarMatrices

/-! ### 4. Diffusively Coupled Oscillator Networks and Synchronizability -/
section Synchronization

/-- Network `(G, f, H)` of identical `l`-dimensional oscillators diffusively coupled along `G`. -/
structure CoupledOscillatorNetwork (V : Type*) (l : ℕ) where
  /-- Weighted adjacency matrix `A_G = (A_{ij})` with arc `j → i` of weight `A_{ij}`. -/
  weightMatrix : Matrix V V ℝ
  /-- Isolated node vector field `f : ℝ^l → ℝ^l`. -/
  isolatedDynamics : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)
  /-- Diffusive coupling function `H : ℝ^l → ℝ^l`. -/
  couplingFn : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)

/-- Coupled network vector field `f(x_i) + Θ ∑_j A_{ij} H(x_j - x_i)` at node `i`. -/
def coupledVectorField {V : Type*} [Fintype V] {l : ℕ} (net : CoupledOscillatorNetwork V l)
    (theta : ℝ) (x : V → EuclideanSpace ℝ (Fin l)) (i : V) : EuclideanSpace ℝ (Fin l) :=
  net.isolatedDynamics (x i) + theta • ∑ j : V, net.weightMatrix i j • net.couplingFn (x j - x i)

/-- Synchronization manifold `{x : V → ℝ^l | ∃ u ∈ U, ∀ i, x_i = u}` associated to `U ⊆ ℝ^l`. -/
def synchronizationManifold (V : Type*) {l : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin l))) : Set (V → EuclideanSpace ℝ (Fin l)) :=
  {x | ∃ u ∈ U, ∀ i : V, x i = u}
@[simp, grind =] theorem mem_synchronizationManifold_iff {V : Type*} {l : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin l))} {x : V → EuclideanSpace ℝ (Fin l)} :
    x ∈ synchronizationManifold V U ↔ ∃ u ∈ U, ∀ i : V, x i = u := Iff.rfl

/-- Critical coupling strength `Θ_c = ρ / Re(λ₂(L_G))`. -/
noncomputable def criticalCouplingStrength {V : Type*} [Fintype V] [DecidableEq V]
    (G : Matrix V V ℝ) (rho : ℝ) : ℝ := rho / spectralGapRe G.outLaplacian
/-- Synchronizability comparison `Θ_c(G₁) < Θ_c(G₂)` between two networks (Definition 1). -/
def IsMoreSynchronizable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₁ : Matrix V₁ V₁ ℝ) (rho₁ : ℝ) (G₂ : Matrix V₂ V₂ ℝ) (rho₂ : ℝ) : Prop :=
  criticalCouplingStrength G₁ rho₁ < criticalCouplingStrength G₂ rho₂

theorem isMoreSynchronizable_iff_spectralGapRe_gt {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : Matrix V₁ V₁ ℝ} {G₂ : Matrix V₂ V₂ ℝ} {rho : ℝ}
    (hrho : 0 < rho) (h₁ : 0 < spectralGapRe G₁.outLaplacian)
    (h₂ : 0 < spectralGapRe G₂.outLaplacian) :
    IsMoreSynchronizable G₁ rho G₂ rho ↔
      spectralGapRe G₂.outLaplacian < spectralGapRe G₁.outLaplacian :=
  div_lt_div_iff_of_pos_left hrho h₁ h₂

end Synchronization

end Papers.arxiv_2409_01244
