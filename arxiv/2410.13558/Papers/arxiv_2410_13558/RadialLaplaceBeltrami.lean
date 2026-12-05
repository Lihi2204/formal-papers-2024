module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2410_13558.RadialLaplaceBeltramiCore
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Radial Laplace–Beltrami Operator: Triangular Action on Monomial Symmetric Polynomials

Formalizes the upper-triangular action of the radial Laplace–Beltrami operator `Δ` on monomial
symmetric polynomials `MvPolynomial.msymm` from Subsection 4.5 (Eqs. (4.15)–(4.16), lines
527–542) of Haoming Wang, *An explicit formula for zonal polynomials* (`arXiv:2410.13558`,
`CC0 1.0`). Re-exports `RadialLaplaceBeltramiCore`.

## Main declarations

* `Papers.arxiv_2410_13558.laplaceBeltramiUpperPoly`: symmetric polynomial encoding the
  strictly dominated off-diagonal terms of `Δ(m_μ)`.
* `Papers.arxiv_2410_13558.msymm_support_spec`,
  `Papers.arxiv_2410_13558.msymm_support_perm_iff`: support and permutation invariance of
  `MvPolynomial.msymm`.
* `Papers.arxiv_2410_13558.laplaceBeltramiRadial_msymm_eq_add_sum_upperPoly`: explicit
  upper-triangular action of `Δ` on `m_μ(y)`.
* `Papers.arxiv_2410_13558.laplaceBeltramiRadial_msymm_eq_add_sum_strictlyDominates`:
  existential upper-triangular form `Δ(m_μ)(y) = λ_μ m_μ(y) + ∑_{μ ⊳ ν} c_{μ,ν} m_ν(y)`.

## Source correspondence

* `inventiones.tex` Subsection 4.5 (lines 527–542):
  * Eqs. (4.15)–(4.16): `laplaceBeltramiRadial_msymm_eq_add_sum_upperPoly`,
    `laplaceBeltramiRadial_msymm_eq_add_sum_strictlyDominates` (and re-exported declarations in
    `RadialLaplaceBeltramiCore`).

## Formalization notes

* See `Papers/arxiv_2410_13558/RadialLaplaceBeltramiCore.lean` for the Eq. (4.16) uniform
  eigenvalue shift statement discrepancy (`erratum_eq4_16_eigenvalue_shift_counterexample`).
-/

public section

namespace Papers.arxiv_2410_13558

section LaplaceBeltramiMsymm

private lemma contDiff_monomial_update {n : ℕ} (a : Fin n → ℕ) (i : Fin n) (y : Fin n → ℝ) :
    ContDiff ℝ 2 (fun t ↦ ∏ r : Fin n, Function.update y i t r ^ a r) := by
  have h : (fun t : ℝ ↦ ∏ r : Fin n, Function.update y i t r ^ a r) =
      fun t : ℝ ↦ (∏ r ∈ Finset.univ.erase i, y r ^ a r) * t ^ a i := by
    ext t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1; refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [h]; fun_prop

private lemma prod_monomial_swap_pair {n : ℕ} (a : Fin n →₀ ℕ) {i j : Fin n} (hij : i ≠ j)
    (y : Fin n → ℝ) :
    (∏ r : Fin n, y r ^ a r) =
      (∏ r ∈ (Finset.univ.erase i).erase j, y r ^ a r) * (y i ^ a i * y j ^ a j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]; ring

private lemma prod_monomial_transferExp {n : ℕ} (a : Fin n →₀ ℕ) {i j : Fin n} (hij : i ≠ j)
    (t : ℕ) (y : Fin n → ℝ) :
    (∏ r : Fin n, y r ^ transferExp a i j t r) =
      (∏ r ∈ (Finset.univ.erase i).erase j, y r ^ a r) * (y i ^ (a i - t) * y j ^ (a j + t)) := by
  rw [prod_monomial_swap_pair _ hij, transferExp_apply_same_left _ hij,
    transferExp_apply_same_right]
  congr 1; refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
  have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  rw [transferExp_apply_of_ne _ hri hrj]

private lemma two_var_cross_identity {x y : ℝ} (hxy : x ≠ y) {p q : ℕ} (hpq : q < p) :
    (p : ℝ) * (x / (x - y)) * (x ^ p * y ^ q) + (q : ℝ) * (y / (y - x)) * (x ^ p * y ^ q) +
      ((q : ℝ) * (x / (x - y)) * (x ^ q * y ^ p) + (p : ℝ) * (y / (y - x)) * (x ^ q * y ^ p)) =
      (p : ℝ) * (x ^ p * y ^ q + x ^ q * y ^ p) +
        ((p - q : ℕ) : ℝ) * ∑ t ∈ Finset.Icc 1 (p - q - 1), x ^ (p - t) * y ^ (q + t) := by
  have hsub1 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq; clear hpq
  have htele : (x - y) * ∑ t ∈ Finset.Icc 1 d, x ^ (q + 1 + d - t) * y ^ (q + t) =
      x ^ (q + 1 + d) * y ^ (q + 1) - x ^ (q + 1) * y ^ (q + 1 + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add]
      have hsum_shift :
          (x - y) * ∑ t ∈ Finset.Icc 1 d, x ^ (q + 1 + (d + 1) - t) * y ^ (q + t) =
            x * ((x - y) * ∑ t ∈ Finset.Icc 1 d, x ^ (q + 1 + d - t) * y ^ (q + t)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht_le : t ≤ d := (Finset.mem_Icc.mp ht).2
        rw [show q + 1 + (d + 1) - t = (q + 1 + d - t) + 1 by omega, pow_succ']; ring
      rw [hsum_shift, ih, show q + 1 + (d + 1) - (d + 1) = q + 1 by omega,
        show q + (d + 1) = q + 1 + d by omega,
        show q + 1 + (d + 1) = (q + 1 + d) + 1 by omega, pow_succ', pow_succ']; ring
  rw [show q + d + 1 - q - 1 = d by omega, show q + d + 1 - q = d + 1 by omega,
    show q + d + 1 = q + 1 + d by omega, show y - x = -(x - y) by ring]
  push_cast; field_simp [hsub1]
  have h1 : x ^ (q + 1 + d) * y ^ q * ((q + 1 + d) * x - y * q) +
      x ^ q * y ^ (q + 1 + d) * (x * q - (q + 1 + d) * y) =
      (q + 1 + d) * (x - y) * (x ^ (q + 1 + d) * y ^ q + x ^ q * y ^ (q + 1 + d)) +
        (d + 1) * (x ^ (q + 1 + d) * y ^ (q + 1) - x ^ (q + 1) * y ^ (q + 1 + d)) := by
    rw [pow_succ x q, pow_succ y q]; ring
  linear_combination h1 - ((d : ℝ) + 1) * htele

private lemma map_univ_val_eq_cons_cons {n : ℕ} (a : Fin n →₀ ℕ) {i j : Fin n} (hij : i ≠ j) :
    Multiset.map a Finset.univ.val =
      a i ::ₘ a j ::ₘ Multiset.map a ((Finset.univ.erase i).erase j).val := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert i (insert j ((Finset.univ.erase i).erase j)) := by
    ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase]; tauto
  have hval : (Finset.univ : Finset (Fin n)).val =
      i ::ₘ j ::ₘ ((Finset.univ.erase i).erase j).val := by
    conv_lhs => rw [huniv]
    rw [Finset.insert_val_of_notMem (by simp [hij]),
      Finset.insert_val_of_notMem (Finset.notMem_erase j _)]
  rw [hval, Multiset.map_cons, Multiset.map_cons]

private lemma weightPartition_eq_ofSums_map_univ {n f : ℕ} (b : Fin n →₀ ℕ) (hb : b.degree = f) :
    TauCeti.weightPartition b hb =
      Nat.Partition.ofSums f (Multiset.map b Finset.univ.val) (by
        rw [← Finset.sum_eq_multiset_sum, ← Finsupp.degree_eq_sum]; exact hb) := by
  refine Nat.Partition.ext ?_
  rw [TauCeti.weightPartition_parts]; simp only [Nat.Partition.ofSums]
  have huniv : (Finset.univ : Finset (Fin n)).val = b.support.val + b.supportᶜ.val := by
    rw [Finset.compl_eq_univ_sdiff, Finset.sdiff_val,
      add_tsub_cancel_of_le (Finset.val_le_iff.mpr b.support.subset_univ)]
  have hzero : Multiset.filter (· ≠ 0) (Multiset.map b b.supportᶜ.val) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact not_not.mpr (Finsupp.notMem_support_iff.mp (Finset.mem_compl.mp hr))
  have hpos : Multiset.filter (· ≠ 0) (Multiset.map b b.support.val) =
      Multiset.map b b.support.val :=
    Multiset.filter_eq_self.mpr fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx; exact Finsupp.mem_support_iff.mp hr
  rw [huniv, Multiset.map_add, Multiset.filter_add, hpos, hzero, add_zero]

private lemma weightPartition_transferExp_strictlyDominates {n f : ℕ} {a : Fin n →₀ ℕ}
    (ha : a.degree = f) {i j : Fin n} (hij : a j < a i) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ a i - a j - 1) :
    (TauCeti.weightPartition a ha).StrictlyDominates
      (TauCeti.weightPartition (transferExp a i j t)
        ((transferExp_degree a (fun h ↦ by subst h; exact lt_irrefl _ hij)
          (by omega)).trans ha)) := by
  have hij_ne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
  let d' := transferExp a i j t
  have hd' : d'.degree = f := (transferExp_degree a hij_ne (by omega)).trans ha
  let M := Multiset.map a ((Finset.univ.erase i).erase j).val
  have hmap_a : Multiset.map a Finset.univ.val = a i ::ₘ a j ::ₘ M :=
    map_univ_val_eq_cons_cons a hij_ne
  have hmap_d' : Multiset.map d' Finset.univ.val = (a i - t) ::ₘ (a j + t) ::ₘ M := by
    rw [map_univ_val_eq_cons_cons d' hij_ne]
    have hM : Multiset.map d' ((Finset.univ.erase i).erase j).val = M :=
      Multiset.map_congr rfl fun r hr ↦ by
        have hr' := Finset.mem_val.mp hr
        have hrj : r ≠ j := (Finset.mem_erase.mp hr').1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr').2).1
        exact transferExp_apply_of_ne a hri hrj t
    rw [show d' i = a i - t from transferExp_apply_same_left a hij_ne t,
      show d' j = a j + t from transferExp_apply_same_right a i j t, hM]
  rw [weightPartition_eq_ofSums_map_univ a ha, weightPartition_eq_ofSums_map_univ d' hd']
  have hsum1 : (a i ::ₘ a j ::ₘ M).sum = f := by
    rw [← hmap_a, ← Finset.sum_eq_multiset_sum, ← Finsupp.degree_eq_sum]; exact ha
  have hsum2 : ((a i - t) ::ₘ (a j + t) ::ₘ M).sum = f := by
    rw [← hmap_d', ← Finset.sum_eq_multiset_sum, ← Finsupp.degree_eq_sum]; exact hd'
  have h1 : Nat.Partition.ofSums f (Multiset.map a Finset.univ.val)
      (by rw [← Finset.sum_eq_multiset_sum, ← Finsupp.degree_eq_sum]; exact ha) =
      Nat.Partition.ofSums f (a i ::ₘ a j ::ₘ M) hsum1 := by congr 1
  have h2 : Nat.Partition.ofSums f (Multiset.map d' Finset.univ.val)
      (by rw [← Finset.sum_eq_multiset_sum, ← Finsupp.degree_eq_sum]; exact hd') =
      Nat.Partition.ofSums f ((a i - t) ::ₘ (a j + t) ::ₘ M) hsum2 := by congr 1
  rw [h1, h2]; exact strictlyDominates_transfer M hij ht1 ht2 hsum1 hsum2

private lemma equivMapDomain_transferExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ)
    (i j : Fin n) (t : ℕ) :
    Finsupp.equivMapDomain σ (transferExp a i j t) =
      transferExp (Finsupp.equivMapDomain σ a) (σ i) (σ j) t := by
  ext r
  rw [Finsupp.equivMapDomain_apply, transferExp_apply, transferExp_apply]
  by_cases hrj : r = σ j
  · subst hrj; simp
  · rw [Function.update_of_ne hrj, Function.update_of_ne (fun h ↦ hrj (by simp [← h]))]
    by_cases hri : r = σ i
    · subst hri; simp
    · rw [Function.update_of_ne hri, Function.update_of_ne (fun h ↦ hri (by simp [← h]))]; rfl

private lemma sum_erase_eq_sum_Ioi_add {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (g i j + g j i) := by
  have hsplit : ∀ i : Fin n,
      (Finset.univ.erase i : Finset (Fin n)) = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  simp_rw [hsplit, Finset.sum_union (hdisj _), Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.Iio i, g i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, g j i := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simpa [Finset.mem_sigma] using hp)
      (fun p₁ _ p₂ _ h ↦ by
        cases p₁; cases p₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_sigma] using hq, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hswap, add_comm]

/-- Upper-triangular polynomial `∑_{i,j} ∑_{a : a_j < a_i} ∑_t (a_i - a_j) X^{transferExp a i j t}`
encoding the sub-dominant terms of `Δ(m_μ)`. -/
noncomputable def laplaceBeltramiUpperPoly (n f : ℕ) (μ : f.Partition) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    ∑ a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support.filter (fun a ↦ a j < a i),
      ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
        MvPolynomial.monomial (transferExp a i j t) ((a i - a j : ℕ) : ℝ)

theorem laplaceBeltramiUpperPoly_def (n f : ℕ) (μ : f.Partition) :
    laplaceBeltramiUpperPoly n f μ =
      ∑ i : Fin n, ∑ j : Fin n,
        ∑ a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support.filter (fun a ↦ a j < a i),
          ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
            MvPolynomial.monomial (transferExp a i j t) ((a i - a j : ℕ) : ℝ) := by rfl

/-- Support characterization of `MvPolynomial.msymm (Fin n) ℝ μ`. -/
theorem msymm_support_spec {n f : ℕ} (μ : f.Partition) {a : Fin n →₀ ℕ}
    (ha : a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support) :
    ∃ hdeg : a.degree = f, TauCeti.weightPartition a hdeg = μ ∧
      (MvPolynomial.msymm (Fin n) ℝ μ).coeff a = 1 := by
  have hne : (MvPolynomial.msymm (Fin n) ℝ μ).coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  by_cases hdeg : a.degree = f
  · refine ⟨hdeg, ?_⟩
    have hc := TauCeti.coeff_msymm (σ := Fin n) ℝ μ hdeg
    rw [hc] at hne
    split_ifs at hne with hw
    · exact ⟨hw, by rw [hc, ite_eq_left_iff.mpr fun h ↦ absurd hw h]⟩
    · exact absurd rfl hne
  · exact absurd (TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ μ hdeg) hne

private lemma laplaceBeltramiUpperPoly_isHomogeneous (n f : ℕ) (μ : f.Partition) :
    (laplaceBeltramiUpperPoly n f μ).IsHomogeneous f := by
  refine MvPolynomial.IsHomogeneous.sum _ _ f fun i _ ↦
    MvPolynomial.IsHomogeneous.sum _ _ f fun j _ ↦
      MvPolynomial.IsHomogeneous.sum _ _ f fun a ha ↦
        MvPolynomial.IsHomogeneous.sum _ _ f fun t ht ↦ ?_
  obtain ⟨ha_deg, _, _⟩ := msymm_support_spec μ (Finset.mem_filter.mp ha).1
  have hij_lt : a j < a i := (Finset.mem_filter.mp ha).2
  have hij_ne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij_lt
  have ht_le : t ≤ a i := by have := (Finset.mem_Icc.mp ht).2; omega
  exact MvPolynomial.isHomogeneous_monomial ((a i - a j : ℕ) : ℝ)
    ((transferExp_degree a hij_ne ht_le).trans ha_deg)

/-- Permutation invariance of the monomial support of `MvPolynomial.msymm (Fin n) ℝ μ`. -/
theorem msymm_support_perm_iff {n f : ℕ} (μ : f.Partition)
    (σ : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ) :
    Finsupp.equivMapDomain σ a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support ↔
      a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support := by
  simp only [MvPolynomial.mem_support_iff, ne_eq]
  have hc : (MvPolynomial.msymm (Fin n) ℝ μ).coeff (Finsupp.equivMapDomain σ a) =
      (MvPolynomial.msymm (Fin n) ℝ μ).coeff a := by
    conv_lhs => rw [← MvPolynomial.msymm_isSymmetric (Fin n) ℝ μ σ]
    rw [Finsupp.equivMapDomain_eq_mapDomain]
    exact MvPolynomial.coeff_rename_mapDomain _ σ.injective _ _
  rw [hc]

private lemma laplaceBeltramiUpperPoly_isSymmetric (n f : ℕ) (μ : f.Partition) :
    (laplaceBeltramiUpperPoly n f μ).IsSymmetric := by
  intro σ; dsimp only [laplaceBeltramiUpperPoly]
  simp only [map_sum, MvPolynomial.rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain,
    equivMapDomain_transferExp]
  have hσ_inv : ∀ b : Fin n →₀ ℕ,
      Finsupp.equivMapDomain σ.symm (Finsupp.equivMapDomain σ b) = b := fun b ↦ by ext r; simp
  refine Fintype.sum_equiv σ _ _ fun i ↦ Fintype.sum_equiv σ _ _ fun j ↦ ?_
  refine Finset.sum_bij (fun a _ ↦ Finsupp.equivMapDomain σ a)
    (fun a ha ↦ Finset.mem_filter.mpr
      ⟨(msymm_support_perm_iff μ σ a).mpr (Finset.mem_filter.mp ha).1,
        by simpa using (Finset.mem_filter.mp ha).2⟩)
    (fun b₁ _ b₂ _ h ↦ by rw [← hσ_inv b₁, h, hσ_inv b₂])
    (fun b hb ↦ ⟨Finsupp.equivMapDomain σ.symm b,
      Finset.mem_filter.mpr ⟨(msymm_support_perm_iff μ σ.symm b).mpr (Finset.mem_filter.mp hb).1,
        by simpa using (Finset.mem_filter.mp hb).2⟩, by ext r; simp⟩)
    (fun _ _ ↦ by simp)

private lemma laplaceBeltramiUpperPoly_eq_sum_msymm (n f : ℕ) (μ : f.Partition) :
    laplaceBeltramiUpperPoly n f μ =
      ∑ ν ∈ Finset.univ.filter (fun ν : f.Partition ↦ μ.StrictlyDominates ν),
        (laplaceBeltramiUpperPoly n f μ).coeff (TauCeti.partWeight (Fin n) ν) •
          MvPolynomial.msymm (Fin n) ℝ ν := by
  have hR_dom : ∀ ν : f.Partition, ν.parts.card ≤ n →
      (laplaceBeltramiUpperPoly n f μ).coeff (TauCeti.partWeight (Fin n) ν) ≠ 0 →
        μ.StrictlyDominates ν := by
    intro ν hν_le hcoeff; dsimp only [laplaceBeltramiUpperPoly] at hcoeff
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff
    obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
    obtain ⟨a, ha_filt, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj_ne
    obtain ⟨t, ht_icc, ht_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_ne
    have heq_exp : transferExp a i j t = TauCeti.partWeight (Fin n) ν := by
      by_contra hne; exact ht_ne (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    obtain ⟨ha_deg, hwa, _⟩ := msymm_support_spec μ (Finset.mem_filter.mp ha_filt).1
    have hij_lt : a j < a i := (Finset.mem_filter.mp ha_filt).2
    have ht_bounds := Finset.mem_Icc.mp ht_icc
    have hstrict := weightPartition_transferExp_strictlyDominates ha_deg hij_lt
      ht_bounds.1 ht_bounds.2
    rw [hwa] at hstrict
    have hν_parts : ν.parts.card ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hν_le
    have hwp_deg : (TauCeti.partWeight (Fin n) ν).degree = f :=
      TauCeti.degree_partWeight ν hν_parts
    have hwp_part : TauCeti.weightPartition (TauCeti.partWeight (Fin n) ν) hwp_deg = ν :=
      TauCeti.weightPartition_partWeight ν hwp_deg
    have heq_wp : TauCeti.weightPartition (transferExp a i j t)
          ((transferExp_degree a (fun h ↦ by subst h; exact lt_irrefl _ hij_lt)
            (by omega)).trans ha_deg) =
          TauCeti.weightPartition (TauCeti.partWeight (Fin n) ν) hwp_deg := by simp only [heq_exp]
    rwa [heq_wp, hwp_part] at hstrict
  ext d; rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hd : d.degree = f
  · let ξ := TauCeti.weightPartition d hd
    have hξ_le : ξ.parts.card ≤ n := by
      dsimp only [ξ]
      simpa [Fintype.card_fin] using TauCeti.card_parts_weightPartition_le (σ := Fin n) d hd
    rw [TauCeti.coeff_eq_coeff_partWeight (laplaceBeltramiUpperPoly_isSymmetric n f μ) hd]
    by_cases hξ_dom : μ.StrictlyDominates ξ
    · rw [Finset.sum_eq_single ξ]
      · rw [TauCeti.coeff_msymm (σ := Fin n) ℝ ξ hd,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      · intro ν _ hνξ
        rw [TauCeti.coeff_msymm (σ := Fin n) ℝ ν hd,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hνξ), mul_zero]
      · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ_dom⟩) hmem
    · have hc0 : (laplaceBeltramiUpperPoly n f μ).coeff (TauCeti.partWeight (Fin n) ξ) = 0 := by
        by_contra hne; exact hξ_dom (hR_dom ξ hξ_le hne)
      rw [hc0]
      exact (Finset.sum_eq_zero fun ν hν ↦ by
        have hν_ne : ξ ≠ ν := fun h ↦ hξ_dom (h ▸ (Finset.mem_filter.mp hν).2)
        rw [TauCeti.coeff_msymm (σ := Fin n) ℝ ν hd,
          ite_eq_right_iff.mpr fun h ↦ absurd h hν_ne, mul_zero]).symm
  · rw [(laplaceBeltramiUpperPoly_isHomogeneous n f μ).coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun ν _ ↦ by
      rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ ν hd, mul_zero]).symm

private lemma msymm_exists_perm_pad {n f : ℕ} (μ : f.Partition) {a : Fin n →₀ ℕ}
    (ha : a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, a (σ i) = padParts n μ i := by
  obtain ⟨ha_deg, hwa, _⟩ := msymm_support_spec μ ha
  obtain ⟨e, he⟩ := TauCeti.exists_perm_mapDomain_eq_partWeight (σ := Fin n) a ha_deg
  rw [hwa] at he
  let e_fin : Fin n ≃ Fin n :=
    (Fintype.equivFin (Fin n)).trans (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
  refine ⟨e_fin.symm.trans e.symm, fun i ↦ ?_⟩
  have h1 := DFunLike.congr_fun he (e_fin.symm i)
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply] at h1
  rw [Equiv.trans_apply, h1, TauCeti.partWeight_apply, YoungDiagram.rowLen_ofPartition,
    padParts_apply]
  have hcast : ((Fintype.equivFin (Fin n)) (e_fin.symm i) : ℕ) = i.1 := by simp [e_fin]
  rw [hcast]

private lemma msymm_sum_max_Ioi_eq {n f : ℕ} (μ : f.Partition) {a : Fin n →₀ ℕ}
    (ha : a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support) :
    (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (max (a i) (a j) : ℝ)) =
      ∑ i : Fin n, ((n - 1 - i.1 : ℕ) : ℝ) * (padParts n μ i : ℝ) := by
  obtain ⟨σ, hσ⟩ := msymm_exists_perm_pad μ ha
  have hdouble : ∀ g : Fin n → ℕ, 2 * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (max (g i) (g j) : ℝ)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (max (g i) (g j) : ℝ) := fun g ↦ by
    rw [sum_erase_eq_sum_Ioi_add, two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [max_comm (g j : ℝ) (g i : ℝ)]
  have herase_eq : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (max (a i) (a j) : ℝ)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (max (padParts n μ i) (padParts n μ j) : ℝ) := by
    refine (Fintype.sum_equiv σ _ _ fun i ↦ ?_).symm
    have her : Finset.univ.erase (σ i) = (Finset.univ.erase i).map σ.toEmbedding := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ ⟨σ.symm x, fun h' ↦ h (by simp [← h']), by simp⟩,
        fun ⟨z, hz, hzx⟩ ↦ by subst hzx; exact σ.injective.ne hz⟩
    rw [her, Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ by simp [hσ]
  have hsum_max_eq : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (max (a i) (a j) : ℝ)) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (max (padParts n μ i) (padParts n μ j) : ℝ) := by
    have h1 := hdouble a; have h2 := hdouble (padParts n μ); linarith
  rw [hsum_max_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hanti : ∀ j ∈ Finset.Ioi i,
      (max (padParts n μ i) (padParts n μ j) : ℝ) = (padParts n μ i : ℝ) := fun j hj ↦ by
    rw [max_eq_left (Nat.cast_le.mpr (padParts_antitone n μ (Finset.mem_Ioi.mp hj).le))]
  rw [Finset.sum_congr rfl hanti, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul]

private lemma laplaceBeltrami_cross_pair {n f : ℕ} (μ : f.Partition) {y : Fin n → ℝ}
    {i j : Fin n} (hij : i ≠ j) (hyij : y i ≠ y j) :
    (∑ a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support,
      (((a i : ℝ) * (y i / (y i - y j)) + (a j : ℝ) * (y j / (y j - y i))) *
        (∏ r : Fin n, y r ^ a r))) =
      (∑ a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support,
        (max (a i) (a j) : ℝ) * (∏ r : Fin n, y r ^ a r)) +
      ∑ a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support.filter (fun a ↦ a j < a i),
        ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
          ((a i - a j : ℕ) : ℝ) * (∏ r : Fin n, y r ^ (transferExp a i j t) r) := by
  let S := (MvPolynomial.msymm (Fin n) ℝ μ).support
  let F : (Fin n →₀ ℕ) → ℝ := fun a ↦
    ((a i : ℝ) * (y i / (y i - y j)) + (a j : ℝ) * (y j / (y j - y i))) * (∏ r : Fin n, y r ^ a r)
  let D : (Fin n →₀ ℕ) → ℝ := fun a ↦ (max (a i) (a j) : ℝ) * (∏ r : Fin n, y r ^ a r)
  have hS_split : ∀ f_val : (Fin n →₀ ℕ) → ℝ, ∑ a ∈ S, f_val a =
      (∑ a ∈ S.filter (fun a ↦ a i = a j), f_val a) +
      ((∑ a ∈ S.filter (fun a ↦ a j < a i), f_val a) +
        (∑ a ∈ S.filter (fun a ↦ a i < a j), f_val a)) := by
    intro f_val
    have h1 : S = S.filter (fun a ↦ a i = a j) ∪
        (S.filter (fun a ↦ a j < a i) ∪ S.filter (fun a ↦ a i < a j)) := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun ha ↦ ?_, by rintro (⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha⟩
      rcases lt_trichotomy (a i) (a j) with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨ha, hlt⟩)
      · exact Or.inl ⟨ha, heq⟩
      · exact Or.inr (Or.inl ⟨ha, hgt⟩)
    have hd1 : Disjoint (S.filter (fun a ↦ a i = a j))
        (S.filter (fun a ↦ a j < a i) ∪ S.filter (fun a ↦ a i < a j)) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      have heq := (Finset.mem_filter.mp ha1).2
      rcases Finset.mem_union.mp ha2 with h | h
      · exact (Finset.mem_filter.mp h).2.ne heq.symm
      · exact (Finset.mem_filter.mp h).2.ne heq
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd1,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
  let τ : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := Finsupp.equivMapDomain (Equiv.swap i j)
  have hτ_inv : ∀ b : Fin n →₀ ℕ, τ (τ b) = b := fun b ↦ by ext r; simp [τ]
  have hτ_bij : ∀ f_val : (Fin n →₀ ℕ) → ℝ, ∑ a ∈ S.filter (fun a ↦ a i < a j), f_val a =
      ∑ a ∈ S.filter (fun a ↦ a j < a i), f_val (τ a) := fun f_val ↦
    Finset.sum_bij (fun a _ ↦ τ a)
      (fun a ha ↦ Finset.mem_filter.mpr
        ⟨(msymm_support_perm_iff μ (Equiv.swap i j) a).mpr (Finset.mem_filter.mp ha).1,
          by simpa [τ] using (Finset.mem_filter.mp ha).2⟩)
      (fun b₁ _ b₂ _ h ↦ by rw [← hτ_inv b₁, h, hτ_inv b₂])
      (fun b hb ↦ ⟨τ b, Finset.mem_filter.mpr
        ⟨(msymm_support_perm_iff μ (Equiv.swap i j) b).mpr (Finset.mem_filter.mp hb).1,
          by simpa [τ] using (Finset.mem_filter.mp hb).2⟩, hτ_inv b⟩)
      (fun a _ ↦ congrArg f_val (hτ_inv a).symm)
  have hF_eq : ∀ a ∈ S.filter (fun a ↦ a i = a j), F a = D a := by
    intro a ha; have heq : a i = a j := (Finset.mem_filter.mp ha).2
    simp only [F, D, heq, max_self, show y j - y i = -(y i - y j) by ring]
    field_simp [sub_ne_zero.mpr hyij]; ring
  have hF_pair : ∀ a ∈ S.filter (fun a ↦ a j < a i), F a + F (τ a) = D a + D (τ a) +
      ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
        ((a i - a j : ℕ) : ℝ) * (∏ r : Fin n, y r ^ (transferExp a i j t) r) := by
    intro a ha; have hlt : a j < a i := (Finset.mem_filter.mp ha).2
    have hτi : τ a i = a j := by simp [τ]
    have hτj : τ a j = a i := by simp [τ]
    have hprod_τ : (∏ r : Fin n, y r ^ (τ a) r) =
        (∏ r ∈ (Finset.univ.erase i).erase j, y r ^ a r) * (y i ^ a j * y j ^ a i) := by
      rw [prod_monomial_swap_pair (τ a) hij, hτi, hτj]
      congr 1; refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [τ, Equiv.swap_apply_of_ne_of_ne hri hrj]
    simp only [F, D, hτi, hτj, max_eq_left (Nat.cast_le.mpr hlt.le),
      max_eq_right (Nat.cast_le.mpr hlt.le)]
    rw [prod_monomial_swap_pair a hij, hprod_τ]; simp_rw [prod_monomial_transferExp a hij]
    set P0 := ∏ r ∈ (Finset.univ.erase i).erase j, y r ^ a r
    have h1 :
        ((a i : ℝ) * (y i / (y i - y j)) + (a j : ℝ) * (y j / (y j - y i))) *
          (P0 * (y i ^ a i * y j ^ a j)) +
        ((a j : ℝ) * (y i / (y i - y j)) + (a i : ℝ) * (y j / (y j - y i))) *
          (P0 * (y i ^ a j * y j ^ a i)) =
        P0 * ((a i : ℝ) * (y i / (y i - y j)) * (y i ^ a i * y j ^ a j) +
          (a j : ℝ) * (y j / (y j - y i)) * (y i ^ a i * y j ^ a j) +
          ((a j : ℝ) * (y i / (y i - y j)) * (y i ^ a j * y j ^ a i) +
            (a i : ℝ) * (y j / (y j - y i)) * (y i ^ a j * y j ^ a i))) := by ring
    rw [h1, two_var_cross_identity hyij hlt, mul_add]
    congr 1
    · ring
    · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hpair_sum :
      (∑ a ∈ S.filter (fun a ↦ a j < a i), (F a + F (τ a))) =
      (∑ a ∈ S.filter (fun a ↦ a j < a i), (D a + D (τ a))) +
      ∑ a ∈ S.filter (fun a ↦ a j < a i), ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
        ((a i - a j : ℕ) : ℝ) * (∏ r : Fin n, y r ^ (transferExp a i j t) r) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hF_pair
  change ∑ a ∈ S, F a = (∑ a ∈ S, D a) + _
  rw [hS_split F, hS_split D, hτ_bij F, hτ_bij D,
    Finset.sum_congr rfl hF_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hpair_sum]
  ring

private lemma laplaceBeltrami_upper_pair_symm {n f : ℕ} (μ : f.Partition) (y : Fin n → ℝ)
    (i j : Fin n) :
    (∑ a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support.filter (fun a ↦ a j < a i),
      ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
        ((a i - a j : ℕ) : ℝ) * (∏ r : Fin n, y r ^ (transferExp a i j t) r)) =
    (∑ a ∈ (MvPolynomial.msymm (Fin n) ℝ μ).support.filter (fun a ↦ a i < a j),
      ∑ t ∈ Finset.Icc 1 (a j - a i - 1),
        ((a j - a i : ℕ) : ℝ) * (∏ r : Fin n, y r ^ (transferExp a j i t) r)) := by
  by_cases hij : i = j
  · subst hij; rfl
  · let τ : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := Finsupp.equivMapDomain (Equiv.swap i j)
    have hτ_inv : ∀ b : Fin n →₀ ℕ, τ (τ b) = b := fun b ↦ by ext r; simp [τ]
    refine Finset.sum_bij (fun a _ ↦ τ a)
      (fun a ha ↦ Finset.mem_filter.mpr
        ⟨(msymm_support_perm_iff μ (Equiv.swap i j) a).mpr (Finset.mem_filter.mp ha).1,
          by simpa [τ] using (Finset.mem_filter.mp ha).2⟩)
      (fun b₁ _ b₂ _ h ↦ by rw [← hτ_inv b₁, h, hτ_inv b₂])
      (fun b hb ↦ ⟨τ b, Finset.mem_filter.mpr
        ⟨(msymm_support_perm_iff μ (Equiv.swap i j) b).mpr (Finset.mem_filter.mp hb).1,
          by simpa [τ] using (Finset.mem_filter.mp hb).2⟩, hτ_inv b⟩)
      (fun a ha ↦ ?_)
    have hlt : a j < a i := (Finset.mem_filter.mp ha).2
    have hτi : τ a i = a j := by simp [τ]
    have hτj : τ a j = a i := by simp [τ]
    rw [hτj, hτi]
    refine Finset.sum_bij (fun t _ ↦ a i - a j - t)
      (fun t ht ↦ by have := Finset.mem_Icc.mp ht; simp only [Finset.mem_Icc]; omega)
      (fun t₁ ht₁ t₂ ht₂ h ↦ by
        have := Finset.mem_Icc.mp ht₁; have := Finset.mem_Icc.mp ht₂; omega)
      (fun s hs ↦ by
        have := Finset.mem_Icc.mp hs
        exact ⟨a i - a j - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun t ht ↦ by
        have := Finset.mem_Icc.mp ht
        congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_; congr 1
        by_cases hrj : r = j
        · rw [hrj, transferExp_apply_same_right, transferExp_apply_same_left _ (Ne.symm hij), hτj]
          omega
        · by_cases hri : r = i
          · rw [hri, transferExp_apply_same_left _ hij, transferExp_apply_same_right]
            simp only [Finsupp.equivMapDomain_apply, τ, Equiv.symm_swap, Equiv.swap_apply_left]
            omega
          · rw [transferExp_apply_of_ne _ hri hrj, transferExp_apply_of_ne _ hrj hri]
            simp [τ, Equiv.swap_apply_of_ne_of_ne hri hrj])

/-- Explicit-coefficient upper-triangular action of `laplaceBeltramiRadial n` on
`MvPolynomial.msymm (Fin n) ℝ μ` at any injective `y : Fin n → ℝ`. -/
theorem laplaceBeltramiRadial_msymm_eq_add_sum_upperPoly
    (n f : ℕ) (μ : f.Partition) {y : Fin n → ℝ} (hy_inj : Function.Injective y) :
    laplaceBeltramiRadial n
      (fun z ↦ MvPolynomial.aeval z (MvPolynomial.msymm (Fin n) ℝ μ)) y =
      laplaceBeltramiRadialEigenvalue n (padParts n μ) *
        MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ μ) +
      ∑ ν ∈ Finset.univ.filter (fun ν : f.Partition ↦ μ.StrictlyDominates ν),
        (((2 : ℝ)⁻¹) * (laplaceBeltramiUpperPoly n f μ).coeff (TauCeti.partWeight (Fin n) ν)) *
          MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ ν) := by
  let S := (MvPolynomial.msymm (Fin n) ℝ μ).support
  have hm_eq_sum : MvPolynomial.msymm (Fin n) ℝ μ = ∑ a ∈ S, MvPolynomial.monomial a (1 : ℝ) := by
    ext d; rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ S
    · obtain ⟨_, _, hc1⟩ := msymm_support_spec μ hd
      rw [hc1, Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; exact ite_eq_right_iff.mpr fun h ↦ absurd h hbd
      · intro hnd; exact absurd hd hnd
    · have hd0 : (MvPolynomial.msymm (Fin n) ℝ μ).coeff d = 0 := by
        by_contra hne; exact hd (MvPolynomial.mem_support_iff.mpr hne)
      rw [hd0]; exact (Finset.sum_eq_zero fun b hb ↦
        ite_eq_right_iff.mpr fun hbd ↦ absurd (hbd ▸ hb) hd).symm
  have haeval_m : ∀ z : Fin n → ℝ, MvPolynomial.aeval z (MvPolynomial.msymm (Fin n) ℝ μ) =
      ∑ a ∈ S, ∏ r : Fin n, z r ^ a r := fun z ↦ by
    conv_lhs => rw [hm_eq_sum]; simp [map_sum, MvPolynomial.aeval_monomial]
  simp_rw [haeval_m]
  rw [laplaceBeltramiRadial_sum S n (fun a z ↦ ∏ r : Fin n, z r ^ a r)
    (fun a _ i z ↦ contDiff_monomial_update a i z)]
  simp_rw [laplaceBeltramiRadial_monomial]; rw [Finset.sum_add_distrib]
  have hdiag_part : (∑ a ∈ S, (∑ i : Fin n, ((a i : ℝ) * ((a i : ℝ) - 1) -
      ((n : ℝ) - 3) * (a i : ℝ))) * (∏ r : Fin n, y r ^ a r)) =
      (∑ i : Fin n, ((padParts n μ i : ℝ) * ((padParts n μ i : ℝ) - 1) -
        ((n : ℝ) - 3) * (padParts n μ i : ℝ))) * (∑ a ∈ S, ∏ r : Fin n, y r ^ a r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    congr 1; obtain ⟨σ, hσ⟩ := msymm_exists_perm_pad μ ha
    rw [← Fintype.sum_equiv σ _ _ fun i ↦ by rw [hσ i]]
  have hcross_swap : (∑ a ∈ S, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ((a i : ℝ) * (y i / (y i - y j))) * (∏ r : Fin n, y r ^ a r)) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ a ∈ S,
        (((a i : ℝ) * (y i / (y i - y j)) + (a j : ℝ) * (y j / (y j - y i))) *
          (∏ r : Fin n, y r ^ a r)) := by
    rw [Finset.sum_comm]
    have hstep : (∑ i : Fin n, ∑ a ∈ S, ∑ j ∈ Finset.univ.erase i,
        ((a i : ℝ) * (y i / (y i - y j))) * (∏ r : Fin n, y r ^ a r)) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ a ∈ S,
          ((a i : ℝ) * (y i / (y i - y j))) * (∏ r : Fin n, y r ^ a r) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hstep, sum_erase_eq_sum_Ioi_add]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ by ring
  let G : Fin n → Fin n → ℝ := fun i j ↦
    ∑ a ∈ S.filter (fun a ↦ a j < a i), ∑ t ∈ Finset.Icc 1 (a i - a j - 1),
      ((a i - a j : ℕ) : ℝ) * (∏ r : Fin n, y r ^ (transferExp a i j t) r)
  have hG_symm : ∀ i j : Fin n, G i j = G j i := fun i j ↦ laplaceBeltrami_upper_pair_symm μ y i j
  have hG_sum : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, G i j) =
      ((2 : ℝ)⁻¹) * MvPolynomial.aeval y (laplaceBeltramiUpperPoly n f μ) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, G i j) = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, G i j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), show G i i = 0 by simp [G],
          zero_add]
    have h2 : MvPolynomial.aeval y (laplaceBeltramiUpperPoly n f μ) =
        ∑ i : Fin n, ∑ j : Fin n, G i j := by
      simp [laplaceBeltramiUpperPoly, S, G, map_sum, MvPolynomial.aeval_monomial]
    rw [h2, h1, sum_erase_eq_sum_Ioi_add]
    simp_rw [← hG_symm, ← two_mul, ← Finset.mul_sum]; ring
  have hmax_part : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ a ∈ S,
      (max (a i) (a j) : ℝ) * (∏ r : Fin n, y r ^ a r)) =
      (∑ i : Fin n, ((n - 1 - i.1 : ℕ) : ℝ) * (padParts n μ i : ℝ)) *
        (∑ a ∈ S, ∏ r : Fin n, y r ^ a r) := by
    have hcomm : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ a ∈ S,
        (max (a i) (a j) : ℝ) * (∏ r : Fin n, y r ^ a r)) =
        ∑ a ∈ S, (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (max (a i) (a j) : ℝ)) *
          (∏ r : Fin n, y r ^ a r) := by
      have h1 : ∀ i : Fin n, (∑ j ∈ Finset.Ioi i, ∑ a ∈ S,
          (max (a i) (a j) : ℝ) * (∏ r : Fin n, y r ^ a r)) =
          ∑ a ∈ S, (∑ j ∈ Finset.Ioi i, (max (a i) (a j) : ℝ)) * (∏ r : Fin n, y r ^ a r) :=
        fun i ↦ by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_mul]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_mul]
    rw [hcomm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [msymm_sum_max_Ioi_eq μ ha]
  rw [hdiag_part, hcross_swap]
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ a ∈ S,
      (((a i : ℝ) * (y i / (y i - y j)) + (a j : ℝ) * (y j / (y j - y i))) *
        (∏ r : Fin n, y r ^ a r))) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ((∑ a ∈ S, (max (a i) (a j) : ℝ) * (∏ r : Fin n, y r ^ a r)) + G i j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      laplaceBeltrami_cross_pair μ (Finset.mem_Ioi.mp hj).ne fun h ↦
        (Finset.mem_Ioi.mp hj).ne (hy_inj h)
  rw [h1]; simp_rw [Finset.sum_add_distrib]; rw [hmax_part, hG_sum, ← add_assoc, ← add_mul]
  have heig_comb : (∑ i : Fin n, ((padParts n μ i : ℝ) * ((padParts n μ i : ℝ) - 1) -
      ((n : ℝ) - 3) * (padParts n μ i : ℝ))) +
      (∑ i : Fin n, ((n - 1 - i.1 : ℕ) : ℝ) * (padParts n μ i : ℝ)) =
      laplaceBeltramiRadialEigenvalue n (padParts n μ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 ≤ n - 1 := Nat.le_pred_of_lt i.2
    have h1 : 1 ≤ n := Nat.zero_lt_of_lt i.2
    rw [Nat.cast_sub hi, Nat.cast_sub h1, Nat.cast_one]; ring
  rw [heig_comb]
  nth_rw 1 [laplaceBeltramiUpperPoly_eq_sum_msymm n f μ]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Upper-triangular action of `laplaceBeltramiRadial n` on monomial symmetric polynomials
`MvPolynomial.msymm (Fin n) ℝ μ` with respect to `Nat.Partition.Dominates`. -/
theorem laplaceBeltramiRadial_msymm_eq_add_sum_strictlyDominates
    (n f : ℕ) (μ : f.Partition) :
    ∃ c : f.Partition → ℝ,
      ∀ {y : Fin n → ℝ}, Function.Injective y →
        laplaceBeltramiRadial n
          (fun z ↦ MvPolynomial.aeval z (MvPolynomial.msymm (Fin n) ℝ μ)) y =
          laplaceBeltramiRadialEigenvalue n (padParts n μ) *
            MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ μ) +
          ∑ ν ∈ Finset.univ.filter (fun ν : f.Partition ↦ μ.StrictlyDominates ν),
            c ν * MvPolynomial.aeval y (MvPolynomial.msymm (Fin n) ℝ ν) :=
  ⟨fun ν ↦ ((2 : ℝ)⁻¹) *
    (laplaceBeltramiUpperPoly n f μ).coeff (TauCeti.partWeight (Fin n) ν),
    fun hy_inj ↦ laplaceBeltramiRadial_msymm_eq_add_sum_upperPoly n f μ hy_inj⟩

end LaplaceBeltramiMsymm

end Papers.arxiv_2410_13558
