module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Monomial

/-!
# Trigonometric Aliasing on the Torus and Gramian Frobenius Gradients

For a finite frequency index set $I \subset \mathbb{Z}^d$, we formalize the trigonometric
polynomial subspace $V(I) = \mathrm{span}\{e^{2\pi i \langle k, \cdot \rangle} : k \in I\}$ inside
$C(\mathbb{T}^d, \mathbb{C})$ on the canonical $d$-dimensional unit torus `UnitAddTorus (Fin d)`
equipped with normalized Haar volume, its difference set $\mathcal{D}(I) = I - I$, the dimension
identity $\dim_{\mathbb{C}} \mathrm{span}\{f \overline{g} : f, g \in V(I)\} = |\mathcal{D}(I)|$,
rational-grid aliasing obstructions to exact $L_2$- and $L_p$-Marcinkiewicz–Zygmund
discretizations on rectilinear grids and lattice rules, and the exact Frobenius-norm objective and
partial derivatives used for numerical optimization of weighted Gramians.

## Main declarations

* `Papers.arxiv_2412_02489.trigPolySubmodule`,
  `Papers.arxiv_2412_02489.trigPolySubmodule_def`,
  `Papers.arxiv_2412_02489.trigPolySubmodule_empty`,
  `Papers.arxiv_2412_02489.trigPolySubmodule_mono`,
  `Papers.arxiv_2412_02489.mem_trigPolySubmodule_of_mem`,
  `Papers.arxiv_2412_02489.star_mFourier`, `Papers.arxiv_2412_02489.mFourier_mul`,
  `Papers.arxiv_2412_02489.mFourier_mul_star`,
  `Papers.arxiv_2412_02489.linearIndependent_mFourier`,
  `Papers.arxiv_2412_02489.trigPolyBasis`, `Papers.arxiv_2412_02489.trigPolyBasis_apply`,
  `Papers.arxiv_2412_02489.finrank_trigPolySubmodule`,
  `Papers.arxiv_2412_02489.integral_mFourier`,
  `Papers.arxiv_2412_02489.integral_mFourier_mul_star`,
  `Papers.arxiv_2412_02489.integral_norm_sq_mFourier_sub`.
* `Papers.arxiv_2412_02489.diffFinset`, `Papers.arxiv_2412_02489.diffFinset_def`,
  `Papers.arxiv_2412_02489.mem_diffFinset_iff`,
  `Papers.arxiv_2412_02489.diffFinset_empty`, `Papers.arxiv_2412_02489.zero_mem_diffFinset`,
  `Papers.arxiv_2412_02489.diffFinset_eq_insert_zero`,
  `Papers.arxiv_2412_02489.card_diffFinset_le`,
  `Papers.arxiv_2412_02489.pairConjSpan_trigPolySubmodule_eq`,
  `Papers.arxiv_2412_02489.finrank_pairConjSpan_trigPolySubmodule`.
* `Papers.arxiv_2412_02489.equidistantGrid1D`,
  `Papers.arxiv_2412_02489.equidistantGrid1D_def`,
  `Papers.arxiv_2412_02489.mem_equidistantGrid1D_iff`,
  `Papers.arxiv_2412_02489.mem_equidistantGrid1D_iff_nsmul_eq_zero`,
  `Papers.arxiv_2412_02489.rectilinearGrid`,
  `Papers.arxiv_2412_02489.rectilinearGrid_def`,
  `Papers.arxiv_2412_02489.mem_rectilinearGrid_iff`,
  `Papers.arxiv_2412_02489.zero_mem_rectilinearGrid`,
  `Papers.arxiv_2412_02489.rectilinearGrid_mono`,
  `Papers.arxiv_2412_02489.mFourier_add_factorial_smul_eq_on_rectilinearGrid`,
  `Papers.arxiv_2412_02489.exists_card_two_violating_exact_mz_on_rectilinearGrid`,
  `Papers.arxiv_2412_02489.exists_card_two_violating_prob_exact_mz_on_rectilinearGrid`.
* `Papers.arxiv_2412_02489.IsCanonicalLatticeNodeSet`,
  `Papers.arxiv_2412_02489.isCanonicalLatticeNodeSet_def`,
  `Papers.arxiv_2412_02489.isCanonicalLatticeNodeSet_iff`,
  `Papers.arxiv_2412_02489.IsCanonicalLatticeNodeSet.subset_rectilinearGrid`,
  `Papers.arxiv_2412_02489.rankOneLatticeNodeSet`,
  `Papers.arxiv_2412_02489.rankOneLatticeNodeSet_def`,
  `Papers.arxiv_2412_02489.mem_rankOneLatticeNodeSet_iff`,
  `Papers.arxiv_2412_02489.isCanonicalLatticeNodeSet_rankOne`,
  `Papers.arxiv_2412_02489.addSubgroup_subset_rectilinearGrid`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_mz_on_rectilinearGrid`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_mz_for_latticeRules`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_mz_for_addSubgroup`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_lp_mz_on_rectilinearGrid`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_lp_mz_for_latticeRules`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_lp_mz_for_addSubgroup`.
* `Papers.arxiv_2412_02489.gramianFrobeniusObj`,
  `Papers.arxiv_2412_02489.gramianFrobeniusObj_def`,
  `Papers.arxiv_2412_02489.gramianFrobeniusObj_eq_sum`,
  `Papers.arxiv_2412_02489.hasDerivAt_gramianFrobeniusObj_weight`,
  `Papers.arxiv_2412_02489.hasDerivAt_gramianFrobeniusObj_coord`,
  `Papers.arxiv_2412_02489.hasDerivAt_mFourier_coord_update`,
  `Papers.arxiv_2412_02489.hasDerivAt_gramianFrobeniusObj_mFourier_coord`.

## Source correspondence

`arXiv:2412.02489v1`, Section 5.1 and Section 6:
* Trigonometric polynomial subspace $V(I)$, difference set $\mathcal{D}(I)$, and conjugate-product
  dimension $|\mathcal{D}(I)| \le |I|^2 - |I| + 1$ (Section 5.1, lines 1005–1025):
  `Papers.arxiv_2412_02489.trigPolySubmodule`,
  `Papers.arxiv_2412_02489.finrank_trigPolySubmodule`,
  `Papers.arxiv_2412_02489.diffFinset`, `Papers.arxiv_2412_02489.card_diffFinset_le`,
  `Papers.arxiv_2412_02489.finrank_pairConjSpan_trigPolySubmodule`.
* Theorem 5.2 (`\label{thm:rationals_aliasing}`, lines 1050–1072):
  `Papers.arxiv_2412_02489.equidistantGrid1D`,
  `Papers.arxiv_2412_02489.rectilinearGrid`,
  `Papers.arxiv_2412_02489.mFourier_add_factorial_smul_eq_on_rectilinearGrid`,
  `Papers.arxiv_2412_02489.exists_card_two_violating_exact_mz_on_rectilinearGrid`,
  `Papers.arxiv_2412_02489.exists_card_two_violating_prob_exact_mz_on_rectilinearGrid`.
* Corollary 5.3 (`\label{cor:lattice_aliasing}`, lines 1074–1083):
  `Papers.arxiv_2412_02489.IsCanonicalLatticeNodeSet`,
  `Papers.arxiv_2412_02489.IsCanonicalLatticeNodeSet.subset_rectilinearGrid`,
  `Papers.arxiv_2412_02489.addSubgroup_subset_rectilinearGrid`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_mz_for_latticeRules`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_mz_for_addSubgroup`.
* Remark on $L_p$ Marcinkiewicz–Zygmund aliasing (lines 1085–1087):
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_lp_mz_on_rectilinearGrid`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_lp_mz_for_latticeRules`,
  `Papers.arxiv_2412_02489.exists_card_eq_violating_exact_lp_mz_for_addSubgroup`.
* Frobenius objective and analytical partial derivatives (Section 6, lines 1196–1223):
  `Papers.arxiv_2412_02489.gramianFrobeniusObj`,
  `Papers.arxiv_2412_02489.gramianFrobeniusObj_eq_sum`,
  `Papers.arxiv_2412_02489.hasDerivAt_gramianFrobeniusObj_weight`,
  `Papers.arxiv_2412_02489.hasDerivAt_gramianFrobeniusObj_coord`,
  `Papers.arxiv_2412_02489.hasDerivAt_gramianFrobeniusObj_mFourier_coord`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Complex UnitAddTorus
open scoped ComplexConjugate Real

namespace Papers.arxiv_2412_02489

/-! ### Trigonometric polynomial spaces `V(I)` and difference sets `D(I)` -/

section TrigPoly

/-- For a finite frequency set `I ⊆ ℤᵈ`, the complex subspace `V(I) ⊆ C(𝕋ᵈ, ℂ)` spanned by the
multivariate Fourier monomials `mFourier k` for `k ∈ I`. -/
noncomputable def trigPolySubmodule {d : ℕ} (I : Finset (Fin d → ℤ)) :
    Submodule ℂ C(UnitAddTorus (Fin d), ℂ) :=
  Submodule.span ℂ ((I : Set (Fin d → ℤ)).image mFourier)

theorem trigPolySubmodule_def {d : ℕ} (I : Finset (Fin d → ℤ)) :
    trigPolySubmodule I = Submodule.span ℂ ((I : Set (Fin d → ℤ)).image mFourier) := by rfl

@[simp] theorem trigPolySubmodule_empty {d : ℕ} :
    trigPolySubmodule (∅ : Finset (Fin d → ℤ)) = ⊥ := by simp [trigPolySubmodule_def]

/-- Monotonicity of `trigPolySubmodule` with respect to frequency-set inclusion. -/
theorem trigPolySubmodule_mono {d : ℕ} {I J : Finset (Fin d → ℤ)} (hIJ : I ⊆ J) :
    trigPolySubmodule I ≤ trigPolySubmodule J :=
  Submodule.span_mono <| Set.image_mono (Finset.coe_subset.mpr hIJ)

/-- Every Fourier monomial `mFourier k` with `k ∈ I` belongs to `trigPolySubmodule I`. -/
theorem mem_trigPolySubmodule_of_mem {d : ℕ} {I : Finset (Fin d → ℤ)} {k : Fin d → ℤ}
    (hk : k ∈ I) : mFourier k ∈ trigPolySubmodule I :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- Pointwise conjugate of a multivariate Fourier monomial negates its frequency. -/
theorem star_mFourier {d : ℕ} (n : Fin d → ℤ) : star (mFourier n) = mFourier (-n) := by
  ext x; exact (mFourier_neg (n := n) (x := x)).symm

/-- Pointwise product of two multivariate Fourier monomials adds their frequencies. -/
theorem mFourier_mul {d : ℕ} (k l : Fin d → ℤ) :
    mFourier k * mFourier l = mFourier (k + l) := by
  ext x; exact (mFourier_add (m := k) (n := l) (x := x)).symm

/-- Pointwise conjugate product of two multivariate Fourier monomials shifts frequencies by their
difference: `mFourier k * star (mFourier l) = mFourier (k - l)`. -/
theorem mFourier_mul_star {d : ℕ} (k l : Fin d → ℤ) :
    mFourier k * star (mFourier l) = mFourier (k - l) := by
  rw [star_mFourier, mFourier_mul, sub_eq_add_neg]

/-- The multivariate Fourier monomials `(mFourier n)_{n ∈ ℤᵈ}` are linearly independent in
`C(UnitAddTorus (Fin d), ℂ)` over `ℂ`. -/
theorem linearIndependent_mFourier {d : ℕ} : LinearIndependent ℂ (mFourier (d := Fin d)) :=
  orthonormal_mFourier.linearIndependent.of_comp
    (ContinuousMap.toLp 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) ℂ).toLinearMap

/-- The canonical basis of `trigPolySubmodule I` indexed by `I` given by the Fourier monomials. -/
noncomputable def trigPolyBasis {d : ℕ} (I : Finset (Fin d → ℤ)) :
    Module.Basis I ℂ (trigPolySubmodule I) :=
  (Module.Basis.span (linearIndependent_mFourier.comp Subtype.val Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ <| by rw [trigPolySubmodule_def, Set.image_eq_range]; rfl)

@[simp]
theorem trigPolyBasis_apply {d : ℕ} (I : Finset (Fin d → ℤ)) (k : I) :
    (trigPolyBasis I k : C(UnitAddTorus (Fin d), ℂ)) = mFourier k.1 := by
  simp [trigPolyBasis]

/-- The complex dimension of `trigPolySubmodule I` equals the cardinality `I.card`. -/
theorem finrank_trigPolySubmodule {d : ℕ} (I : Finset (Fin d → ℤ)) :
    Module.finrank ℂ (trigPolySubmodule I) = I.card := by
  rw [Module.finrank_eq_card_basis (trigPolyBasis I), Fintype.card_coe]

private lemma integral_fourier_unitAddCircle (n : ℤ) :
    (∫ u : UnitAddCircle, fourier n u) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure UnitAddCircle))
      (fun u : UnitAddCircle ↦ fourier n u) (((1 : ℝ) / 2 / n : ℝ) : UnitAddCircle)
    simp_rw [fourier_add_half_inv_index hn zero_lt_one, integral_neg] at hshift
    exact CharZero.eq_neg_self_iff.mp hshift.symm

/-- The integral of `mFourier k` over `UnitAddTorus (Fin d)` equals `1` if `k = 0` and `0`
otherwise. -/
theorem integral_mFourier {d : ℕ} (k : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), mFourier k x) = if k = 0 then 1 else 0 := by
  change (∫ x : Fin d → UnitAddCircle, ∏ j : Fin d, fourier (k j) (x j)) = _
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_fourier_unitAddCircle]
  by_cases hk : k = 0
  · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
    have hj0 : k j ≠ 0 := by simpa using hj
    simp only [hk, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0])

/-- Orthonormality of multivariate Fourier monomials with respect to normalized Haar `volume` on
`UnitAddTorus (Fin d)`. -/
theorem integral_mFourier_mul_star {d : ℕ} (k l : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), mFourier k x * star (mFourier l x)) =
      if k = l then 1 else 0 := by
  have hpoint (x : UnitAddTorus (Fin d)) :
      mFourier k x * star (mFourier l x) = mFourier (k - l) x := by
    have hm := DFunLike.congr_fun (mFourier_mul_star k l) x
    rwa [ContinuousMap.mul_apply, ContinuousMap.star_apply] at hm
  simp_rw [hpoint, integral_mFourier, sub_eq_zero]

/-- For distinct frequencies `a ≠ b` in `ℤᵈ`, the `L²` norm squared of `mFourier a - mFourier b`
with respect to normalized Haar `volume` on `UnitAddTorus (Fin d)` equals `2`. -/
theorem integral_norm_sq_mFourier_sub {d : ℕ} {a b : Fin d → ℤ} (hab : a ≠ b) :
    (∫ x : UnitAddTorus (Fin d), ‖mFourier a x - mFourier b x‖ ^ 2) = 2 := by
  have hpoint (x : UnitAddTorus (Fin d)) :
      ‖mFourier a x - mFourier b x‖ ^ 2 = 2 - 2 * (mFourier (a - b) x).re := by
    have hdiff : mFourier (a - b) x = mFourier a x * conj (mFourier b x) := by
      have hm := DFunLike.congr_fun (mFourier_mul_star a b) x
      rw [ContinuousMap.mul_apply, ContinuousMap.star_apply, RCLike.star_def] at hm
      exact hm.symm
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
      norm_mFourier_apply a x, norm_mFourier_apply b x, hdiff]; ring
  simp_rw [hpoint]
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ (mFourier (a - b) x).re) volume :=
    (Complex.continuous_re.comp (mFourier (a - b)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (integrable_const (2 : ℝ)) (hint.const_mul 2), integral_const,
    integral_const_mul]
  have hint_c : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (a - b) x) volume :=
    (mFourier (a - b)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm := Complex.reCLM.integral_comp_comm hint_c
  change (∫ x : UnitAddTorus (Fin d), (mFourier (a - b) x).re) =
    (∫ x : UnitAddTorus (Fin d), mFourier (a - b) x).re at hcomm
  rw [hcomm, integral_mFourier]; simp [sub_ne_zero.mpr hab]

/-- For a finite frequency set `I ⊆ ℤᵈ`, the difference set `D(I) = {k - l : k, l ∈ I}`. -/
def diffFinset {d : ℕ} (I : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (I ×ˢ I).image fun p ↦ p.1 - p.2

theorem diffFinset_def {d : ℕ} (I : Finset (Fin d → ℤ)) :
    diffFinset I = (I ×ˢ I).image fun p ↦ p.1 - p.2 := by rfl

@[simp, grind =]
theorem mem_diffFinset_iff {d : ℕ} {I : Finset (Fin d → ℤ)} {m : Fin d → ℤ} :
    m ∈ diffFinset I ↔ ∃ k ∈ I, ∃ l ∈ I, k - l = m := by
  simp only [diffFinset_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨k, l, ⟨hk, hl⟩, h⟩ ↦ ⟨k, hk, l, hl, h⟩,
    fun ⟨k, hk, l, hl, h⟩ ↦ ⟨k, l, ⟨hk, hl⟩, h⟩⟩

@[simp]
theorem diffFinset_empty {d : ℕ} : diffFinset (∅ : Finset (Fin d → ℤ)) = ∅ := by
  simp [diffFinset_def]

/-- The zero vector belongs to `diffFinset I` whenever `I` is nonempty. -/
theorem zero_mem_diffFinset {d : ℕ} {I : Finset (Fin d → ℤ)} (hI : I.Nonempty) :
    (0 : Fin d → ℤ) ∈ diffFinset I :=
  let ⟨k, hk⟩ := hI; mem_diffFinset_iff.mpr ⟨k, hk, k, hk, sub_self k⟩

/-- Decomposition of `diffFinset I` for nonempty `I` into `0` and off-diagonal differences. -/
theorem diffFinset_eq_insert_zero {d : ℕ} {I : Finset (Fin d → ℤ)} (hI : I.Nonempty) :
    diffFinset I = insert 0 (I.offDiag.image fun p ↦ p.1 - p.2) := by
  ext m
  simp only [mem_diffFinset_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_offDiag,
    Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, l, hl, rfl⟩
    exact (eq_or_ne k l).elim (fun h ↦ Or.inl (h ▸ sub_self k)) fun hne ↦
      Or.inr ⟨k, l, ⟨hk, hl, hne⟩, rfl⟩
  · rintro (rfl | ⟨k, l, ⟨hk, hl, -⟩, rfl⟩)
    · obtain ⟨k, hk⟩ := hI; exact ⟨k, hk, k, hk, sub_self k⟩
    · exact ⟨k, hk, l, hl, rfl⟩

/-- Upper bound `|D(I)| ≤ |I|² - |I| + 1` on the cardinality of the difference set of a nonempty
finite frequency set `I ⊆ ℤᵈ`. -/
theorem card_diffFinset_le {d : ℕ} {I : Finset (Fin d → ℤ)} (hI : I.Nonempty) :
    (diffFinset I).card ≤ I.card ^ 2 - I.card + 1 := by
  rw [diffFinset_eq_insert_zero hI]
  exact (Finset.card_insert_le _ _).trans <|
    (Nat.add_le_add_right Finset.card_image_le 1).trans_eq (by rw [Finset.offDiag_card, sq])

/-- The complex linear span of pairwise conjugate products `{f * star g : f, g ∈ V(I)}` coincides
with `V(D(I))`. -/
theorem pairConjSpan_trigPolySubmodule_eq {d : ℕ} (I : Finset (Fin d → ℤ)) :
    Submodule.span ℂ
        {h : C(UnitAddTorus (Fin d), ℂ) |
          ∃ f ∈ trigPolySubmodule I, ∃ g ∈ trigPolySubmodule I, h = f * star g} =
      trigPolySubmodule (diffFinset I) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro h ⟨f, hf, g, hg, rfl⟩
    change f * star g ∈ trigPolySubmodule (diffFinset I)
    rw [trigPolySubmodule_def] at hf hg
    induction hf using Submodule.span_induction with
    | mem f₀ hf₀ =>
      obtain ⟨k, hk, rfl⟩ := hf₀
      induction hg using Submodule.span_induction with
      | mem g₀ hg₀ =>
        obtain ⟨l, hl, rfl⟩ := hg₀
        rw [mFourier_mul_star]
        exact mem_trigPolySubmodule_of_mem (mem_diffFinset_iff.mpr ⟨k, hk, l, hl, rfl⟩)
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ => rw [star_add, mul_add]; exact add_mem ih₁ ih₂
      | smul c g₁ _ ih =>
        have hsmul : mFourier k * star (c • g₁) = star c • (mFourier k * star g₁) := by ext x; simp
        rw [hsmul]; exact Submodule.smul_mem _ (star c) ih
    | zero => simp
    | add f₁ f₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
    | smul c f₁ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  · rw [trigPolySubmodule_def, Submodule.span_le]
    rintro h ⟨m, hm, rfl⟩
    obtain ⟨k, hk, l, hl, rfl⟩ := mem_diffFinset_iff.mp hm
    exact Submodule.subset_span ⟨mFourier k, mem_trigPolySubmodule_of_mem hk,
      mFourier l, mem_trigPolySubmodule_of_mem hl, (mFourier_mul_star k l).symm⟩

/-- The complex dimension of `span {f * star g : f, g ∈ V(I)}` equals `(diffFinset I).card`. -/
theorem finrank_pairConjSpan_trigPolySubmodule {d : ℕ} (I : Finset (Fin d → ℤ)) :
    Module.finrank ℂ
        (Submodule.span ℂ
          {h : C(UnitAddTorus (Fin d), ℂ) |
            ∃ f ∈ trigPolySubmodule I, ∃ g ∈ trigPolySubmodule I, h = f * star g}) =
      (diffFinset I).card := by
  rw [pairConjSpan_trigPolySubmodule_eq, finrank_trigPolySubmodule]

end TrigPoly

/-! ### Equidistant rational grids and rectilinear-grid aliasing -/

section RectilinearAliasing

/-- The one-dimensional equidistant rational grid `R_K = {0, 1/K, ..., (K - 1)/K}` inside
`UnitAddCircle = ℝ / ℤ`. -/
def equidistantGrid1D (K : ℕ) : Set UnitAddCircle :=
  {x | ∃ l < K, x = (((l : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle)}

theorem equidistantGrid1D_def (K : ℕ) :
    equidistantGrid1D K = {x | ∃ l < K, x = (((l : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle)} := by rfl

@[simp, grind =]
theorem mem_equidistantGrid1D_iff {K : ℕ} {x : UnitAddCircle} :
    x ∈ equidistantGrid1D K ↔ ∃ l < K, x = (((l : ℝ) / (K : ℝ) : ℝ) : UnitAddCircle) := by rfl

/-- For `0 < K`, the equidistant grid `equidistantGrid1D K` is precisely the `K`-torsion subgroup
`{x ∈ ℝ / ℤ : K • x = 0}`. -/
theorem mem_equidistantGrid1D_iff_nsmul_eq_zero {K : ℕ} (hK : 0 < K) {x : UnitAddCircle} :
    x ∈ equidistantGrid1D K ↔ K • x = 0 := by
  rw [mem_equidistantGrid1D_iff, AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) hK]
  exact exists_congr fun l ↦ and_congr_right fun _ ↦ by rw [mul_one, eq_comm]

/-- The `d`-dimensional rectilinear rational grid `R^{M, d} = (⋃_{K = 1}^M R_K)^d` inside
`UnitAddTorus (Fin d)`. -/
def rectilinearGrid (M d : ℕ) : Set (UnitAddTorus (Fin d)) :=
  {x | ∀ j : Fin d, ∃ K ∈ Set.Icc 1 M, x j ∈ equidistantGrid1D K}

theorem rectilinearGrid_def (M d : ℕ) :
    rectilinearGrid M d = {x | ∀ j : Fin d, ∃ K ∈ Set.Icc 1 M, x j ∈ equidistantGrid1D K} := by rfl

@[simp, grind =]
theorem mem_rectilinearGrid_iff {M d : ℕ} {x : UnitAddTorus (Fin d)} :
    x ∈ rectilinearGrid M d ↔ ∀ j : Fin d, ∃ K ∈ Set.Icc 1 M, x j ∈ equidistantGrid1D K := by rfl

/-- For `0 < M`, the origin `0` belongs to `rectilinearGrid M d`. -/
theorem zero_mem_rectilinearGrid {M d : ℕ} (hM : 0 < M) :
    (0 : UnitAddTorus (Fin d)) ∈ rectilinearGrid M d :=
  fun _ ↦ ⟨1, ⟨le_rfl, hM⟩, 0, Nat.zero_lt_one, by simp⟩

/-- Monotonicity of `rectilinearGrid` in the denominator bound `M`. -/
theorem rectilinearGrid_mono {M₁ M₂ d : ℕ} (hM : M₁ ≤ M₂) :
    rectilinearGrid M₁ d ⊆ rectilinearGrid M₂ d :=
  fun _ hx j ↦ let ⟨K, ⟨hK₁, hK₂⟩, hxK⟩ := hx j; ⟨K, ⟨hK₁, hK₂.trans hM⟩, hxK⟩

/-- Factorial frequency-shift aliasing on `rectilinearGrid M d`: shifting any frequency `a` by an
integer multiple of `M!` leaves `mFourier` unchanged at every point of `rectilinearGrid M d`. -/
theorem mFourier_add_factorial_smul_eq_on_rectilinearGrid {M d : ℕ} (a b : Fin d → ℤ)
    {x : UnitAddTorus (Fin d)} (hx : x ∈ rectilinearGrid M d) :
    mFourier (a + (Nat.factorial M : ℤ) • b) x = mFourier a x := by
  rw [mFourier_add]
  suffices mFourier ((Nat.factorial M : ℤ) • b) x = 1 by rw [this, mul_one]
  change (∏ j : Fin d, fourier (((Nat.factorial M : ℤ) • b) j) (x j)) = 1
  refine Finset.prod_eq_one fun j _ ↦ ?_
  obtain ⟨K, ⟨hK₁, hK₂⟩, hxK⟩ := hx j
  have htor : K • x j = 0 := (mem_equidistantGrid1D_iff_nsmul_eq_zero hK₁).mp hxK
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hK₁ hK₂
  have hfac : Nat.factorial M • x j = 0 := by rw [hq, mul_comm, mul_smul, htor, smul_zero]
  rw [Pi.smul_apply, smul_eq_mul, fourier_apply]
  have hz : ((Nat.factorial M : ℤ) * b j) • x j = 0 := by
    rw [mul_comm, mul_smul, natCast_zsmul, hfac, smul_zero]
  rw [hz, fourier_zero']

private lemma exists_fooling_pair_of_ne_zero {d : ℕ} (M : ℕ) (a : Fin d → ℤ) {b : Fin d → ℤ}
    (hb : b ≠ 0) (hfac_pos : 0 < Nat.factorial M) :
    ∃ I : Finset (Fin d → ℤ), I.card = 2 ∧ ∃ f ∈ trigPolySubmodule I,
      (∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 = 2) ∧ ∀ y ∈ rectilinearGrid M d, f y = 0 := by
  let a' : Fin d → ℤ := a + (Nat.factorial M : ℤ) • b
  have haa' : a ≠ a' := fun h ↦ by
    have hsb : (Nat.factorial M : ℤ) • b = 0 := by simpa [a'] using sub_eq_zero.mpr h.symm
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    rcases mul_eq_zero.mp (by simpa using congr_fun hsb j : (Nat.factorial M : ℤ) * b j = 0) with
      hM0 | hbj
    · exact (Int.natCast_pos.mpr hfac_pos).ne' hM0
    · exact hj hbj
  refine ⟨{a, a'}, Finset.card_pair haa', mFourier a - mFourier a',
    sub_mem (mem_trigPolySubmodule_of_mem (by simp)) (mem_trigPolySubmodule_of_mem (by simp)),
    by simpa using integral_norm_sq_mFourier_sub haa', fun y hy ↦ ?_⟩
  dsimp only [a']
  rw [ContinuousMap.sub_apply, mFourier_add_factorial_smul_eq_on_rectilinearGrid a b hy, sub_self]

/-- For `0 < d` and `0 < M`, there exists a 2-element frequency set `I ⊆ ℤᵈ` and a trigonometric
polynomial `f ∈ V(I)` with `∫ ‖f‖² = 2` vanishing identically on `rectilinearGrid M d`, so that
the exact `L²` Marcinkiewicz–Zygmund identity fails for every finite node family in
`rectilinearGrid M d` and every real weight vector. -/
theorem exists_card_two_violating_exact_mz_on_rectilinearGrid {d M : ℕ}
    (hd : 0 < d) (hM : 0 < M) :
    ∃ I : Finset (Fin d → ℤ), I.card = 2 ∧ ∃ f ∈ trigPolySubmodule I,
      (∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 = 2) ∧ (∀ y ∈ rectilinearGrid M d, f y = 0) ∧
      ∀ (N : ℕ) (x : Fin N → UnitAddTorus (Fin d)), (∀ i, x i ∈ rectilinearGrid M d) →
        ∀ w : Fin N → ℝ,
          ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 ≠ ∑ i : Fin N, w i * ‖f (x i)‖ ^ 2 := by
  let j₀ : Fin d := ⟨0, hd⟩
  have hb : (Pi.single j₀ (1 : ℤ) : Fin d → ℤ) ≠ 0 := fun h ↦ by simpa using congr_fun h j₀
  obtain ⟨I, hIcard, f, hfI, hint, hzero⟩ :=
    exists_fooling_pair_of_ne_zero M 0 hb (hM.trans_le (Nat.self_le_factorial M))
  refine ⟨I, hIcard, f, hfI, hint, hzero, fun N x hx w ↦ ?_⟩
  rw [hint, Finset.sum_eq_zero fun i _ ↦ by simp [hzero (x i) (hx i)]]; norm_num

/-- Companion specialization of `exists_card_two_violating_exact_mz_on_rectilinearGrid` to
non-negative probability weights `0 ≤ w i` with `∑ i, w i = 1`. -/
theorem exists_card_two_violating_prob_exact_mz_on_rectilinearGrid {d M : ℕ}
    (hd : 0 < d) (hM : 0 < M) :
    ∃ I : Finset (Fin d → ℤ), I.card = 2 ∧
      ∀ (N : ℕ) (x : Fin N → UnitAddTorus (Fin d)), (∀ i, x i ∈ rectilinearGrid M d) →
        ∀ w : Fin N → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
          ∃ f ∈ trigPolySubmodule I,
            ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 ≠ ∑ i : Fin N, w i * ‖f (x i)‖ ^ 2 := by
  obtain ⟨I, hIcard, f, hfI, -, -, hviol⟩ :=
    exists_card_two_violating_exact_mz_on_rectilinearGrid hd hM
  exact ⟨I, hIcard, fun N x hx w ↦ imp_intro <| imp_intro ⟨f, hfI, hviol N x hx w⟩⟩

end RectilinearAliasing

/-! ### Lattice rules and `L_p` Marcinkiewicz–Zygmund aliasing -/

section LatticeAliasing

/-- A sampling set `X ⊆ 𝕋ᵈ` is the node set of a canonical rank-`m` lattice rule of size bound
`M` (in Sloan–Lyness canonical form) if there exist a rank `m : ℕ`, positive integer moduli
`M' : Fin m → ℕ` with `∏ r, M' r ≤ M`, and generating vectors `z : Fin m → Fin d → ℤ` such that
every `x ∈ X` has coordinates `x k = ∑ r, ((j r * z r k) / M' r mod 1)` for some `j : Fin m → ℕ`. -/
def IsCanonicalLatticeNodeSet {d : ℕ} (M : ℕ) (X : Set (UnitAddTorus (Fin d))) : Prop :=
  ∃ (m : ℕ) (M' : Fin m → ℕ) (z : Fin m → Fin d → ℤ),
    (∀ r, 0 < M' r) ∧ ∏ r, M' r ≤ M ∧
      ∀ x ∈ X, ∃ j : Fin m → ℕ, ∀ k : Fin d,
        x k = ∑ r : Fin m, (((j r : ℤ) * z r k : ℝ) / (M' r : ℝ) : UnitAddCircle)

theorem isCanonicalLatticeNodeSet_def {d : ℕ} (M : ℕ) (X : Set (UnitAddTorus (Fin d))) :
    IsCanonicalLatticeNodeSet M X =
      ∃ (m : ℕ) (M' : Fin m → ℕ) (z : Fin m → Fin d → ℤ),
        (∀ r, 0 < M' r) ∧ ∏ r, M' r ≤ M ∧
          ∀ x ∈ X, ∃ j : Fin m → ℕ, ∀ k : Fin d,
            x k = ∑ r : Fin m, (((j r : ℤ) * z r k : ℝ) / (M' r : ℝ) : UnitAddCircle) := by rfl

@[simp, grind =]
theorem isCanonicalLatticeNodeSet_iff {d : ℕ} {M : ℕ} {X : Set (UnitAddTorus (Fin d))} :
    IsCanonicalLatticeNodeSet M X ↔
      ∃ (m : ℕ) (M' : Fin m → ℕ) (z : Fin m → Fin d → ℤ),
        (∀ r, 0 < M' r) ∧ ∏ r, M' r ≤ M ∧
          ∀ x ∈ X, ∃ j : Fin m → ℕ, ∀ k : Fin d,
            x k = ∑ r : Fin m, (((j r : ℤ) * z r k : ℝ) / (M' r : ℝ) : UnitAddCircle) := by rfl

/-- Every canonical rank-`m` lattice node set of size bound `M` is contained in the rectilinear
grid `rectilinearGrid M d`. -/
theorem IsCanonicalLatticeNodeSet.subset_rectilinearGrid {d M : ℕ}
    {X : Set (UnitAddTorus (Fin d))} (hX : IsCanonicalLatticeNodeSet M X) :
    X ⊆ rectilinearGrid M d := by
  obtain ⟨m, M', z, hM'_pos, hprod_le, hnodes⟩ := hX
  let K : ℕ := ∏ r : Fin m, M' r
  have hK_pos : 0 < K := Finset.prod_pos fun r _ ↦ hM'_pos r
  intro x hx k
  obtain ⟨j, hj⟩ := hnodes x hx
  refine ⟨K, ⟨hK_pos, hprod_le⟩, (mem_equidistantGrid1D_iff_nsmul_eq_zero hK_pos).mpr ?_⟩
  rw [hj k, Finset.smul_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem M' (Finset.mem_univ r)
  change (∏ i : Fin m, M' i) • (((j r : ℤ) * z r k : ℝ) / (M' r : ℝ) : UnitAddCircle) = 0
  rw [hq, mul_comm, mul_smul]
  have hMr_ne : (M' r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM'_pos r).ne'
  have hterm : M' r • (((j r : ℤ) * z r k : ℝ) / (M' r : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hMr_ne, AddCircle.coe_eq_zero_iff]
    exact ⟨(j r : ℤ) * z r k, by simp⟩
  rw [hterm, smul_zero]

/-- The node set `{(i / M) z mod 1 : 0 ≤ i < M}` of a rank-`1` (Korobov) lattice rule on
`UnitAddTorus (Fin d)` with modulus `M` and generating vector `z ∈ ℤᵈ`. -/
def rankOneLatticeNodeSet {d : ℕ} (M : ℕ) (z : Fin d → ℤ) : Set (UnitAddTorus (Fin d)) :=
  {x | ∃ i < M, ∀ k : Fin d, x k = (((i : ℤ) * z k : ℝ) / (M : ℝ) : UnitAddCircle)}

theorem rankOneLatticeNodeSet_def {d : ℕ} (M : ℕ) (z : Fin d → ℤ) :
    rankOneLatticeNodeSet M z =
      {x | ∃ i < M, ∀ k : Fin d, x k = (((i : ℤ) * z k : ℝ) / (M : ℝ) : UnitAddCircle)} := by rfl

@[simp, grind =]
theorem mem_rankOneLatticeNodeSet_iff {d M : ℕ} {z : Fin d → ℤ} {x : UnitAddTorus (Fin d)} :
    x ∈ rankOneLatticeNodeSet M z ↔
      ∃ i < M, ∀ k : Fin d, x k = (((i : ℤ) * z k : ℝ) / (M : ℝ) : UnitAddCircle) := by rfl

/-- Every rank-`1` lattice rule with positive modulus `M` is an instance of
`IsCanonicalLatticeNodeSet M`. -/
theorem isCanonicalLatticeNodeSet_rankOne {d M : ℕ} (hM : 0 < M) (z : Fin d → ℤ) :
    IsCanonicalLatticeNodeSet M (rankOneLatticeNodeSet M z) := by
  refine ⟨1, fun _ ↦ M, fun _ ↦ z, fun _ ↦ hM, by simp, ?_⟩
  rintro _ ⟨i, -, hi⟩
  exact ⟨fun _ ↦ i, fun k ↦ by simpa using hi k⟩

/-- Every finite additive subgroup `L ≤ UnitAddTorus (Fin d)` (group-theoretic integration
lattice) of cardinality `Nat.card L ≤ M` is contained in `rectilinearGrid M d` (noting `0 < M`
automatically since `0 ∈ L` implies `0 < Nat.card L`). -/
theorem addSubgroup_subset_rectilinearGrid {d M : ℕ} (L : AddSubgroup (UnitAddTorus (Fin d)))
    [Finite L] (hL : Nat.card L ≤ M) :
    (L : Set (UnitAddTorus (Fin d))) ⊆ rectilinearGrid M d := by
  let K : ℕ := Nat.card L
  have hK_pos : 0 < K := Nat.card_pos
  intro x hx j
  refine ⟨K, ⟨hK_pos, hL⟩, (mem_equidistantGrid1D_iff_nsmul_eq_zero hK_pos).mpr ?_⟩
  have hsub : K • (⟨x, hx⟩ : L) = 0 := by
    let _ : Fintype L := Fintype.ofFinite L
    rw [show K = Fintype.card L from Nat.card_eq_fintype_card]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (⟨x, hx⟩ : L)))
  exact congr_fun (congr_arg Subtype.val hsub) j

/-- Extension of the 2-element aliasing construction to any prescribed cardinality `n ≥ 2` on
`rectilinearGrid M d`. -/
theorem exists_card_eq_violating_exact_mz_on_rectilinearGrid {d n M : ℕ}
    (hd : 0 < d) (hn : 2 ≤ n) (hM : 0 < M) :
    ∃ I : Finset (Fin d → ℤ), I.card = n ∧ ∃ f ∈ trigPolySubmodule I,
      (∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 = 2) ∧ (∀ y ∈ rectilinearGrid M d, f y = 0) ∧
      ∀ (N : ℕ) (x : Fin N → UnitAddTorus (Fin d)), (∀ i, x i ∈ rectilinearGrid M d) →
        ∀ w : Fin N → ℝ,
          ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 ≠ ∑ i : Fin N, w i * ‖f (x i)‖ ^ 2 := by
  obtain ⟨I₀, hI₀card, f, hfI₀, hint, hzero, hviol⟩ :=
    exists_card_two_violating_exact_mz_on_rectilinearGrid hd hM
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨I, hsub, hIcard⟩ := Infinite.exists_superset_card_eq I₀ n (hI₀card.trans_le hn)
  exact ⟨I, hIcard, f, trigPolySubmodule_mono hsub hfI₀, hint, hzero, hviol⟩

/-- For any `0 < d`, `2 ≤ n`, and `0 < M`, there exists an `n`-element frequency set `I ⊆ ℤᵈ` and
a function `f ∈ V(I)` such that exact `L²` Marcinkiewicz–Zygmund discretization fails for every
canonical rank-`m` lattice rule of size bound `M` and every weight vector `w`. -/
theorem exists_card_eq_violating_exact_mz_for_latticeRules {d n M : ℕ}
    (hd : 0 < d) (hn : 2 ≤ n) (hM : 0 < M) :
    ∃ I : Finset (Fin d → ℤ), I.card = n ∧ ∃ f ∈ trigPolySubmodule I,
      (∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 = 2) ∧
      ∀ (X : Set (UnitAddTorus (Fin d))), IsCanonicalLatticeNodeSet M X →
        ∀ (N : ℕ) (x : Fin N → UnitAddTorus (Fin d)), (∀ i, x i ∈ X) → ∀ w : Fin N → ℝ,
          ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 ≠ ∑ i : Fin N, w i * ‖f (x i)‖ ^ 2 := by
  obtain ⟨I, hIcard, f, hfI, hint, -, hviol⟩ :=
    exists_card_eq_violating_exact_mz_on_rectilinearGrid hd hn hM
  exact ⟨I, hIcard, f, hfI, hint, fun X hX N x hx w ↦
    hviol N x (fun i ↦ hX.subset_rectilinearGrid (hx i)) w⟩

/-- Group-theoretic lattice version: for any `0 < d`, `2 ≤ n`, and `0 < M`, there exists an
`n`-element frequency set `I ⊆ ℤᵈ` and `f ∈ V(I)` such that exact `L²` Marcinkiewicz–Zygmund
discretization fails for every finite `AddSubgroup` of `UnitAddTorus (Fin d)` of cardinality at
most `M` and every weight vector `w`. -/
theorem exists_card_eq_violating_exact_mz_for_addSubgroup {d n M : ℕ}
    (hd : 0 < d) (hn : 2 ≤ n) (hM : 0 < M) :
    ∃ I : Finset (Fin d → ℤ), I.card = n ∧ ∃ f ∈ trigPolySubmodule I,
      (∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 = 2) ∧
      ∀ (L : AddSubgroup (UnitAddTorus (Fin d))) [Finite L], Nat.card L ≤ M →
        ∀ (N : ℕ) (x : Fin N → UnitAddTorus (Fin d)), (∀ i, x i ∈ L) → ∀ w : Fin N → ℝ,
          ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 ≠ ∑ i : Fin N, w i * ‖f (x i)‖ ^ 2 := by
  obtain ⟨I, hIcard, f, hfI, hint, -, hviol⟩ :=
    exists_card_eq_violating_exact_mz_on_rectilinearGrid hd hn hM
  exact ⟨I, hIcard, f, hfI, hint, fun L _ hL N x hx w ↦
    hviol N x (fun i ↦ addSubgroup_subset_rectilinearGrid L hL (hx i)) w⟩

/-- `L_p` aliasing obstruction on `rectilinearGrid M d`: for any `0 < d`, `2 ≤ n`, `0 < M`, and
real exponent `0 < p`, there exist `I ⊆ ℤᵈ` with `I.card = n` and `f ∈ V(I)` such that
`0 < ∫ ‖f‖^p` while every weighted `L_p` sum on `rectilinearGrid M d` vanishes, violating exact
`L_p` Marcinkiewicz–Zygmund discretization. -/
theorem exists_card_eq_violating_exact_lp_mz_on_rectilinearGrid {d n M : ℕ} {p : ℝ}
    (hd : 0 < d) (hn : 2 ≤ n) (hM : 0 < M) (hp : 0 < p) :
    ∃ I : Finset (Fin d → ℤ), I.card = n ∧ ∃ f ∈ trigPolySubmodule I,
      (0 < ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ p) ∧ (∀ y ∈ rectilinearGrid M d, f y = 0) ∧
      ∀ (N : ℕ) (x : Fin N → UnitAddTorus (Fin d)), (∀ i, x i ∈ rectilinearGrid M d) →
        ∀ w : Fin N → ℝ, (∑ i : Fin N, w i * ‖f (x i)‖ ^ p = 0) ∧
          ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ p ≠ ∑ i : Fin N, w i * ‖f (x i)‖ ^ p := by
  obtain ⟨I, hIcard, f, hfI, hint2, hzero, -⟩ :=
    exists_card_eq_violating_exact_mz_on_rectilinearGrid hd hn hM
  have hg_int : Integrable (fun y : UnitAddTorus (Fin d) ↦ ‖f y‖ ^ p) volume :=
    (f.continuous.norm.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg_nonneg (y : UnitAddTorus (Fin d)) : 0 ≤ ‖f y‖ ^ p :=
    Real.rpow_nonneg (norm_nonneg _) p
  have hint_pos : 0 < ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ p := by
    refine lt_of_le_of_ne (integral_nonneg hg_nonneg) fun h0 ↦ ?_
    have hae2 : (fun y : UnitAddTorus (Fin d) ↦ ‖f y‖ ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp h0.symm] with y hy
      simp [(Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp hy]
    linarith [integral_eq_zero_of_ae hae2]
  refine ⟨I, hIcard, f, hfI, hint_pos, hzero, fun N x hx w ↦ ?_⟩
  have hsum : (∑ i : Fin N, w i * ‖f (x i)‖ ^ p) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [hzero (x i) (hx i), norm_zero, Real.zero_rpow hp.ne', mul_zero]
  exact ⟨hsum, by rw [hsum]; exact hint_pos.ne'⟩

/-- `L_p` aliasing obstruction for canonical rank-`m` lattice rules of size bound `M`. -/
theorem exists_card_eq_violating_exact_lp_mz_for_latticeRules {d n M : ℕ} {p : ℝ}
    (hd : 0 < d) (hn : 2 ≤ n) (hM : 0 < M) (hp : 0 < p) :
    ∃ I : Finset (Fin d → ℤ), I.card = n ∧ ∃ f ∈ trigPolySubmodule I,
      (0 < ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ p) ∧
      ∀ (X : Set (UnitAddTorus (Fin d))), IsCanonicalLatticeNodeSet M X →
        ∀ (N : ℕ) (x : Fin N → UnitAddTorus (Fin d)), (∀ i, x i ∈ X) → ∀ w : Fin N → ℝ,
          (∑ i : Fin N, w i * ‖f (x i)‖ ^ p = 0) ∧
            ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ p ≠ ∑ i : Fin N, w i * ‖f (x i)‖ ^ p := by
  obtain ⟨I, hIcard, f, hfI, hint_pos, -, hviol⟩ :=
    exists_card_eq_violating_exact_lp_mz_on_rectilinearGrid hd hn hM hp
  exact ⟨I, hIcard, f, hfI, hint_pos, fun X hX N x hx w ↦
    hviol N x (fun i ↦ hX.subset_rectilinearGrid (hx i)) w⟩

/-- `L_p` aliasing obstruction for finite `AddSubgroup` integration lattices of cardinality at
most `M`. -/
theorem exists_card_eq_violating_exact_lp_mz_for_addSubgroup {d n M : ℕ} {p : ℝ}
    (hd : 0 < d) (hn : 2 ≤ n) (hM : 0 < M) (hp : 0 < p) :
    ∃ I : Finset (Fin d → ℤ), I.card = n ∧ ∃ f ∈ trigPolySubmodule I,
      (0 < ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ p) ∧
      ∀ (L : AddSubgroup (UnitAddTorus (Fin d))) [Finite L], Nat.card L ≤ M →
        ∀ (N : ℕ) (x : Fin N → UnitAddTorus (Fin d)), (∀ i, x i ∈ L) → ∀ w : Fin N → ℝ,
          (∑ i : Fin N, w i * ‖f (x i)‖ ^ p = 0) ∧
            ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ p ≠ ∑ i : Fin N, w i * ‖f (x i)‖ ^ p := by
  obtain ⟨I, hIcard, f, hfI, hint_pos, -, hviol⟩ :=
    exists_card_eq_violating_exact_lp_mz_on_rectilinearGrid hd hn hM hp
  exact ⟨I, hIcard, f, hfI, hint_pos, fun L _ hL N x hx w ↦
    hviol N x (fun i ↦ addSubgroup_subset_rectilinearGrid L hL (hx i)) w⟩

end LatticeAliasing

/-! ### Gramian Frobenius objective and exact partial derivatives -/

section FrobeniusObjective

open scoped Matrix Matrix.Norms.Frobenius

/-- Squared Frobenius-norm residual `‖∑ i, α_i φ(x^i) φ(x^i)* - I‖_F^2` measuring deviation of the
weighted empirical Gramian of a feature family `φ : ι → (Fin d → ℝ) → ℂ` at sample nodes
`x : σ → Fin d → ℝ` and weights `α : σ → ℝ` from the identity matrix. -/
noncomputable def gramianFrobeniusObj {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {d : ℕ} (φ : ι → (Fin d → ℝ) → ℂ) (x : σ → Fin d → ℝ) (α : σ → ℝ) : ℝ :=
  ‖(∑ i : σ, (α i : ℂ) • Matrix.vecMulVec (fun k ↦ φ k (x i)) (star fun l ↦ φ l (x i))) - 1‖ ^ 2

theorem gramianFrobeniusObj_def {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {d : ℕ} (φ : ι → (Fin d → ℝ) → ℂ) (x : σ → Fin d → ℝ) (α : σ → ℝ) :
    gramianFrobeniusObj φ x α =
      ‖(∑ i : σ, (α i : ℂ) •
        Matrix.vecMulVec (fun k ↦ φ k (x i)) (star fun l ↦ φ l (x i))) - 1‖ ^ 2 := by rfl

/-- Entrywise expansion of the squared Frobenius residual `gramianFrobeniusObj`. -/
theorem gramianFrobeniusObj_eq_sum {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {d : ℕ} (φ : ι → (Fin d → ℝ) → ℂ) (x : σ → Fin d → ℝ) (α : σ → ℝ) :
    gramianFrobeniusObj φ x α =
      ∑ k : ι, ∑ l : ι,
        ‖(∑ i : σ, (α i : ℂ) * φ k (x i) * star (φ l (x i))) - if k = l then 1 else 0‖ ^ 2 := by
  rw [gramianFrobeniusObj_def, Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ k : ι, ∑ l : ι,
      ‖((∑ i : σ, (α i : ℂ) •
        Matrix.vecMulVec (fun k ↦ φ k (x i)) (star fun l ↦ φ l (x i))) - 1) k l‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.rpow_two]; congr 2
  simp [Matrix.sub_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, mul_assoc]

private def gramianResidualMatrix {ι σ : Type*} [DecidableEq ι] [Fintype σ] {d : ℕ}
    (φ : ι → (Fin d → ℝ) → ℂ) (x : σ → Fin d → ℝ) (α : σ → ℝ) : Matrix ι ι ℂ :=
  (∑ i : σ, (α i : ℂ) • Matrix.vecMulVec (fun k ↦ φ k (x i)) (star fun l ↦ φ l (x i))) - 1

private lemma gramianResidualMatrix_apply {ι σ : Type*} [DecidableEq ι] [Fintype σ] {d : ℕ}
    (φ : ι → (Fin d → ℝ) → ℂ) (x : σ → Fin d → ℝ) (α : σ → ℝ) (k l : ι) :
    gramianResidualMatrix φ x α k l =
      (∑ i : σ, (α i : ℂ) * φ k (x i) * star (φ l (x i))) - if k = l then 1 else 0 := by
  simp [gramianResidualMatrix, Matrix.sub_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.one_apply, mul_assoc]

private lemma star_gramianResidualMatrix_apply {ι σ : Type*} [DecidableEq ι] [Fintype σ] {d : ℕ}
    (φ : ι → (Fin d → ℝ) → ℂ) (x : σ → Fin d → ℝ) (α : σ → ℝ) (k l : ι) :
    star (gramianResidualMatrix φ x α k l) = gramianResidualMatrix φ x α l k := by
  rw [gramianResidualMatrix_apply, gramianResidualMatrix_apply, star_sub, star_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul, star_mul, star_star]
    simp only [RCLike.star_def, Complex.conj_ofReal]; ring
  · by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]

private lemma hasDerivAt_sum_norm_sq {ι : Type*} [Fintype ι] {M : ℝ → ι → ι → ℂ}
    {dM : ι → ι → ℂ} {t₀ : ℝ}
    (hM : ∀ k l : ι, HasDerivAt (fun t : ℝ ↦ M t k l) (dM k l) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ k : ι, ∑ l : ι, ‖M t k l‖ ^ 2)
      (∑ k : ι, ∑ l : ι, 2 * (star (M t₀ k l) * dM k l).re) t₀ := by
  refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
  have hre : HasDerivAt (fun t : ℝ ↦ (M t k l).re) (dM k l).re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ (hM k l)
  have him : HasDerivAt (fun t : ℝ ↦ (M t k l).im) (dM k l).im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hM k l)
  have hsq : (fun t : ℝ ↦ ‖M t k l‖ ^ 2) =
      fun t : ℝ ↦ (M t k l).re * (M t k l).re + (M t k l).im * (M t k l).im := by
    ext t; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hsq]
  convert (hre.mul hre).add (him.mul him) using 1
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma hasDerivAt_sum_single_sub {σ : Type*} [Fintype σ] {f : σ → ℝ → ℂ}
    {df c : ℂ} {t₀ : ℝ} (i' : σ) (hf_eq : HasDerivAt (f i') df t₀)
    (hf_ne : ∀ i ≠ i', ∀ t, f i t = f i t₀) :
    HasDerivAt (fun t : ℝ ↦ (∑ i : σ, f i t) - c) df t₀ := by
  classical
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : σ, f i t)
      (∑ i : σ, if i = i' then df else 0) t₀ :=
    HasDerivAt.fun_sum fun i _ ↦ by
      by_cases h : i = i'
      · subst h; simpa using hf_eq
      · simp only [h, ↓reduceIte]
        rw [show f i = fun _ ↦ f i t₀ from funext (hf_ne i h)]
        exact hasDerivAt_const t₀ _
  simpa using hsum.sub_const c

private lemma re_star_dotProduct_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (u v : ι → ℂ) :
    (star u ⬝ᵥ (A *ᵥ v)).re = ∑ k : ι, ∑ l : ι, (star (u k) * A k l * v l).re := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  simp_rw [Finset.mul_sum, ← Complex.re_sum, mul_assoc]

/-- Exact derivative of `gramianFrobeniusObj` with respect to a single quadrature weight `α i'`. -/
theorem hasDerivAt_gramianFrobeniusObj_weight {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {d : ℕ} (φ : ι → (Fin d → ℝ) → ℂ) (x : σ → Fin d → ℝ)
    (α : σ → ℝ) (i' : σ) :
    HasDerivAt (fun t : ℝ ↦ gramianFrobeniusObj φ x (Function.update α i' t))
      (2 * (star (fun k ↦ φ k (x i')) ⬝ᵥ
        (((∑ i : σ, (α i : ℂ) •
          Matrix.vecMulVec (fun k ↦ φ k (x i)) (star fun l ↦ φ l (x i))) - 1) *ᵥ
          fun l ↦ φ l (x i'))).re) (α i') := by
  rw [show (fun t : ℝ ↦ gramianFrobeniusObj φ x (Function.update α i' t)) = _ from
    funext fun t ↦ gramianFrobeniusObj_eq_sum φ x (Function.update α i' t)]
  have hentry (k l : ι) :
      HasDerivAt (fun t : ℝ ↦ (∑ i : σ, (Function.update α i' t i : ℂ) * φ k (x i) *
          star (φ l (x i))) - if k = l then 1 else 0)
        (φ k (x i') * star (φ l (x i'))) (α i') :=
    hasDerivAt_sum_single_sub i' (by simpa [Function.update_self, mul_assoc] using
      ((hasDerivAt_id (α i')).ofReal_comp).mul_const (φ k (x i') * star (φ l (x i'))))
      (fun i hi t ↦ by simp [Function.update_of_ne hi])
  convert hasDerivAt_sum_norm_sq hentry using 1
  change 2 * (star (fun k ↦ φ k (x i')) ⬝ᵥ
    (gramianResidualMatrix φ x α *ᵥ fun l ↦ φ l (x i'))).re = _
  simp only [Function.update_eq_self]
  rw [re_star_dotProduct_mulVec, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← gramianResidualMatrix_apply φ x α l k, star_gramianResidualMatrix_apply]; congr 2; ring

/-- Exact partial derivative of `gramianFrobeniusObj` with respect to a single node coordinate
`x i' j`. -/
theorem hasDerivAt_gramianFrobeniusObj_coord {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {d : ℕ} (φ : ι → (Fin d → ℝ) → ℂ) (x : σ → Fin d → ℝ)
    (α : σ → ℝ) (i' : σ) (j : Fin d) (dφ : ι → ℂ)
    (hdφ : ∀ k : ι, HasDerivAt (fun t : ℝ ↦ φ k (Function.update (x i') j t)) (dφ k) (x i' j)) :
    HasDerivAt
      (fun t : ℝ ↦ gramianFrobeniusObj φ (Function.update x i' (Function.update (x i') j t)) α)
      (4 * α i' * (star (fun k ↦ φ k (x i')) ⬝ᵥ
        (((∑ i : σ, (α i : ℂ) •
          Matrix.vecMulVec (fun k ↦ φ k (x i)) (star fun l ↦ φ l (x i))) - 1) *ᵥ dφ)).re)
      (x i' j) := by
  rw [show (fun t : ℝ ↦
      gramianFrobeniusObj φ (Function.update x i' (Function.update (x i') j t)) α) = _ from
    funext fun t ↦
      gramianFrobeniusObj_eq_sum φ (Function.update x i' (Function.update (x i') j t)) α]
  have hentry (k l : ι) :
      HasDerivAt (fun t : ℝ ↦ (∑ i : σ, (α i : ℂ) *
          φ k (Function.update x i' (Function.update (x i') j t) i) *
          star (φ l (Function.update x i' (Function.update (x i') j t) i))) -
          if k = l then 1 else 0)
        ((α i' : ℂ) * (dφ k * star (φ l (x i')) + φ k (x i') * star (dφ l))) (x i' j) :=
    hasDerivAt_sum_single_sub i' (by simpa [Function.update_self, Function.update_eq_self,
      mul_assoc] using ((hdφ k).mul (hdφ l).star).const_mul (α i' : ℂ))
      (fun i hi t ↦ by simp [Function.update_of_ne hi])
  convert hasDerivAt_sum_norm_sq hentry using 1
  simp only [Function.update_eq_self]
  have hterm (k l : ι) :
      (star ((∑ i : σ, (α i : ℂ) * φ k (x i) * star (φ l (x i))) - if k = l then 1 else 0) *
        ((α i' : ℂ) * (dφ k * star (φ l (x i')) + φ k (x i') * star (dφ l)))).re =
      α i' * (star (φ l (x i')) * gramianResidualMatrix φ x α l k * dφ k).re +
        α i' * (star (φ k (x i')) * gramianResidualMatrix φ x α k l * dφ l).re := by
    rw [← gramianResidualMatrix_apply φ x α k l, ← star_gramianResidualMatrix_apply]
    simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  rw [show (∑ k : ι, ∑ l : ι,
        2 * (α i' * (star (φ l (x i')) * gramianResidualMatrix φ x α l k * dφ k).re)) =
      ∑ k : ι, ∑ l : ι,
        2 * (α i' * (star (φ k (x i')) * gramianResidualMatrix φ x α k l * dφ l).re) from
    Finset.sum_comm]
  change 4 * α i' * (star (fun k ↦ φ k (x i')) ⬝ᵥ (gramianResidualMatrix φ x α *ᵥ dφ)).re = _
  rw [re_star_dotProduct_mulVec]
  have hfactor : (∑ k : ι, ∑ l : ι,
      2 * (α i' * (star (φ k (x i')) * gramianResidualMatrix φ x α k l * dφ l).re)) =
      2 * α i' * ∑ k : ι, ∑ l : ι,
        (star (φ k (x i')) * gramianResidualMatrix φ x α k l * dφ l).re := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  linarith

/-- Coordinate derivative of a lifted multivariate Fourier monomial
`y ↦ mFourier k (fun r ↦ (y r : UnitAddCircle))` along the `j`-th coordinate. -/
theorem hasDerivAt_mFourier_coord_update {d : ℕ} (k : Fin d → ℤ) (y : Fin d → ℝ) (j : Fin d) :
    HasDerivAt
      (fun t : ℝ ↦ UnitAddTorus.mFourier k (fun r ↦ (Function.update y j t r : UnitAddCircle)))
      (2 * π * Complex.I * (k j : ℂ) * UnitAddTorus.mFourier k (fun r ↦ (y r : UnitAddCircle)))
      (y j) := by
  have hfac :
      (fun t : ℝ ↦ UnitAddTorus.mFourier k (fun r ↦ (Function.update y j t r : UnitAddCircle))) =
      fun t : ℝ ↦ fourier (k j) (t : UnitAddCircle) *
        ∏ r ∈ Finset.univ.erase j, fourier (k r) (y r : UnitAddCircle) := by
    ext t; change (∏ r : Fin d, fourier (k r) (Function.update y j t r : UnitAddCircle)) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    exact congr_arg _ (Finset.prod_congr rfl fun r hr ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)])
  rw [hfac]
  have hd1 := hasDerivAt_fourier (1 : ℝ) (k j) (y j)
  rw [Complex.ofReal_one, div_one] at hd1
  convert hd1.mul_const (∏ r ∈ Finset.univ.erase j, fourier (k r) (y r : UnitAddCircle)) using 1
  change 2 * π * Complex.I * (k j : ℂ) * (∏ r : Fin d, fourier (k r) (y r : UnitAddCircle)) = _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; ring

/-- Concrete specialization of `hasDerivAt_gramianFrobeniusObj_coord` to the trigonometric
polynomial basis `φ k y = mFourier k (y mod 1)` used in numerical experiments. -/
theorem hasDerivAt_gramianFrobeniusObj_mFourier_coord {d : ℕ} (I : Finset (Fin d → ℤ))
    {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → Fin d → ℝ) (α : σ → ℝ) (i' : σ) (j : Fin d) :
    let φ : I → (Fin d → ℝ) → ℂ :=
      fun k y ↦ UnitAddTorus.mFourier k.1 (fun r ↦ (y r : UnitAddCircle))
    HasDerivAt
      (fun t : ℝ ↦ gramianFrobeniusObj φ (Function.update x i' (Function.update (x i') j t)) α)
      (4 * α i' * (star (fun k : I ↦ φ k (x i')) ⬝ᵥ
        (((∑ i : σ, (α i : ℂ) •
          Matrix.vecMulVec (fun k : I ↦ φ k (x i)) (star fun l : I ↦ φ l (x i))) - 1) *ᵥ
          fun k : I ↦ 2 * π * Complex.I * (k.1 j : ℂ) * φ k (x i'))).re) (x i' j) :=
  hasDerivAt_gramianFrobeniusObj_coord _ x α i' j _
    (fun k ↦ hasDerivAt_mFourier_coord_update k.1 (x i') j)

end FrobeniusObjective

end Papers.arxiv_2412_02489
