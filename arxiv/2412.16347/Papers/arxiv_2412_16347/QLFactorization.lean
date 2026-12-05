module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16347.Defs
public import Papers.arxiv_2412_16347.AUCMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Null-Space Block Form and Time-Varying `W^{1,1}_loc` QL Factorization

This module provides the block-diagonal null-space decomposition predicate `HasNullSpaceBlockForm`
and the time-varying `W^{1,1}_loc` QL factorization used in Section 5 of Riccardo Morandin and
Dorothea Hinsen, *Dissipative energy functionals of passive linear time-varying systems*
(`arXiv:2412.16347`), using only standard Lean axioms:

* `HasNullSpaceBlockForm`, `hasNullSpaceBlockForm_def`, `hasNullSpaceBlockForm_iff`,
* `HasNullSpaceBlockForm.posSemidef`, `HasNullSpaceBlockForm.rank_eq`,
* `posSemidef_hasNullSpaceBlockForm_of_ker`,
* `HasNullSpaceBlockForm.lowerTriangular_congruence`,
* `exists_ql_factorization_W11Loc`: reverse-order Gram–Schmidt QL factorization in `W^{1,1}_loc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal

/-! ### Null-space block-diagonal form -/

/-- A matrix `M` has null-space block form of rank `r ≤ n` if its leading `r × r` principal
submatrix is positive definite and all entries outside the leading `r × r` block vanish. -/
def HasNullSpaceBlockForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) (hr : r ≤ n) : Prop :=
  (M.submatrix (Fin.castLE hr) (Fin.castLE hr)).PosDef ∧
    ∀ i j : Fin n, r ≤ i.1 ∨ r ≤ j.1 → M i j = 0

theorem hasNullSpaceBlockForm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) (hr : r ≤ n) :
    HasNullSpaceBlockForm M r hr =
      ((M.submatrix (Fin.castLE hr) (Fin.castLE hr)).PosDef ∧
        ∀ i j : Fin n, r ≤ i.1 ∨ r ≤ j.1 → M i j = 0) := by rfl

@[simp]
theorem hasNullSpaceBlockForm_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {r : ℕ} {hr : r ≤ n} :
    HasNullSpaceBlockForm M r hr ↔
      (M.submatrix (Fin.castLE hr) (Fin.castLE hr)).PosDef ∧
        ∀ i j : Fin n, r ≤ i.1 ∨ r ≤ j.1 → M i j = 0 := by rfl

/-- Helper restricting a sum over `Fin n` to `Fin r` when terms vanish for `r ≤ i.1`. -/
private theorem fin_sum_castLE_eq {n r : ℕ} (hr : r ≤ n) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) (hf : ∀ i : Fin n, r ≤ i.1 → f i = 0) :
    ∑ i : Fin n, f i = ∑ i : Fin r, f (Fin.castLE hr i) := by
  have hfilter : ∑ i : Fin n, f i = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), f i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact hf i (Nat.le_of_not_lt h)
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun i _ => Fin.castLE hr i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _; simp [Fin.castLE]
  · intro a _ b _ hab
    exact Fin.castLE_injective hr hab
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Any matrix in null-space block form is positive semidefinite. -/
theorem HasNullSpaceBlockForm.posSemidef {n r : ℕ} {hr : r ≤ n}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : HasNullSpaceBlockForm M r hr) :
    M.PosSemidef := by
  rw [hasNullSpaceBlockForm_iff] at hM
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply]
    by_cases hij : r ≤ i.1 ∨ r ≤ j.1
    · rw [hM.2 i j hij, hM.2 j i hij.symm, star_zero]
    · push Not at hij
      have hH := congrFun (congrFun hM.1.isHermitian.eq ⟨i.1, hij.1⟩) ⟨j.1, hij.2⟩
      simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Fin.castLE] using hH
  · have hdot : star x ⬝ᵥ M *ᵥ x =
        star (x ∘ Fin.castLE hr) ⬝ᵥ
          (M.submatrix (Fin.castLE hr) (Fin.castLE hr)) *ᵥ (x ∘ Fin.castLE hr) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      rw [fin_sum_castLE_eq hr]
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [fin_sum_castLE_eq hr]
        intro j hj
        rw [hM.2 (Fin.castLE hr i) j (Or.inr hj), zero_mul]
      · intro i hi
        have hzero : ∑ j : Fin n, M i j * x j = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hM.2 i j (Or.inl hi), zero_mul]
        rw [hzero, mul_zero]
    rw [hdot]
    exact hM.1.posSemidef.dotProduct_mulVec_nonneg (x ∘ Fin.castLE hr)

/-- A matrix in null-space block form of parameter `r` has rank `r`. -/
theorem HasNullSpaceBlockForm.rank_eq {n r : ℕ} {hr : r ≤ n}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : HasNullSpaceBlockForm M r hr) :
    M.rank = r := by
  rw [hasNullSpaceBlockForm_iff] at hM
  apply le_antisymm
  · let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < r)
    have hsupp : Function.support M.row ⊆ (s : Set (Fin n)) := by
      intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, s]
      by_contra hge
      apply hi
      ext j
      exact hM.2 i j (Or.inl (Nat.le_of_not_lt hge))
    have hle := Matrix.rank_le_card_of_support_subset M s hsupp
    have hcard : s.card = r := by
      have hs_eq : s = Finset.univ.image (Fin.castLE hr) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, s]
        constructor
        · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.2
      rw [hs_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hr), Finset.card_fin]
    omega
  · have hsub : (M.submatrix (Fin.castLE hr) (Fin.castLE hr)).rank ≤ M.rank :=
      Matrix.rank_submatrix_le M (Fin.castLE hr) (Fin.castLE hr)
    have hunit : IsUnit (M.submatrix (Fin.castLE hr) (Fin.castLE hr)) := hM.1.isUnit
    have hrank := Matrix.rank_of_isUnit _ hunit
    simp only [Fintype.card_fin] at hrank
    omega

/-- Characterization of `HasNullSpaceBlockForm` for positive semidefinite matrices via their
kernel: `M` has null-space block form of rank `r` if `ker M` consists precisely of vectors
whose first `r` coordinates vanish. -/
theorem posSemidef_hasNullSpaceBlockForm_of_ker {n r : ℕ} {hr : r ≤ n}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (hker : ∀ x : Fin n → ℂ, x ∈ LinearMap.ker M.mulVecLin ↔
      ∀ i : Fin r, x (Fin.castLE hr i) = 0) :
    HasNullSpaceBlockForm M r hr := by
  have hzero : ∀ i j : Fin n, r ≤ i.1 ∨ r ≤ j.1 → M i j = 0 := by
    have hcol : ∀ j : Fin n, r ≤ j.1 → ∀ i : Fin n, M i j = 0 := by
      intro j hj i
      have hej : Pi.single j (1 : ℂ) ∈ LinearMap.ker M.mulVecLin := by
        rw [hker]
        intro k
        have hne : Fin.castLE hr k ≠ j := fun h => by
          have := congrArg Fin.val h; simp [Fin.castLE] at this; omega
        simp [hne]
      have hmul : (M *ᵥ Pi.single j (1 : ℂ)) i = 0 := congrFun (LinearMap.mem_ker.mp hej) i
      simpa [Matrix.mulVec_single] using hmul
    intro i j hij
    rcases hij with hi | hj
    · have hH := congrFun (congrFun hM.isHermitian.eq i) j
      rw [← hH, Matrix.conjTranspose_apply, hcol i hi j, star_zero]
    · exact hcol j hj i
  rw [hasNullSpaceBlockForm_iff]
  refine ⟨?_, hzero⟩
  have hsub_psd : (M.submatrix (Fin.castLE hr) (Fin.castLE hr)).PosSemidef :=
    hM.submatrix (Fin.castLE hr)
  rw [hsub_psd.posDef_iff_mulVec_injective]
  intro y₁ y₂ hy
  let y : Fin r → ℂ := y₁ - y₂
  have hy0 : (M.submatrix (Fin.castLE hr) (Fin.castLE hr)) *ᵥ y = 0 := by
    dsimp only [y]; rw [Matrix.mulVec_sub, hy, sub_self]
  let x : Fin n → ℂ := fun i => if h : i.1 < r then y ⟨i.1, h⟩ else 0
  have hx_ker : x ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hi : i.1 < r
    · rw [fin_sum_castLE_eq hr]
      · have hyi := congrFun hy0 ⟨i.1, hi⟩
        simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, x, Fin.castLE] using hyi
      · intro j hj
        rw [hzero i j (Or.inr hj), zero_mul]
    · exact Finset.sum_eq_zero fun j _ => by
        rw [hzero i j (Or.inl (Nat.le_of_not_lt hi)), zero_mul]
  have hx0 := (hker x).mp hx_ker
  have hy_eq : y = 0 := by
    ext k
    simpa [x, Fin.castLE] using hx0 k
  exact sub_eq_zero.mp hy_eq

/-- Lower-triangular congruence preserves null-space block form (used in Theorem 5.4(3)). -/
theorem HasNullSpaceBlockForm.lowerTriangular_congruence {n r : ℕ} {hr : r ≤ n}
    {M L : Matrix (Fin n) (Fin n) ℂ}
    (hM : HasNullSpaceBlockForm M r hr) (hL_unit : IsUnit L)
    (hL_lt : ∀ i j : Fin n, i < j → L i j = 0) :
    HasNullSpaceBlockForm (Lᴴ * M * L) r hr := by
  rw [hasNullSpaceBlockForm_iff] at hM ⊢
  have hentry : ∀ i j : Fin n,
      (Lᴴ * M * L) i j = ∑ a : Fin r, ∑ b : Fin r,
        star (L (Fin.castLE hr a) i) * M (Fin.castLE hr a) (Fin.castLE hr b) *
          L (Fin.castLE hr b) j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [fin_sum_castLE_eq hr]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [fin_sum_castLE_eq hr]
      intro b hb
      rw [hM.2 (Fin.castLE hr a) b (Or.inr hb), mul_zero, zero_mul]
    · intro a ha
      exact Finset.sum_eq_zero fun b _ => by rw [hM.2 a b (Or.inl ha), mul_zero, zero_mul]
  have hzero : ∀ i j : Fin n, r ≤ i.1 ∨ r ≤ j.1 → (Lᴴ * M * L) i j = 0 := by
    intro i j hij
    rw [hentry i j]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rcases hij with hi | hj
    · have hai : Fin.castLE hr a < i := by
        change (Fin.castLE hr a).1 < i.1; simp [Fin.castLE]; omega
      rw [hL_lt _ _ hai, star_zero, zero_mul, zero_mul]
    · have hbj : Fin.castLE hr b < j := by
        change (Fin.castLE hr b).1 < j.1; simp [Fin.castLE]; omega
      rw [hL_lt _ _ hbj, mul_zero]
  refine ⟨?_, hzero⟩
  let L11 : Matrix (Fin r) (Fin r) ℂ := L.submatrix (Fin.castLE hr) (Fin.castLE hr)
  let M11 : Matrix (Fin r) (Fin r) ℂ := M.submatrix (Fin.castLE hr) (Fin.castLE hr)
  have hsub_eq : (Lᴴ * M * L).submatrix (Fin.castLE hr) (Fin.castLE hr) = L11ᴴ * M11 * L11 := by
    ext i j
    simp only [Matrix.submatrix_apply, hentry, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul, L11, M11]
    rw [Finset.sum_comm]
  rw [hsub_eq]
  have hL_bt : L.BlockTriangular OrderDual.toDual := fun i j hij => hL_lt i j hij
  have hL_det : L.det = ∏ i : Fin n, L i i := Matrix.det_of_isLowerTriangular L hL_bt
  have hL_det_ne : L.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det L).mp hL_unit |>.ne_zero
  have hL_diag : ∀ i : Fin n, L i i ≠ 0 := by
    intro i hi
    apply hL_det_ne
    rw [hL_det]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hL11_bt : L11.BlockTriangular OrderDual.toDual := fun i j hij =>
    hL_lt (Fin.castLE hr i) (Fin.castLE hr j) hij
  have hL11_det_ne : L11.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L11 hL11_bt]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hL_diag (Fin.castLE hr i)
  have hL11_unit : IsUnit L11 :=
    (Matrix.isUnit_iff_isUnit_det L11).mpr (isUnit_iff_ne_zero.mpr hL11_det_ne)
  have hL11_inj : Function.Injective L11.mulVec := by
    obtain ⟨u, hu⟩ := hL11_unit
    intro x y hxy
    have := congrArg (fun v => (↑u⁻¹ : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec, ← hu] using this
  exact hM.1.conjTranspose_mul_mul_same hL11_inj

/-! ### Time-varying `W^{1,1}_loc` QL factorization -/

/-- Constant function is AC on every interval. -/
private theorem ac_const {E : Type*} [PseudoMetricSpace E] (c : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Entrywise extraction of a matrix is `1`-Lipschitz in the spectral norm. -/
private theorem lipschitzWith_matrix_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    LipschitzWith 1 (fun A : Matrix (Fin m) (Fin n) ℂ => A i j) := by
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h1 : ‖(A - B) i j‖ ≤ ‖A - B‖ := by
    let ej : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm (Pi.single j 1)
    have hej : ‖ej‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ k : Fin n, ‖ej.ofLp k‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [ej]
        · intro k _ hkj; simp [ej, hkj]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hsum, Real.sqrt_one]
    have hmul : ‖(EuclideanSpace.equiv (Fin m) ℂ).symm ((A - B) *ᵥ ej)‖ ≤ ‖A - B‖ * ‖ej‖ :=
      Matrix.l2_opNorm_mulVec (A - B) ej
    rw [hej, mul_one] at hmul
    have hcoord : ‖(A - B) i j‖ ≤ ‖(EuclideanSpace.equiv (Fin m) ℂ).symm ((A - B) *ᵥ ej)‖ := by
      have hpi := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin m) ℂ).symm ((A - B) *ᵥ ej)) i
      have heval : ((A - B) *ᵥ ej) i = (A - B) i j := by
        simp [Matrix.mulVec, dotProduct, ej]
      simpa [heval] using hpi
    exact hcoord.trans hmul
  simpa using h1

/-- Finite sum of AC functions into a normed group is AC. -/
private theorem ac_finset_sum {ι E : Type*} [SeminormedAddCommGroup E] {s : Finset ι}
    {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using ac_const (0 : E) a b
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hadd : AbsolutelyContinuousOnInterval (fun t => f i t + ∑ j ∈ s, f j t) a b :=
      h1.add h2
    refine hadd.congr fun t _ => ?_
    simp [Finset.sum_insert hi]

/-- A matrix-valued function is AC on `[a, b]` if all its entries are AC on `[a, b]`. -/
private theorem ac_matrix_of_entries {m n : ℕ} {F : ℝ → Matrix (Fin m) (Fin n) ℂ} {a b : ℝ}
    (h : ∀ i j, AbsolutelyContinuousOnInterval (fun t => F t i j) a b) :
    AbsolutelyContinuousOnInterval F a b := by
  have hsum : F = fun t => ∑ i : Fin m, ∑ j : Fin n,
      (F t i j) • Matrix.single i j (1 : ℂ) := by
    ext t i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ => by simp [hai]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hsum]
  refine ac_finset_sum fun i _ => ac_finset_sum fun j _ => ?_
  let Eij : Matrix (Fin m) (Fin n) ℂ := Matrix.single i j (1 : ℂ)
  have hlip : LipschitzWith ‖Eij‖₊ (fun c : ℂ => c • Eij) := by
    refine LipschitzWith.of_dist_le_mul fun c₁ c₂ => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, coe_nnNorm, mul_comm]
  exact hlip.comp_absolutelyContinuousOnInterval (h i j)

/-- If `g : ℝ → ℝ` is AC and strictly positive on `[a, b]` (`a ≤ b`), then `t ↦ (√(g t))⁻¹` is
AC on `[a, b]`. -/
private theorem ac_inv_sqrt {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hpos : ∀ t ∈ Icc a b, 0 < g t) :
    AbsolutelyContinuousOnInterval (fun t => (Real.sqrt (g t))⁻¹) a b := by
  have hcont : ContinuousOn g (Icc a b) := by
    simpa [uIcc_of_le hab] using hg.continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont
  let c : ℝ := g t₀
  have hc : 0 < c := hpos t₀ ht₀
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let K : ℝ≥0 := ⟨(2 * c * Real.sqrt c)⁻¹, by positivity⟩
  have hlip : LipschitzOnWith K (fun x : ℝ => (Real.sqrt x)⁻¹) (Ici c) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hcx : c ≤ x := hx
    have hcy : c ≤ y := hy
    have hsx : Real.sqrt c ≤ Real.sqrt x := Real.sqrt_le_sqrt hcx
    have hsy : Real.sqrt c ≤ Real.sqrt y := Real.sqrt_le_sqrt hcy
    have hsx_pos : 0 < Real.sqrt x := hsc.trans_le hsx
    have hsy_pos : 0 < Real.sqrt y := hsc.trans_le hsy
    have hdenom_pos : 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by positivity
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ =
        (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
      have hsq : (Real.sqrt y - Real.sqrt x) * (Real.sqrt x + Real.sqrt y) = y - x := by
        have hx2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (hc.le.trans hcx)
        have hy2 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (hc.le.trans hcy)
        nlinarith
      have hne1 : Real.sqrt x ≠ 0 := hsx_pos.ne'
      have hne2 : Real.sqrt y ≠ 0 := hsy_pos.ne'
      have hne3 : Real.sqrt x + Real.sqrt y ≠ 0 := by linarith
      field_simp
      linarith
    rw [hdiff, abs_div, abs_of_pos hdenom_pos, abs_sub_comm]
    have hdenom : 2 * c * Real.sqrt c ≤
        Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by
      have hc_eq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
      have hxy : c ≤ Real.sqrt x * Real.sqrt y := by nlinarith
      nlinarith
    rw [div_le_iff₀ hdenom_pos]
    have hK_val : (K : ℝ) = (2 * c * Real.sqrt c)⁻¹ := rfl
    rw [hK_val, mul_assoc, mul_left_comm (2 * c * Real.sqrt c)⁻¹]
    have h1 : (2 * c * Real.sqrt c)⁻¹ * (Real.sqrt x * Real.sqrt y *
        (Real.sqrt x + Real.sqrt y)) ≥ 1 := by
      rw [ge_iff_le, one_le_inv_mul₀ (by positivity)]
      exact hdenom
    nlinarith [abs_nonneg (x - y)]
  have hmaps : MapsTo g (uIcc a b) (Ici c) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact hmin ht
  exact hlip.comp_absolutelyContinuousOnInterval hmaps hg

/-- Pointwise reverse-order Gram–Schmidt orthonormal vectors `u_k` for `k < n`. -/
private def gsUnitVec {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : ℕ → Fin n → ℂ
  | k =>
    if hk : k < n then
      let v : Fin n → ℂ := V.col (Fin.rev ⟨k, hk⟩)
      let w : Fin n → ℂ := v - ∑ m : Fin k, (star (gsUnitVec V m.1) ⬝ᵥ v) • gsUnitVec V m.1
      ((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℂ) • w
    else 0

/-- Unnormalized reverse-order Gram–Schmidt orthogonal vector at step `k < n`. -/
private def gsRawVec {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) : Fin n → ℂ :=
  let v : Fin n → ℂ := V.col (Fin.rev k)
  v - ∑ m : Fin k.1, (star (gsUnitVec V m.1) ⬝ᵥ v) • gsUnitVec V m.1

private theorem gsUnitVec_eq {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    gsUnitVec V k.1 =
      (((Real.sqrt (star (gsRawVec V k) ⬝ᵥ gsRawVec V k).re)⁻¹ : ℝ) : ℂ) • gsRawVec V k := by
  rw [gsUnitVec]
  simp [k.2, gsRawVec]

/-- Real part of `star x ⬝ᵥ x` is strictly positive iff `x ≠ 0`, and its imaginary part is `0`. -/
private theorem star_dotProduct_self_re_pos {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ x).re ∧ (star x ⬝ᵥ x).im = 0 := by
  have him : (star x ⬝ᵥ x).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]
  have hre : (star x ⬝ᵥ x).re = ∑ i : Fin n, ‖x i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨?_, him⟩
  rw [hre]
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

/-- Core algebraic properties of reverse-order Gram–Schmidt on an invertible matrix `V`:
non-vanishing residuals, orthonormality, and span invariance. -/
private theorem gsUnitVec_spec {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnit V) :
    ∀ k : ℕ, (hk : k < n) →
      let w := gsRawVec V ⟨k, hk⟩
      w ≠ 0 ∧
      (star (gsUnitVec V k) ⬝ᵥ gsUnitVec V k = 1) ∧
      (∀ m : ℕ, m < k → star (gsUnitVec V m) ⬝ᵥ gsUnitVec V k = 0) ∧
      (gsUnitVec V k ∈ Submodule.span ℂ
        (Set.range (fun j : Fin (k + 1) => V.col (Fin.rev ⟨j.1, by omega⟩)))) := by
  have hcol_li : LinearIndependent ℂ (fun j : Fin n => V.col (Fin.rev j)) := by
    have hli_col : LinearIndependent ℂ V.col := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : V *ᵥ c = 0 := by
        ext i
        have := congrFun hc i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      obtain ⟨u, hu⟩ := hV
      have := congrArg (fun v => (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) hmul
      have hc0 : c = 0 := by simpa [Matrix.mulVec_mulVec, ← hu] using this
      intro j; exact congrFun hc0 j
    exact hli_col.comp Fin.rev Fin.rev_injective
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let v : Fin n → ℂ := V.col (Fin.rev ⟨k, hk⟩)
    let w : Fin n → ℂ := gsRawVec V ⟨k, hk⟩
    have hprev_span : ∀ m : Fin k, gsUnitVec V m.1 ∈ Submodule.span ℂ
        (Set.range (fun j : Fin k => V.col (Fin.rev ⟨j.1, j.2.trans hk⟩))) := by
      intro m
      have hm := (ih m.1 m.2 (m.2.trans hk)).2.2.2
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j.1, by omega⟩, rfl⟩
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hv_eq : v = ∑ m : Fin k, (star (gsUnitVec V m.1) ⬝ᵥ v) • gsUnitVec V m.1 :=
        sub_eq_zero.mp hw0
      have hv_mem : v ∈ Submodule.span ℂ
          (Set.range (fun j : Fin k => V.col (Fin.rev ⟨j.1, j.2.trans hk⟩))) := by
        rw [hv_eq]
        exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hprev_span m)
      have hnot : v ∉ Submodule.span ℂ
          ((fun j : Fin n => V.col (Fin.rev j)) '' {j : Fin n | j ≠ ⟨k, hk⟩}) :=
        hcol_li.notMem_span_image (by simp)
      apply hnot
      refine Submodule.span_mono ?_ hv_mem
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j.1, j.2.trans hk⟩,
        fun h => by have := congrArg Fin.val h; simp at this; omega, rfl⟩
    have hw_pos := star_dotProduct_self_re_pos hw_ne
    have hns_pos : 0 < Real.sqrt (star w ⬝ᵥ w).re := Real.sqrt_pos.mpr hw_pos.1
    have hww_eq : star w ⬝ᵥ w = ((star w ⬝ᵥ w).re : ℂ) := Complex.ext rfl hw_pos.2
    have hortho_w : ∀ m : ℕ, (hm : m < k) → star (gsUnitVec V m) ⬝ᵥ w = 0 := by
      intro m hm
      dsimp only [w, gsRawVec]
      rw [dotProduct_sub, dotProduct_sum]
      have hsum : ∑ i : Fin k, star (gsUnitVec V m) ⬝ᵥ
          ((star (gsUnitVec V i.1) ⬝ᵥ v) • gsUnitVec V i.1) =
          star (gsUnitVec V m) ⬝ᵥ v := by
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · rw [dotProduct_smul, smul_eq_mul, (ih m hm (hm.trans hk)).2.1, mul_one]
        · intro i _ hine
          rw [dotProduct_smul, smul_eq_mul]
          have hne_val : i.1 ≠ m := fun h => hine (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have h0 := (ih m hm (hm.trans hk)).2.2.1 i.1 hlt
            have hconj : star (star (gsUnitVec V i.1) ⬝ᵥ gsUnitVec V m) = 0 := by
              rw [h0, star_zero]
            have hflip : star (gsUnitVec V m) ⬝ᵥ gsUnitVec V i.1 = 0 := by
              simpa [dotProduct, star_sum, star_mul, mul_comm] using hconj
            rw [hflip, mul_zero]
          · rw [(ih i.1 i.2 (i.2.trans hk)).2.2.1 m hgt, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum, sub_self]
    have hu_eq := gsUnitVec_eq V ⟨k, hk⟩
    have hunorm : star (gsUnitVec V k) ⬝ᵥ gsUnitVec V k = 1 := by
      rw [hu_eq, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hww_eq]
      simp only [Complex.ofReal_re, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      have hreal : (Real.sqrt (star w ⬝ᵥ w).re)⁻¹ *
          ((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ * (star w ⬝ᵥ w).re) = 1 := by
        have hsq : Real.sqrt (star w ⬝ᵥ w).re * Real.sqrt (star w ⬝ᵥ w).re = (star w ⬝ᵥ w).re :=
          Real.mul_self_sqrt hw_pos.1.le
        have hne : Real.sqrt (star w ⬝ᵥ w).re ≠ 0 := hns_pos.ne'
        field_simp
        linarith
      exact_mod_cast hreal
    have hortho_u : ∀ m : ℕ, m < k → star (gsUnitVec V m) ⬝ᵥ gsUnitVec V k = 0 := by
      intro m hm
      rw [hu_eq, dotProduct_smul, smul_eq_mul, hortho_w m hm, mul_zero]
    have hspan_u : gsUnitVec V k ∈ Submodule.span ℂ
        (Set.range (fun j : Fin (k + 1) => V.col (Fin.rev ⟨j.1, by omega⟩))) := by
      rw [hu_eq]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
      · refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
        refine Submodule.span_mono ?_ (hprev_span m)
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨j.1, by omega⟩, rfl⟩
    exact ⟨hw_ne, hunorm, hortho_u, hspan_u⟩

/-- Time-varying QL factorization in `W^{1,1}_loc`: every invertible `V ∈ W^{1,1}_loc(T, GL_n)`
factors as `V(t) = U(t) L(t)` with `U, L ∈ W^{1,1}_loc(T, GL_n)`, `U(t)` unitary, and `L(t)`
lower triangular with strictly positive real diagonal entries. -/
theorem exists_ql_factorization_W11Loc {n : ℕ} {T : Set ℝ}
    {V : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hV_ac : LocallyAbsolutelyContinuousOn V T)
    (hV_unit : ∀ t ∈ T, IsUnit (V t)) :
    ∃ U L : ℝ → Matrix (Fin n) (Fin n) ℂ,
      LocallyAbsolutelyContinuousOn U T ∧
      LocallyAbsolutelyContinuousOn L T ∧
      (∀ t ∈ T, U t ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      (∀ t ∈ T, IsUnit (L t)) ∧
      (∀ t ∈ T, ∀ i j : Fin n, i < j → L t i j = 0) ∧
      (∀ t ∈ T, ∀ i : Fin n, (L t i i).im = 0 ∧ 0 < (L t i i).re) ∧
      (∀ t ∈ T, V t = U t * L t) := by
  let U : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun t => Matrix.of (fun r j => gsUnitVec (V t) (Fin.rev j).1 r)
  let L : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => (U t)ᴴ * V t
  have hU_unitary : ∀ t ∈ T, U t ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    intro t ht
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply]
    have hdot : ∑ r : Fin n, star (gsUnitVec (V t) (Fin.rev i).1 r) *
        gsUnitVec (V t) (Fin.rev j).1 r =
        star (gsUnitVec (V t) (Fin.rev i).1) ⬝ᵥ gsUnitVec (V t) (Fin.rev j).1 := rfl
    rw [hdot]
    have hspec := gsUnitVec_spec (hV_unit t ht)
    by_cases hij : i = j
    · subst hij
      simpa using (hspec (Fin.rev i).1 (Fin.rev i).2).2.1
    · simp only [hij, ↓reduceIte]
      have hne : (Fin.rev i).1 ≠ (Fin.rev j).1 := fun h =>
        hij (Fin.rev_injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hspec (Fin.rev j).1 (Fin.rev j).2).2.2.1 (Fin.rev i).1 hlt
      · have h0 := (hspec (Fin.rev i).1 (Fin.rev i).2).2.2.1 (Fin.rev j).1 hgt
        have hconj : star (star (gsUnitVec (V t) (Fin.rev j).1) ⬝ᵥ
            gsUnitVec (V t) (Fin.rev i).1) = 0 := by rw [h0, star_zero]
        simpa [dotProduct, star_sum, star_mul, mul_comm] using hconj
  have hV_eq : ∀ t ∈ T, V t = U t * L t := by
    intro t ht
    have hu : U t * (U t)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU_unitary t ht)
    dsimp only [L]
    rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hL_unit : ∀ t ∈ T, IsUnit (L t) := by
    intro t ht
    have hu1 : U t * (U t)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU_unitary t ht)
    have hu2 : (U t)ᴴ * U t = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU_unitary t ht)
    have hU_H_unit : IsUnit (U t)ᴴ := ⟨⟨(U t)ᴴ, U t, hu2, hu1⟩, rfl⟩
    exact hU_H_unit.mul (hV_unit t ht)
  have hcol_decomp : ∀ t ∈ T, ∀ k : Fin n,
      (V t).col (Fin.rev k) =
        ((Real.sqrt (star (gsRawVec (V t) k) ⬝ᵥ gsRawVec (V t) k).re : ℝ) : ℂ) •
          gsUnitVec (V t) k.1 +
        ∑ m : Fin k.1, (star (gsUnitVec (V t) m.1) ⬝ᵥ (V t).col (Fin.rev k)) •
          gsUnitVec (V t) m.1 := by
    intro t ht k
    have hw_ne := (gsUnitVec_spec (hV_unit t ht) k.1 k.2).1
    have hpos := (star_dotProduct_self_re_pos hw_ne).1
    have hsqrt_ne : Real.sqrt (star (gsRawVec (V t) k) ⬝ᵥ gsRawVec (V t) k).re ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    have hu_eq := gsUnitVec_eq (V t) k
    have hscal : ((Real.sqrt (star (gsRawVec (V t) k) ⬝ᵥ gsRawVec (V t) k).re : ℝ) : ℂ) •
        gsUnitVec (V t) k.1 = gsRawVec (V t) k := by
      rw [hu_eq, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt_ne,
        Complex.ofReal_one, one_smul]
    rw [hscal]
    dsimp only [gsRawVec]
    abel
  have hL_lt : ∀ t ∈ T, ∀ i j : Fin n, i < j → L t i j = 0 := by
    intro t ht i j hij
    have hdot : L t i j = star (gsUnitVec (V t) (Fin.rev i).1) ⬝ᵥ (V t).col j := by
      simp [L, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, U, Matrix.col]
    rw [hdot]
    have hrev_j : Fin.rev (Fin.rev j) = j := Fin.rev_rev j
    rw [← hrev_j, hcol_decomp t ht (Fin.rev j), dotProduct_add, dotProduct_smul, dotProduct_sum,
      smul_eq_mul]
    have hlt_rev : (Fin.rev j).1 < (Fin.rev i).1 := by
      simp only [Fin.rev]; have : i.1 < j.1 := hij; omega
    have hspec := gsUnitVec_spec (hV_unit t ht)
    have hortho : ∀ m : ℕ, m < (Fin.rev i).1 →
        star (gsUnitVec (V t) (Fin.rev i).1) ⬝ᵥ gsUnitVec (V t) m = 0 := by
      intro m hm
      have h0 := (hspec (Fin.rev i).1 (Fin.rev i).2).2.2.1 m hm
      have hconj : star (star (gsUnitVec (V t) m) ⬝ᵥ gsUnitVec (V t) (Fin.rev i).1) = 0 := by
        rw [h0, star_zero]
      simpa [dotProduct, star_sum, star_mul, mul_comm] using hconj
    rw [hortho _ hlt_rev, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [dotProduct_smul, smul_eq_mul, hortho m.1 (m.2.trans hlt_rev), mul_zero]
  have hL_diag : ∀ t ∈ T, ∀ i : Fin n, (L t i i).im = 0 ∧ 0 < (L t i i).re := by
    intro t ht i
    have hdot : L t i i = star (gsUnitVec (V t) (Fin.rev i).1) ⬝ᵥ (V t).col i := by
      simp [L, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, U, Matrix.col]
    rw [hdot]
    have hdecomp := hcol_decomp t ht (Fin.rev i)
    rw [Fin.rev_rev] at hdecomp
    rw [hdecomp, dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul]
    have hspec := gsUnitVec_spec (hV_unit t ht)
    have h1 := (hspec (Fin.rev i).1 (Fin.rev i).2).2.1
    have hsum0 : ∑ m : Fin (Fin.rev i).1,
        star (gsUnitVec (V t) (Fin.rev i).1) ⬝ᵥ
          ((star (gsUnitVec (V t) m.1) ⬝ᵥ (V t).col i) • gsUnitVec (V t) m.1) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [dotProduct_smul, smul_eq_mul]
      have h0 := (hspec (Fin.rev i).1 (Fin.rev i).2).2.2.1 m.1 m.2
      have hconj : star (star (gsUnitVec (V t) m.1) ⬝ᵥ gsUnitVec (V t) (Fin.rev i).1) = 0 := by
        rw [h0, star_zero]
      have hflip : star (gsUnitVec (V t) (Fin.rev i).1) ⬝ᵥ gsUnitVec (V t) m.1 = 0 := by
        simpa [dotProduct, star_sum, star_mul, mul_comm] using hconj
      rw [hflip, mul_zero]
    rw [h1, mul_one, hsum0, add_zero]
    have hw_ne := (hspec (Fin.rev i).1 (Fin.rev i).2).1
    exact ⟨Complex.ofReal_im _, Real.sqrt_pos.mpr (star_dotProduct_self_re_pos hw_ne).1⟩
  have hstar_lip : LipschitzWith 1 (star : ℂ → ℂ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← star_sub, norm_star]
  have hgs_ac : ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ T →
      ∀ k : ℕ, (hk : k < n) → ∀ r : Fin n,
        AbsolutelyContinuousOnInterval (fun t => gsUnitVec (V t) k r) a b := by
    intro a b hab habT
    have hV_ab : AbsolutelyContinuousOnInterval V a b :=
      (locallyAbsolutelyContinuousOn_iff.mp hV_ac) hab habT
    have hV_entry : ∀ r j : Fin n,
        AbsolutelyContinuousOnInterval (fun t => V t r j) a b := fun r j =>
      (lipschitzWith_matrix_entry r j).comp_absolutelyContinuousOnInterval hV_ab
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hcoeff_ac : ∀ m : Fin k,
          AbsolutelyContinuousOnInterval
            (fun t => star (gsUnitVec (V t) m.1) ⬝ᵥ (V t).col (Fin.rev ⟨k, hk⟩)) a b := by
        intro m
        refine ac_finset_sum fun r _ => ?_
        have h1 : AbsolutelyContinuousOnInterval (fun t => star (gsUnitVec (V t) m.1 r)) a b :=
          hstar_lip.comp_absolutelyContinuousOnInterval (ih m.1 m.2 (m.2.trans hk) r)
        have h2 := hV_entry r (Fin.rev ⟨k, hk⟩)
        exact h1.smul h2
      have hw_ac : ∀ r : Fin n,
          AbsolutelyContinuousOnInterval (fun t => gsRawVec (V t) ⟨k, hk⟩ r) a b := by
        intro r
        have hv_ac := hV_entry r (Fin.rev ⟨k, hk⟩)
        have hproj_ac : AbsolutelyContinuousOnInterval
            (fun t => ∑ m : Fin k,
              (star (gsUnitVec (V t) m.1) ⬝ᵥ (V t).col (Fin.rev ⟨k, hk⟩)) *
                gsUnitVec (V t) m.1 r) a b :=
          ac_finset_sum fun m _ => (hcoeff_ac m).smul (ih m.1 m.2 (m.2.trans hk) r)
        exact (hv_ac.sub hproj_ac).congr fun t _ => by
          simp [gsRawVec, Matrix.col, Finset.sum_apply]
      have hnormSq_ac : AbsolutelyContinuousOnInterval
          (fun t => (star (gsRawVec (V t) ⟨k, hk⟩) ⬝ᵥ gsRawVec (V t) ⟨k, hk⟩).re) a b := by
        have hdot_ac : AbsolutelyContinuousOnInterval
            (fun t => star (gsRawVec (V t) ⟨k, hk⟩) ⬝ᵥ gsRawVec (V t) ⟨k, hk⟩) a b :=
          ac_finset_sum fun r _ =>
            (hstar_lip.comp_absolutelyContinuousOnInterval (hw_ac r)).smul (hw_ac r)
        have hre_lip : LipschitzWith 1 Complex.re :=
          LipschitzWith.of_dist_le_mul fun x y => by
            rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
            exact Complex.abs_re_le_norm (x - y)
        exact hre_lip.comp_absolutelyContinuousOnInterval hdot_ac
      have hnormSq_pos : ∀ t ∈ Icc a b,
          0 < (star (gsRawVec (V t) ⟨k, hk⟩) ⬝ᵥ gsRawVec (V t) ⟨k, hk⟩).re := fun t ht =>
        (star_dotProduct_self_re_pos (gsUnitVec_spec (hV_unit t (habT ht)) k hk).1).1
      have hinv_ac : AbsolutelyContinuousOnInterval
          (fun t => (((Real.sqrt (star (gsRawVec (V t) ⟨k, hk⟩) ⬝ᵥ
            gsRawVec (V t) ⟨k, hk⟩).re)⁻¹ : ℝ) : ℂ)) a b := by
        have hofReal_lip : LipschitzWith 1 ((↑) : ℝ → ℂ) :=
          LipschitzWith.of_dist_le_mul fun x y => by
            rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
        exact hofReal_lip.comp_absolutelyContinuousOnInterval
          (ac_inv_sqrt hab hnormSq_ac hnormSq_pos)
      intro r
      have heq : (fun t => gsUnitVec (V t) k r) = fun t =>
          (((Real.sqrt (star (gsRawVec (V t) ⟨k, hk⟩) ⬝ᵥ
            gsRawVec (V t) ⟨k, hk⟩).re)⁻¹ : ℝ) : ℂ) * gsRawVec (V t) ⟨k, hk⟩ r := by
        ext t; exact congrFun (gsUnitVec_eq (V t) ⟨k, hk⟩) r
      rw [heq]
      exact hinv_ac.smul (hw_ac r)
  have hU_ac : LocallyAbsolutelyContinuousOn U T := by
    rw [locallyAbsolutelyContinuousOn_iff]
    intro a b hab habT
    exact ac_matrix_of_entries fun r j => hgs_ac hab habT (Fin.rev j).1 (Fin.rev j).2 r
  have hL_ac : LocallyAbsolutelyContinuousOn L T := by
    rw [locallyAbsolutelyContinuousOn_iff]
    intro a b hab habT
    have hV_ab := (locallyAbsolutelyContinuousOn_iff.mp hV_ac) hab habT
    refine ac_matrix_of_entries fun i j => ?_
    have hLij : (fun t => L t i j) =
        fun t => ∑ r : Fin n, star (gsUnitVec (V t) (Fin.rev i).1 r) * V t r j := by
      ext t; simp [L, U, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hLij]
    refine ac_finset_sum fun r _ => ?_
    have h1 := hstar_lip.comp_absolutelyContinuousOnInterval
      (hgs_ac hab habT (Fin.rev i).1 (Fin.rev i).2 r)
    have h2 := (lipschitzWith_matrix_entry r j).comp_absolutelyContinuousOnInterval hV_ab
    exact h1.smul h2
  exact ⟨U, L, hU_ac, hL_ac, hU_unitary, hL_unit, hL_lt, hL_diag, hV_eq⟩

end Papers.arxiv_2412_16347
