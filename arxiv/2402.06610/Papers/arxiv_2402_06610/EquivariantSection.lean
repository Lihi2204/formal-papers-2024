module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2402_06610.Defs
public import Papers.arxiv_2402_06610.Equivariantization

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Equivariant Sections and Equivariant Matrix Completion

Formalization of Section 3.3 (`subs-eqmc`) of Hong and Kogan (`arXiv:2402.06610v2`):
equivariantization of matrix-completion maps (`thm_eq_mc`), coefficient matrix and right-pivot
structure (`coeffMat`, `IsRightPivot`, `rightPivotIdx`, `rightmostSubmatrix`), explicit piecewise
rational equivariant sections `sectionSL` (`ρ₁`) and `sectionShift` (`ρ₂`), the combined section
`sectionProd` (`ρ = (ρ₁ ∘ π₂, ρ₂)`) and staircase canonical form (`thm_rho12`), and the
equivariant matrix-completion corollary (`cor_eq_mc`).

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`), `\label{thm-eq-mc}`,
`\label{thm-rho12}` (`\label{eq-kv}`, `\label{eq-rho2}`, `\label{canonical}`), and
`\label{cor-eq-mc}`.

-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section RestrictedActionsAndEqMC

variable {K : Type*} [Field K]

/-- Restricted `SL_n(K)` action on `RegularPolyVec K n`. -/
def slActReg {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (v : RegularPolyVec K n) : RegularPolyVec K n :=
  ⟨slActVec L v.1, by simpa only [lsActVec_apply, isGroupAction_shiftActVec.one] using
    isRegularPolyVec_lsActVec (L, (1 : Multiplicative K)) v.2⟩

@[simp] lemma slActReg_coe {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (v : RegularPolyVec K n) : (slActReg L v).1 = slActVec L v.1 := by unfold slActReg; rfl

lemma isGroupAction_slActReg {n : ℕ} : IsGroupAction (slActReg (K := K) (n := n)) :=
  (isGroupAction_def _).mpr ⟨fun _ _ _ ↦ Subtype.ext (by simp [isGroupAction_slActVec.mul]),
    fun _ ↦ Subtype.ext (by simp [isGroupAction_slActVec.one])⟩

/-- Restricted parameter-shift action of `K` on `RegularPolyVec K n`. -/
def shiftActReg {n : ℕ} (s : Multiplicative K) (v : RegularPolyVec K n) : RegularPolyVec K n :=
  ⟨shiftActVec s v.1, by simpa only [lsActVec_apply, isGroupAction_slActVec.one] using
    isRegularPolyVec_lsActVec ((1 : Matrix.SpecialLinearGroup (Fin n) K), s) v.2⟩

@[simp] lemma shiftActReg_coe {n : ℕ} (s : Multiplicative K) (v : RegularPolyVec K n) :
    (shiftActReg s v).1 = shiftActVec s v.1 := by unfold shiftActReg; rfl

lemma isGroupAction_shiftActReg {n : ℕ} : IsGroupAction (shiftActReg (K := K) (n := n)) :=
  (isGroupAction_def _).mpr ⟨fun _ _ _ ↦ Subtype.ext (by simp [isGroupAction_shiftActVec.mul]),
    fun _ ↦ Subtype.ext (by simp [isGroupAction_shiftActVec.one])⟩

lemma slActReg_shiftActReg_comm {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (s : Multiplicative K) (v : RegularPolyVec K n) :
    slActReg L (shiftActReg s v) = shiftActReg s (slActReg L v) :=
  Subtype.ext (by simp only [slActReg_coe, shiftActReg_coe, slActVec_shiftActVec_comm])

lemma lsActReg_eq_prodAction {n : ℕ} :
    (lsActReg (K := K) (n := n)) = prodAction slActReg shiftActReg := by
  funext ⟨L, s⟩ v; exact Subtype.ext (by simp [lsActVec_apply])

private lemma isMatrixCompletion_lsActMat_aux {n : ℕ} [NeZero n]
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    {w : Fin n → K[X]} {A : Matrix (Fin n) (Fin n) K[X]} (hA : IsMatrixCompletion w A) :
    IsMatrixCompletion (lsActVec g w) (lsActMat g A) := by
  rw [isMatrixCompletion_def] at hA ⊢; rcases g with ⟨L, s⟩
  refine ⟨fun i ↦ by simp only [lsActMat_apply, slActMat_apply, shiftActMat_apply,
    lsActVec_apply, slActVec_apply, shiftActVec_apply, hA.1], ?_⟩
  let φ : K[X] →+* K[X] :=
    { toFun := shiftPoly (Multiplicative.toAdd s), map_one' := by simp [shiftPoly_apply]
      map_mul' := fun _ _ ↦ by simp [shiftPoly_apply, mul_comp]
      map_add' := fun _ _ ↦ by simp [shiftPoly_apply, add_comp]
      map_zero' := by simp [shiftPoly_apply] }
  have hsl : lsActMat (L, s) A = C.mapMatrix L.1 * φ.mapMatrix A := by
    ext i j; simp only [lsActMat_apply, slActMat_apply, Matrix.mul_apply, Matrix.map_apply,
      RingHom.mapMatrix_apply, shiftActMat_apply]; rfl
  rw [hsl, Matrix.det_mul, ← RingHom.map_det, L.2, map_one, one_mul, ← RingHom.map_det, hA.2,
    map_one]

/-- Equivariant matrix-completion theorem (`thm-eq-mc`, `eq-mc`): given a matrix-completion map `M`
and an `SL_n(K) × K`-equivariant section `ρ`, the equivariantization
`M̃(v) = ρ(v) · M(ρ(v)⁻¹ · v)` is the unique `SL_n(K) × K`-equivariant matrix-completion map
agreeing with `M` on the canonical set `canonSet lsActReg ρ`. -/
theorem thm_eq_mc {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X])
    (hM : IsMatrixCompletionMap M)
    (ρ : RegularPolyVec K n → Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (hρ : IsEquivSection lsActReg ρ) :
    IsEquivariantMatrixCompletionMap (equivariantize lsActReg lsActMat ρ M) ∧
    (∀ w ∈ canonSet lsActReg ρ, equivariantize lsActReg lsActMat ρ M w = M w) ∧
    (∀ M' : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X],
      IsEquivariant lsActReg lsActMat M' → (∀ w ∈ canonSet lsActReg ρ, M' w = M w) →
      ∀ v, M' v = equivariantize lsActReg lsActMat ρ M v) := by
  rw [isMatrixCompletionMap_def] at hM
  rw [isEquivariantMatrixCompletionMap_def, isMatrixCompletionMap_def]
  refine ⟨⟨fun v ↦ ?_, equivariantize_isEquivariant isGroupAction_lsActReg
      isGroupAction_lsActMat hρ M⟩,
    fun _ hw ↦ equivariantize_eq_on_canonSet isGroupAction_lsActReg
      isGroupAction_lsActMat hρ M hw,
    fun M' hM' hagree v ↦ equivariantize_unique isGroupAction_lsActReg M' M hM' hagree v⟩
  rw [equivariantize_apply, show v.1 = lsActVec (ρ v) (canonMap lsActReg ρ v).1 from by
    rw [← lsActReg_coe, canonMap_apply, isGroupAction_lsActReg.mul_inv_cancel]]
  exact isMatrixCompletion_lsActMat_aux (ρ v) (hM (canonMap lsActReg ρ v))

end RestrictedActionsAndEqMC

section PivotStructure

variable {K : Type*} [Field K]

private lemma regular_li {n : ℕ} (v : RegularPolyVec K n) : LinearIndependent K v.1 :=
  ((isRegularPolyVec_def v.1).mp v.2).2.1

private lemma regular_deg {n : ℕ} (v : RegularPolyVec K n) : n ≤ vecDeg v.1 :=
  ((isRegularPolyVec_def v.1).mp v.2).2.2

/-- Ambient dimension of any regular polynomial vector satisfies `1 < n`. -/
lemma one_lt_of_regular {n : ℕ} (v : RegularPolyVec K n) : 1 < n := by
  have hv := (isRegularPolyVec_def v.1).mp v.2; by_contra hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_not_lt hn) with rfl | rfl
  · rw [show v.1 = 0 from funext fun i ↦ Fin.elim0 i, (vecGcd_eq_zero_iff 0).mpr rfl] at hv
    exact zero_ne_one hv.1
  · have htop := (vecGcd_eq_one_iff_span_eq_top v.1).mp hv.1
    rw [show Set.range v.1 = {v.1 0} from Set.ext fun _ ↦
      ⟨fun ⟨i, hi⟩ ↦ Subsingleton.elim i 0 ▸ hi.symm, fun hp ↦ ⟨0, hp.symm⟩⟩,
      Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    have hvd : vecDeg v.1 ≤ 0 := vecDeg_le_iff.mpr fun i ↦ by
      rw [Subsingleton.elim i 0, natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one htop)]
    have := hv.2.2; omega

/-- Degree of a regular polynomial vector is strictly greater than `1`. -/
lemma one_lt_vecDeg_of_regular {n : ℕ} (v : RegularPolyVec K n) : 1 < vecDeg v.1 :=
  lt_of_lt_of_le (one_lt_of_regular v) (regular_deg v)

/-- Coefficient matrix `V ∈ K^{n × (d+1)}` (`V i j = (v i).coeff j`). -/
def coeffMat {n : ℕ} (v : Fin n → K[X]) (d : ℕ) : Matrix (Fin n) (Fin (d + 1)) K :=
  Matrix.of fun i j ↦ (v i).coeff j.1

theorem coeffMat_def {n : ℕ} (v : Fin n → K[X]) (d : ℕ) :
    coeffMat v d = Matrix.of fun i j ↦ (v i).coeff j.1 := by unfold coeffMat; rfl

@[simp] lemma coeffMat_apply {n : ℕ} (v : Fin n → K[X]) (d : ℕ) (i : Fin n)
    (j : Fin (d + 1)) : coeffMat v d i j = (v i).coeff j.1 := by unfold coeffMat; rfl

lemma coeffMat_slActVec {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (v : Fin n → K[X]) (d : ℕ) : coeffMat (slActVec L v) d = L.1 * coeffMat v d := by
  ext i j
  simp only [coeffMat_apply, slActVec_apply, finsetSum_coeff, coeff_C_mul, Matrix.mul_apply]

lemma linearIndependent_coeffMat_row {n : ℕ} {v : Fin n → K[X]}
    (hli : LinearIndependent K v) {d : ℕ} (hd : vecDeg v ≤ d) :
    LinearIndependent K (coeffMat v d).row := by
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro c hc
  refine hli c ?_
  ext m
  simp only [finsetSum_coeff, smul_eq_C_mul, coeff_C_mul, coeff_zero]
  by_cases hm : m ≤ d
  · simpa [Matrix.row_apply, coeffMat_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hc ⟨m, Nat.lt_succ_of_le hm⟩
  · exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt ((natDegree_le_vecDeg v i).trans hd) (Nat.lt_of_not_ge hm)), mul_zero]

lemma coeffMat_rank_of_le {n : ℕ} {v : Fin n → K[X]} (hli : LinearIndependent K v) {d : ℕ}
    (hd : vecDeg v ≤ d) : Matrix.rank (coeffMat v d) = n :=
  (linearIndependent_coeffMat_row hli hd).rank_matrix.trans (Fintype.card_fin n)

lemma coeffMat_rank_of_regular {n : ℕ} (v : RegularPolyVec K n) :
    Matrix.rank (coeffMat v.1 (vecDeg v.1)) = n := coeffMat_rank_of_le (regular_li v) le_rfl

/-- Column `j` of `V : Matrix (Fin n) (Fin (d + 1)) K` is a right pivot if it does not lie
in the `K`-span of the columns strictly to its right (`j < m`). -/
def IsRightPivot {n d : ℕ} (V : Matrix (Fin n) (Fin (d + 1)) K) (j : Fin (d + 1)) : Prop :=
  (fun i ↦ V i j) ∉
    Submodule.span K { f : Fin n → K | ∃ m : Fin (d + 1), j < m ∧ f = fun i ↦ V i m }

theorem isRightPivot_iff {n d : ℕ} (V : Matrix (Fin n) (Fin (d + 1)) K) (j : Fin (d + 1)) :
    IsRightPivot V j ↔ (fun i ↦ V i j) ∉ Submodule.span K
      { f : Fin n → K | ∃ m : Fin (d + 1), j < m ∧ f = fun i ↦ V i m } := Iff.rfl

/-- Finset of right-pivot column indices of `V`. -/
def rightPivotSet {n d : ℕ} (V : Matrix (Fin n) (Fin (d + 1)) K) : Finset (Fin (d + 1)) :=
  @Finset.filter (Fin (d + 1)) (IsRightPivot V) (Classical.decPred _) Finset.univ

@[simp] lemma mem_rightPivotSet_iff {n d : ℕ} (V : Matrix (Fin n) (Fin (d + 1)) K)
    (j : Fin (d + 1)) : j ∈ rightPivotSet V ↔ IsRightPivot V j := by
  unfold rightPivotSet; simp [@Finset.mem_filter _ _ (Classical.decPred _)]

private lemma col_mem_span_rightPivots_ge {n d : ℕ} (V : Matrix (Fin n) (Fin (d + 1)) K) :
    ∀ j : Fin (d + 1), V.col j ∈
      Submodule.span K (V.col '' { m : Fin (d + 1) | m ∈ rightPivotSet V ∧ j ≤ m }) := by
  suffices ∀ t : ℕ, ∀ j : Fin (d + 1), d - j.1 = t → V.col j ∈
      Submodule.span K (V.col '' { m : Fin (d + 1) | m ∈ rightPivotSet V ∧ j ≤ m }) from
    fun j ↦ this (d - j.1) j rfl
  intro t; induction t using Nat.strong_induction_on with | ind t ih =>
  intro j ht; by_cases hp : j ∈ rightPivotSet V
  · exact Submodule.subset_span ⟨j, ⟨hp, le_rfl⟩, rfl⟩
  · rw [mem_rightPivotSet_iff, isRightPivot_iff, not_not] at hp
    refine (Submodule.span_le.mpr ?_) hp; rintro _ ⟨m, hm, rfl⟩
    have hdm : d - m.1 < t := by have := Fin.lt_def.mp hm; have := Nat.le_of_lt_succ m.2; omega
    exact Submodule.span_mono (Set.image_mono (Set.ofPred_subset_ofPred.mpr fun _ hx ↦
      ⟨hx.1, le_trans (le_of_lt hm) hx.2⟩)) (ih (d - m.1) hdm m rfl)

private lemma col_mem_span_rightPivots_gt {n d : ℕ} (V : Matrix (Fin n) (Fin (d + 1)) K)
    {r m : Fin (d + 1)} (hrm : r < m) : V.col m ∈
      Submodule.span K (V.col '' { p : Fin (d + 1) | p ∈ rightPivotSet V ∧ r < p }) :=
  Submodule.span_mono (Set.image_mono (Set.ofPred_subset_ofPred.mpr fun _ hp ↦
    ⟨hp.1, lt_of_lt_of_le hrm hp.2⟩)) (col_mem_span_rightPivots_ge V m)

private lemma linearIndependent_rightPivotSet {n d : ℕ} (V : Matrix (Fin n) (Fin (d + 1)) K) :
    LinearIndependent K (fun p : rightPivotSet V ↦ V.col p.1) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc p; by_contra hp
  let S : Finset (rightPivotSet V) := Finset.univ.filter fun x ↦ c x ≠ 0
  let p₀ := S.min' ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  have hp₀ : p₀ ∈ S := Finset.min'_mem S _
  have hsumS : ∑ x ∈ S, c x • V.col x.1 = 0 := hc ▸ Finset.sum_subset (Finset.subset_univ S)
    fun x _ hx ↦ by simp [not_ne_iff.mp fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)]
  have hadd := (Finset.add_sum_erase S (fun x ↦ c x • V.col x.1) hp₀).trans hsumS
  have heq : V.col p₀.1 = ∑ x ∈ S.erase p₀, (-(c p₀)⁻¹ * c x) • V.col x.1 := by
    rw [← one_smul K (V.col p₀.1), ← inv_mul_cancel₀ (Finset.mem_filter.mp hp₀).2, mul_smul,
      eq_neg_of_add_eq_zero_left hadd, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul, ← neg_smul, neg_mul]
  refine ((mem_rightPivotSet_iff V p₀.1).mp p₀.2) ?_
  change V.col p₀.1 ∈ _; rw [heq]
  refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
  exact ⟨x.1, lt_of_le_of_ne (Finset.min'_le S x hxS) (fun h ↦ hne (Subtype.ext h).symm), rfl⟩

theorem rightPivotSet_card_eq_rank {n d : ℕ} (V : Matrix (Fin n) (Fin (d + 1)) K) :
    (rightPivotSet V).card = Matrix.rank V := by
  have hspan : Submodule.span K (Set.range fun p : rightPivotSet V ↦ V.col p.1) =
      Submodule.span K (Set.range V.col) := le_antisymm
    (Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ Submodule.subset_span ⟨p.1, rfl⟩)
    (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Submodule.span_mono
      (by rintro _ ⟨m, hm, rfl⟩; exact ⟨⟨m, hm.1⟩, rfl⟩) (col_mem_span_rightPivots_ge V j))
  rw [Matrix.rank_eq_finrank_span_cols, ← hspan,
    finrank_span_eq_card (linearIndependent_rightPivotSet V), Fintype.card_coe]

lemma rightPivotSet_card_of_regular {n : ℕ} (v : RegularPolyVec K n) :
    (rightPivotSet (coeffMat v.1 (vecDeg v.1))).card = n :=
  (rightPivotSet_card_eq_rank _).trans (coeffMat_rank_of_regular v)

/-- Strictly increasing enumeration `i₀ < i₁ < ⋯ < i_{n-1}` of the right pivots of `v`. -/
def rightPivotIdx {n : ℕ} (v : RegularPolyVec K n) : Fin n → Fin (vecDeg v.1 + 1) :=
  (rightPivotSet (coeffMat v.1 (vecDeg v.1))).orderEmbOfFin (rightPivotSet_card_of_regular v)

theorem rightPivotIdx_def {n : ℕ} (v : RegularPolyVec K n) : rightPivotIdx v = (rightPivotSet
    (coeffMat v.1 (vecDeg v.1))).orderEmbOfFin (rightPivotSet_card_of_regular v) := by
  unfold rightPivotIdx; rfl

lemma rightPivotIdx_strictMono {n : ℕ} (v : RegularPolyVec K n) :
    StrictMono (rightPivotIdx v) := by
  unfold rightPivotIdx; exact (Finset.orderEmbOfFin _ _).strictMono

lemma rightPivotIdx_mem {n : ℕ} (v : RegularPolyVec K n) (r : Fin n) :
    IsRightPivot (coeffMat v.1 (vecDeg v.1)) (rightPivotIdx v r) := by
  unfold rightPivotIdx; exact (mem_rightPivotSet_iff _ _).mp (Finset.orderEmbOfFin_mem _ _ r)

private lemma deg_mem_rightPivotSet {n : ℕ} (v : RegularPolyVec K n) :
    ⟨vecDeg v.1, Nat.lt_succ_self (vecDeg v.1)⟩ ∈ rightPivotSet (coeffMat v.1 (vecDeg v.1)) := by
  have hn := Nat.lt_trans Nat.zero_lt_one (one_lt_of_regular v)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
    (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    (fun i ↦ (v.1 i).natDegree)
  have hne0 : (v.1 i₀).coeff (vecDeg v.1) ≠ 0 := by
    rw [show vecDeg v.1 = (v.1 i₀).natDegree by rw [vecDeg_def]; exact hi₀]
    exact leadingCoeff_ne_zero.mpr ((regular_li v).ne_zero i₀)
  rw [mem_rightPivotSet_iff, isRightPivot_iff, show Submodule.span K { f : Fin n → K |
      ∃ m : Fin (vecDeg v.1 + 1), ⟨vecDeg v.1, Nat.lt_succ_self _⟩ < m ∧
        f = fun i ↦ coeffMat v.1 (vecDeg v.1) i m } = ⊥ by
    rw [Submodule.span_eq_bot]; rintro _ ⟨m, hm, _⟩
    exact absurd hm (Nat.not_lt_of_ge (Nat.le_of_lt_succ m.2)), Submodule.mem_bot]
  exact fun hfun ↦ hne0 (by simpa [coeffMat_apply] using congrFun hfun i₀)

lemma rightPivotIdx_last {n : ℕ} (v : RegularPolyVec K n) :
    rightPivotIdx v ⟨n - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one (one_lt_of_regular v))
      Nat.one_pos⟩ = ⟨vecDeg v.1, Nat.lt_succ_self (vecDeg v.1)⟩ := by
  have hn := Nat.lt_trans Nat.zero_lt_one (one_lt_of_regular v)
  have hne : (rightPivotSet (coeffMat v.1 (vecDeg v.1))).Nonempty :=
    Finset.card_pos.mp ((rightPivotSet_card_of_regular v).symm ▸ hn)
  rw [rightPivotIdx_def, Finset.orderEmbOfFin_last (rightPivotSet_card_of_regular v) hn]
  exact le_antisymm (Fin.le_def.mpr (Nat.le_of_lt_succ ((rightPivotSet _).max' hne).2))
    (Finset.le_max' _ _ (deg_mem_rightPivotSet v))

private lemma rightPivotIdx_val_eq_of_subset {n : ℕ} {v₁ v₂ : RegularPolyVec K n}
    (hd : vecDeg v₁.1 = vecDeg v₂.1)
    (hsub : ∀ r : Fin n, IsRightPivot (coeffMat v₁.1 (vecDeg v₁.1))
      ⟨(rightPivotIdx v₂ r).1, by rw [hd]; exact (rightPivotIdx v₂ r).2⟩) :
    ∀ r : Fin n, (rightPivotIdx v₁ r).1 = (rightPivotIdx v₂ r).1 := by
  have huniq : (fun r ↦ ⟨(rightPivotIdx v₂ r).1, by rw [hd]; exact (rightPivotIdx v₂ r).2⟩) =
      rightPivotIdx v₁ := by
    unfold rightPivotIdx; exact Finset.orderEmbOfFin_unique (rightPivotSet_card_of_regular v₁)
      (fun s ↦ (mem_rightPivotSet_iff _ _).mpr (hsub s))
      (fun _ _ hab ↦ Fin.lt_def.mpr ((rightPivotIdx_strictMono v₂) hab))
  exact fun r ↦ congrArg Fin.val (congrFun huniq.symm r)

private lemma isRightPivot_mul_of {n d : ℕ} (M : Matrix (Fin n) (Fin n) K)
    {V : Matrix (Fin n) (Fin (d + 1)) K} {j : Fin (d + 1)}
    (h : ¬ IsRightPivot V j) : ¬ IsRightPivot (M * V) j := by
  rw [isRightPivot_iff, not_not] at h ⊢
  have hcol : ∀ m, M.mulVecLin (fun i ↦ V i m) = fun i ↦ (M * V) i m := fun m ↦ funext fun i ↦ by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [← hcol j]; refine Submodule.span_induction (fun _ ⟨m, hm, hf⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun a _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ a ha) h
  exact hf ▸ hcol m ▸ Submodule.subset_span ⟨m, hm, rfl⟩

private lemma isRightPivot_slMul_iff {n d : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (V : Matrix (Fin n) (Fin (d + 1)) K) (j : Fin (d + 1)) :
    IsRightPivot (L.1 * V) j ↔ IsRightPivot V j :=
  not_iff_not.mp ⟨fun h ↦ by
    simpa only [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, _root_.inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] using isRightPivot_mul_of (L⁻¹).1 h,
    isRightPivot_mul_of L.1⟩

private lemma isRightPivot_cast_iff {n d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (M : Matrix (Fin n) (Fin (d₁ + 1)) K) (j : Fin (d₁ + 1)) :
    IsRightPivot (M.submatrix id (Fin.cast (congrArg (· + 1) hd.symm)))
      ⟨j.1, Nat.lt_of_lt_of_eq j.2 (congrArg (· + 1) hd)⟩ ↔ IsRightPivot M j := by
  subst hd; rw [show M.submatrix id (Fin.cast rfl) = M from by ext _ _; rfl]

lemma rightPivotIdx_slActReg_val {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (v : RegularPolyVec K n) (r : Fin n) :
    (rightPivotIdx (slActReg L v) r).1 = (rightPivotIdx v r).1 := by
  have hd : vecDeg v.1 = vecDeg (slActReg L v).1 := by rw [slActReg_coe, vecDeg_slActVec]
  refine rightPivotIdx_val_eq_of_subset hd.symm (fun s ↦ ?_) r
  have hmat : coeffMat (slActReg L v).1 (vecDeg (slActReg L v).1) =
      (L.1 * coeffMat v.1 (vecDeg v.1)).submatrix id (Fin.cast (congrArg (· + 1) hd.symm)) := by
    ext i j; simp only [slActReg_coe, coeffMat_apply, slActVec_apply, finsetSum_coeff,
      coeff_C_mul, Matrix.submatrix_apply, id_eq, Fin.val_cast, Matrix.mul_apply]
  rw [hmat, isRightPivot_cast_iff hd, isRightPivot_slMul_iff]; exact rightPivotIdx_mem v s

/-- Rightmost full-rank `n × n` submatrix `Vbar` of `coeffMat v (vecDeg v)`. -/
def rightmostSubmatrix {n : ℕ} (v : RegularPolyVec K n) : Matrix (Fin n) (Fin n) K :=
  (coeffMat v.1 (vecDeg v.1)).submatrix id (rightPivotIdx v)

theorem rightmostSubmatrix_def {n : ℕ} (v : RegularPolyVec K n) :
    rightmostSubmatrix v = (coeffMat v.1 (vecDeg v.1)).submatrix id (rightPivotIdx v) := by
  unfold rightmostSubmatrix; rfl

@[simp] lemma rightmostSubmatrix_apply {n : ℕ} (v : RegularPolyVec K n) (i r : Fin n) :
    rightmostSubmatrix v i r = (v.1 i).coeff (rightPivotIdx v r).1 := by
  unfold rightmostSubmatrix; simp only [Matrix.submatrix_apply, id_eq, coeffMat_apply]

theorem rightmostSubmatrix_det_ne_zero {n : ℕ} (v : RegularPolyVec K n) :
    (rightmostSubmatrix v).det ≠ 0 := by
  let emb : Fin n → rightPivotSet (coeffMat v.1 (vecDeg v.1)) :=
    fun r ↦ ⟨rightPivotIdx v r, (mem_rightPivotSet_iff _ _).mpr (rightPivotIdx_mem v r)⟩
  have hli : LinearIndependent K (rightmostSubmatrix v).col := by
    convert (linearIndependent_rightPivotSet _).comp emb
      (fun _ _ h ↦ (rightPivotIdx_strictMono v).injective (congrArg Subtype.val h)) using 1
    ext r i; simp [Matrix.col_apply, rightmostSubmatrix_apply, coeffMat_apply, emb]
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hli)

lemma rightmostSubmatrix_slActReg {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (v : RegularPolyVec K n) :
    rightmostSubmatrix (slActReg L v) = L.1 * rightmostSubmatrix v := by
  ext i r; simp only [rightmostSubmatrix_apply, slActReg_coe, slActVec_apply, finsetSum_coeff,
    coeff_C_mul, rightPivotIdx_slActReg_val, Matrix.mul_apply]

end PivotStructure

section SLSection

variable {K : Type*} [Field K]

private lemma prod_diag_last {n : ℕ} (hn : 0 < n) (f : Fin n → K) (x : K)
    (hf : ∀ r : Fin n, f r = if r.1 + 1 = n then x else 1) : (∏ r : Fin n, f r) = x := by
  let rlast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [Finset.prod_eq_single rlast (fun r _ hr ↦ by have := r.2; rw [hf r, ite_eq_right_iff.mpr
      fun h ↦ absurd h fun _ ↦ hr (Fin.ext (by dsimp [rlast]; omega))])
    (fun h ↦ absurd (Finset.mem_univ rlast) h), hf rlast,
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_add_cancel hn) h]

/-- Equivariant section `ρ₁ : RegularPolyVec K n → SL_n(K)` obtained by dividing the last
column of `rightmostSubmatrix v` by its determinant (`thm-rho12` part 1). -/
def sectionSL {n : ℕ} (v : RegularPolyVec K n) : Matrix.SpecialLinearGroup (Fin n) K :=
  ⟨rightmostSubmatrix v *
      Matrix.diagonal (fun r : Fin n ↦ if r.1 + 1 = n then (rightmostSubmatrix v).det⁻¹ else 1),
    by rw [Matrix.det_mul, Matrix.det_diagonal, prod_diag_last
      (Nat.lt_trans Nat.zero_lt_one (one_lt_of_regular v)) _ _ (fun _ ↦ rfl),
      mul_inv_cancel₀ (rightmostSubmatrix_det_ne_zero v)]⟩

theorem sectionSL_def {n : ℕ} (v : RegularPolyVec K n) : (sectionSL v).1 = rightmostSubmatrix v *
    Matrix.diagonal (fun r : Fin n ↦ if r.1 + 1 = n then (rightmostSubmatrix v).det⁻¹ else 1) :=
  by unfold sectionSL; rfl

lemma sectionSL_apply {n : ℕ} (v : RegularPolyVec K n) (i r : Fin n) : (sectionSL v).1 i r =
    if r.1 + 1 = n then rightmostSubmatrix v i r / (rightmostSubmatrix v).det
    else rightmostSubmatrix v i r := by
  unfold sectionSL; simp only [Matrix.mul_diagonal, div_eq_mul_inv]; split_ifs <;> simp

lemma rightmostSubmatrix_eq_sectionSL_mul_diag {n : ℕ} (v : RegularPolyVec K n) :
    rightmostSubmatrix v = (sectionSL v).1 * Matrix.diagonal
      (fun r : Fin n ↦ if r.1 + 1 = n then (rightmostSubmatrix v).det else 1) := by
  ext i r; simp only [Matrix.mul_diagonal, sectionSL_apply]
  split_ifs <;> simp [rightmostSubmatrix_det_ne_zero v]

lemma sectionSL_isEquivSection {n : ℕ} :
    IsEquivSection (slActReg (K := K) (n := n)) sectionSL := by
  rw [isEquivSection_def]; intro L v; ext i r
  simp only [Matrix.SpecialLinearGroup.coe_mul, sectionSL_apply, rightmostSubmatrix_slActReg,
    Matrix.det_mul, L.2, one_mul, Matrix.mul_apply]
  split_ifs <;> [simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]; rfl]

lemma coeff_canonMap_sl_pivot {n : ℕ} (v : RegularPolyVec K n) (r s : Fin n) :
    ((canonMap slActReg sectionSL v).1 r).coeff (rightPivotIdx v s).1 =
      if r = s then (if r.1 + 1 = n then (rightmostSubmatrix v).det else 1) else 0 := by
  have hmul : (sectionSL v)⁻¹.1 * rightmostSubmatrix v = Matrix.diagonal
      (fun j : Fin n ↦ if j.1 + 1 = n then (rightmostSubmatrix v).det else 1) := by
    conv_lhs => rw [rightmostSubmatrix_eq_sectionSL_mul_diag v]
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, _root_.inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  simpa only [canonMap_apply, slActReg_coe, slActVec_apply, finsetSum_coeff, coeff_C_mul,
    Matrix.mul_apply, rightmostSubmatrix_apply, Matrix.diagonal_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M r s) hmul

private lemma mem_rightPivotSet_exists_idx {n : ℕ} (v : RegularPolyVec K n)
    {p : Fin (vecDeg v.1 + 1)} (hp : p ∈ rightPivotSet (coeffMat v.1 (vecDeg v.1))) :
    ∃ s : Fin n, rightPivotIdx v s = p := by
  let iso := (rightPivotSet (coeffMat v.1 (vecDeg v.1))).orderIsoOfFin
    (rightPivotSet_card_of_regular v)
  exact ⟨iso.symm ⟨p, hp⟩, by unfold rightPivotIdx Finset.orderEmbOfFin
                              exact congrArg Subtype.val (iso.apply_symm_apply ⟨p, hp⟩)⟩

lemma coeff_canonMap_sl_gt {n : ℕ} (v : RegularPolyVec K n) (r : Fin n) {m : ℕ}
    (hm : (rightPivotIdx v r).1 < m) : ((canonMap slActReg sectionSL v).1 r).coeff m = 0 := by
  by_cases hmd : m ≤ vecDeg v.1
  · let V := coeffMat v.1 (vecDeg v.1); let e := ((sectionSL v)⁻¹.1).mulVecLin
    have he_col : ∀ j : Fin (vecDeg v.1 + 1),
        e (V.col j) r = ((canonMap slActReg sectionSL v).1 r).coeff j.1 := fun j ↦ by
      simp only [e, V, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
        coeffMat_apply, canonMap_apply, slActReg_coe, slActVec_apply, finsetSum_coeff,
        coeff_C_mul]
    have hsub : Submodule.map e (Submodule.span K (V.col ''
        { p | p ∈ rightPivotSet V ∧ rightPivotIdx v r < p })) ≤
        LinearMap.ker (LinearMap.proj r) := by
      rw [LinearMap.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨p, ⟨hp, hgt⟩, rfl⟩, rfl⟩
      obtain ⟨s, rfl⟩ := mem_rightPivotSet_exists_idx v hp
      have hc := coeff_canonMap_sl_pivot v r s
      rw [ite_eq_right_iff.mpr fun hrs ↦ absurd (hrs ▸ hgt) (lt_irrefl _)] at hc
      simpa only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, he_col] using hc
    exact (he_col ⟨m, Nat.lt_succ_of_le hmd⟩).symm.trans (LinearMap.mem_ker.mp
      (hsub (Submodule.mem_map_of_mem (col_mem_span_rightPivots_gt V (Fin.lt_def.mpr hm)))))
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_le_vecDeg _ r)
      (by rw [canonMap_apply, slActReg_coe, vecDeg_slActVec]; omega))

lemma natDegree_canonMap_sl {n : ℕ} (v : RegularPolyVec K n) (r : Fin n) :
    ((canonMap slActReg sectionSL v).1 r).natDegree = (rightPivotIdx v r).1 := by
  have hne : ((canonMap slActReg sectionSL v).1 r).coeff (rightPivotIdx v r).1 ≠ 0 := by
    rw [coeff_canonMap_sl_pivot, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    split_ifs <;> [exact rightmostSubmatrix_det_ne_zero v; exact one_ne_zero]
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hne)
  by_contra hgt; push Not at hgt
  exact leadingCoeff_ne_zero.mpr (fun h0 ↦ hne (by rw [h0, coeff_zero]))
    (coeff_canonMap_sl_gt v r hgt)

end SLSection

section NonPivotIndex

variable {K : Type*} [Field K]

lemma nonPivotFinset_nonempty {n : ℕ} (v : RegularPolyVec K n) :
    (Finset.univ \ rightPivotSet (coeffMat v.1 (vecDeg v.1))).Nonempty := by
  refine Finset.card_pos.mp ?_; have := regular_deg v
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    rightPivotSet_card_of_regular v]; omega

/-- Index `k : ℕ` of the rightmost column of `coeffMat v (vecDeg v)` not included in
`rightmostSubmatrix v` (`eq-kv`). -/
def rightmostNonPivotIdx {n : ℕ} (v : RegularPolyVec K n) : ℕ :=
  ((Finset.univ \ rightPivotSet (coeffMat v.1 (vecDeg v.1))).max'
    (nonPivotFinset_nonempty v)).1

theorem rightmostNonPivotIdx_def {n : ℕ} (v : RegularPolyVec K n) : rightmostNonPivotIdx v =
    ((Finset.univ \ rightPivotSet (coeffMat v.1 (vecDeg v.1))).max'
      (nonPivotFinset_nonempty v)).1 := by unfold rightmostNonPivotIdx; rfl

lemma rightmostNonPivotIdx_not_mem {n : ℕ} (v : RegularPolyVec K n)
    (hk : rightmostNonPivotIdx v < vecDeg v.1 + 1) :
    ⟨rightmostNonPivotIdx v, hk⟩ ∉ rightPivotSet (coeffMat v.1 (vecDeg v.1)) :=
  (Finset.mem_sdiff.mp (Finset.max'_mem _ (nonPivotFinset_nonempty v))).2

private lemma rightPivotIdx_val_ne_nonPivot {n : ℕ} (v : RegularPolyVec K n) (r : Fin n) :
    (rightPivotIdx v r).1 ≠ rightmostNonPivotIdx v := fun heq ↦ by
  have hk : rightmostNonPivotIdx v < vecDeg v.1 + 1 := heq ▸ (rightPivotIdx v r).2
  refine rightmostNonPivotIdx_not_mem v hk ?_
  rw [show (⟨rightmostNonPivotIdx v, hk⟩ : Fin (vecDeg v.1 + 1)) = rightPivotIdx v r from
    Fin.ext heq.symm, mem_rightPivotSet_iff]; exact rightPivotIdx_mem v r

lemma rightmostNonPivotIdx_lt_vecDeg {n : ℕ} (v : RegularPolyVec K n) :
    rightmostNonPivotIdx v < vecDeg v.1 := by
  have hlt := ((Finset.univ \ rightPivotSet (coeffMat v.1 (vecDeg v.1))).max'
    (nonPivotFinset_nonempty v)).2
  exact lt_of_le_of_ne (Nat.le_of_lt_succ hlt) fun heq ↦ rightmostNonPivotIdx_not_mem v hlt
    ((Fin.ext heq : (⟨rightmostNonPivotIdx v, hlt⟩ : Fin (vecDeg v.1 + 1)) =
      ⟨vecDeg v.1, Nat.lt_succ_self _⟩) ▸ deg_mem_rightPivotSet v)

lemma mem_rightPivotSet_of_gt_rightmostNonPivotIdx {n : ℕ} (v : RegularPolyVec K n)
    {m : Fin (vecDeg v.1 + 1)} (hm : rightmostNonPivotIdx v < m.1) :
    m ∈ rightPivotSet (coeffMat v.1 (vecDeg v.1)) := by
  by_contra hnot
  exact absurd (Finset.le_max' _ m (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hnot⟩))
    (Fin.not_le.mpr (Fin.lt_def.mpr hm))

lemma one_le_sub_rightmostNonPivotIdx {n : ℕ} (v : RegularPolyVec K n) :
    1 ≤ vecDeg v.1 - rightmostNonPivotIdx v := by have := rightmostNonPivotIdx_lt_vecDeg v; omega

lemma sub_rightmostNonPivotIdx_le {n : ℕ} (v : RegularPolyVec K n) :
    vecDeg v.1 - rightmostNonPivotIdx v ≤ n := by
  let k := rightmostNonPivotIdx v; let d := vecDeg v.1
  let f : Fin (d - k) → Fin (d + 1) := fun j ↦ ⟨k + 1 + j.1, by omega⟩
  have hle := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ ↦
    mem_rightPivotSet_of_gt_rightmostNonPivotIdx v (by dsimp [f]; omega) :
    Finset.univ.image f ⊆ rightPivotSet (coeffMat v.1 d))
  rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext
    (by have := congrArg Fin.val h; dsimp [f] at this; omega)), Finset.card_univ,
    Fintype.card_fin, rightPivotSet_card_of_regular v] at hle

lemma pivotJumpRow_lt {n : ℕ} (v : RegularPolyVec K n) :
    n - (vecDeg v.1 - rightmostNonPivotIdx v) < n := by
  have := one_le_sub_rightmostNonPivotIdx v; have := one_lt_of_regular v; omega

private lemma strictMono_nat_le_add {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    {a b : Fin n} (hab : a ≤ b) : f a + (b.1 - a.1) ≤ f b := by
  suffices ∀ t : ℕ, ∀ b : Fin n, b.1 = a.1 + t → f a + t ≤ f b from this (b.1 - a.1) b (by omega)
  intro t; induction t with
  | zero => intro b hb; rw [show a = b from Fin.ext hb.symm]; omega
  | succ t ih =>
    intro b hb; have := ih ⟨a.1 + t, by omega⟩ rfl
    have := hf (Fin.lt_def.mpr (by dsimp; omega) : (⟨a.1 + t, by omega⟩ : Fin n) < b); omega

lemma rightPivotIdx_jump_ge {n : ℕ} (v : RegularPolyVec K n) {r : Fin n}
    (hr : n - (vecDeg v.1 - rightmostNonPivotIdx v) ≤ r.1) :
    (rightPivotIdx v r).1 =
      rightmostNonPivotIdx v + 1 + (r.1 - (n - (vecDeg v.1 - rightmostNonPivotIdx v))) := by
  let k := rightmostNonPivotIdx v; let d := vecDeg v.1
  let r₀ : Fin n := ⟨n - (d - k), pivotJumpRow_lt v⟩
  have h1 := one_le_sub_rightmostNonPivotIdx v; have h2 := sub_rightmostNonPivotIdx_le v
  have hk_ge : k + 1 ≤ (rightPivotIdx v r₀).1 := by
    by_contra hlt; have hlt_k := lt_of_le_of_ne (by omega) (rightPivotIdx_val_ne_nonPivot v r₀)
    let f₂ : Fin (d - k) → Fin (d + 1) := fun j ↦ ⟨k + 1 + j.1, by omega⟩
    have hdisj : Disjoint ((Finset.Iic r₀).image (rightPivotIdx v)) (Finset.univ.image f₂) :=
      Finset.disjoint_left.mpr fun _ hm₁ hm₂ ↦ by
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hm₁
        obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp hm₂
        have := Fin.le_def.mp ((rightPivotIdx_strictMono v).monotone (Finset.mem_Iic.mp hj₁))
        have := congrArg Fin.val h; dsimp [f₂] at *; omega
    have hcard := Finset.card_le_card (Finset.union_subset
      (Finset.image_subset_iff.mpr fun j _ ↦
        (mem_rightPivotSet_iff _ _).mpr (rightPivotIdx_mem v j))
      (Finset.image_subset_iff.mpr fun j _ ↦
        mem_rightPivotSet_of_gt_rightmostNonPivotIdx v (by dsimp [f₂]; omega)) :
      (Finset.Iic r₀).image (rightPivotIdx v) ∪ Finset.univ.image f₂ ⊆
        rightPivotSet (coeffMat v.1 d))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
        (rightPivotIdx_strictMono v).injective, Fin.card_Iic, Finset.card_image_of_injective _
        (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [f₂] at this; omega)),
      Finset.card_univ, Fintype.card_fin, rightPivotSet_card_of_regular v] at hcard
    dsimp [r₀] at hcard; omega
  have hmono : StrictMono (fun x : Fin n ↦ (rightPivotIdx v x).1) :=
    fun _ _ hab ↦ Fin.lt_def.mpr ((rightPivotIdx_strictMono v) hab)
  have hlo := strictMono_nat_le_add hmono (Fin.le_def.mpr hr : r₀ ≤ r)
  have hhi := strictMono_nat_le_add hmono (Fin.le_def.mpr (Nat.le_pred_of_lt r.2) :
    r ≤ ⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) r.2) Nat.one_pos⟩)
  rw [congrArg Fin.val (rightPivotIdx_last v)] at hhi; dsimp [r₀] at hk_ge hlo hhi; omega

lemma rightPivotIdx_jump {n : ℕ} (v : RegularPolyVec K n) :
    (rightPivotIdx v ⟨n - (vecDeg v.1 - rightmostNonPivotIdx v), pivotJumpRow_lt v⟩).1 =
      rightmostNonPivotIdx v + 1 := by
  simpa using rightPivotIdx_jump_ge v (r := ⟨_, pivotJumpRow_lt v⟩) le_rfl

lemma rightPivotIdx_lt_of_lt_jump {n : ℕ} (v : RegularPolyVec K n) {r : Fin n}
    (hr : r.1 < n - (vecDeg v.1 - rightmostNonPivotIdx v)) :
    (rightPivotIdx v r).1 < rightmostNonPivotIdx v := by
  have hlt := (rightPivotIdx_strictMono v) (Fin.lt_def.mpr hr : r < ⟨_, pivotJumpRow_lt v⟩)
  change (rightPivotIdx v r).1 < _ at hlt; rw [rightPivotIdx_jump v] at hlt
  have := rightPivotIdx_val_ne_nonPivot v r; omega

lemma rightmostNonPivotIdx_eq_of_pivots_eq {n : ℕ} {v₁ v₂ : RegularPolyVec K n}
    (hd : vecDeg v₁.1 = vecDeg v₂.1)
    (hpiv : ∀ r : Fin n, (rightPivotIdx v₁ r).1 = (rightPivotIdx v₂ r).1) :
    rightmostNonPivotIdx v₁ = rightmostNonPivotIdx v₂ := by
  have aux : ∀ a b : RegularPolyVec K n, vecDeg a.1 = vecDeg b.1 →
      (∀ r : Fin n, (rightPivotIdx a r).1 = (rightPivotIdx b r).1) →
      rightmostNonPivotIdx a ≤ rightmostNonPivotIdx b := fun a b hab hpa ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨s, hs⟩ := mem_rightPivotSet_exists_idx b (mem_rightPivotSet_of_gt_rightmostNonPivotIdx
      b (m := ⟨rightmostNonPivotIdx a, hab ▸ Nat.lt_trans (rightmostNonPivotIdx_lt_vecDeg a)
        (Nat.lt_succ_self _)⟩) hgt)
    exact rightPivotIdx_val_ne_nonPivot a s (by rw [hpa s, hs])
  exact le_antisymm (aux v₁ v₂ hd hpiv) (aux v₂ v₁ hd.symm fun r ↦ (hpiv r).symm)

end NonPivotIndex

section ShiftAndProdSection

variable {K : Type*} [Field K]

private lemma shiftPoly_coeff_succ (a : K) {p : K[X]} {k : ℕ} (hdeg : p.natDegree = k + 1) :
    (shiftPoly a p).coeff (k + 1) = p.coeff (k + 1) := by
  have ht : (taylor a p).natDegree = k + 1 := by rw [natDegree_taylor, hdeg]
  rw [shiftPoly_apply, ← taylor_apply]
  conv_lhs => rw [← ht, ← leadingCoeff, leadingCoeff_taylor, leadingCoeff, hdeg]

private lemma shiftPoly_coeff_pred (a : K) {p : K[X]} {k : ℕ} (hdeg : p.natDegree ≤ k + 1) :
    (shiftPoly a p).coeff k = p.coeff k + ((k + 1 : ℕ) : K) * a * p.coeff (k + 1) := by
  have hshift : shiftPoly a p = ∑ m ∈ Finset.range (k + 2), C (p.coeff m) * (X + C a) ^ m := by
    conv_lhs => rw [as_sum_range' p (k + 2) (Nat.lt_succ_of_le hdeg), shiftPoly_apply]
    simp only [← C_mul_X_pow_eq_monomial, sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  rw [hshift, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero fun m hm ↦ by rw [coeff_C_mul, coeff_X_add_C_pow,
      Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm)]; simp, zero_add]
  simp only [coeff_C_mul, coeff_X_add_C_pow, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, show k.succ - k = 1 from by omega, pow_one,
    ← Nat.choose_symm (Nat.le_succ k), Nat.choose_one_right]
  push_cast; ring

private lemma shift_canon_coeff_pivot {n : ℕ} (v : RegularPolyVec K n) (s : Multiplicative K)
    (r : Fin n) :
    ((shiftActReg s (canonMap slActReg sectionSL v)).1 r).coeff (rightPivotIdx v r).1 =
      if r.1 + 1 = n then (rightmostSubmatrix v).det else 1 := by
  have ht : (taylor (Multiplicative.toAdd s) ((canonMap slActReg sectionSL v).1 r)).natDegree =
      (rightPivotIdx v r).1 := by rw [natDegree_taylor, natDegree_canonMap_sl]
  rw [shiftActReg_coe, shiftActVec_apply, shiftPoly_apply, ← taylor_apply, ← ht, ← leadingCoeff,
    leadingCoeff_taylor, leadingCoeff, natDegree_canonMap_sl, coeff_canonMap_sl_pivot,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma shift_canon_pivots_eq {n : ℕ} (v : RegularPolyVec K n) (s : Multiplicative K) :
    let w := shiftActReg s (canonMap slActReg sectionSL v)
    ∀ r : Fin n, (rightPivotIdx w r).1 = (rightPivotIdx v r).1 := by
  intro w r
  have hd : vecDeg w.1 = vecDeg v.1 := by
    simp only [w, shiftActReg_coe, vecDeg_shiftActVec, canonMap_apply, slActReg_coe,
      vecDeg_slActVec]
  refine rightPivotIdx_val_eq_of_subset hd (fun j ↦ ?_) r; rw [isRightPivot_iff]
  have hdeg_j : (w.1 j).natDegree = (rightPivotIdx v j).1 := by
    simp only [w, shiftActReg_coe, shiftActVec_apply, natDegree_shiftPoly, natDegree_canonMap_sl]
  intro hmem; have h0 := (Submodule.span_le (p := LinearMap.ker (LinearMap.proj j))).mpr
    (by rintro _ ⟨m, hm, rfl⟩; exact coeff_eq_zero_of_natDegree_lt (hdeg_j ▸ Fin.lt_def.mp hm))
    hmem
  rw [LinearMap.mem_ker, LinearMap.proj_apply, coeffMat_apply, shift_canon_coeff_pivot] at h0
  split_ifs at h0 <;> [exact rightmostSubmatrix_det_ne_zero v h0; exact one_ne_zero h0]

private lemma shift_canon_rightmostSubmatrix_det {n : ℕ} (v : RegularPolyVec K n)
    (s : Multiplicative K) :
    let w := shiftActReg s (canonMap slActReg sectionSL v)
    (rightmostSubmatrix w).IsLowerTriangular ∧
      (∀ r : Fin n, rightmostSubmatrix w r r =
        if r.1 + 1 = n then (rightmostSubmatrix v).det else 1) ∧
      (rightmostSubmatrix w).det = (rightmostSubmatrix v).det := by
  intro w; have hpiv := shift_canon_pivots_eq v s
  have htri : (rightmostSubmatrix w).IsLowerTriangular := fun j r hjr ↦ by
    rw [rightmostSubmatrix_apply, hpiv r]; exact coeff_eq_zero_of_natDegree_lt (by
      simp only [w, shiftActReg_coe, shiftActVec_apply, natDegree_shiftPoly,
        natDegree_canonMap_sl]; exact (rightPivotIdx_strictMono v) hjr)
  have hdiag : ∀ r : Fin n, rightmostSubmatrix w r r =
      if r.1 + 1 = n then (rightmostSubmatrix v).det else 1 := fun r ↦
    (rightmostSubmatrix_apply w r r).trans (by rw [hpiv r]; exact shift_canon_coeff_pivot v s r)
  exact ⟨htri, hdiag, (Matrix.det_of_isLowerTriangular _ htri).trans
    (prod_diag_last (Nat.lt_trans Nat.zero_lt_one (one_lt_of_regular v)) _ _ hdiag)⟩

private lemma shift_canon_sectionSL_inv_lowerTri {n : ℕ} (v : RegularPolyVec K n)
    (s : Multiplicative K) :
    let w := shiftActReg s (canonMap slActReg sectionSL v)
    (sectionSL w)⁻¹.1.IsLowerTriangular ∧ (∀ r : Fin n, (sectionSL w)⁻¹.1 r r = 1) := by
  intro w; obtain ⟨htri_V, hw_diag, hdet_w⟩ := shift_canon_rightmostSubmatrix_det v s
  have htri : (sectionSL w).1.IsLowerTriangular := fun j r hjr ↦ by
    simp only [sectionSL_apply]; split_ifs <;> [rw [htri_V hjr, zero_div]; exact htri_V hjr]
  have hdiag : ∀ r : Fin n, (sectionSL w).1 r r = 1 := fun r ↦ by
    rw [sectionSL_apply, hw_diag r, hdet_w]
    split_ifs <;> simp [rightmostSubmatrix_det_ne_zero v]
  let M := (sectionSL w).1; let N := (sectionSL w)⁻¹.1
  have hNM : N * M = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, _root_.inv_mul_cancel]; rfl
  let : Invertible M := invertibleOfLeftInverse M N hNM
  have hN_tri : N.IsLowerTriangular :=
    (Matrix.inv_eq_left_inv hNM).symm ▸ Matrix.blockTriangular_inv_of_blockTriangular htri
  refine ⟨hN_tri, fun r ↦ ?_⟩
  have h1 := congrArg (fun A : Matrix (Fin n) (Fin n) K ↦ A r r) hNM
  rwa [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single r (fun j _ hjr ↦
    (lt_or_gt_of_ne hjr).elim (fun h ↦ by rw [show M j r = 0 from htri h, mul_zero])
      (fun h ↦ by rw [show N r j = 0 from hN_tri h, zero_mul]))
    (fun h ↦ absurd (Finset.mem_univ r) h), show M r r = 1 from hdiag r, mul_one] at h1

private lemma shift_canon_row_coeff_ge {n : ℕ} (v : RegularPolyVec K n) (s : Multiplicative K)
    {m : ℕ} (hm : rightmostNonPivotIdx v ≤ m) :
    let w := shiftActReg s (canonMap slActReg sectionSL v)
    let r₀ : Fin n := ⟨n - (vecDeg v.1 - rightmostNonPivotIdx v), pivotJumpRow_lt v⟩
    ((canonMap slActReg sectionSL w).1 r₀).coeff m = (w.1 r₀).coeff m := by
  intro w r₀; obtain ⟨hN_tri, hN_diag⟩ := shift_canon_sectionSL_inv_lowerTri v s
  rw [canonMap_apply, slActReg_coe, slActVec_apply, finsetSum_coeff]; simp only [coeff_C_mul]
  refine (Finset.sum_eq_single r₀ (fun j _ hj ↦ (lt_or_gt_of_ne hj).elim (fun hlt ↦ by
    have := rightPivotIdx_lt_of_lt_jump v (Fin.lt_def.mp hlt)
    rw [coeff_eq_zero_of_natDegree_lt (by simp only [w, shiftActReg_coe, shiftActVec_apply,
      natDegree_shiftPoly, natDegree_canonMap_sl]; omega), mul_zero])
    (fun hgt ↦ by rw [hN_tri hgt, zero_mul])) (fun h ↦ absurd (Finset.mem_univ r₀) h)).trans
    (by rw [hN_diag r₀, one_mul])

private lemma shift_canon_jump_coeffs {n : ℕ} (v : RegularPolyVec K n) (s : Multiplicative K) :
    let k := rightmostNonPivotIdx v
    let r₀ : Fin n := ⟨n - (vecDeg v.1 - k), pivotJumpRow_lt v⟩
    let v1 := canonMap slActReg sectionSL v
    let w := shiftActReg s v1
    ((canonMap slActReg sectionSL w).1 r₀).coeff k =
      (v1.1 r₀).coeff k + ((k + 1 : ℕ) : K) * Multiplicative.toAdd s * (v1.1 r₀).coeff (k + 1) ∧
    ((canonMap slActReg sectionSL w).1 r₀).coeff (k + 1) = (v1.1 r₀).coeff (k + 1) ∧
    (v1.1 r₀).coeff (k + 1) ≠ 0 := by
  intro k r₀ v1 w
  have hdeg_v1 : (v1.1 r₀).natDegree = k + 1 :=
    (natDegree_canonMap_sl v r₀).trans (rightPivotIdx_jump v)
  refine ⟨?_, ?_, ?_⟩
  · rw [shift_canon_row_coeff_ge v s le_rfl, shiftActReg_coe, shiftActVec_apply]
    exact shiftPoly_coeff_pred (Multiplicative.toAdd s) hdeg_v1.le
  · rw [shift_canon_row_coeff_ge v s (Nat.le_add_right k 1), shiftActReg_coe, shiftActVec_apply]
    exact shiftPoly_coeff_succ (Multiplicative.toAdd s) hdeg_v1
  · rw [← rightPivotIdx_jump v, coeff_canonMap_sl_pivot, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    split_ifs <;> [exact rightmostSubmatrix_det_ne_zero v; exact one_ne_zero]

/-- Shift component `ρ₂(v)` (`eq-rho2`), defined uniformly for `k < d - 1` and `k = d - 1`. -/
def sectionShiftVal {n : ℕ} (v : RegularPolyVec K n) : K :=
  let k := rightmostNonPivotIdx v; let r₀ : Fin n := ⟨n - (vecDeg v.1 - k), pivotJumpRow_lt v⟩
  let vbar := (canonMap slActReg sectionSL v).1
  (vbar r₀).coeff k / (((k + 1 : ℕ) : K) * (vbar r₀).coeff (k + 1))

theorem sectionShiftVal_def {n : ℕ} (v : RegularPolyVec K n) : sectionShiftVal v =
    ((canonMap slActReg sectionSL v).1 ⟨n - (vecDeg v.1 - rightmostNonPivotIdx v),
        pivotJumpRow_lt v⟩).coeff (rightmostNonPivotIdx v) /
      (((rightmostNonPivotIdx v + 1 : ℕ) : K) * ((canonMap slActReg sectionSL v).1
        ⟨n - (vecDeg v.1 - rightmostNonPivotIdx v), pivotJumpRow_lt v⟩).coeff
        (rightmostNonPivotIdx v + 1)) := by unfold sectionShiftVal; rfl

/-- Parameter-shift equivariant section `ρ₂ : RegularPolyVec K n → Multiplicative K`. -/
def sectionShift {n : ℕ} (v : RegularPolyVec K n) : Multiplicative K :=
  Multiplicative.ofAdd (sectionShiftVal v)

theorem sectionShift_def {n : ℕ} (v : RegularPolyVec K n) :
    sectionShift v = Multiplicative.ofAdd (sectionShiftVal v) := by unfold sectionShift; rfl

@[simp] lemma toAdd_sectionShift {n : ℕ} (v : RegularPolyVec K n) :
    Multiplicative.toAdd (sectionShift v) = sectionShiftVal v := by unfold sectionShift; rfl

/-- `SL_n(K)`-invariance of `sectionShiftVal` (`inv-rho2`). -/
lemma sectionShiftVal_slActReg {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (v : RegularPolyVec K n) : sectionShiftVal (slActReg L v) = sectionShiftVal v := by
  have hd : vecDeg (slActReg L v).1 = vecDeg v.1 := by rw [slActReg_coe, vecDeg_slActVec]
  have hk := rightmostNonPivotIdx_eq_of_pivots_eq hd (rightPivotIdx_slActReg_val L v)
  have hpi := (isInvariant_def _ _).mp
    (canonMap_invariant isGroupAction_slActReg sectionSL_isEquivSection) L v
  have hr₀ : (⟨n - (vecDeg (slActReg L v).1 - rightmostNonPivotIdx (slActReg L v)),
      pivotJumpRow_lt (slActReg L v)⟩ : Fin n) = ⟨n - (vecDeg v.1 - rightmostNonPivotIdx v),
        pivotJumpRow_lt v⟩ := Fin.ext (by dsimp only; rw [hd, hk])
  rw [sectionShiftVal_def, sectionShiftVal_def, hpi, hr₀, hk]

lemma sectionShift_isInvariant_slActReg {n : ℕ} :
    IsInvariant (slActReg (K := K) (n := n)) sectionShift :=
  (isInvariant_def _ _).mpr fun _ _ ↦
    Multiplicative.toAdd.injective (by simp only [toAdd_sectionShift, sectionShiftVal_slActReg])

/-- Parameter-shift equivariance of `sectionShiftVal` (`eqv-rho2`). -/
lemma sectionShiftVal_shiftActReg {n : ℕ} [CharZero K] (s : Multiplicative K)
    (v : RegularPolyVec K n) :
    sectionShiftVal (shiftActReg s v) = Multiplicative.toAdd s + sectionShiftVal v := by
  let w := shiftActReg s (canonMap slActReg sectionSL v)
  have hshift_eq : sectionShiftVal (shiftActReg s v) = sectionShiftVal w := by
    rw [show w = slActReg (sectionSL v)⁻¹ (shiftActReg s v) from by
      dsimp only [w]; rw [canonMap_apply, slActReg_shiftActReg_comm], sectionShiftVal_slActReg]
  have hd : vecDeg w.1 = vecDeg v.1 := by simp only [w, shiftActReg_coe, vecDeg_shiftActVec,
    canonMap_apply, slActReg_coe, vecDeg_slActVec]
  have hk := rightmostNonPivotIdx_eq_of_pivots_eq hd (shift_canon_pivots_eq v s)
  let k := rightmostNonPivotIdx v
  have hr₀ : (⟨n - (vecDeg w.1 - rightmostNonPivotIdx w), pivotJumpRow_lt w⟩ : Fin n) =
      ⟨n - (vecDeg v.1 - k), pivotJumpRow_lt v⟩ := Fin.ext (by dsimp only; rw [hd, hk])
  obtain ⟨hw_k, hw_k1, hc_ne0⟩ := shift_canon_jump_coeffs v s
  rw [hshift_eq, sectionShiftVal_def w, sectionShiftVal_def v, hr₀, hk, hw_k, hw_k1]
  have hk_ne0 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr k.succ_ne_zero; field_simp; ring

lemma sectionShift_isEquivSection {n : ℕ} [CharZero K] :
    IsEquivSection (shiftActReg (K := K) (n := n)) sectionShift :=
  (isEquivSection_def _ _).mpr fun _ _ ↦ Multiplicative.toAdd.injective
    (by simp only [toAdd_sectionShift, toAdd_mul, sectionShiftVal_shiftActReg])

/-- Combined `SL_n(K) × K`-equivariant section `ρ(v) = (ρ₁(π₂(v)), ρ₂(v))` (`eq-product-rho`). -/
def sectionProd {n : ℕ} (v : RegularPolyVec K n) :
    Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K :=
  (sectionSL (canonMap shiftActReg sectionShift v), sectionShift v)

theorem sectionProd_def {n : ℕ} (v : RegularPolyVec K n) :
    sectionProd v = (sectionSL (canonMap shiftActReg sectionShift v), sectionShift v) := by
  unfold sectionProd; rfl

lemma sectionProd_isEquivSection {n : ℕ} [CharZero K] :
    IsEquivSection (lsActReg (K := K) (n := n)) sectionProd := by
  rw [lsActReg_eq_prodAction]; unfold sectionProd
  exact inductive_isEquivSection isGroupAction_slActReg isGroupAction_shiftActReg
    slActReg_shiftActReg_comm sectionSL_isEquivSection sectionShift_isEquivSection
    sectionShift_isInvariant_slActReg

/-- Canonical staircase form of `π(v) = ρ(v)⁻¹ · v` (`canonical`). -/
lemma canonMap_sectionProd_staircase {n : ℕ} [CharZero K] (v : RegularPolyVec K n) :
    (∀ r j : Fin n,
      ((canonMap lsActReg sectionProd v).1 r).coeff (rightPivotIdx v j).1 =
        if r = j then (if r.1 + 1 = n then (rightmostSubmatrix v).det else 1) else 0) ∧
    (∀ r : Fin n, ∀ m : ℕ, (rightPivotIdx v r).1 < m →
      ((canonMap lsActReg sectionProd v).1 r).coeff m = 0) ∧
    ((canonMap lsActReg sectionProd v).1
      ⟨n - (vecDeg v.1 - rightmostNonPivotIdx v), pivotJumpRow_lt v⟩).coeff
        (rightmostNonPivotIdx v) = 0 := by
  let s := (sectionShift v)⁻¹; let L₁ := sectionSL v
  let w := shiftActReg s (canonMap slActReg sectionSL v)
  have hv2 : canonMap shiftActReg sectionShift v = slActReg L₁ w := by
    rw [canonMap_apply, slActReg_shiftActReg_comm]; refine congrArg (shiftActReg s) ?_
    rw [canonMap_apply, isGroupAction_slActReg.mul_inv_cancel]
  have hpi : canonMap lsActReg sectionProd v = canonMap slActReg sectionSL w := by
    rw [lsActReg_eq_prodAction]; unfold sectionProd; rw [inductive_canonMap_eq, hv2]
    exact (isInvariant_def _ _).mp
      (canonMap_invariant isGroupAction_slActReg sectionSL_isEquivSection) L₁ w
  have hpiv := shift_canon_pivots_eq v s
  obtain ⟨_, _, hdet_w⟩ := shift_canon_rightmostSubmatrix_det v s
  rw [hpi]; refine ⟨fun r j ↦ ?_, fun r m hm ↦ ?_, ?_⟩
  · rw [← hpiv j, coeff_canonMap_sl_pivot w r j, hdet_w]
  · exact coeff_canonMap_sl_gt w r (hpiv r ▸ hm)
  · let k := rightmostNonPivotIdx v; let r₀ : Fin n := ⟨n - (vecDeg v.1 - k), pivotJumpRow_lt v⟩
    obtain ⟨hw_k, _, hc_ne0⟩ := shift_canon_jump_coeffs v s
    rw [hw_k, show Multiplicative.toAdd s = -sectionShiftVal v by
      simp [s, toAdd_inv, toAdd_sectionShift], sectionShiftVal_def]
    have hk_ne0 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr k.succ_ne_zero; field_simp; ring

/-- Equivariant sections theorem (`thm-rho12`): `ρ₁` is an `SL_n(K)`-equivariant section,
`ρ₂` is `K`-equivariant and `SL_n(K)`-invariant, and `ρ = (ρ₁ ∘ π₂, ρ₂)` is an
`SL_n(K) × K`-equivariant section yielding an invariant staircase canonical form (`canonical`). -/
theorem thm_rho12 {n : ℕ} [CharZero K] :
    IsEquivSection slActReg (sectionSL (K := K) (n := n)) ∧
    (IsEquivSection shiftActReg (sectionShift (K := K) (n := n)) ∧
      IsInvariant slActReg (sectionShift (K := K) (n := n))) ∧
    (IsEquivSection lsActReg (sectionProd (K := K) (n := n)) ∧
      IsInvariant lsActReg (canonMap lsActReg (sectionProd (K := K) (n := n))) ∧
      ∀ v : RegularPolyVec K n,
        (∀ r j : Fin n,
          ((canonMap lsActReg sectionProd v).1 r).coeff (rightPivotIdx v j).1 =
            if r = j then (if r.1 + 1 = n then (rightmostSubmatrix v).det else 1) else 0) ∧
        (∀ r : Fin n, ∀ m : ℕ, (rightPivotIdx v r).1 < m →
          ((canonMap lsActReg sectionProd v).1 r).coeff m = 0) ∧
        ((canonMap lsActReg sectionProd v).1
          ⟨n - (vecDeg v.1 - rightmostNonPivotIdx v), pivotJumpRow_lt v⟩).coeff
            (rightmostNonPivotIdx v) = 0) :=
  ⟨sectionSL_isEquivSection, ⟨sectionShift_isEquivSection, sectionShift_isInvariant_slActReg⟩,
    ⟨sectionProd_isEquivSection,
      canonMap_invariant isGroupAction_lsActReg sectionProd_isEquivSection,
      canonMap_sectionProd_staircase⟩⟩

/-- Equivariant matrix-completion corollary (`cor-eq-mc`, `eq-mcG1G2`): applying equivariantization
with the explicit section `sectionProd` turns any matrix-completion map into an
`SL_n(K) × K`-equivariant matrix-completion map. -/
theorem cor_eq_mc {n : ℕ} [NeZero n] [CharZero K]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X])
    (hM : IsMatrixCompletionMap M) :
    IsEquivariantMatrixCompletionMap (equivariantize lsActReg lsActMat sectionProd M) :=
  (thm_eq_mc M hM sectionProd sectionProd_isEquivSection).1

end ShiftAndProdSection

end

end Papers.arxiv_2402_06610
