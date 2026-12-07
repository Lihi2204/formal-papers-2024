module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, "Remarks on some Limit
   Geometric Properties related to an Idempotent and Non-Associative Algebraic Structure",
   arXiv:2401.07317, https://arxiv.org/abs/2401.07317v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07317.LimitOps
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import PaperLib.Topology.Hyperspace.CompactLimits

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Limit Scalar Products, Smile Forms, Determinants, and Idempotent Symmetric Convexity

Formalizes Sections 1.2–1.3 (`lines 300–700`, plus Eq. `lines 1188–1189`) of
`main.tex` (`arXiv:2401.07317v2`) strictly inside
`namespace Papers.arxiv_2401_07317` under standard Lean axioms.

## Source correspondence

- `lines 310–342`: `phiInner`, `boxInner`, `sublevelSet`, `strictSublevelSet`, `superlevelSet`.
- `lines 347–414` (Eq. `\eqref{manysmiles}`): `smileMinus`, `smileMinusFinset`, `smileMinusForm`,
  `smilePlus`, `smilePlusFinset`, `smilePlusForm`, semicontinuity and LSC/USC regularizations.
- `lines 421–464`: `matPhi`, `matPhiInv`, `matPhiMulVec`, `IsPhiLinear`, `phiDet`, `boxDet`.
- `lines 465–521`, `611–614`, `1188–1189`: `phiConvexHull`, `bConvexHull`, `IsBConvex`,
  `orthantComboSet`, `IsIdempotentSymmConvex`, `boxSegment`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_07317

/-! ### Scalar products in limit and sublevel helpers -/

section InnerProducts
/-- The `φ_p`-transported scalar product `⟨x, y⟩_p = φ_p⁻¹(⟨φ_p(x), φ_p(y)⟩)` defined via
the canonical `EuclideanSpace ℝ (Fin n)` inner product. -/
noncomputable def phiInner (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  realOddRoot p (inner ℝ (WithLp.toLp 2 (vecPhi p n x)) (WithLp.toLp 2 (vecPhi p n y)))
theorem phiInner_def (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : phiInner p x y = realOddRoot p
    (inner ℝ (WithLp.toLp 2 (vecPhi p n x)) (WithLp.toLp 2 (vecPhi p n y))) := rfl
/-- Explicit finite-sum formula `⟨x, y⟩_p = φ_p⁻¹(∑ i, (x i * y i)^(2p+1))`. -/
theorem phiInner_eq_phiFinsetSum (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiInner p x y = phiFinsetSum p Finset.univ (fun i ↦ x i * y i) := by
  rw [phiInner_def, PiLp.inner_apply, phiFinsetSum_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change inner ℝ (vecPhi p n x i) (vecPhi p n y i) = realOddPow p (x i * y i)
  simp only [vecPhi_apply, RCLike.inner_apply, conj_trivial]; rw [mul_comm, realOddPow_mul]
/-- Symmetry of the `φ_p`-scalar product. -/
theorem phiInner_comm (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : phiInner p x y = phiInner p y x := by
  rw [phiInner_def, real_inner_comm, phiInner_def]
/-- Additivity in the left argument with respect to `vecPhiAdd p`. -/
theorem phiInner_vecPhiAdd_left (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) :
    phiInner p (vecPhiAdd p x y) z = phiAdd p (phiInner p x z) (phiInner p y z) := by
  rw [phiInner_eq_phiFinsetSum, phiAdd_def, phiInner_eq_phiFinsetSum, phiInner_eq_phiFinsetSum,
    realOddPow_phiFinsetSum, realOddPow_phiFinsetSum, phiFinsetSum_def, ← Finset.sum_add_distrib]
  exact congrArg (realOddRoot p) (Finset.sum_congr rfl fun i _ ↦ by
    rw [vecPhiAdd_apply, realOddPow_mul, realOddPow_phiAdd, add_mul, realOddPow_mul,
      realOddPow_mul])
/-- Additivity in the right argument with respect to `vecPhiAdd p`. -/
theorem phiInner_vecPhiAdd_right (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) :
    phiInner p x (vecPhiAdd p y z) = phiAdd p (phiInner p x y) (phiInner p x z) := by
  rw [phiInner_comm, phiInner_vecPhiAdd_left, phiInner_comm p y x, phiInner_comm p z x]
/-- Scalar homogeneity in the left argument of `phiInner`. -/
theorem phiInner_smul_left (p : ℕ) {n : ℕ} (α : ℝ) (x y : Fin n → ℝ) :
    phiInner p (α • x) y = α * phiInner p x y := by
  rw [phiInner_eq_phiFinsetSum, phiInner_eq_phiFinsetSum, mul_phiFinsetSum]
  exact phiFinsetSum_congr p fun i _ ↦ by simp [mul_assoc]
/-- Scalar homogeneity in the right argument of `phiInner`. -/
theorem phiInner_smul_right (p : ℕ) {n : ℕ} (α : ℝ) (x y : Fin n → ℝ) :
    phiInner p x (α • y) = α * phiInner p x y := by
  rw [phiInner_comm, phiInner_smul_left, phiInner_comm]
/-- The limit scalar product `⟨x, y⟩_∞ = ⨆⊞_{i ∈ Fin n} (x i * y i)`. -/
noncomputable def boxInner {n : ℕ} (x y : Fin n → ℝ) : ℝ := fsum Finset.univ (fun i ↦ x i * y i)
theorem boxInner_def {n : ℕ} (x y : Fin n → ℝ) :
    boxInner x y = fsum Finset.univ (fun i ↦ x i * y i) := rfl
/-- Convergence `⟨x, y⟩_p → ⟨x, y⟩_∞` as `p → ∞`. -/
theorem tendsto_phiInner_boxInner {n : ℕ} (x y : Fin n → ℝ) :
    Tendsto (fun p ↦ phiInner p x y) atTop (𝓝 (boxInner x y)) := by
  simpa only [phiInner_eq_phiFinsetSum, boxInner_def] using
    tendsto_phiFinsetSum_fsum Finset.univ (fun i ↦ x i * y i)
/-- Symmetry of `boxInner`. -/
theorem boxInner_comm {n : ℕ} (x y : Fin n → ℝ) : boxInner x y = boxInner y x := by
  simpa only [boxInner_def] using fsum_congr fun i _ ↦ mul_comm (x i) (y i)
/-- Identity `⟨x, x⟩_∞ = ‖x‖ ^ 2` for the Chebyshev norm `‖x‖` on `Fin n → ℝ`. -/
theorem boxInner_self_eq_norm_sq {n : ℕ} (x : Fin n → ℝ) : boxInner x x = ‖x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [boxInner_def, norm_eq_zero.mpr (Subsingleton.elim x 0)]; simp
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [boxInner_def, fsum_of_nonneg hne fun i _ ↦ mul_self_nonneg (x i)]
    refine le_antisymm (Finset.sup'_le hne _ fun i _ ↦ by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2) ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ |x i|
    have hnorm : ‖x‖ = |x i₀| := le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      fun j ↦ by simpa only [Real.norm_eq_abs, ← hi₀] using
        Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ j)) (norm_le_pi_norm x i₀)
    rw [hnorm, sq_abs, sq]; exact Finset.le_sup' (fun i ↦ x i * x i) (Finset.mem_univ i₀)
/-- Nonnegativity of `⟨x, x⟩_∞`. -/
theorem boxInner_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ boxInner x x := by
  rw [boxInner_self_eq_norm_sq]; positivity
/-- Property `(i)`: `√⟨x, x⟩_∞ = ‖x‖`. -/
theorem sqrt_boxInner_self {n : ℕ} (x : Fin n → ℝ) : Real.sqrt (boxInner x x) = ‖x‖ := by
  rw [boxInner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
/-- Property `(ii)`: Cauchy–Schwarz-type bound `|⟨x, y⟩_∞| ≤ ‖x‖ * ‖y‖`. -/
theorem abs_boxInner_le {n : ℕ} (x y : Fin n → ℝ) : |boxInner x y| ≤ ‖x‖ * ‖y‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [boxInner_def, norm_eq_zero.mpr (Subsingleton.elim x 0)]; simp
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact (abs_fsum_le Finset.univ _).trans <| (fsum_of_nonneg hne fun _ _ ↦ abs_nonneg _).trans_le
      <| Finset.sup'_le hne _ fun i _ ↦ (abs_mul _ _).trans_le
        (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _))
/-- Property `(iii)`: homogeneity `α * ⟨x, y⟩_∞ = ⟨α • x, y⟩_∞`. -/
theorem smul_boxInner {n : ℕ} (α : ℝ) (x y : Fin n → ℝ) :
    α * boxInner x y = boxInner (α • x) y := by
  rw [boxInner_def, mul_fsum, boxInner_def]; exact fsum_congr fun i _ ↦ by simp [mul_assoc]
theorem boxInner_smul_left {n : ℕ} (α : ℝ) (x y : Fin n → ℝ) :
    boxInner (α • x) y = α * boxInner x y := (smul_boxInner α x y).symm
theorem boxInner_smul_right {n : ℕ} (α : ℝ) (x y : Fin n → ℝ) :
    boxInner x (α • y) = α * boxInner x y := by
  rw [boxInner_comm, boxInner_smul_left, boxInner_comm]
/-- Sublevel set `[f ≤ c] = f ⁻¹' (-∞, c]`. -/
def sublevelSet {α : Type*} (f : α → ℝ) (c : ℝ) : Set α := f ⁻¹' Iic c
theorem sublevelSet_def {α : Type*} (f : α → ℝ) (c : ℝ) : sublevelSet f c = f ⁻¹' Iic c := rfl
@[simp, grind =] theorem mem_sublevelSet {α : Type*} {f : α → ℝ} {c : ℝ} {x : α} :
    x ∈ sublevelSet f c ↔ f x ≤ c := Iff.rfl
/-- Strict sublevel set `[f < c] = f ⁻¹' (-∞, c)`. -/
def strictSublevelSet {α : Type*} (f : α → ℝ) (c : ℝ) : Set α := f ⁻¹' Iio c
theorem strictSublevelSet_def {α : Type*} (f : α → ℝ) (c : ℝ) :
    strictSublevelSet f c = f ⁻¹' Iio c := rfl
@[simp, grind =] theorem mem_strictSublevelSet {α : Type*} {f : α → ℝ} {c : ℝ} {x : α} :
    x ∈ strictSublevelSet f c ↔ f x < c := Iff.rfl
/-- Superlevel set `[f ≥ c] = f ⁻¹' [c, ∞)`. -/
def superlevelSet {α : Type*} (f : α → ℝ) (c : ℝ) : Set α := f ⁻¹' Ici c
theorem superlevelSet_def {α : Type*} (f : α → ℝ) (c : ℝ) : superlevelSet f c = f ⁻¹' Ici c := rfl
@[simp, grind =] theorem mem_superlevelSet {α : Type*} {f : α → ℝ} {c : ℝ} {x : α} :
    x ∈ superlevelSet f c ↔ c ≤ f x := Iff.rfl
/-- Identity `[f ≥ c] = [-f ≤ -c]`. -/
theorem superlevelSet_eq_sublevelSet_neg {α : Type*} (f : α → ℝ) (c : ℝ) :
    superlevelSet f c = sublevelSet (-f) (-c) := by ext x; simp [neg_le_neg_iff]
end InnerProducts

/-! ### Lower/upper smile operations and semicontinuous regularizations -/

section SmileOps
/-- Lower smile operation `u ◡⁻ v`: chooses the argument with strictly larger absolute value,
and `min u v` when `|u| = |v|`. -/
noncomputable def smileMinus (u v : ℝ) : ℝ :=
  if |v| < |u| then u else if |u| < |v| then v else min u v
theorem smileMinus_def (u v : ℝ) :
    smileMinus u v = if |v| < |u| then u else if |u| < |v| then v else min u v := rfl
theorem smileMinus_of_abs_gt {u v : ℝ} (h : |v| < |u|) : smileMinus u v = u := by
  rw [smileMinus_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
theorem smileMinus_of_abs_lt {u v : ℝ} (h : |u| < |v|) : smileMinus u v = v := by
  rw [smileMinus_def, ite_eq_right_iff.mpr fun h' ↦ absurd h (lt_asymm h'),
    ite_eq_left_iff.mpr fun h' ↦ absurd h h']
theorem smileMinus_of_abs_eq {u v : ℝ} (h : |u| = |v|) : smileMinus u v = min u v := by
  simp [smileMinus_def, h]
private def smileKey (u : ℝ) : ℝᵒᵈ ×ₗ ℝ := toLex (OrderDual.toDual |u|, u)
private lemma smileKey_injective : Function.Injective smileKey :=
  fun _ _ h ↦ congrArg (fun x : ℝᵒᵈ ×ₗ ℝ ↦ (ofLex x).2) h
private lemma smileKey_le_iff (u v : ℝ) :
    smileKey u ≤ smileKey v ↔ |v| < |u| ∨ (|u| = |v| ∧ u ≤ v) := by
  simp only [smileKey, Prod.Lex.toLex_le_toLex, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]
private lemma smileMinus_eq_ite_smileKey (u v : ℝ) :
    smileMinus u v = if smileKey u ≤ smileKey v then u else v := by
  rw [smileMinus_def]; rcases lt_trichotomy |u| |v| with h | h | h
  · simp [smileKey_le_iff, h, h.not_gt, h.ne]
  · by_cases hle : u ≤ v <;> simp [smileKey_le_iff, h, hle, le_of_not_ge]
  · simp [smileKey_le_iff, h]
private lemma smileKey_smileMinus (u v : ℝ) :
    smileKey (smileMinus u v) = min (smileKey u) (smileKey v) := by
  rw [smileMinus_eq_ite_smileKey]; split_ifs with h <;>
    [exact (min_eq_left h).symm; exact (min_eq_right (le_of_not_ge h)).symm]
/-- Commutativity of `smileMinus`. -/
theorem smileMinus_comm (u v : ℝ) : smileMinus u v = smileMinus v u :=
  smileKey_injective (by simp only [smileKey_smileMinus, min_comm])
/-- Associativity of `smileMinus`. -/
theorem smileMinus_assoc (u v w : ℝ) :
    smileMinus (smileMinus u v) w = smileMinus u (smileMinus v w) :=
  smileKey_injective (by simp only [smileKey_smileMinus, min_assoc])
@[simp, grind =] theorem smileMinus_self (u : ℝ) : smileMinus u u = u := by
  rw [smileMinus_of_abs_eq rfl, min_self]
@[simp, grind =] theorem smileMinus_zero (u : ℝ) : smileMinus u 0 = u := (eq_or_ne u 0).elim
  (fun h ↦ by simp [h]) fun h ↦ smileMinus_of_abs_gt (by simpa [abs_pos] using h)
@[simp, grind =] theorem zero_smileMinus (u : ℝ) : smileMinus 0 u = u := by
  rw [smileMinus_comm, smileMinus_zero]
/-- Identity `u ⊞ v = (1 / 2) * ((u ◡⁻ v) - ((-u) ◡⁻ (-v)))`. -/
theorem boxplus_eq_half_smileMinus (u v : ℝ) :
    boxplus u v = (smileMinus u v - smileMinus (-u) (-v)) / 2 := by
  rcases lt_trichotomy |u| |v| with h | h | h
  · rw [boxplus_of_abs_lt h, smileMinus_of_abs_lt h, smileMinus_of_abs_lt (by simpa using h)]; ring
  · rw [boxplus_of_abs_eq h, smileMinus_of_abs_eq h, smileMinus_of_abs_eq (by simpa using h)]
    rcases le_total u v with hle | hle <;> [rw [min_eq_left hle, min_eq_right (neg_le_neg hle)];
      rw [min_eq_right hle, min_eq_left (neg_le_neg hle)]] <;> ring
  · rw [boxplus_of_abs_gt h, smileMinus_of_abs_gt h, smileMinus_of_abs_gt (by simpa using h)]; ring
/-- The `n`-ary iterated lower smile operation over a finite index set `I`. -/
noncomputable def smileMinusFinset {ι : Type*} (I : Finset ι) (u : ι → ℝ) : ℝ :=
  @Finset.fold ι ℝ smileMinus ⟨smileMinus_comm⟩ ⟨smileMinus_assoc⟩ 0 u I
theorem smileMinusFinset_def {ι : Type*} (I : Finset ι) (u : ι → ℝ) : smileMinusFinset I u =
    @Finset.fold ι ℝ smileMinus ⟨smileMinus_comm⟩ ⟨smileMinus_assoc⟩ 0 u I := rfl
@[simp, grind =] theorem smileMinusFinset_empty {ι : Type*} (u : ι → ℝ) :
    smileMinusFinset (∅ : Finset ι) u = 0 := rfl
@[simp, grind =] theorem smileMinusFinset_singleton {ι : Type*} (i : ι) (u : ι → ℝ) :
    smileMinusFinset ({i} : Finset ι) u = u i := smileMinus_zero (u i)
theorem smileMinusFinset_insert {ι : Type*} [DecidableEq ι] {I : Finset ι} {i : ι}
    (hi : i ∉ I) (u : ι → ℝ) : smileMinusFinset (insert i I) u =
    smileMinus (u i) (smileMinusFinset I u) :=
  Finset.fold_insert (hc := ⟨smileMinus_comm⟩) (ha := ⟨smileMinus_assoc⟩) hi
theorem smileMinusFinset_pair {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) (u : ι → ℝ) :
    smileMinusFinset {i, j} u = smileMinus (u i) (u j) := by
  rw [smileMinusFinset_insert (Finset.notMem_singleton.mpr hij), smileMinusFinset_singleton]
theorem smileMinusFinset_congr {ι : Type*} {I : Finset ι} {u v : ι → ℝ} (h : ∀ i ∈ I, u i = v i) :
    smileMinusFinset I u = smileMinusFinset I v :=
  Finset.fold_congr (hc := ⟨smileMinus_comm⟩) (ha := ⟨smileMinus_assoc⟩) h
private lemma smileKey_smileMinusFinset_le {ι : Type*} {I : Finset ι} {u : ι → ℝ} {i : ι}
    (hi : i ∈ I) : smileKey (smileMinusFinset I u) ≤ smileKey (u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hi
  | @insert a s ha ih =>
    rw [smileMinusFinset_insert ha, smileKey_smileMinus]
    exact (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ min_le_left _ _)
      fun h ↦ (min_le_right _ _).trans (ih h)
private lemma abs_le_abs_smileMinusFinset {ι : Type*} {I : Finset ι} (u : ι → ℝ) {i : ι}
    (hi : i ∈ I) : |u i| ≤ |smileMinusFinset I u| := by
  rcases (smileKey_le_iff _ _).mp (smileKey_smileMinusFinset_le hi) with h1 | ⟨h1, _⟩ <;> linarith
private lemma le_of_abs_eq_smileMinusFinset {ι : Type*} {I : Finset ι} (u : ι → ℝ) {i : ι}
    (hi : i ∈ I) (heq : |u i| = |smileMinusFinset I u|) : smileMinusFinset I u ≤ u i :=
  ((smileKey_le_iff _ _).mp (smileKey_smileMinusFinset_le hi)).elim (fun h ↦ absurd heq h.ne)
    And.right
private lemma exists_mem_eq_smileMinusFinset {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    (u : ι → ℝ) : ∃ i ∈ I, smileMinusFinset I u = u i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact absurd hI Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [smileMinusFinset_insert ha]; rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_insert_self a ∅, by simp⟩
    · obtain ⟨j, hj, hj_eq⟩ := ih hs; rw [smileMinus_eq_ite_smileKey]; split_ifs
      exacts [⟨a, Finset.mem_insert_self a s, rfl⟩, ⟨j, Finset.mem_insert_of_mem hj, hj_eq⟩]
theorem smileMinusFinset_eq_zero_of_all_zero {ι : Type*} {I : Finset ι} {u : ι → ℝ}
    (h0 : ∀ i ∈ I, u i = 0) : smileMinusFinset I u = 0 :=
  I.eq_empty_or_nonempty.elim (fun h ↦ by simp [h]) fun hI ↦
    let ⟨i, hi, hi_eq⟩ := exists_mem_eq_smileMinusFinset hI u; hi_eq.trans (h0 i hi)
private lemma smileMinusFinset_eq_sup'_of_nonneg {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {u : ι → ℝ} (hu : ∀ i ∈ I, 0 ≤ u i) : smileMinusFinset I u = I.sup' hI u := by
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_eq_smileMinusFinset hI u
  refine le_antisymm (hi₀_eq ▸ Finset.le_sup' u hi₀) (Finset.sup'_le hI u fun j hj ↦ ?_)
  have h := abs_le_abs_smileMinusFinset u hj
  rwa [abs_of_nonneg (hu j hj), hi₀_eq, abs_of_nonneg (hu i₀ hi₀), ← hi₀_eq] at h
private lemma smileMinusFinset_eq_inf'_of_nonpos {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {u : ι → ℝ} (hu : ∀ i ∈ I, u i ≤ 0) : smileMinusFinset I u = I.inf' hI u := by
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_eq_smileMinusFinset hI u
  refine le_antisymm (Finset.le_inf' hI u fun j hj ↦ ?_) (hi₀_eq ▸ Finset.inf'_le u hi₀)
  have h := abs_le_abs_smileMinusFinset u hj
  rw [abs_of_nonpos (hu j hj), hi₀_eq, abs_of_nonpos (hu i₀ hi₀)] at h; linarith
/-- Equation `\eqref{manysmiles}` when no negative entries exist. -/
theorem smileMinusFinset_eq_sup'_pos_of_neg_empty {ι : Type*} {I : Finset ι} {u : ι → ℝ}
    (hpos : (I.filter fun i ↦ 0 < u i).Nonempty) (hneg : (I.filter fun i ↦ u i < 0) = ∅) :
    smileMinusFinset I u = (I.filter fun i ↦ 0 < u i).sup' hpos u := by
  have hall : ∀ i ∈ I, 0 ≤ u i := fun i hi ↦
    not_lt.mp fun h ↦ Finset.notMem_empty i (hneg ▸ Finset.mem_filter.mpr ⟨hi, h⟩)
  rw [smileMinusFinset_eq_sup'_of_nonneg ⟨_, (Finset.mem_filter.mp hpos.choose_spec).1⟩ hall]
  exact le_antisymm (Finset.sup'_le _ u fun i hi ↦ (hall i hi).eq_or_lt.elim (fun h0 ↦ h0 ▸
      (Finset.mem_filter.mp hpos.choose_spec).2.le.trans (Finset.le_sup' u hpos.choose_spec))
    fun hgt ↦ Finset.le_sup' u (Finset.mem_filter.mpr ⟨hi, hgt⟩))
    (Finset.sup'_le hpos u fun i hi ↦ Finset.le_sup' u (Finset.mem_filter.mp hi).1)
/-- Equation `\eqref{manysmiles}` when no positive entries exist. -/
theorem smileMinusFinset_eq_inf'_neg_of_pos_empty {ι : Type*} {I : Finset ι} {u : ι → ℝ}
    (hneg : (I.filter fun i ↦ u i < 0).Nonempty) (hpos : (I.filter fun i ↦ 0 < u i) = ∅) :
    smileMinusFinset I u = (I.filter fun i ↦ u i < 0).inf' hneg u := by
  have hall : ∀ i ∈ I, u i ≤ 0 := fun i hi ↦
    not_lt.mp fun h ↦ Finset.notMem_empty i (hpos ▸ Finset.mem_filter.mpr ⟨hi, h⟩)
  rw [smileMinusFinset_eq_inf'_of_nonpos ⟨_, (Finset.mem_filter.mp hneg.choose_spec).1⟩ hall]
  exact le_antisymm (Finset.le_inf' hneg u fun i hi ↦ Finset.inf'_le u (Finset.mem_filter.mp hi).1)
    (Finset.le_inf' _ u fun i hi ↦ (hall i hi).eq_or_lt.elim (fun h0 ↦ (Finset.inf'_le u
      hneg.choose_spec).trans ((Finset.mem_filter.mp hneg.choose_spec).2.le.trans h0.symm.le))
      fun hlt ↦ Finset.inf'_le u (Finset.mem_filter.mpr ⟨hi, hlt⟩))
/-- Equation `\eqref{manysmiles}` when both `I_+` and `I_-` are nonempty. -/
theorem smileMinusFinset_eq_ite_of_nonempty_pos_neg {ι : Type*} {I : Finset ι} {u : ι → ℝ}
    (hpos : (I.filter fun i ↦ 0 < u i).Nonempty) (hneg : (I.filter fun i ↦ u i < 0).Nonempty) :
    let Ip := I.filter fun i ↦ 0 < u i; let Im := I.filter fun i ↦ u i < 0
    smileMinusFinset I u =
      if Im.sup' hneg (fun i ↦ |u i|) < Ip.sup' hpos u then Ip.sup' hpos u else Im.inf' hneg u := by
  intro Ip Im; obtain ⟨ip, hip, hip_eq⟩ := Finset.exists_mem_eq_sup' hpos u
  obtain ⟨im, him, him_eq⟩ := Finset.exists_mem_eq_inf' hneg u
  obtain ⟨hipI, hip_pos⟩ := Finset.mem_filter.mp hip
  obtain ⟨himI, him_neg⟩ := Finset.mem_filter.mp him
  have him_abs : Im.sup' hneg (fun i ↦ |u i|) = -Im.inf' hneg u := le_antisymm
    (Finset.sup'_le hneg _ fun j hj ↦
      abs_of_neg (Finset.mem_filter.mp hj).2 ▸ neg_le_neg (Finset.inf'_le u hj))
    (by rw [him_eq, ← abs_of_neg him_neg]; exact Finset.le_sup' (fun i ↦ |u i|) him)
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_eq_smileMinusFinset ⟨ip, hipI⟩ u
  have hbound : |u i₀| ≤ max (Ip.sup' hpos u) (Im.sup' hneg (fun i ↦ |u i|)) := by
    rcases lt_trichotomy (u i₀) 0 with h | h | h
    · exact le_max_of_le_right (Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_filter.mpr ⟨hi₀, h⟩))
    · rw [h, abs_zero]; exact le_max_of_le_left (hip_pos.le.trans (Finset.le_sup' u hip))
    · exact le_max_of_le_left
        ((abs_of_pos h).symm ▸ Finset.le_sup' u (Finset.mem_filter.mpr ⟨hi₀, h⟩))
  split_ifs with hlt
  · have h_abs : |smileMinusFinset I u| = Ip.sup' hpos u := le_antisymm
      (hi₀_eq ▸ hbound.trans (max_le le_rfl hlt.le))
      (by rw [hip_eq, ← abs_of_pos hip_pos]; exact abs_le_abs_smileMinusFinset u hipI)
    refine ((abs_eq (hip_pos.le.trans (Finset.le_sup' u hip))).mp h_abs).elim id fun h ↦ ?_
    have hneg0 : u i₀ < 0 := by linarith [hi₀_eq, hip_eq]
    linarith [abs_of_neg hneg0 ▸ Finset.le_sup' (s := Im) (fun i ↦ |u i|)
      (Finset.mem_filter.mpr ⟨hi₀, hneg0⟩)]
  · have h_abs : |smileMinusFinset I u| = -Im.inf' hneg u := le_antisymm
      (hi₀_eq ▸ hbound.trans (max_le (by linarith [not_lt.mp hlt, him_abs]) him_abs.le))
      (by rw [him_eq, ← abs_of_neg him_neg]; exact abs_le_abs_smileMinusFinset u himI)
    exact ((abs_eq (by linarith [him_eq, him_neg])).mp h_abs).elim (fun h ↦ absurd
      (le_of_abs_eq_smileMinusFinset u himI (by rw [abs_of_neg him_neg, ← him_eq, h_abs]))
      (by linarith [him_eq, him_neg])) fun h ↦ by linarith
/-- Complete branch characterization of `smileMinusFinset I u` (Eq. `\eqref{manysmiles}`). -/
theorem smileMinusFinset_eq_manysmiles {ι : Type*} {I : Finset ι} {u : ι → ℝ} :
    let Ip := I.filter fun i ↦ 0 < u i; let Im := I.filter fun i ↦ u i < 0
    (∀ hpos : Ip.Nonempty, (Im = ∅ ∨ ∃ hneg : Im.Nonempty,
        Im.sup' hneg (fun i ↦ |u i|) < Ip.sup' hpos u) → smileMinusFinset I u = Ip.sup' hpos u) ∧
    (∀ hneg : Im.Nonempty, (Ip = ∅ ∨ ∃ hpos : Ip.Nonempty,
        Ip.sup' hpos u ≤ Im.sup' hneg (fun i ↦ |u i|)) → smileMinusFinset I u = Im.inf' hneg u) :=
  ⟨fun hpos hc ↦ hc.elim (smileMinusFinset_eq_sup'_pos_of_neg_empty hpos) fun ⟨hneg, hlt⟩ ↦ by
      rw [smileMinusFinset_eq_ite_of_nonempty_pos_neg hpos hneg,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h],
    fun hneg hc ↦ hc.elim (smileMinusFinset_eq_inf'_neg_of_pos_empty hneg) fun ⟨hpos, hle⟩ ↦ by
      rw [smileMinusFinset_eq_ite_of_nonempty_pos_neg hpos hneg,
        ite_eq_right_iff.mpr fun h ↦ absurd h hle.not_gt]⟩
/-- Idempotent lower symmetric form `⟨a, x⟩_∞⁻ = ◡⁻_{i ∈ Fin n} (a i * x i)`. -/
noncomputable def smileMinusForm {n : ℕ} (a x : Fin n → ℝ) : ℝ :=
  smileMinusFinset Finset.univ (fun i ↦ a i * x i)
theorem smileMinusForm_def {n : ℕ} (a x : Fin n → ℝ) :
    smileMinusForm a x = smileMinusFinset Finset.univ (fun i ↦ a i * x i) := rfl
private lemma smileMinusFinset_nonpos_of_pair {ι : Type*} {I : Finset ι} {u : ι → ℝ} {i₀ : ι}
    (hi₀ : i₀ ∈ I) (hi₀_le : u i₀ ≤ 0) (hpair : ∀ j ∈ I, u i₀ + u j ≤ 0) :
    smileMinusFinset I u ≤ 0 := by
  by_contra hgt; push Not at hgt
  obtain ⟨i₁, hi₁, hi₁_eq⟩ := exists_mem_eq_smileMinusFinset ⟨i₀, hi₀⟩ u
  have h12 : smileMinusFinset I u = -u i₀ := le_antisymm (by linarith [hi₁_eq, hpair i₁ hi₁])
    (by simpa [abs_of_nonpos hi₀_le, abs_of_pos hgt] using abs_le_abs_smileMinusFinset u hi₀)
  linarith [le_of_abs_eq_smileMinusFinset u hi₀ (by rw [abs_of_nonpos hi₀_le, abs_of_pos hgt, h12])]
private lemma exists_pair_le_of_smileMinusFinset_lt_zero {ι : Type*} {I : Finset ι} {u : ι → ℝ}
    (hm : smileMinusFinset I u < 0) :
    ∃ i₀ ∈ I, smileMinusFinset I u = u i₀ ∧ ∀ j ∈ I, u i₀ + u j ≤ 0 := by
  have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hIe ↦ by simp [hIe] at hm
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_eq_smileMinusFinset hI u
  refine ⟨i₀, hi₀, hi₀_eq, fun j hj ↦ ?_⟩
  have h := (le_abs_self (u j)).trans (abs_le_abs_smileMinusFinset u hj)
  rw [abs_of_neg hm, hi₀_eq] at h; linarith
private lemma smileMinusFinset_le_iff {ι : Type*} (I : Finset ι) (u : ι → ℝ) (c : ℝ) :
    smileMinusFinset I u ≤ c ↔
      (0 ≤ c ∧ ∀ i ∈ I, u i ≤ c) ∨ (∃ i ∈ I, u i ≤ c ∧ ∀ j ∈ I, u i + u j ≤ 0) := by
  refine ⟨fun hm ↦ (em (0 ≤ c ∧ ∀ i ∈ I, u i ≤ c)).elim Or.inl fun h1 ↦ ?_, fun h ↦ h.elim
      (fun ⟨hc, hall⟩ ↦ I.eq_empty_or_nonempty.elim (fun hem ↦ by simpa [hem] using hc) fun hI ↦
        (exists_mem_eq_smileMinusFinset hI u).elim fun i ⟨hi, eq⟩ ↦ eq.symm ▸ hall i hi)
      fun ⟨i₀, hi₀, hi₀_le, hp⟩ ↦ ?_⟩
  · have hm_neg : smileMinusFinset I u < 0 := by_contra fun hmnn ↦ h1 ⟨(not_lt.mp hmnn).trans hm,
      fun j hj ↦ ((le_abs_self (u j)).trans (abs_le_abs_smileMinusFinset u hj)).trans
        ((abs_of_nonneg (not_lt.mp hmnn)).symm ▸ hm)⟩
    obtain ⟨i₀, hi₀, hi₀_eq, hpair⟩ := exists_pair_le_of_smileMinusFinset_lt_zero hm_neg
    exact Or.inr ⟨i₀, hi₀, hi₀_eq ▸ hm, hpair⟩
  · have hm0 := smileMinusFinset_nonpos_of_pair hi₀ (by linarith [hp i₀ hi₀]) hp
    have h1 := abs_le_abs_smileMinusFinset u hi₀
    rw [abs_of_nonpos (by linarith [hp i₀ hi₀]), abs_of_nonpos hm0] at h1; linarith
/-- Sublevel sets `[⟨a, ·⟩_∞⁻ ≤ c]` are closed in `Fin n → ℝ`. -/
theorem isClosed_sublevel_smileMinusForm {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    IsClosed (sublevelSet (smileMinusForm a) c) := by
  have hc0 (i : Fin n) : IsClosed {x : Fin n → ℝ | a i * x i ≤ c} :=
    isClosed_le (continuous_const.mul (continuous_apply i)) continuous_const
  rw [show sublevelSet (smileMinusForm a) c = ({x | 0 ≤ c} ∩ ⋂ i, {x | a i * x i ≤ c}) ∪
      ⋃ i, {x | a i * x i ≤ c} ∩ ⋂ j, {x | a i * x i + a j * x j ≤ 0} by
    ext x; simpa only [mem_sublevelSet, smileMinusForm_def, mem_union, mem_inter_iff, mem_iInter,
      mem_iUnion, mem_ofPred_eq, Finset.mem_univ, true_and, true_implies] using
      smileMinusFinset_le_iff Finset.univ (fun i ↦ a i * x i) c]
  exact ((isClosed_le continuous_const continuous_const).inter (isClosed_iInter hc0)).union
    (isClosed_iUnion_of_finite fun i ↦ (hc0 i).inter (isClosed_iInter fun j ↦ isClosed_le
      ((continuous_const.mul (continuous_apply i)).add (continuous_const.mul (continuous_apply j)))
      continuous_const))
/-- An idempotent lower symmetric form `⟨a, ·⟩_∞⁻` is lower semicontinuous. -/
theorem lowerSemicontinuous_smileMinusForm {n : ℕ} (a : Fin n → ℝ) :
    LowerSemicontinuous (smileMinusForm a) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr fun c ↦ isClosed_sublevel_smileMinusForm a c
theorem smileMinusFinset_le_fsum {ι : Type*} (I : Finset ι) (u : ι → ℝ) :
    smileMinusFinset I u ≤ fsum I u := by
  by_cases hzero : ∀ i ∈ I, u i = 0
  · rw [smileMinusFinset_eq_zero_of_all_zero hzero, fsum_eq_zero_of_residualIndices_eq_empty
      (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
        ne_zero_of_mem_residualIndices hj (hzero j (residualIndices_subset I u hj)))]
  · push Not at hzero; obtain ⟨j₀, hj₀, _⟩ := hzero; let m := smileMinusFinset I u
    by_cases hopp : ∃ j ∈ I, u j = -m
    · obtain ⟨j, hj, hj_neg⟩ := hopp
      have hm_le : m ≤ -m := hj_neg ▸ le_of_abs_eq_smileMinusFinset u hj (by rw [hj_neg, abs_neg])
      linarith [(abs_le.mp ((abs_fsum_le I u).trans_eq
        (fsum_of_nonneg ⟨j₀, hj₀⟩ fun _ _ ↦ abs_nonneg _) |>.trans (Finset.sup'_le ⟨j₀, hj₀⟩ _
          fun i hi ↦ (abs_le_abs_smileMinusFinset u hi).trans_eq (abs_of_nonpos (by linarith))))).1]
    · push Not at hopp; obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_eq_smileMinusFinset ⟨j₀, hj₀⟩ u
      exact (eq_fsum_of_symmCount (symmCount_pos_of_witness hi₀ hi₀_eq.symm hopp) fun c hc ↦
        symmCount_eq_zero_of_abs_lt_all fun j hj ↦
          (abs_le_abs_smileMinusFinset u hj).trans_lt hc).symm.le
/-- Pointwise inequality `⟨a, x⟩_∞⁻ ≤ ⟨a, x⟩_∞`. -/
theorem smileMinusForm_le_boxInner {n : ℕ} (a x : Fin n → ℝ) :
    smileMinusForm a x ≤ boxInner a x := smileMinusFinset_le_fsum Finset.univ (fun i ↦ a i * x i)
/-- Every point `x` is approached by a sequence `u k → x` along which
`⟨a, u k⟩_∞ → ⟨a, x⟩_∞⁻`. -/
theorem exists_tendsto_boxInner_eq_smileMinusForm {n : ℕ} (a x : Fin n → ℝ) :
    ∃ u : ℕ → Fin n → ℝ, Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun k ↦ boxInner a (u k)) atTop (𝓝 (smileMinusForm a x)) := by
  by_cases heq : smileMinusForm a x = boxInner a x
  · exact ⟨fun _ ↦ x, tendsto_const_nhds, by simpa only [heq] using tendsto_const_nhds⟩
  have hI_ne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.nonempty_iff_ne_empty.mpr
    fun hem ↦ heq (by rw [smileMinusForm_def, boxInner_def, hem]; simp)
  obtain ⟨i₀, _, hi₀_eq⟩ := exists_mem_eq_smileMinusFinset hI_ne (fun i ↦ a i * x i)
  rw [← smileMinusForm_def] at hi₀_eq; have hkey_le (j : Fin n) : |a j * x j| ≤ |a i₀ * x i₀| :=
    hi₀_eq ▸ abs_le_abs_smileMinusFinset (fun i ↦ a i * x i) (Finset.mem_univ j)
  have hi₀_ne : a i₀ * x i₀ ≠ 0 := fun h0 ↦ heq <| by
    rw [hi₀_eq, h0, boxInner_def, fsum_eq_zero_of_residualIndices_eq_empty
      (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ne_zero_of_mem_residualIndices hj
        (abs_eq_zero.mp (le_antisymm (by simpa [h0] using hkey_le j) (abs_nonneg _))))]
  let c : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  let u : ℕ → Fin n → ℝ := fun k j ↦ if j = i₀ then c k * x i₀ else x j
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, tendsto_pi_nhds.mpr fun j ↦ (eq_or_ne j i₀).elim
    (fun hj ↦ by subst hj; simpa [u] using hc_lim.mul (tendsto_const_nhds (x := x j)))
    (fun hj ↦ tendsto_const_nhds.congr fun k ↦ by simp [u, hj]), ?_⟩
  have hval (k : ℕ) : boxInner a (u k) = c k * (a i₀ * x i₀) := by
    have h1lt : 1 < c k := lt_add_of_pos_right 1 (by positivity)
    have hlt_other {j : Fin n} (hji : j ≠ i₀) : |a j * u k j| < |c k * (a i₀ * x i₀)| := by
      simp only [u, hji, ↓reduceIte]; rw [abs_mul (c k), abs_of_pos (zero_lt_one.trans h1lt)]
      exact (hkey_le j).trans_lt (lt_mul_of_one_lt_left (abs_pos.mpr hi₀_ne) h1lt)
    rw [boxInner_def]; refine eq_fsum_of_symmCount
      (symmCount_pos_of_witness (Finset.mem_univ i₀) (by simp [u]; ring) fun j _ hj_neg ↦ ?_)
      fun r hr ↦ symmCount_eq_zero_of_abs_lt_all fun j _ ↦ ?_
    · rcases eq_or_ne j i₀ with rfl | hji
      · simp only [u, ↓reduceIte] at hj_neg; dsimp only [c] at hj_neg; exact hi₀_ne ((mul_eq_zero.mp
          (by linear_combination hj_neg : (2 + 2 / ((k : ℝ) + 1)) * (a j * x j) = 0)).resolve_left
          (by positivity))
      · exact (hlt_other hji).ne (by rw [hj_neg, abs_neg])
    · exact (eq_or_ne j i₀).elim (fun h ↦ by subst h; simpa only [u, ↓reduceIte, mul_left_comm]
        using hr) fun hji ↦ (hlt_other hji).trans hr
  rw [hi₀_eq]; simpa only [one_mul] using
    (hc_lim.mul (tendsto_const_nhds (x := a i₀ * x i₀))).congr fun k ↦ (hval k).symm
/-- Universal property of lower semicontinuous regularization: `⟨a, ·⟩_∞⁻` is the largest lower
semicontinuous function bounded above by `⟨a, ·⟩_∞`. -/
theorem le_smileMinusForm_of_lowerSemicontinuous {n : ℕ} {a : Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} (hh : LowerSemicontinuous h) (hle : ∀ y, h y ≤ boxInner a y)
    (x : Fin n → ℝ) : h x ≤ smileMinusForm a x := by
  obtain ⟨u, hux, hu_lim⟩ := exists_tendsto_boxInner_eq_smileMinusForm a x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hopen := (lowerSemicontinuous_iff_isOpen_preimage.mp hh) (h x - ε)
  linarith [ge_of_tendsto hu_lim
    ((hux.eventually (hopen.mem_nhds (sub_lt_self (h x) hε))).mono fun _ hk ↦ hk.le.trans (hle _))]
/-- Upper smile operation `u ◡⁺ v = -[(-u) ◡⁻ (-v)]`. -/
noncomputable def smilePlus (u v : ℝ) : ℝ := -smileMinus (-u) (-v)
theorem smilePlus_def (u v : ℝ) : smilePlus u v = -smileMinus (-u) (-v) := rfl
theorem smilePlus_comm (u v : ℝ) : smilePlus u v = smilePlus v u := by
  rw [smilePlus_def, smileMinus_comm, smilePlus_def]
theorem smilePlus_assoc (u v w : ℝ) : smilePlus (smilePlus u v) w =
    smilePlus u (smilePlus v w) := by simp only [smilePlus_def, neg_neg, smileMinus_assoc]
@[simp, grind =] theorem smilePlus_self (u : ℝ) : smilePlus u u = u := by simp [smilePlus_def]
@[simp, grind =] theorem smilePlus_zero (u : ℝ) : smilePlus u 0 = u := by simp [smilePlus_def]
@[simp, grind =] theorem zero_smilePlus (u : ℝ) : smilePlus 0 u = u := by simp [smilePlus_def]
theorem boxplus_eq_half_smilePlus_smileMinus (u v : ℝ) :
    boxplus u v = (smileMinus u v + smilePlus u v) / 2 := by
  rw [boxplus_eq_half_smileMinus, smilePlus_def]; ring
/-- The `n`-ary iterated upper smile operation over a finite index set `I`. -/
noncomputable def smilePlusFinset {ι : Type*} (I : Finset ι) (u : ι → ℝ) : ℝ :=
  -smileMinusFinset I (fun i ↦ -u i)
theorem smilePlusFinset_def {ι : Type*} (I : Finset ι) (u : ι → ℝ) :
    smilePlusFinset I u = -smileMinusFinset I (fun i ↦ -u i) := rfl
@[simp, grind =] theorem smilePlusFinset_empty {ι : Type*} (u : ι → ℝ) :
    smilePlusFinset (∅ : Finset ι) u = 0 := by simp [smilePlusFinset_def]
@[simp, grind =] theorem smilePlusFinset_singleton {ι : Type*} (i : ι) (u : ι → ℝ) :
    smilePlusFinset ({i} : Finset ι) u = u i := by simp [smilePlusFinset_def]
theorem smilePlusFinset_insert {ι : Type*} [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∉ I)
    (u : ι → ℝ) : smilePlusFinset (insert i I) u = smilePlus (u i) (smilePlusFinset I u) := by
  simp [smilePlusFinset_def, smilePlus_def, smileMinusFinset_insert hi]
theorem smilePlusFinset_congr {ι : Type*} {I : Finset ι} {u v : ι → ℝ} (h : ∀ i ∈ I, u i = v i) :
    smilePlusFinset I u = smilePlusFinset I v :=
  congrArg Neg.neg (smileMinusFinset_congr fun i hi ↦ congrArg Neg.neg (h i hi))
/-- Idempotent upper symmetric form `⟨a, x⟩_∞⁺ = ◡⁺_{i ∈ Fin n} (a i * x i)`. -/
noncomputable def smilePlusForm {n : ℕ} (a x : Fin n → ℝ) : ℝ :=
  smilePlusFinset Finset.univ (fun i ↦ a i * x i)
theorem smilePlusForm_def {n : ℕ} (a x : Fin n → ℝ) :
    smilePlusForm a x = smilePlusFinset Finset.univ (fun i ↦ a i * x i) := rfl
theorem smilePlusForm_eq_neg_smileMinusForm {n : ℕ} (a x : Fin n → ℝ) :
    smilePlusForm a x = -smileMinusForm a (-x) := by
  simp only [smilePlusForm_def, smilePlusFinset_def, smileMinusForm_def, Pi.neg_apply, mul_neg]
theorem smileMinusForm_eq_neg_smilePlusForm {n : ℕ} (a x : Fin n → ℝ) :
    smileMinusForm a x = -smilePlusForm a (-x) := by
  rw [smilePlusForm_eq_neg_smileMinusForm, neg_neg, neg_neg]
private lemma boxInner_neg_right {n : ℕ} (a x : Fin n → ℝ) : boxInner a (-x) = -boxInner a x := by
  simpa using boxInner_smul_right (-1) a x
/-- Superlevel sets `[⟨a, ·⟩_∞⁺ ≥ c]` are closed in `Fin n → ℝ`. -/
theorem isClosed_superlevel_smilePlusForm {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    IsClosed (superlevelSet (smilePlusForm a) c) := by
  rw [show superlevelSet (smilePlusForm a) c = (fun x : Fin n → ℝ ↦ -x) ⁻¹'
      sublevelSet (smileMinusForm a) (-c) by
    ext x; simp [smilePlusForm_eq_neg_smileMinusForm, le_neg]]
  exact (isClosed_sublevel_smileMinusForm a (-c)).preimage continuous_neg
/-- An idempotent upper symmetric form `⟨a, ·⟩_∞⁺` is upper semicontinuous. -/
theorem upperSemicontinuous_smilePlusForm {n : ℕ} (a : Fin n → ℝ) :
    UpperSemicontinuous (smilePlusForm a) :=
  upperSemicontinuous_iff_isClosed_preimage.mpr fun c ↦ isClosed_superlevel_smilePlusForm a c
/-- Pointwise inequality `⟨a, x⟩_∞ ≤ ⟨a, x⟩_∞⁺`. -/
theorem boxInner_le_smilePlusForm {n : ℕ} (a x : Fin n → ℝ) :
    boxInner a x ≤ smilePlusForm a x := by
  linarith [smileMinusForm_le_boxInner a (-x), boxInner_neg_right a x,
    smilePlusForm_eq_neg_smileMinusForm a x]
/-- Every point `x` is approached by a sequence `u k → x` along which
`⟨a, u k⟩_∞ → ⟨a, x⟩_∞⁺`. -/
theorem exists_tendsto_boxInner_eq_smilePlusForm {n : ℕ} (a x : Fin n → ℝ) :
    ∃ u : ℕ → Fin n → ℝ, Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun k ↦ boxInner a (u k)) atTop (𝓝 (smilePlusForm a x)) := by
  obtain ⟨v, hvx, hvlim⟩ := exists_tendsto_boxInner_eq_smileMinusForm a (-x)
  refine ⟨fun k ↦ -v k, by simpa only [neg_neg] using hvx.neg, ?_⟩
  rw [smilePlusForm_eq_neg_smileMinusForm]; exact hvlim.neg.congr fun k ↦ by rw [boxInner_neg_right]
/-- Universal property of upper semicontinuous regularization: `⟨a, ·⟩_∞⁺` is the smallest upper
semicontinuous function bounded below by `⟨a, ·⟩_∞`. -/
theorem smilePlusForm_le_of_upperSemicontinuous {n : ℕ} {a : Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} (hh : UpperSemicontinuous h) (hle : ∀ y, boxInner a y ≤ h y)
    (x : Fin n → ℝ) : smilePlusForm a x ≤ h x := by
  have hlsc : LowerSemicontinuous (fun y ↦ -h (-y)) :=
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun c ↦ (show (fun y ↦ -h (-y)) ⁻¹' Ioi c =
      (fun y : Fin n → ℝ ↦ -y) ⁻¹' (h ⁻¹' Iio (-c)) by ext y; simp [lt_neg]) ▸
      ((upperSemicontinuous_iff_isOpen_preimage.mp hh) (-c)).preimage continuous_neg
  have hres := le_smileMinusForm_of_lowerSemicontinuous hlsc
    (fun y ↦ by linarith [boxInner_neg_right a y, hle (-y)]) (-x)
  simp only [neg_neg] at hres; rw [smilePlusForm_eq_neg_smileMinusForm]; linarith
end SmileOps

/-! ### Limit matrices and determinants -/

section MatrixDet
open scoped Matrix
/-- Entrywise `φ_p`-matrix transform `Φ_p(A) = (a_{ij}^{2p+1})`. -/
def matPhi (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ realOddPow p (A i j)
theorem matPhi_def (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matPhi p A = Matrix.of (fun i j ↦ realOddPow p (A i j)) := rfl
@[simp, grind =] theorem matPhi_apply (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : matPhi p A i j = realOddPow p (A i j) := rfl
/-- Entrywise inverse matrix transform `Φ_p⁻¹(A) = (φ_p⁻¹(a_{ij}))`. -/
noncomputable def matPhiInv (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ realOddRoot p (A i j)
theorem matPhiInv_def (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matPhiInv p A = Matrix.of (fun i j ↦ realOddRoot p (A i j)) := rfl
@[simp, grind =] theorem matPhiInv_apply (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : matPhiInv p A i j = realOddRoot p (A i j) := rfl
@[simp, grind =] theorem matPhiInv_matPhi (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matPhiInv p (matPhi p A) = A := by ext i j; simp
@[simp, grind =] theorem matPhi_matPhiInv (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matPhi p (matPhiInv p A) = A := by ext i j; simp
theorem matPhi_injective (p n : ℕ) : Function.Injective (matPhi p (n := n)) := fun _ _ h ↦ by
  ext i j; exact realOddPow_injective p (congrFun (congrFun h i) j)
theorem matPhi_transpose (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matPhi p Aᵀ = (matPhi p A)ᵀ := rfl
/-- Transported matrix-vector product `A ·_p x = φ_p⁻¹(Φ_p(A) · φ_p(x))`. -/
noncomputable def matPhiMulVec (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ := (vecPhi p n).symm (matPhi p A *ᵥ vecPhi p n x)
theorem matPhiMulVec_def (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    matPhiMulVec p A x = (vecPhi p n).symm (matPhi p A *ᵥ vecPhi p n x) := rfl
@[simp, grind =] theorem matPhiMulVec_apply (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) : matPhiMulVec p A x i =
    phiFinsetSum p Finset.univ (fun j ↦ A i j * x j) := by
  rw [matPhiMulVec_def, vecPhi_symm_apply, Matrix.mulVec_apply_eq_sum, phiFinsetSum_def]
  exact congrArg (realOddRoot p) (Finset.sum_congr rfl fun j _ ↦ by simp [realOddPow_mul])
theorem matPhiMulVec_apply_eq_phiInner (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) : matPhiMulVec p A x i = phiInner p (A i) x := by
  rw [matPhiMulVec_apply, phiInner_eq_phiFinsetSum]
/-- `φ_p`-linearity: preservation of `vecPhiAdd p` and standard scalar multiplication. -/
def IsPhiLinear (p : ℕ) {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  (∀ x y, g (vecPhiAdd p x y) = vecPhiAdd p (g x) (g y)) ∧
    (∀ (α : ℝ) (x : Fin n → ℝ), g (α • x) = α • g x)
theorem IsPhiLinear_def (p : ℕ) {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ)) : IsPhiLinear p g ↔
    (∀ x y, g (vecPhiAdd p x y) = vecPhiAdd p (g x) (g y)) ∧
      (∀ (α : ℝ) (x : Fin n → ℝ), g (α • x) = α • g x) := Iff.rfl
/-- Every matrix product `x ↦ A ·_p x` is `φ_p`-linear. -/
theorem isPhiLinear_matPhiMulVec (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPhiLinear p (matPhiMulVec p A) := by
  refine ⟨fun x y ↦ ?_, fun α x ↦ ?_⟩ <;> ext i
  · simp only [matPhiMulVec_apply_eq_phiInner, vecPhiAdd_apply, phiInner_vecPhiAdd_right]
  · simp only [matPhiMulVec_apply_eq_phiInner, Pi.smul_apply, smul_eq_mul, phiInner_smul_right]
/-- Converse representation theorem: every `φ_p`-linear endomorphism of `Fin n → ℝ` is
represented by a matrix `A` via `matPhiMulVec p A`. -/
theorem exists_matPhiMulVec_of_isPhiLinear (p : ℕ) {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} (hg : IsPhiLinear p g) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, ∀ x, g x = matPhiMulVec p A x := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ vecPhi p n (g ((vecPhi p n).symm v))
      map_add' := fun u v ↦ by
        rw [← (vecPhi p n).apply_symm_apply u, ← (vecPhi p n).apply_symm_apply v, ← vecPhi_add,
          (vecPhi p n).symm_apply_apply, hg.1, vecPhi_add,
          (vecPhi p n).apply_symm_apply, (vecPhi p n).apply_symm_apply]
      map_smul' := fun c v ↦ by
        rw [show (vecPhi p n).symm (c • v) = realOddRoot p c • (vecPhi p n).symm v by
          simpa using vecPhi_smul p n (realOddRoot p c) ((vecPhi p n).symm v),
          hg.2, vecPhi_smul_eq, realOddPow_realOddRoot]; rfl }
  refine ⟨matPhiInv p (LinearMap.toMatrix' L), fun x ↦ ?_⟩
  rw [matPhiMulVec_def, matPhi_matPhiInv, show LinearMap.toMatrix' L *ᵥ vecPhi p n x =
    Matrix.toLin' (LinearMap.toMatrix' L) (vecPhi p n x) from rfl, Matrix.toLin'_toMatrix']
  simp [L]
/-- The `φ_p`-determinant `|A|_p = φ_p⁻¹(|Φ_p(A)|)`. -/
noncomputable def phiDet (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  realOddRoot p (matPhi p A).det
theorem phiDet_def (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    phiDet p A = realOddRoot p (matPhi p A).det := rfl
theorem phiDet_transpose (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    phiDet p Aᵀ = phiDet p A := by
  rw [phiDet_def, matPhi_transpose, Matrix.det_transpose, phiDet_def]
/-- Leibniz expansion of the `φ_p`-determinant. -/
theorem phiDet_eq_phiFinsetSum (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    phiDet p A = phiFinsetSum p Finset.univ
      (fun σ : Equiv.Perm (Fin n) ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A i (σ i)) := by
  rw [phiDet_def, ← Matrix.det_transpose, ← matPhi_transpose, Matrix.det_apply, phiFinsetSum_def]
  exact congrArg (realOddRoot p) (Finset.sum_congr rfl fun σ _ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, realOddPow_def, Finset.prod_pow, Odd.neg_pow ⟨p, rfl⟩])
/-- The idempotent limit determinant `|A|_∞ = ⨆⊞_{σ ∈ S_n} sgn(σ) ∏ i, A i (σ i)`. -/
noncomputable def boxDet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  fsum Finset.univ (fun σ : Equiv.Perm (Fin n) ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A i (σ i))
theorem boxDet_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : boxDet A = fsum Finset.univ
    (fun σ : Equiv.Perm (Fin n) ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A i (σ i)) := rfl
/-- Convergence `|A|_p → |A|_∞` as `p → ∞`. -/
theorem tendsto_phiDet_boxDet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun p ↦ phiDet p A) atTop (𝓝 (boxDet A)) := by
  simpa only [phiDet_eq_phiFinsetSum, boxDet_def] using tendsto_phiFinsetSum_fsum Finset.univ _
theorem boxDet_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : boxDet Aᵀ = boxDet A :=
  tendsto_nhds_unique (tendsto_phiDet_boxDet Aᵀ)
    ((tendsto_phiDet_boxDet A).congr fun p ↦ (phiDet_transpose p A).symm)
@[simp] theorem boxDet_fin_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : boxDet A = 1 := by
  rw [boxDet_def, show (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} by ext σ; simp]; simp
@[simp] theorem boxDet_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) : boxDet A = A 0 0 := by
  rw [boxDet_def, show (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} by ext σ; simp]; simp
/-- Two-dimensional limit determinant formula `|A|_∞ = (A 0 0 * A 1 1) ⊟ (A 0 1 * A 1 0)`. -/
theorem boxDet_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    boxDet A = boxminus (A 0 0 * A 1 1) (A 0 1 * A 1 0) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hfin2 (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) (σ.injective.ne (by decide))
    · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
    · exact Or.inr (by ext i; fin_cases i <;> simp [h0, h1])
    · exact absurd (h0.trans h1.symm) (σ.injective.ne (by decide))
  rw [boxDet_def, huniv, fsum_pair (fun h ↦ by have := Equiv.congr_fun h 0; simp at this),
    boxminus_def]; simp [Fin.prod_univ_two, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
theorem boxDet_fin_two_eq_boxplus (A : Matrix (Fin 2) (Fin 2) ℝ) :
    boxDet A = boxplus (A 0 0 * A 1 1) (-(A 0 1 * A 1 0)) := by rw [boxDet_fin_two, boxminus_def]
end MatrixDet

/-! ### `φ_p`-convex hulls, orthant limits, and idempotent symmetric convexity -/

section Convexity
private lemma realOddPow_nonneg_of (p : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ realOddPow p a :=
  (realOddPow_nonneg_iff p).mpr ha
private lemma realOddPow_le_one_of (p : ℕ) {a : ℝ} (ha : a ≤ 1) : realOddPow p a ≤ 1 := by
  rwa [← realOddPow_one p, realOddPow_le_realOddPow_iff]
/-- The `φ_p`-convex hull `Co^p(S) = φ_p⁻¹(conv(φ_p(S)))` of `S ⊆ Fin n → ℝ`. -/
noncomputable def phiConvexHull (p : ℕ) {n : ℕ} (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (vecPhi p n).symm '' convexHull ℝ (vecPhi p n '' S)
theorem phiConvexHull_def (p : ℕ) {n : ℕ} (S : Set (Fin n → ℝ)) :
    phiConvexHull p S = (vecPhi p n).symm '' convexHull ℝ (vecPhi p n '' S) := rfl
@[simp] theorem phiConvexHull_empty (p n : ℕ) :
    phiConvexHull p (∅ : Set (Fin n → ℝ)) = ∅ := by simp [phiConvexHull_def]
theorem subset_phiConvexHull (p : ℕ) {n : ℕ} (S : Set (Fin n → ℝ)) : S ⊆ phiConvexHull p S :=
  fun x hx ↦ ⟨vecPhi p n x, subset_convexHull ℝ _ ⟨x, hx, rfl⟩, (vecPhi p n).symm_apply_apply x⟩
theorem phiConvexHull_mono (p : ℕ) {n : ℕ} {S T : Set (Fin n → ℝ)} (hST : S ⊆ T) :
    phiConvexHull p S ⊆ phiConvexHull p T := Set.image_mono (convexHull_mono (Set.image_mono hST))
/-- Finite-indexed `Co^p(x '' I)` equals `φ_p`-convex combinations over `I`. -/
theorem mem_phiConvexHull_image_iff (p : ℕ) {ι : Type*} {n : ℕ} (I : Finset ι)
    (x : ι → Fin n → ℝ) {z : Fin n → ℝ} : z ∈ phiConvexHull p (x '' (I : Set ι)) ↔
    ∃ t : ι → ℝ, (∀ i ∈ I, 0 ≤ t i) ∧ phiFinsetSum p I t = 1 ∧
      z = vecPhiFinsetSum p I (fun i ↦ t i • x i) := by
  rw [phiConvexHull_def]; refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun ⟨t, ht0, htsum, hz⟩ ↦ ?_⟩
  · rw [Set.image_image, mem_convexHull_iff_exists_fintype] at hy
    obtain ⟨κ, _, w, u, hw0, hwsum, hu_mem, huy⟩ := hy
    choose idx hidx_mem hidx_eq using fun j ↦ hu_mem j; dsimp only at hidx_eq
    classical
    let wI : ι → ℝ := fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), w j
    have hwI_vec : ∑ i ∈ I, wI i • vecPhi p n (x i) = y := by
      have h1 : ∑ i ∈ I, wI i • vecPhi p n (x i) = ∑ i ∈ I, ∑ j ∈ Finset.univ.filter
          (fun j ↦ idx j = i), w j • vecPhi p n (x (idx j)) := Finset.sum_congr rfl fun i _ ↦ by
        simp only [wI, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      rw [h1, Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hidx_mem j) _]
      exact (Finset.sum_congr rfl fun j _ ↦ by rw [hidx_eq j]).trans huy
    refine ⟨fun i ↦ realOddRoot p (wI i), fun i _ ↦ (realOddRoot_nonneg_iff p).mpr
        (Finset.sum_nonneg fun j _ ↦ hw0 j), ?_, ?_⟩
    · rw [phiFinsetSum_def, ← realOddRoot_one p]; congr 1; simpa only [realOddPow_realOddRoot,
        wI, Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hidx_mem j) w] using hwsum
    · rw [← hyz, vecPhiFinsetSum_eq_symm]; congr 1; rw [← hwI_vec]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [vecPhi_smul_eq, realOddPow_realOddRoot]
  · refine ⟨vecPhi p n z, ?_, (vecPhi p n).symm_apply_apply z⟩
    rcases I.eq_empty_or_nonempty with rfl | _; · simp at htsum
    rw [show vecPhi p n '' (x '' (I : Set ι)) = (↑(I.image fun i ↦ vecPhi p n (x i)) : Set _) by
        ext v; simp, hz, vecPhiFinsetSum_eq_symm, (vecPhi p n).apply_symm_apply]
    simp_rw [vecPhi_smul_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i hi ↦ realOddPow_nonneg_of p (ht0 i hi))
      (by rw [← realOddPow_one p, ← htsum, realOddPow_phiFinsetSum])
      fun i hi ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
/-- Finite `φ_p`-convex combination characterization. -/
theorem mem_phiConvexHull_iff_exists_fin (p : ℕ) {n : ℕ} {S : Set (Fin n → ℝ)} {z : Fin n → ℝ} :
    z ∈ phiConvexHull p S ↔ ∃ (m : ℕ) (t : Fin m → ℝ) (x : Fin m → Fin n → ℝ),
      (∀ i, x i ∈ S) ∧ (∀ i, 0 ≤ t i) ∧ phiFinsetSum p Finset.univ t = 1 ∧
      z = vecPhiFinsetSum p Finset.univ (fun i ↦ t i • x i) := by
  refine ⟨fun hz ↦ ?_, fun ⟨m, t, x, hxS, ht0, htsum, hz⟩ ↦ phiConvexHull_mono p
    (Set.image_subset_iff.mpr fun i _ ↦ hxS i)
    ((mem_phiConvexHull_image_iff p Finset.univ x).mpr ⟨t, fun _ _ ↦ ht0 _, htsum, hz⟩)⟩
  rw [phiConvexHull_def] at hz; obtain ⟨y, hy, hyz⟩ := hz
  rw [mem_convexHull_iff_exists_fintype] at hy; obtain ⟨ι, _, w, u, hw0, hwsum, huS, huy⟩ := hy
  choose v hvS hvu using fun j ↦ huS j; let e := Fintype.equivFin ι
  let x : Fin (Fintype.card ι) → Fin n → ℝ := fun i ↦ v (e.symm i)
  obtain ⟨t, ht0, htsum, hz⟩ := (mem_phiConvexHull_image_iff p Finset.univ x).mp ⟨y,
    huy ▸ (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw0 j) hwsum fun j _ ↦ subset_convexHull ℝ _
      ⟨x (e j), ⟨e j, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩, by simp [x, hvu]⟩, hyz⟩
  exact ⟨Fintype.card ι, t, x, fun i ↦ hvS _, fun i ↦ ht0 i (Finset.mem_univ i), htsum, hz⟩
/-- Pair specialization `Co^p({x, y}) = φ_p⁻¹(segment ℝ (φ_p(x)) (φ_p(y)))`. -/
theorem phiConvexHull_pair_eq_segment (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiConvexHull p {x, y} = (vecPhi p n).symm '' segment ℝ (vecPhi p n x) (vecPhi p n y) := by
  rw [phiConvexHull_def, Set.image_pair, convexHull_pair]
theorem mem_phiConvexHull_pair_iff (p : ℕ) {n : ℕ} {x y z : Fin n → ℝ} :
    z ∈ phiConvexHull p {x, y} ↔ ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ phiAdd p t s = 1 ∧
      z = vecPhiAdd p (t • x) (s • y) := by
  rw [phiConvexHull_pair_eq_segment]
  refine ⟨fun ⟨v, hv, hvz⟩ ↦ ?_, fun ⟨t, s, ht, hs, hsum, hz⟩ ↦ ?_⟩
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_segment_iff_div.mp hv
    exact ⟨realOddRoot p (a / (a + b)), realOddRoot p (b / (a + b)),
      (realOddRoot_nonneg_iff p).mpr (div_nonneg ha hab.le),
      (realOddRoot_nonneg_iff p).mpr (div_nonneg hb hab.le), by rw [phiAdd_def,
        realOddPow_realOddRoot, realOddPow_realOddRoot, ← add_div, div_self hab.ne',
        realOddRoot_one], by rw [← hvz, vecPhiAdd_eq_symm, vecPhi_smul_eq, vecPhi_smul_eq,
        realOddPow_realOddRoot, realOddPow_realOddRoot]⟩
  · refine ⟨vecPhi p n z, mem_segment_iff_div.mpr ⟨realOddPow p t, realOddPow p s,
      realOddPow_nonneg_of p ht, realOddPow_nonneg_of p hs,
      by rw [← realOddPow_phiAdd, hsum, realOddPow_one]; norm_num,
      by rw [← realOddPow_phiAdd, hsum, realOddPow_one, div_one, div_one, hz,
        vecPhiAdd_eq_symm, (vecPhi p n).apply_symm_apply, vecPhi_smul_eq, vecPhi_smul_eq]⟩,
      (vecPhi p n).symm_apply_apply z⟩
/-- The Kuratowski–Painlevé upper limit hull `Co^∞(S) = Ls_{p → ∞} Co^p(S)`. -/
noncomputable def bConvexHull {n : ℕ} (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  TopologicalSpace.seqSetLimsup (fun p ↦ phiConvexHull p S)
theorem bConvexHull_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    bConvexHull S = TopologicalSpace.seqSetLimsup (fun p ↦ phiConvexHull p S) := rfl
@[simp] theorem bConvexHull_empty (n : ℕ) : bConvexHull (∅ : Set (Fin n → ℝ)) = ∅ := by
  simp [bConvexHull_def]
theorem isClosed_bConvexHull {n : ℕ} (S : Set (Fin n → ℝ)) : IsClosed (bConvexHull S) :=
  TopologicalSpace.isClosed_seqSetLimsup _
theorem subset_bConvexHull {n : ℕ} (S : Set (Fin n → ℝ)) : S ⊆ bConvexHull S := fun _ hx ↦
  TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
    ⟨id, fun _ ↦ _, strictMono_id, tendsto_const_nhds, fun p ↦ subset_phiConvexHull p S hx⟩
theorem bConvexHull_mono {n : ℕ} {S T : Set (Fin n → ℝ)} (hST : S ⊆ T) :
    bConvexHull S ⊆ bConvexHull T :=
  TopologicalSpace.seqSetLimsup_mono (Eventually.of_forall fun p ↦ phiConvexHull_mono p hST)
/-- A set `C ⊆ Fin n → ℝ` is `𝔹`-convex if `Co^∞(A) ⊆ C` for every finite subset `A ⊆ C`. -/
def IsBConvex {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  ∀ A : Finset (Fin n → ℝ), (A : Set (Fin n → ℝ)) ⊆ C → bConvexHull (A : Set (Fin n → ℝ)) ⊆ C
theorem IsBConvex_def {n : ℕ} (C : Set (Fin n → ℝ)) : IsBConvex C ↔
    ∀ A : Finset (Fin n → ℝ), (A : Set (Fin n → ℝ)) ⊆ C → bConvexHull (A : Set (Fin n → ℝ)) ⊆ C :=
  Iff.rfl
/-- Algebraic orthant convex combinations `{⨆⊞_{i ∈ I} t i • x i | t i ∈ [0, 1], max t i = 1}`. -/
noncomputable def orthantComboSet {ι : Type*} {n : ℕ} (I : Finset ι) (x : ι → Fin n → ℝ) :
    Set (Fin n → ℝ) := {z | ∃ t : ι → ℝ, (∀ i ∈ I, 0 ≤ t i) ∧ (∀ i ∈ I, t i ≤ 1) ∧
    (∃ i ∈ I, t i = 1) ∧ z = vecFsum I (fun i ↦ t i • x i)}
theorem orthantComboSet_def {ι : Type*} {n : ℕ} (I : Finset ι) (x : ι → Fin n → ℝ) :
    orthantComboSet I x = {z | ∃ t : ι → ℝ, (∀ i ∈ I, 0 ≤ t i) ∧ (∀ i ∈ I, t i ≤ 1) ∧
      (∃ i ∈ I, t i = 1) ∧ z = vecFsum I (fun i ↦ t i • x i)} := rfl
theorem orthantComboSet_eq_sup' {ι : Type*} {n : ℕ} {I : Finset ι} (hI : I.Nonempty)
    (x : ι → Fin n → ℝ) : orthantComboSet I x = {z | ∃ t : ι → ℝ, (∀ i ∈ I, 0 ≤ t i) ∧
      I.sup' hI t = 1 ∧ z = vecFsum I (fun i ↦ t i • x i)} := by
  ext z; simp only [orthantComboSet_def, mem_ofPred_eq]
  refine ⟨fun ⟨t, ht0, ht1, ⟨i₀, hi₀, hti₀⟩, hz⟩ ↦ ⟨t, ht0,
      le_antisymm (Finset.sup'_le hI t ht1) (hti₀ ▸ Finset.le_sup' t hi₀), hz⟩,
    fun ⟨t, ht0, hsup, hz⟩ ↦ let ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hI t
      ⟨t, ht0, fun i hi ↦ hsup ▸ Finset.le_sup' t hi, ⟨i₀, hi₀, hi₀_eq.symm.trans hsup⟩, hz⟩⟩
private lemma tendsto_realOddRoot_const_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ realOddRoot p c) atTop (𝓝 1) := by
  have hexp : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (2 * (p : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have hrpow := (tendsto_const_nhds (x := c)).rpow hexp (Or.inl hc.ne')
  rw [Real.rpow_zero] at hrpow; exact hrpow.congr fun p ↦ (realOddRoot_of_nonneg hc.le).symm
private lemma tendsto_realOddRoot_one_of_bounded {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {u : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hbound : ∀ᶠ k in atTop, a ≤ u k ∧ u k ≤ b) :
    Tendsto (fun k ↦ realOddRoot (φ k) (u k)) atTop (𝓝 1) :=
  have hb : 0 < b := ha.trans_le (let ⟨_, hk⟩ := hbound.exists; hk.1.trans hk.2)
  tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_realOddRoot_const_one ha).comp hφ)
    ((tendsto_realOddRoot_const_one hb).comp hφ)
    (hbound.mono fun k ⟨hle, _⟩ ↦ (realOddRoot_le_realOddRoot_iff (φ k)).mpr hle)
    (hbound.mono fun k ⟨_, hle⟩ ↦ (realOddRoot_le_realOddRoot_iff (φ k)).mpr hle)
/-- Every algebraic orthant combination lies in the Kuratowski lower limit of `Co^p(x '' I)`. -/
theorem orthantComboSet_subset_seqSetLiminf {ι : Type*} {n : ℕ} (I : Finset ι)
    (x : ι → Fin n → ℝ) : orthantComboSet I x ⊆
      TopologicalSpace.seqSetLiminf (fun p ↦ phiConvexHull p (x '' (I : Set ι))) := by
  intro z ⟨t, ht0, ht1, ⟨i₀, hi₀, hti₀⟩, hz⟩
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  let s : ℕ → ℝ := fun p ↦ phiFinsetSum p I t
  have hs_pos (p : ℕ) : 0 < s p := zero_lt_one.trans_le <| by
    dsimp only [s]; rw [phiFinsetSum_def, ← realOddRoot_one p, realOddRoot_le_realOddRoot_iff]
    simpa [hti₀] using Finset.single_le_sum (fun i hi ↦ realOddPow_nonneg_of p (ht0 i hi)) hi₀
  have hfsum : fsum I t = 1 := (fsum_of_nonneg ⟨i₀, hi₀⟩ ht0).trans <|
    le_antisymm (Finset.sup'_le ⟨i₀, hi₀⟩ t ht1) (hti₀ ▸ Finset.le_sup' t hi₀)
  refine ⟨fun p ↦ (1 / s p) • vecPhiFinsetSum p I (fun i ↦ t i • x i), ?_,
    Eventually.of_forall fun p ↦ (mem_phiConvexHull_image_iff p I x).mpr
      ⟨fun i ↦ t i / s p, fun i hi ↦ div_nonneg (ht0 i hi) (hs_pos p).le, ?_, ?_⟩⟩
  · rw [hz]; have hlim := ((hfsum ▸ tendsto_phiFinsetSum_fsum I t).inv₀ one_ne_zero).smul
      (tendsto_vecPhiFinsetSum_vecFsum I (fun i ↦ t i • x i))
    rw [inv_one, one_smul] at hlim; simpa only [s, one_div] using hlim
  · rw [show (fun i ↦ t i / s p) = (fun i ↦ (1 / s p) * t i) by ext i; ring, ← mul_phiFinsetSum]
    exact one_div_mul_cancel (hs_pos p).ne'
  · ext k; dsimp only; rw [Pi.smul_apply, smul_eq_mul, vecPhiFinsetSum_apply, mul_phiFinsetSum]
    exact phiFinsetSum_congr p fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
private lemma tendsto_phiFinsetSum_of_tendsto {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {f : ℕ → ι → ℝ} {f₀ : ι → ℝ}
    (hf0 : ∀ k, ∀ i ∈ I, 0 ≤ f k i) (hlim : ∀ i ∈ I, Tendsto (fun k ↦ f k i) atTop (𝓝 (f₀ i))) :
    Tendsto (fun k ↦ phiFinsetSum (φ k) I (f k)) atTop (𝓝 (I.sup' hI f₀)) := by
  let M : ℕ → ℝ := fun k ↦ I.sup' hI (f k)
  have hM : Tendsto M atTop (𝓝 (I.sup' hI f₀)) := Filter.Tendsto.finset_sup'_nhds_apply hI hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hM
    (by simpa only [Function.comp_apply, one_mul] using
      ((tendsto_realOddRoot_const_one (Nat.cast_pos.mpr hI.card_pos)).comp hφ).mul hM)
    (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
  · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hI (f k)
    dsimp only [M]; rw [hi₀_eq, phiFinsetSum_def, ← realOddRoot_realOddPow (φ k) (f k i₀),
      realOddRoot_le_realOddRoot_iff]
    exact Finset.single_le_sum (fun i hi ↦ realOddPow_nonneg_of (φ k) (hf0 k i hi)) hi₀
  · rw [phiFinsetSum_def, ← realOddRoot_realOddPow (φ k) (M k), ← realOddRoot_mul,
      realOddRoot_le_realOddRoot_iff, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi ↦ (realOddPow_le_realOddPow_iff (φ k)).mpr
      (Finset.le_sup' (f k) hi)
/-- When `x '' I` lies in a single closed orthant, the Kuratowski upper limit of `Co^p(x '' I)`
is contained in `orthantComboSet I x`. -/
theorem seqSetLimsup_subset_orthantComboSet_of_orthant {ι : Type*} {n : ℕ} {I : Finset ι}
    (hI : I.Nonempty) {x : ι → Fin n → ℝ}
    (horth : ∀ k : Fin n, (∀ i ∈ I, 0 ≤ x i k) ∨ (∀ i ∈ I, x i k ≤ 0)) :
    TopologicalSpace.seqSetLimsup (fun p ↦ phiConvexHull p (x '' (I : Set ι))) ⊆
      orthantComboSet I x := by
  classical
  intro z hz
  obtain ⟨φ, u, hφ, hu_lim, hu_mem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hz
  choose t ht0 htsum hu_eq using fun k ↦ (mem_phiConvexHull_image_iff (φ k) I x).mp (hu_mem k)
  have ht_le (k : ℕ) {i : ι} (hi : i ∈ I) : t k i ≤ 1 := (realOddPow_le_realOddPow_iff (φ k)).mp
    ((Finset.single_le_sum (fun j hj ↦ realOddPow_nonneg_of (φ k) (ht0 k j hj)) hi).trans_eq
      (by rw [← realOddPow_phiFinsetSum, htsum k, realOddPow_one]))
  obtain ⟨t₀, ht₀_mem, ψ, hψ_mono, ht_lim⟩ :=
    (isCompact_univ_pi fun _ : I ↦ isCompact_Icc).tendsto_subseq (x := fun k i ↦ t k i.1)
      fun k i _ ↦ ⟨ht0 k i.1 i.2, ht_le k i.2⟩
  let tLim : ι → ℝ := fun i ↦ if hi : i ∈ I then t₀ ⟨i, hi⟩ else 0
  have htLim0 {i : ι} (hi : i ∈ I) : 0 ≤ tLim i := by
    dsimp only [tLim]; rw [dite_eq_left hi]; exact (ht₀_mem ⟨i, hi⟩ trivial).1
  have htLim_c {i : ι} (hi : i ∈ I) : Tendsto (fun k ↦ t (ψ k) i) atTop (𝓝 (tLim i)) := by
    dsimp only [tLim]; rw [dite_eq_left hi]
    exact (continuous_apply ⟨i, hi⟩).continuousAt.tendsto.comp ht_lim
  have hφψ := (hφ.comp hψ_mono).tendsto_atTop
  have hsup_eq : I.sup' hI tLim = 1 := tendsto_nhds_unique
    (tendsto_phiFinsetSum_of_tendsto hI hφψ (fun k i hi ↦ ht0 (ψ k) i hi) fun _ hi ↦ htLim_c hi)
    (tendsto_const_nhds.congr fun k ↦ (htsum (ψ k)).symm)
  refine (orthantComboSet_eq_sup' hI x).symm ▸ ⟨tLim, fun _ hi ↦ htLim0 hi, hsup_eq, ?_⟩; ext j
  have hu_j : Tendsto (fun k ↦ u (ψ k) j) atTop (𝓝 (z j)) :=
    ((continuous_apply j).continuousAt.tendsto.comp hu_lim).comp hψ_mono.tendsto_atTop
  have hnn (y : ι → ℝ) (hy : ∀ i ∈ I, 0 ≤ y i) :
      Tendsto (fun k ↦ phiFinsetSum (φ (ψ k)) I (fun i ↦ t (ψ k) i * y i)) atTop
        (𝓝 (fsum I (fun i ↦ tLim i * y i))) :=
    (fsum_of_nonneg hI fun i hi ↦ mul_nonneg (htLim0 hi) (hy i hi)).symm ▸
      tendsto_phiFinsetSum_of_tendsto hI hφψ
        (fun k i hi ↦ mul_nonneg (ht0 (ψ k) i hi) (hy i hi))
        fun i hi ↦ (htLim_c hi).mul tendsto_const_nhds
  refine tendsto_nhds_unique hu_j ((horth j).elim (fun hn ↦ (hnn _ hn).congr fun k ↦ by
      rw [hu_eq (ψ k), vecPhiFinsetSum_apply]; exact phiFinsetSum_congr _ fun _ _ ↦ rfl)
    fun hnp ↦ ?_); have hneg := (hnn (fun i ↦ -x i j) fun i hi ↦ neg_nonneg.mpr (hnp i hi)).neg
  rw [neg_fsum, show fsum I (fun i ↦ -(tLim i * -x i j)) = vecFsum I (fun i ↦ tLim i • x i) j
    by rw [vecFsum_apply]; exact fsum_congr fun _ _ ↦ by simp [Pi.smul_apply]] at hneg
  exact hneg.congr fun k ↦ by
    rw [neg_phiFinsetSum, hu_eq (ψ k), vecPhiFinsetSum_apply]
    exact phiFinsetSum_congr _ fun i _ ↦ by simp [mul_neg]
/-- In any single closed orthant, `Li_{p → ∞} Co^p(x '' I) = orthantComboSet I x`. -/
theorem seqSetLiminf_phiConvexHull_orthant {ι : Type*} {n : ℕ} {I : Finset ι} (hI : I.Nonempty)
    {x : ι → Fin n → ℝ} (horth : ∀ k : Fin n, (∀ i ∈ I, 0 ≤ x i k) ∨ (∀ i ∈ I, x i k ≤ 0)) :
    TopologicalSpace.seqSetLiminf (fun p ↦ phiConvexHull p (x '' (I : Set ι))) =
      orthantComboSet I x :=
  subset_antisymm ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _).trans
    (seqSetLimsup_subset_orthantComboSet_of_orthant hI horth))
    (orthantComboSet_subset_seqSetLiminf I x)
/-- In any single closed orthant, `Co^∞(x '' I) = orthantComboSet I x`. -/
theorem seqSetLimsup_phiConvexHull_orthant {ι : Type*} {n : ℕ} {I : Finset ι} (hI : I.Nonempty)
    {x : ι → Fin n → ℝ} (horth : ∀ k : Fin n, (∀ i ∈ I, 0 ≤ x i k) ∨ (∀ i ∈ I, x i k ≤ 0)) :
    bConvexHull (x '' (I : Set ι)) = orthantComboSet I x :=
  subset_antisymm (seqSetLimsup_subset_orthantComboSet_of_orthant hI horth)
    ((orthantComboSet_subset_seqSetLiminf I x).trans
      (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _))
/-- Specialization to the nonnegative orthant `ℝ_+^n`:
`⨆⊞_{i ∈ I} t i • x i = ⋁_{i ∈ I} t i • x i`. -/
theorem vecFsum_nonneg_eq_sup' {ι : Type*} {n : ℕ} {I : Finset ι} (hI : I.Nonempty)
    {x : ι → Fin n → ℝ} (hx : ∀ i ∈ I, ∀ k : Fin n, 0 ≤ x i k)
    {t : ι → ℝ} (ht : ∀ i ∈ I, 0 ≤ t i) (k : Fin n) :
    vecFsum I (fun i ↦ t i • x i) k = I.sup' hI (fun i ↦ t i * x i k) := by
  rw [vecFsum_apply]; exact fsum_of_nonneg hI fun i hi ↦ mul_nonneg (ht i hi) (hx i hi k)
/-- Idempotent symmetric convexity of `C ⊆ Fin n → ℝ`: `x ⊞ t • y ∈ C` for `x, y ∈ C`,
`t ∈ [0, 1]`. -/
def IsIdempotentSymmConvex {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, vecBoxplus x (t • y) ∈ C
theorem IsIdempotentSymmConvex_def {n : ℕ} (C : Set (Fin n → ℝ)) : IsIdempotentSymmConvex C ↔
    ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, vecBoxplus x (t • y) ∈ C := Iff.rfl
/-- Four-parameter algebraic segment `Co^∞(x, y)` (Eq. `\eqref{fond2}`). -/
noncomputable def boxSegment {n : ℕ} (x y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∃ t r s w : ℝ, 0 ≤ t ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ w ∧
    max (max t r) (max s w) = 1 ∧ z = vecBoxplus4 (t • x) (r • x) (s • y) (w • y)}
theorem boxSegment_def {n : ℕ} (x y : Fin n → ℝ) : boxSegment x y =
    {z | ∃ t r s w : ℝ, 0 ≤ t ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ w ∧
      max (max t r) (max s w) = 1 ∧ z = vecBoxplus4 (t • x) (r • x) (s • y) (w • y)} := rfl
private lemma fsum_fin4_perm (a b c d : ℝ) (σ : Equiv.Perm (Fin 4)) :
    fsum Finset.univ (![a, b, c, d] ∘ σ) = fsum Finset.univ ![a, b, c, d] :=
  tendsto_nhds_unique (tendsto_phiFinsetSum_fsum Finset.univ (![a, b, c, d] ∘ σ)) <| by
    have hsum (p : ℕ) : phiFinsetSum p Finset.univ (![a, b, c, d] ∘ σ) =
        phiFinsetSum p Finset.univ ![a, b, c, d] := by
      rw [phiFinsetSum_def, phiFinsetSum_def]; congr 1
      exact Finset.sum_equiv σ (by simp) fun _ _ ↦ rfl
    simpa only [hsum] using tendsto_phiFinsetSum_fsum Finset.univ ![a, b, c, d]
private lemma boxplus4_swap_pairs (a b c d : ℝ) : boxplus4 a b c d = boxplus4 c d a b := by
  have h := fsum_fin4_perm c d a b ⟨![2, 3, 0, 1], ![2, 3, 0, 1],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  rw [boxplus4_def, boxplus4_def, ← h]; exact fsum_congr fun i _ ↦ by fin_cases i <;> rfl
private lemma boxplus4_swap_left (a b c d : ℝ) : boxplus4 a b c d = boxplus4 b a c d := by
  rw [boxplus4_def, boxplus4_def, ← fsum_fin4_perm b a c d (Equiv.swap 0 1)]
  exact fsum_congr fun i _ ↦ by fin_cases i <;> rfl
private lemma boxplus4_swap_right (a b c d : ℝ) : boxplus4 a b c d = boxplus4 a b d c := by
  rw [boxplus4_swap_pairs, boxplus4_swap_left, boxplus4_swap_pairs]
private lemma boxplus4_zero_right (a b : ℝ) : boxplus4 a 0 b 0 = boxplus a b := by
  rw [boxplus4_def, fsum_subset_zero (Finset.subset_univ ({0, 2} : Finset (Fin 4))) fun i _ hni ↦ by
    fin_cases i <;> simp at hni ⊢, fsum_pair (by decide : (0 : Fin 4) ≠ 2)]; rfl
private lemma boxplus4_cancel_first_third (a b d : ℝ) : boxplus4 a b (-a) d = boxplus b d := by
  refine tendsto_nhds_unique (tendsto_phiAdd4_boxplus4 a b (-a) d) ?_
  have h (p : ℕ) : phiAdd p (phiAdd p (phiAdd p a b) (-a)) d = phiAdd p b d := by
    apply realOddPow_injective p; simp only [realOddPow_phiAdd, realOddPow_neg]; ring
  simpa only [h] using tendsto_phiAdd_boxplus b d
/-- Symmetry `boxSegment x y = boxSegment y x`. -/
theorem boxSegment_comm {n : ℕ} (x y : Fin n → ℝ) : boxSegment x y = boxSegment y x := by
  suffices h : ∀ u v : Fin n → ℝ, boxSegment u v ⊆ boxSegment v u from
    subset_antisymm (h x y) (h y x); intro u v z ⟨t, r, s, w, ht, hr, hs, hw, hmax, hz⟩
  exact ⟨s, w, t, r, hs, hw, ht, hr, by rw [max_comm, hmax], funext fun i ↦ by
    rw [hz, vecBoxplus4_apply, vecBoxplus4_apply, boxplus4_swap_pairs]⟩
theorem left_mem_boxSegment {n : ℕ} (x y : Fin n → ℝ) : x ∈ boxSegment x y :=
  ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num,
    funext fun i ↦ by simp [boxplus4_zero_right]⟩
theorem right_mem_boxSegment {n : ℕ} (x y : Fin n → ℝ) : y ∈ boxSegment x y :=
  boxSegment_comm x y ▸ left_mem_boxSegment y x
theorem vecBoxplus_smul_mem_boxSegment {n : ℕ} (x y : Fin n → ℝ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : vecBoxplus x (t • y) ∈ boxSegment x y :=
  ⟨1, 0, t, 0, zero_le_one, le_rfl, ht0, le_rfl, by simp [ht1],
    funext fun i ↦ by simp [boxplus4_zero_right]⟩
/-- First half of `Lim_{p → ∞} Co^p({x, y}) = Co^∞(x, y)`: `boxSegment x y ⊆ Li Co^p({x, y})`. -/
theorem boxSegment_subset_seqSetLiminf_phiConvexHull_pair {n : ℕ} (x y : Fin n → ℝ) :
    boxSegment x y ⊆ TopologicalSpace.seqSetLiminf (fun p ↦ phiConvexHull p {x, y}) := by
  intro z ⟨t, r, s, w, ht, hr, hs, hw, hmax, hz⟩
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  let A : ℕ → ℝ := fun p ↦ realOddPow p t + realOddPow p r
  let B : ℕ → ℝ := fun p ↦ realOddPow p s + realOddPow p w; let C : ℕ → ℝ := fun p ↦ A p + B p
  have hC_ge (p : ℕ) : 1 ≤ C p := by
    rcases (show t = 1 ∨ r = 1 ∨ s = 1 ∨ w = 1 by
      rcases max_choice (max t r) (max s w) with h1 | h1 <;> rw [h1] at hmax <;>
        [rcases max_choice t r with h2 | h2; rcases max_choice s w with h2 | h2] <;>
        rw [h2] at hmax <;> simp [hmax]) with rfl | rfl | rfl | rfl <;>
      simp only [C, A, B, realOddPow_one] <;> linarith [realOddPow_nonneg_of p ht,
        realOddPow_nonneg_of p hr, realOddPow_nonneg_of p hs, realOddPow_nonneg_of p hw]
  obtain ⟨⟨ht1, hr1⟩, ⟨hs1, hw1⟩⟩ : (t ≤ 1 ∧ r ≤ 1) ∧ (s ≤ 1 ∧ w ≤ 1) := by
    simpa [max_le_iff] using hmax.le
  have hC_le (p : ℕ) : C p ≤ 4 := by
    dsimp only [C, A, B]; linarith [realOddPow_le_one_of p ht1, realOddPow_le_one_of p hr1,
      realOddPow_le_one_of p hs1, realOddPow_le_one_of p hw1]
  have hC_pos (p : ℕ) : 0 < C p := zero_lt_one.trans_le (hC_ge p)
  refine ⟨fun p ↦ (1 / realOddRoot p (C p)) •
      vecPhiAdd p (vecPhiAdd p (vecPhiAdd p (t • x) (r • x)) (s • y)) (w • y),
    by simpa only [one_div, id_eq, inv_one, one_smul, ← hz] using
      ((tendsto_realOddRoot_one_of_bounded tendsto_id zero_lt_one
        (Eventually.of_forall fun p ↦ ⟨hC_ge p, hC_le p⟩)).inv₀ one_ne_zero).smul
        (tendsto_vecPhiAdd4_vecBoxplus4 (t • x) (r • x) (s • y) (w • y)),
    Eventually.of_forall fun p ↦ (mem_phiConvexHull_pair_iff p).mpr ⟨realOddRoot p (A p / C p),
      realOddRoot p (B p / C p), (realOddRoot_nonneg_iff p).mpr (div_nonneg (add_nonneg
        (realOddPow_nonneg_of p ht) (realOddPow_nonneg_of p hr)) (hC_pos p).le),
      (realOddRoot_nonneg_iff p).mpr (div_nonneg (add_nonneg (realOddPow_nonneg_of p hs)
        (realOddPow_nonneg_of p hw)) (hC_pos p).le), by rw [phiAdd_def, realOddPow_realOddRoot,
        realOddPow_realOddRoot, ← add_div, div_self (hC_pos p).ne', realOddRoot_one],
      funext fun i ↦ realOddPow_injective p <| by
        simp only [Pi.smul_apply, smul_eq_mul, realOddPow_mul, realOddPow_div, realOddPow_one,
          realOddPow_realOddRoot, vecPhiAdd_apply, realOddPow_phiAdd]
        have hCne : C p ≠ 0 := (hC_pos p).ne'; dsimp only [A, B]; field_simp [hCne]; ring⟩⟩
private lemma phiAdd_le_root2_max {p : ℕ} (a b : ℝ) : phiAdd p a b ≤ realOddRoot p 2 * max a b := by
  rw [phiAdd_def, ← realOddRoot_realOddPow p (max a b), ← realOddRoot_mul,
    realOddRoot_le_realOddRoot_iff]
  linarith [(realOddPow_le_realOddPow_iff p).mpr (le_max_left a b),
    (realOddPow_le_realOddPow_iff p).mpr (le_max_right a b)]
private lemma eq_of_abs_eq_not_neg {a b : ℝ} (h1 : |a| = |b|) (h2 : ¬(a = -b ∧ a ≠ 0)) : a = b :=
  (abs_eq_abs.mp h1).elim id fun h ↦ by have ha0 : a = 0 := by_contra fun hn ↦ h2 ⟨h, hn⟩; linarith
private lemma tendsto_phiAdd_of_tendsto_cases {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    (|b| < |a| → Tendsto (fun k ↦ phiAdd (φ k) (u k) (v k)) atTop (𝓝 a)) ∧
    (|a| < |b| → Tendsto (fun k ↦ phiAdd (φ k) (u k) (v k)) atTop (𝓝 b)) ∧
    (a = b → Tendsto (fun k ↦ phiAdd (φ k) (u k) (v k)) atTop (𝓝 a)) := by
  have hgt {u' v' : ℕ → ℝ} {a' b' : ℝ} (hu' : Tendsto u' atTop (𝓝 a'))
      (hv' : Tendsto v' atTop (𝓝 b')) (hlt : |b'| < |a'|) :
      Tendsto (fun k ↦ phiAdd (φ k) (u' k) (v' k)) atTop (𝓝 a') := by
    have ha' : a' ≠ 0 := fun h0 ↦ (abs_nonneg b').not_gt (by simpa [h0] using hlt)
    let r := (|a'| + |b'|) / 2; let θ := (|b'| + r) / (2 * r)
    have hr : 0 < r := by dsimp [r]; linarith [abs_nonneg b', abs_pos.mpr ha']
    have hθ : θ < 1 := by dsimp [θ, r]; rw [div_lt_one (by positivity)]; linarith
    have hev : ∀ᶠ k in atTop, r ≤ |u' k| ∧ |v' k| ≤ (|b'| + r) / 2 :=
      (hu'.abs.eventually (le_mem_nhds (by dsimp [r]; linarith))).and
        (hv'.abs.eventually (ge_mem_nhds (by dsimp [r]; linarith)))
    have h2φ : Tendsto (fun k ↦ 2 * φ k + 1) atTop atTop := tendsto_atTop_atTop.mpr fun m ↦
      (tendsto_atTop_atTop.mp hφ m).imp fun N hN k hk ↦ by have := hN k hk; omega
    let q : ℕ → ℝ := fun k ↦ (v' k / u' k) ^ (2 * φ k + 1)
    have hdiv : Tendsto q atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := θ) (by
          rw [abs_of_nonneg (by dsimp [θ]; positivity)]; exact hθ)).comp h2φ)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hev.mono fun k ⟨huk, hvk⟩ ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_div]; exact pow_le_pow_left₀ (by positivity)
            ((div_le_div₀ (by positivity) hvk hr huk).trans_eq (by dsimp [θ]; rw [div_div])) _))
    have harg : ∀ᶠ k in atTop, (1 : ℝ) / 2 ≤ 1 + q k ∧ 1 + q k ≤ 3 / 2 :=
      (hdiv.eventually (Metric.ball_mem_nhds 0 (half_pos one_pos))).mono fun k hk ↦ by
        rw [Real.dist_eq, sub_zero, abs_lt] at hk; constructor <;> linarith
    have hlim := hu'.mul (tendsto_realOddRoot_one_of_bounded hφ (half_pos one_pos) harg)
    rw [mul_one] at hlim; refine hlim.congr' (hev.mono fun k ⟨huk, _⟩ ↦ ?_)
    have huk_ne : u' k ≠ 0 := abs_pos.mp (hr.trans_le huk); dsimp only
    rw [phiAdd_def, show realOddPow (φ k) (u' k) + realOddPow (φ k) (v' k) =
        realOddPow (φ k) (u' k) * (1 + q k) by
      dsimp only [q]; rw [realOddPow_def, realOddPow_def, div_pow]; field_simp [huk_ne],
      realOddRoot_mul, realOddRoot_realOddPow]
  refine ⟨hgt hu hv, fun hlt ↦ (hgt hv hu hlt).congr fun k ↦ phiAdd_comm (φ k) (v k) (u k),
    fun hab ↦ ?_⟩; subst hab
  have hpos_eq {u' v' : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hu' : Tendsto u' atTop (𝓝 c))
      (hv' : Tendsto v' atTop (𝓝 c)) : Tendsto (fun k ↦ phiAdd (φ k) (u' k) (v' k)) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hu'
      (by simpa only [Function.comp_apply, sup_idem, one_mul] using
        ((tendsto_realOddRoot_const_one two_pos).comp hφ).mul (hu'.sup_nhds hv'))
      ((hv'.eventually (le_mem_nhds hc)).mono fun k hvk ↦ by
        rw [phiAdd_def]; nth_rw 1 [← realOddRoot_realOddPow (φ k) (u' k)]
        rw [realOddRoot_le_realOddRoot_iff]; linarith [realOddPow_nonneg_of (φ k) hvk])
      (Eventually.of_forall fun k ↦ phiAdd_le_root2_max (u' k) (v' k))
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simpa only [neg_neg, ← neg_phiAdd] using (hpos_eq (neg_pos.mpr ha) hu.neg hv.neg).neg
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [Function.comp_apply, abs_zero, sup_idem, mul_zero] using
        ((tendsto_realOddRoot_const_one two_pos).comp hφ).mul (hu.abs.sup_nhds hv.abs))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦
        (Real.norm_eq_abs _).symm ▸ (abs_phiAdd_le _ _ _).trans (phiAdd_le_root2_max _ _)))
  · exact hpos_eq ha hu hv
private lemma eq_boxplus_of_tendsto_phiAdd {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {u v : ℕ → ℝ} {a b w : ℝ} (hw : Tendsto (fun k ↦ phiAdd (φ k) (u k) (v k)) atTop (𝓝 w))
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) (hno : ¬ (a = -b ∧ a ≠ 0)) :
    w = boxplus a b := by
  have hlim := tendsto_phiAdd_of_tendsto_cases hφ hu hv; refine tendsto_nhds_unique hw ?_
  rcases lt_trichotomy |a| |b| with hlt | heq | hgt
  · rw [boxplus_of_abs_lt hlt]; exact hlim.2.1 hlt
  · have hab := eq_of_abs_eq_not_neg heq hno; rw [hab, boxplus_self]; exact hab ▸ hlim.2.2 hab
  · rw [boxplus_of_abs_gt hgt]; exact hlim.1 hgt
private lemma boxplus4_eq_boxplus_of_le_one {a b r d : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hno : ¬ (a = -b ∧ a ≠ 0)) :
    boxplus4 a (r * a) b (d * b) = boxplus a b := by
  have heq (p : ℕ) : phiAdd p (phiAdd p (phiAdd p a (r * a)) b) (d * b) =
      phiAdd p (realOddRoot p (1 + realOddPow p r) * a)
        (realOddRoot p (1 + realOddPow p d) * b) := realOddPow_injective p <| by
    simp only [phiAdd_def, realOddPow_realOddRoot, realOddPow_mul]; ring
  have hlim_mul (s c : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Tendsto (fun p ↦ realOddRoot p (1 + realOddPow p s) * c) atTop (𝓝 c) := by
    simpa only [id_eq, one_mul] using (tendsto_realOddRoot_one_of_bounded tendsto_id zero_lt_one
      (b := 2) (Eventually.of_forall fun p ↦ ⟨by linarith [realOddPow_nonneg_of p hs0],
        by linarith [realOddPow_le_one_of p hs1]⟩)).mul tendsto_const_nhds
  exact eq_boxplus_of_tendsto_phiAdd tendsto_id
    (by simpa only [heq, id_eq] using tendsto_phiAdd4_boxplus4 a (r * a) b (d * b))
    (hlim_mul r a hr0 hr1) (hlim_mul d b hd0 hd1) hno
private lemma div_or_zero_spec {w s : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (hws : w ≤ s) :
    let d := if s = 0 then 0 else w / s; 0 ≤ d ∧ d ≤ 1 ∧ ∀ v : ℝ, w * v = d * (s * v) := by
  dsimp only; split_ifs with hs0
  · rw [hs0] at hws; rw [le_antisymm hws hw]; exact ⟨le_rfl, zero_le_one, fun _ ↦ by simp⟩
  · exact ⟨div_nonneg hw hs, (div_le_one (lt_of_le_of_ne hs (Ne.symm hs0))).mpr hws,
      fun v ↦ by field_simp [hs0]⟩
private noncomputable def boxLerp (u v c : ℝ) : ℝ := if u = -v ∧ u ≠ 0 then c * u else boxplus u v
private noncomputable def boxNormal {n : ℕ} (x y : Fin n → ℝ) (a b c : ℝ) : Fin n → ℝ :=
  fun i ↦ boxLerp (a * x i) (b * y i) c
private lemma boxLerp_of_neg_ne {u v c : ℝ} (h : u = -v ∧ u ≠ 0) : boxLerp u v c = c * u :=
  ite_eq_left_iff.mpr fun h0 ↦ absurd h h0
private lemma boxLerp_of_not_neg_ne {u v c : ℝ} (h : ¬(u = -v ∧ u ≠ 0)) :
    boxLerp u v c = boxplus u v := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h
private lemma boxLerp_swap (u v c : ℝ) : boxLerp u v c = boxLerp v u (-c) := by
  by_cases h1 : u = -v ∧ u ≠ 0
  · rw [boxLerp_of_neg_ne h1, boxLerp_of_neg_ne ⟨by linarith, fun _ ↦ h1.2 (by linarith)⟩,
      h1.1]; ring
  · rw [boxLerp_of_not_neg_ne h1, boxLerp_of_not_neg_ne fun h ↦ h1 ⟨by linarith,
      fun _ ↦ h.2 (by linarith)⟩, boxplus_comm]
private lemma boxLerp_mul_nonneg {l : ℝ} (hl : 0 ≤ l) (u v c : ℝ) :
    l * boxLerp u v c = boxLerp (l * u) (l * v) c := by
  rcases hl.eq_or_lt with rfl | hl_pos; · simp [boxLerp]
  by_cases h1 : u = -v ∧ u ≠ 0
  · rw [boxLerp_of_neg_ne h1,
      boxLerp_of_neg_ne ⟨by rw [h1.1, mul_neg], mul_ne_zero hl_pos.ne' h1.2⟩]; ring
  · rw [boxLerp_of_not_neg_ne h1, boxLerp_of_not_neg_ne fun h ↦ h1 ⟨mul_left_cancel₀
      hl_pos.ne' (by linarith [h.1]), fun h0 ↦ h.2 (by rw [h0, mul_zero])⟩, mul_boxplus]
private lemma abs_boxLerp_le {u v c : ℝ} (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    |boxLerp u v c| ≤ max |u| |v| := by
  by_cases h : u = -v ∧ u ≠ 0
  · rw [boxLerp_of_neg_ne h, abs_mul]
    exact le_max_of_le_left (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hc0, hc1⟩))
  · rw [boxLerp_of_not_neg_ne h]
    exact (abs_boxplus_le u v).trans_eq (boxplus_of_nonneg (abs_nonneg _) (abs_nonneg _))
private lemma boxLerp_eq_boxplus4 {u v r d : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : boxplus4 u (r * u) v (d * v) = boxLerp u v (boxplus r (-d)) := by
  by_cases h : u = -v ∧ u ≠ 0
  · rw [boxLerp_of_neg_ne h, show v = -u by linarith [h.1], boxplus4_cancel_first_third,
      show r * u = u * r by ring, show d * -u = u * (-d) by ring, ← mul_boxplus, mul_comm]
  · rw [boxLerp_of_not_neg_ne h]; exact boxplus4_eq_boxplus_of_le_one hr0 hr1 hd0 hd1 h
private lemma boxNormal_swap {n : ℕ} (x y : Fin n → ℝ) (a b c : ℝ) :
    boxNormal x y a b c = boxNormal y x b a (-c) := funext fun _ ↦ boxLerp_swap _ _ c
private lemma boxNormal_mem_boxSegment_left {n : ℕ} (x y : Fin n → ℝ) {b c : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    boxNormal x y 1 b c ∈ boxSegment x y := by
  rcases le_or_gt 0 c with hc | hc
  · refine ⟨1, c, b, 0, zero_le_one, hc, hb0, le_rfl, by simp [hc1, hb1], funext fun i ↦ ?_⟩
    simpa [boxNormal, zero_mul, neg_zero, boxplus_zero] using
      (boxLerp_eq_boxplus4 (u := x i) (v := b * y i) hc hc1 le_rfl zero_le_one).symm
  · have hnc0 : 0 ≤ -c := neg_nonneg.mpr hc.le; have hnc1 : -c ≤ 1 := by linarith
    refine ⟨1, 0, b, (-c) * b, zero_le_one, le_rfl, hb0, mul_nonneg hnc0 hb0, by
        rw [max_eq_left zero_le_one, max_eq_left
          (max_le hb1 ((mul_le_of_le_one_left hb0 hnc1).trans hb1))], funext fun i ↦ ?_⟩
    simpa [boxNormal, zero_mul, zero_boxplus, neg_neg, mul_assoc] using
      (boxLerp_eq_boxplus4 (u := x i) (v := b * y i) le_rfl zero_le_one hnc0 hnc1).symm
private lemma boxNormal_mem_boxSegment {n : ℕ} (x y : Fin n → ℝ) {a b c : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hmax : max a b = 1) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    boxNormal x y a b c ∈ boxSegment x y := by
  rcases max_choice a b with h | h <;> rw [hmax] at h
  · rw [← h]; exact boxNormal_mem_boxSegment_left x y hb0 hb1 hc0 hc1
  · rw [← h, boxNormal_swap, boxSegment_comm]
    exact boxNormal_mem_boxSegment_left y x ha0 ha1 (by linarith) (by linarith)
private lemma vecBoxplus4_swap_pairs {n : ℕ} (a b c d : Fin n → ℝ) : vecBoxplus4 a b c d =
    vecBoxplus4 c d a b := funext fun _ ↦ by simp only [vecBoxplus4_apply, boxplus4_swap_pairs]
private lemma vecBoxplus4_swap_left {n : ℕ} (a b c d : Fin n → ℝ) : vecBoxplus4 a b c d =
    vecBoxplus4 b a c d := funext fun _ ↦ by simp only [vecBoxplus4_apply, boxplus4_swap_left]
private lemma vecBoxplus4_swap_right {n : ℕ} (a b c d : Fin n → ℝ) : vecBoxplus4 a b c d =
    vecBoxplus4 a b d c := funext fun _ ↦ by simp only [vecBoxplus4_apply, boxplus4_swap_right]
private lemma vecBoxplus4_reorder_boxSegment {n : ℕ}
    {P : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop}
    (hP : ∀ u v t r s w, 0 ≤ r → 0 ≤ s → 0 ≤ w → r ≤ t → w ≤ s →
      max t r = 1 → max s w ≤ 1 → P u v t r s w)
    (hswap_pair : ∀ u v t r s w, P v u s w t r → P u v t r s w)
    (hswap_l : ∀ u v t r s w, P u v r t s w → P u v t r s w)
    (hswap_r : ∀ u v t r s w, P u v t r w s → P u v t r s w)
    {x y : Fin n → ℝ} {t r s w : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hmax : max (max t r) (max s w) = 1) : P x y t r s w := by
  have hred (u v : Fin n → ℝ) {t' r' s' w' : ℝ} (ht' : 0 ≤ t') (hr' : 0 ≤ r') (hs' : 0 ≤ s')
      (hw' : 0 ≤ w') (h1 : max t' r' = 1) (h2 : max s' w' ≤ 1) : P u v t' r' s' w' := by
    rcases le_total r' t' with htr | hrt <;> rcases le_total w' s' with hsw | hws
    · exact hP u v t' r' s' w' hr' hs' hw' htr hsw h1 h2
    · exact hswap_r _ _ _ _ _ _ (hP u v t' r' w' s' hr' hw' hs' htr hws h1 (by rwa [max_comm]))
    · exact hswap_l _ _ _ _ _ _ (hP u v r' t' s' w' ht' hs' hw' hrt hsw (by rwa [max_comm]) h2)
    · exact hswap_l _ _ _ _ _ _ (hswap_r _ _ _ _ _ _
        (hP u v r' t' w' s' ht' hw' hs' hrt hws (by rwa [max_comm]) (by rwa [max_comm])))
  rcases max_choice (max t r) (max s w) with h1 | h2
  · exact hred x y ht hr hs hw (h1.symm.trans hmax) ((le_max_right _ _).trans hmax.le)
  · exact hswap_pair _ _ _ _ _ _
      (hred y x hs hw ht hr (h2.symm.trans hmax) ((le_max_left _ _).trans hmax.le))
private lemma mem_boxSegment_iff_exists_boxNormal {n : ℕ} {x y z : Fin n → ℝ} :
    z ∈ boxSegment x y ↔ ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      max a b = 1 ∧ -1 ≤ c ∧ c ≤ 1 ∧ z = boxNormal x y a b c := by
  refine ⟨fun ⟨t, r, s, w, ht, hr, hs, hw, hmax, hz⟩ ↦ ?_, fun ⟨a, b, c, ha0, ha1, hb0, hb1,
    hmax, hc0, hc1, hz⟩ ↦ hz ▸ boxNormal_mem_boxSegment x y ha0 ha1 hb0 hb1 hmax hc0 hc1⟩
  refine vecBoxplus4_reorder_boxSegment
    (P := fun u v t' r' s' w' ↦ z = vecBoxplus4 (t' • u) (r' • u) (s' • v) (w' • v) →
      ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ max a b = 1 ∧ -1 ≤ c ∧ c ≤ 1 ∧
        z = boxNormal u v a b c) (fun u v t' r' s' w' hr' hs' hw' htr hsw htr1 hsw1 hzu ↦ ?_)
    (fun u v t' r' s' w' h hzu ↦ by
      obtain ⟨a, b, c, ha0, ha1, hb0, hb1, hm, hc0, hc1, hze⟩ :=
        h (hzu.trans (vecBoxplus4_swap_pairs _ _ _ _))
      exact ⟨b, a, -c, hb0, hb1, ha0, ha1, by rw [max_comm, hm], by linarith, by linarith,
        by rw [hze, boxNormal_swap]⟩)
    (fun _ _ _ _ _ _ h hzu ↦ h (hzu.trans (vecBoxplus4_swap_left _ _ _ _)))
    (fun _ _ _ _ _ _ h hzu ↦ h (hzu.trans (vecBoxplus4_swap_right _ _ _ _))) ht hr hs hw hmax hz
  have ht1 : t' = 1 := by rwa [max_eq_left htr] at htr1
  have hs1 : s' ≤ 1 := (le_max_left s' w').trans hsw1; subst ht1
  let d := if s' = 0 then 0 else w' / s'; have hd := div_or_zero_spec hs' hw' hsw
  have hc_abs : |boxplus r' (-d)| ≤ 1 := (abs_boxplus_le r' (-d)).trans <| by
    rw [boxplus_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_of_nonneg hr', abs_neg,
      abs_of_nonneg hd.1]; exact max_le htr hd.2.1
  refine ⟨1, s', boxplus r' (-d), zero_le_one, le_rfl, hs', hs1, max_eq_left hs1,
    (abs_le.mp hc_abs).1, (abs_le.mp hc_abs).2, funext fun i ↦ ?_⟩
  simp only [hzu, vecBoxplus4_apply, boxNormal, one_mul, Pi.smul_apply, smul_eq_mul]
  rw [hd.2.2 (v i)]; exact boxLerp_eq_boxplus4 hr' htr hd.1 hd.2.1
/-- Second half of `Lim_{p → ∞} Co^p({x, y}) = Co^∞(x, y)`: `Ls Co^p({x, y}) ⊆ boxSegment x y`. -/
theorem seqSetLimsup_phiConvexHull_pair_subset_boxSegment {n : ℕ} (x y : Fin n → ℝ) :
    TopologicalSpace.seqSetLimsup (fun p ↦ phiConvexHull p {x, y}) ⊆ boxSegment x y := by
  intro z hz
  obtain ⟨φ, u, hφ, hu_lim, hu_mem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hz
  choose α β hα0 hβ0 hsum hu_eq using fun k ↦ (mem_phiConvexHull_pair_iff (φ k)).mp (hu_mem k)
  have hpow1 (k : ℕ) : realOddPow (φ k) (α k) + realOddPow (φ k) (β k) = 1 := by
    rw [← realOddPow_phiAdd (φ k), hsum k, realOddPow_one]
  have hα_le (k : ℕ) : α k ≤ 1 := (realOddPow_le_realOddPow_iff (φ k)).mp <| by
    rw [realOddPow_one]; linarith [hpow1 k, realOddPow_nonneg_of (φ k) (hβ0 k)]
  have hβ_le (k : ℕ) : β k ≤ 1 := (realOddPow_le_realOddPow_iff (φ k)).mp <| by
    rw [realOddPow_one]; linarith [hpow1 k, realOddPow_nonneg_of (φ k) (hα0 k)]
  obtain ⟨⟨α₀, β₀⟩, ⟨⟨hα₀_0, hα₀_1⟩, ⟨hβ₀_0, hβ₀_1⟩⟩, ψ, hψ_mono, hpair_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun k ↦ (α k, β k)) fun k ↦
      ⟨⟨hα0 k, hα_le k⟩, ⟨hβ0 k, hβ_le k⟩⟩
  have hα_lim := continuous_fst.continuousAt.tendsto.comp hpair_lim
  have hβ_lim := continuous_snd.continuousAt.tendsto.comp hpair_lim
  have hmax_lim : max α₀ β₀ = 1 := tendsto_nhds_unique (hα_lim.sup_nhds hβ_lim)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le ((tendsto_realOddRoot_const_one
      (half_pos one_pos)).comp (hφ.comp hψ_mono).tendsto_atTop) tendsto_const_nhds (fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [← realOddRoot_realOddPow (φ (ψ k)) (max _ _), realOddRoot_le_realOddRoot_iff]
        linarith [hpow1 (ψ k), (realOddPow_le_realOddPow_iff (φ (ψ k))).mpr (le_max_left (α (ψ k))
          (β (ψ k))), (realOddPow_le_realOddPow_iff (φ (ψ k))).mpr (le_max_right (α (ψ k))
          (β (ψ k)))]) fun k ↦ max_le (hα_le _) (hβ_le _))
  suffices hleft : ∀ (x' y' z' : Fin n → ℝ) (α' β' : ℕ → ℝ) (β'_lim : ℝ), 0 ≤ β'_lim → β'_lim ≤ 1 →
      Tendsto (fun m ↦ vecPhiAdd (φ (ψ m)) (α' m • x') (β' m • y')) atTop (𝓝 z') →
      (∀ k, 0 ≤ α' k ∧ α' k ≤ 1 ∧ 0 ≤ β' k) →
      Tendsto α' atTop (𝓝 1) → Tendsto β' atTop (𝓝 β'_lim) → z' ∈ boxSegment x' y' by
    rcases max_choice α₀ β₀ with h | h <;> rw [hmax_lim] at h
    · exact hleft x y z (α ∘ ψ) (β ∘ ψ) β₀ hβ₀_0 hβ₀_1 ((hu_lim.comp hψ_mono.tendsto_atTop).congr
        fun k ↦ by simp [hu_eq (ψ k)]) (fun k ↦ ⟨hα0 _, hα_le _, hβ0 _⟩) (h ▸ hα_lim) hβ_lim
    · rw [boxSegment_comm]; exact hleft y x z (β ∘ ψ) (α ∘ ψ) α₀ hα₀_0 hα₀_1
        ((hu_lim.comp hψ_mono.tendsto_atTop).congr fun k ↦ by simp [hu_eq (ψ k), vecPhiAdd_comm])
        (fun k ↦ ⟨hβ0 _, hβ_le _, hα0 _⟩) (h ▸ hβ_lim) hα_lim
  intro x' y' z' α' β' β'_lim hβ0' hβ1' hz_lim hbounds hα_one hβ_one
  have hz_coord (i : Fin n) : Tendsto (fun k ↦ phiAdd (φ (ψ k)) (α' k * x' i) (β' k * y' i))
      atTop (𝓝 (z' i)) :=
    ((continuous_apply i).continuousAt.tendsto.comp hz_lim).congr fun k ↦ by simp [vecPhiAdd_apply]
  rcases eq_or_lt_of_le hβ0' with rfl | hβ_pos
  · refine (show z' = x' from funext fun i ↦ ?_) ▸ left_mem_boxSegment x' y'
    rw [← boxplus_zero (x' i)]
    exact eq_boxplus_of_tendsto_phiAdd (hφ.comp hψ_mono).tendsto_atTop (hz_coord i)
      (by simpa only [one_mul] using hα_one.mul (tendsto_const_nhds (x := x' i)))
      (by simpa only [zero_mul] using hβ_one.mul (tendsto_const_nhds (x := y' i))) (by simp)
  · obtain ⟨c, hc0, hc1, hmatch⟩ : ∃ c : ℝ, -1 ≤ c ∧ c ≤ 1 ∧
        ∀ i : Fin n, x' i = -(β'_lim * y' i) ∧ x' i ≠ 0 → z' i = c * x' i := by
      by_cases hex : ∃ i₀ : Fin n, x' i₀ = -(β'_lim * y' i₀) ∧ x' i₀ ≠ 0
      · obtain ⟨i₀, hi₀_eq, hi₀_ne⟩ := hex
        let ck : ℕ → ℝ := fun k ↦ realOddRoot (φ (ψ k))
          (realOddPow (φ (ψ k)) (α' k) - realOddPow (φ (ψ k)) (β' k / β'_lim))
        have hratio (i : Fin n) (h : x' i = -(β'_lim * y' i) ∧ x' i ≠ 0) (k : ℕ) :
            phiAdd (φ (ψ k)) (α' k * x' i) (β' k * y' i) / x' i = ck k := by
          have hyi : y' i = -x' i / β'_lim := by field_simp [hβ_pos.ne']; linarith [h.1]
          rw [← realOddRoot_realOddPow (φ (ψ k)) (x' i), phiAdd_def, ← realOddRoot_div,
            realOddRoot_realOddPow]; congr 1
          simp_rw [hyi, realOddPow_mul, realOddPow_div, realOddPow_neg]
          field_simp [h.2, hβ_pos.ne']; ring
        have hck_lim : Tendsto ck atTop (𝓝 (z' i₀ / x' i₀)) :=
          ((hz_coord i₀).div_const (x' i₀)).congr fun k ↦ hratio i₀ ⟨hi₀_eq, hi₀_ne⟩ k
        refine ⟨_, le_of_tendsto_of_tendsto (by simpa only [div_self hβ_pos.ne'] using
            (hβ_one.div_const β'_lim).neg) hck_lim (Eventually.of_forall fun k ↦ by
              rw [← realOddRoot_realOddPow (φ (ψ k)) (β' k / β'_lim), ← realOddRoot_neg,
                realOddRoot_le_realOddRoot_iff]
              linarith [realOddPow_nonneg_of (φ (ψ k)) (hbounds k).1]),
          le_of_tendsto hck_lim (Eventually.of_forall fun k ↦ by
            rw [← realOddRoot_one (φ (ψ k)), realOddRoot_le_realOddRoot_iff]
            linarith [realOddPow_le_one_of (φ (ψ k)) (hbounds k).2.1,
              realOddPow_nonneg_of (φ (ψ k)) (div_nonneg (hbounds k).2.2 hβ_pos.le)]),
          fun i hcond ↦ (div_eq_iff hcond.2).mp (tendsto_nhds_unique
            ((hz_coord i).div_const (x' i)) (hck_lim.congr fun k ↦ (hratio i hcond k).symm))⟩
      · exact ⟨0, by norm_num, zero_le_one, fun i h ↦ absurd ⟨i, h⟩ hex⟩
    refine (show z' = boxNormal x' y' 1 β'_lim c from funext fun i ↦ ?_) ▸
      boxNormal_mem_boxSegment_left x' y' hβ0' hβ1' hc0 hc1
    simp only [boxNormal, one_mul]; by_cases hcond : x' i = -(β'_lim * y' i) ∧ x' i ≠ 0
    · rw [boxLerp_of_neg_ne hcond]; exact hmatch i hcond
    · rw [boxLerp_of_not_neg_ne hcond]
      exact eq_boxplus_of_tendsto_phiAdd (hφ.comp hψ_mono).tendsto_atTop (hz_coord i)
        (by simpa only [one_mul] using hα_one.mul (tendsto_const_nhds (x := x' i)))
        (hβ_one.mul (tendsto_const_nhds (x := y' i))) hcond
/-- Kuratowski–Painlevé lower limit of `{Co^p({x, y})}` equals `boxSegment x y`. -/
theorem seqSetLiminf_phiConvexHull_pair_eq_boxSegment {n : ℕ} (x y : Fin n → ℝ) :
    TopologicalSpace.seqSetLiminf (fun p ↦ phiConvexHull p {x, y}) = boxSegment x y :=
  subset_antisymm ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _).trans
    (seqSetLimsup_phiConvexHull_pair_subset_boxSegment x y))
    (boxSegment_subset_seqSetLiminf_phiConvexHull_pair x y)
/-- Kuratowski–Painlevé upper limit `Co^∞({x, y})` equals `boxSegment x y`. -/
theorem seqSetLimsup_phiConvexHull_pair_eq_boxSegment {n : ℕ} (x y : Fin n → ℝ) :
    bConvexHull {x, y} = boxSegment x y :=
  subset_antisymm (seqSetLimsup_phiConvexHull_pair_subset_boxSegment x y)
    ((boxSegment_subset_seqSetLiminf_phiConvexHull_pair x y).trans
      (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _))
private lemma abs_mul_le_of_nonneg_le {r s t : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) :
    |r * t| ≤ |s * t| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (hr0.trans hrs)]; gcongr
private lemma abs_mul_lt_of_nonneg_lt {r s t : ℝ} (hr0 : 0 ≤ r) (hrs : r < s) (hst : s * t ≠ 0) :
    |r * t| < |s * t| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (hr0.trans hrs.le)]
  exact mul_lt_mul_of_pos_right hrs (abs_pos.mpr fun h0 ↦ hst (by simp [h0]))
private lemma boxplus_self_mul {u r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : boxplus u (r * u) = u := by
  rcases eq_or_ne u 0 with rfl | hu0; · simp
  rcases hr1.eq_or_lt with rfl | hlt; · simp
  rw [boxplus_of_abs_gt]; rw [abs_mul, abs_of_nonneg hr0]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hu0) hlt
private lemma mul_eq_zero_of_nonneg_le {a' a x : ℝ} (ha'0 : 0 ≤ a') (ha'a : a' ≤ a)
    (hax0 : a * x = 0) : a' * x = 0 := abs_eq_zero.mp <| le_antisymm
  ((abs_mul_le_of_nonneg_le ha'0 ha'a).trans_eq (by rw [hax0, abs_zero])) (abs_nonneg _)
private lemma boxplus4_pair_assoc {u₀ v₀ r s w : ℝ} (hr : 0 ≤ r) (htr : r ≤ 1) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hsw : w ≤ s) : boxplus4 u₀ (r * u₀) (s * v₀) (w * v₀) =
      boxplus (boxplus (boxplus u₀ (s * v₀)) (r * u₀)) (w * v₀) := by
  by_cases hcond : u₀ = -(s * v₀) ∧ u₀ ≠ 0
  · rw [show s * v₀ = -u₀ by linarith [hcond.1], boxplus4_cancel_first_third,
      boxplus_neg_self, zero_boxplus]
  · have hd := div_or_zero_spec hs hw hsw
    rw [show boxplus4 u₀ (r * u₀) (s * v₀) (w * v₀) = boxplus u₀ (s * v₀) from by
      rw [hd.2.2 v₀]; exact boxplus4_eq_boxplus_of_le_one hr htr hd.1 hd.2.1 hcond]
    have hadd_ne (hne : s * v₀ ≠ 0) : s * v₀ + w * v₀ ≠ 0 := by
      have hspos : 0 < s := lt_of_le_of_ne hs (left_ne_zero_of_mul hne).symm
      rw [← add_mul]; exact mul_ne_zero (by linarith) (right_ne_zero_of_mul hne)
    rcases lt_trichotomy |u₀| |s * v₀| with hlt | heq_abs | hgt
    · have hne : s * v₀ ≠ 0 := fun h0 ↦ (abs_nonneg u₀).not_gt (by simpa [h0] using hlt)
      have hru : |r * u₀| < |s * v₀| :=
        ((abs_mul_le_of_nonneg_le (t := u₀) hr htr).trans_eq (by rw [one_mul])).trans_lt hlt
      rw [boxplus_of_abs_lt hlt, boxplus_of_abs_gt hru]
      exact (boxplus_eq_left_of_le (abs_mul_le_of_nonneg_le hw hsw) (hadd_ne hne)).symm
    · have hu_eq : u₀ = s * v₀ := eq_of_abs_eq_not_neg heq_abs hcond
      rw [← hu_eq, boxplus_self, boxplus_self_mul hr htr, hu_eq]
      exact (eq_or_ne (s * v₀) 0).elim
        (fun h0 ↦ by rw [h0, mul_eq_zero_of_nonneg_le hw hsw h0, boxplus_self])
        fun hne ↦ (boxplus_eq_left_of_le (abs_mul_le_of_nonneg_le hw hsw) (hadd_ne hne)).symm
    · rw [boxplus_of_abs_gt hgt, boxplus_self_mul hr htr]
      exact (boxplus_of_abs_gt ((abs_mul_le_of_nonneg_le hw hsw).trans_lt hgt)).symm
/-- Characterization of idempotent symmetric convexity via `Co^∞(x, y) ⊆ C`. -/
theorem isIdempotentSymmConvex_iff_boxSegment_subset {n : ℕ} (C : Set (Fin n → ℝ)) :
    IsIdempotentSymmConvex C ↔ ∀ x ∈ C, ∀ y ∈ C, boxSegment x y ⊆ C := by
  refine ⟨fun hC x hx y hy z ⟨t, r, s, w, ht, hr, hs, hw, hmax, hz⟩ ↦ hz ▸ ?_,
    fun hsub x hx y hy t ⟨ht0, ht1⟩ ↦ hsub x hx y hy (vecBoxplus_smul_mem_boxSegment x y ht0 ht1)⟩
  refine vecBoxplus4_reorder_boxSegment (P := fun u v t' r' s' w' ↦ u ∈ C → v ∈ C →
      vecBoxplus4 (t' • u) (r' • u) (s' • v) (w' • v) ∈ C)
    (fun u v t' r' s' w' hr' hs' hw' htr hsw htr1 hsw1 hu hv ↦ ?_)
    (fun _ _ _ _ _ _ h hu hv ↦ by rw [vecBoxplus4_swap_pairs]; exact h hv hu)
    (fun _ _ _ _ _ _ h hu hv ↦ by rw [vecBoxplus4_swap_left]; exact h hu hv)
    (fun _ _ _ _ _ _ h hu hv ↦ by rw [vecBoxplus4_swap_right]; exact h hu hv)
    ht hr hs hw hmax hx hy; have ht1 : t' = 1 := by rwa [max_eq_left htr] at htr1
  subst ht1; rw [one_smul, show vecBoxplus4 u (r' • u) (s' • v) (w' • v) =
      vecBoxplus (vecBoxplus (vecBoxplus u (s' • v)) (r' • u)) (w' • v) from funext fun i ↦ by
    simp only [vecBoxplus4_apply, vecBoxplus_apply, Pi.smul_apply, smul_eq_mul]
    exact boxplus4_pair_assoc hr' htr hs' hw' hsw]
  exact hC _ (hC _ (hC u hu v hv s' ⟨hs', (le_max_left s' w').trans hsw1⟩) u hu r' ⟨hr', htr⟩)
    v hv w' ⟨hw', (le_max_right s' w').trans hsw1⟩
private lemma boxLerp_of_eq_left {a a' b b' c' x₀ y₀ : ℝ}
    (hb'0 : 0 ≤ b') (hb'b : b' ≤ b) (heq : a * x₀ = b * y₀) :
    a' = a → boxLerp (a' * x₀) (b' * y₀) c' = a * x₀ := by
  rintro rfl; rcases eq_or_lt_of_le (hb'0.trans hb'b) with rfl | hb_pos
  · rw [le_antisymm hb'b hb'0, zero_mul, heq]; simp [boxLerp]
  · have hmul : b' * y₀ = (b' / b) * (a' * x₀) := by rw [heq]; field_simp [hb_pos.ne']
    rw [boxLerp_of_not_neg_ne fun ⟨h1, h2⟩ ↦ h2 ((mul_eq_zero.mp (by
        rw [hmul] at h1; linarith : (1 + b' / b) * (a' * x₀) = 0)).resolve_left (by positivity)),
      hmul]; exact boxplus_self_mul (div_nonneg hb'0 hb_pos.le) ((div_le_one hb_pos).mpr hb'b)
private lemma boxplus_boxLerp_of_not_opp {a₁ a₂ b₁ b₂ c₁ c₂ x₀ y₀ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂) (hb₁0 : 0 ≤ b₁) (hb₂0 : 0 ≤ b₂)
    (hc₁0 : -1 ≤ c₁) (hc₁1 : c₁ ≤ 1) (hc₂0 : -1 ≤ c₂) (hc₂1 : c₂ ≤ 1)
    (hcase : max a₁ a₂ * x₀ = max b₁ b₂ * y₀ ∨ |max b₁ b₂ * y₀| < |max a₁ a₂ * x₀|) :
    boxplus (boxLerp (a₁ * x₀) (b₁ * y₀) c₁) (boxLerp (a₂ * x₀) (b₂ * y₀) c₂) =
      max a₁ a₂ * x₀ := by
  suffices hmain : ∀ {u₁ u₂ v₁ v₂ d₁ d₂ : ℝ}, 0 ≤ u₂ → 0 ≤ v₁ → 0 ≤ v₂ → -1 ≤ d₁ → d₁ ≤ 1 →
      -1 ≤ d₂ → d₂ ≤ 1 → u₂ ≤ u₁ →
      (u₁ * x₀ = max v₁ v₂ * y₀ ∨ |max v₁ v₂ * y₀| < |u₁ * x₀|) →
      boxplus (boxLerp (u₁ * x₀) (v₁ * y₀) d₁) (boxLerp (u₂ * x₀) (v₂ * y₀) d₂) = u₁ * x₀ by
    rcases le_total a₂ a₁ with h21 | h12
    · rw [max_eq_left h21] at hcase ⊢; exact hmain ha₂0 hb₁0 hb₂0 hc₁0 hc₁1 hc₂0 hc₂1 h21 hcase
    · rw [max_eq_right h12] at hcase ⊢; rw [boxplus_comm]; rw [max_comm b₁ b₂] at hcase
      exact hmain ha₁0 hb₂0 hb₁0 hc₂0 hc₂1 hc₁0 hc₁1 h12 hcase
  intro u₁ u₂ v₁ v₂ d₁ d₂ hu₂0 hv₁0 hv₂0 hd₁0 hd₁1 hd₂0 hd₂1 hu₂₁ hv; let v := max v₁ v₂
  have htop {v' d' : ℝ} (hv'0 : 0 ≤ v') (hv'v : v' ≤ v) :
      boxLerp (u₁ * x₀) (v' * y₀) d' = u₁ * x₀ := hv.elim
    (fun heq ↦ boxLerp_of_eq_left hv'0 hv'v heq rfl) fun hgt ↦ by
      have hgt' : |v' * y₀| < |u₁ * x₀| := (abs_mul_le_of_nonneg_le hv'0 hv'v).trans_lt hgt
      rw [boxLerp_of_not_neg_ne fun ⟨h1, _⟩ ↦ absurd (by rw [h1, abs_neg]) hgt'.ne,
        boxplus_of_abs_gt hgt']
  have hsub : boxLerp (u₂ * x₀) (v₂ * y₀) d₂ = u₁ * x₀ ∨
      |boxLerp (u₂ * x₀) (v₂ * y₀) d₂| < |u₁ * x₀| := by
    rcases hu₂₁.eq_or_lt with rfl | hu₂_lt; · exact Or.inl (htop hv₂0 (le_max_right _ _))
    by_cases hux0 : u₁ * x₀ = 0
    · exact hv.elim (fun heq ↦ Or.inl (by rw [mul_eq_zero_of_nonneg_le hu₂0 hu₂₁ hux0,
        mul_eq_zero_of_nonneg_le hv₂0 (le_max_right _ _) (heq ▸ hux0), hux0]; simp [boxLerp]))
        fun hgt ↦ absurd hgt (by rw [hux0, abs_zero]; exact (abs_nonneg _).not_gt)
    have hlt_u : |u₂ * x₀| < |u₁ * x₀| := abs_mul_lt_of_nonneg_lt hu₂0 hu₂_lt hux0
    rcases hv with heq | hgt
    · rcases (le_max_right v₁ v₂ : v₂ ≤ v).eq_or_lt with hv₂_eq | hv₂_lt
      · exact Or.inl <| by
          rw [boxLerp_swap, heq]; exact boxLerp_of_eq_left hu₂0 hu₂₁ heq.symm hv₂_eq
      · exact Or.inr ((abs_boxLerp_le hd₂0 hd₂1).trans_lt (max_lt hlt_u (by
          rw [heq]; exact abs_mul_lt_of_nonneg_lt hv₂0 hv₂_lt (by rw [← heq]; exact hux0))))
    · exact Or.inr ((abs_boxLerp_le hd₂0 hd₂1).trans_lt
        (max_lt hlt_u ((abs_mul_le_of_nonneg_le hv₂0 (le_max_right _ _)).trans_lt hgt)))
  rw [htop hv₁0 (le_max_left _ _)]
  exact hsub.elim (fun h ↦ by rw [h, boxplus_self]) boxplus_of_abs_gt
/-- Every pair segment `Co^∞(x, y) = boxSegment x y` is itself idempotent symmetric convex. -/
theorem isIdempotentSymmConvex_boxSegment {n : ℕ} (x y : Fin n → ℝ) :
    IsIdempotentSymmConvex (boxSegment x y) := by
  intro u hu v hv l ⟨hl0, hl1⟩
  obtain ⟨a₁, b₁, c₁, ha₁0, ha₁1, hb₁0, hb₁1, hmax₁, hc₁0, hc₁1, rfl⟩ :=
    mem_boxSegment_iff_exists_boxNormal.mp hu
  obtain ⟨a₂', b₂', c₂, ha₂0', ha₂1', hb₂0', hb₂1', _, hc₂0, hc₂1, rfl⟩ :=
    mem_boxSegment_iff_exists_boxNormal.mp hv
  let a₂ := l * a₂'; let b₂ := l * b₂'; let a := max a₁ a₂; let b := max b₁ b₂
  have ha₂0 : 0 ≤ a₂ := mul_nonneg hl0 ha₂0'; have hb₂0 : 0 ≤ b₂ := mul_nonneg hl0 hb₂0'
  have ha0 : 0 ≤ a := le_max_of_le_left ha₁0; have hb0 : 0 ≤ b := le_max_of_le_left hb₁0
  have ha1 : a ≤ 1 := max_le ha₁1 ((mul_le_of_le_one_left ha₂0' hl1).trans ha₂1')
  have hb1 : b ≤ 1 := max_le hb₁1 ((mul_le_of_le_one_left hb₂0' hl1).trans hb₂1')
  have hmax : max a b = 1 :=
    le_antisymm (max_le ha1 hb1) (hmax₁ ▸ max_le_max (le_max_left a₁ a₂) (le_max_left b₁ b₂))
  let κ (a' b' c' : ℝ) : ℝ := if a = 0 ∨ b = 0 then 0 else
    if a' * b = a * b' then c' * (a' / a) else boxplus (a' / a) (-(b' / b))
  have hκ_abs {a' b' c' : ℝ} (ha'0 : 0 ≤ a') (ha'a : a' ≤ a) (hb'0 : 0 ≤ b') (hb'b : b' ≤ b)
      (hc'0 : -1 ≤ c') (hc'1 : c' ≤ 1) : |κ a' b' c'| ≤ 1 := by
    by_cases h0 : a = 0 ∨ b = 0; · simp [κ, h0]
    have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm (not_or.mp h0).1)
    have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm (not_or.mp h0).2)
    dsimp only [κ]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)]; split_ifs
    · rw [abs_mul, abs_of_nonneg (div_nonneg ha'0 ha_pos.le)]
      exact (mul_le_of_le_one_left (div_nonneg ha'0 ha_pos.le) (abs_le.mpr ⟨hc'0, hc'1⟩)).trans
        ((div_le_one ha_pos).mpr ha'a)
    · exact (abs_boxplus_le _ _).trans <| by
        rw [boxplus_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_neg,
          abs_of_nonneg (div_nonneg ha'0 ha_pos.le), abs_of_nonneg (div_nonneg hb'0 hb_pos.le)]
        exact max_le ((div_le_one ha_pos).mpr ha'a) ((div_le_one hb_pos).mpr hb'b)
  have hc_abs : |boxplus (κ a₁ b₁ c₁) (κ a₂ b₂ c₂)| ≤ 1 := (abs_boxplus_le _ _).trans <| by
    rw [boxplus_of_nonneg (abs_nonneg _) (abs_nonneg _)]
    exact max_le (hκ_abs ha₁0 (le_max_left _ _) hb₁0 (le_max_left _ _) hc₁0 hc₁1)
      (hκ_abs ha₂0 (le_max_right _ _) hb₂0 (le_max_right _ _) hc₂0 hc₂1)
  convert boxNormal_mem_boxSegment x y ha0 ha1 hb0 hb1 hmax
    (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2 using 1; ext i
  rw [vecBoxplus_apply, Pi.smul_apply, smul_eq_mul, boxNormal, boxNormal,
    boxLerp_mul_nonneg hl0 (a₂' * x i) (b₂' * y i) c₂, ← mul_assoc, ← mul_assoc]
  change boxplus (boxLerp (a₁ * x i) (b₁ * y i) c₁)
    (boxLerp (a₂ * x i) (b₂ * y i) c₂) = boxLerp (a * x i) (b * y i) _
  by_cases hcond : a * x i = -(b * y i) ∧ a * x i ≠ 0
  · rw [boxLerp_of_neg_ne hcond]
    have ha_pos : 0 < a := lt_of_le_of_ne ha0 fun h0 ↦ hcond.2 (by rw [← h0, zero_mul])
    have hb_pos : 0 < b :=
      lt_of_le_of_ne hb0 fun h0 ↦ hcond.2 (by rw [hcond.1, ← h0, zero_mul, neg_zero])
    have hval (a' b' c' : ℝ) : boxLerp (a' * x i) (b' * y i) c' = κ a' b' c' * (a * x i) := by
      dsimp only [κ]; rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (h0.elim ha_pos.ne' hb_pos.ne'),
        show a' * x i = (a' / a) * (a * x i) by field_simp [ha_pos.ne'],
        show b' * y i = -(b' / b) * (a * x i) by rw [hcond.1]; field_simp [hb_pos.ne']]
      by_cases h1 : a' * b = a * b'
      · have hdiv : a' / a = b' / b :=
          (div_eq_div_iff ha_pos.ne' hb_pos.ne').mpr (by linear_combination h1)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ← hdiv]
        exact (eq_or_ne (a' / a) 0).elim (fun h0 ↦ by simp [h0, boxLerp]) fun hne ↦ by
          rw [boxLerp_of_neg_ne ⟨by ring, mul_ne_zero hne hcond.2⟩]; ring
      · have hne : ¬ ((a' / a) * (a * x i) = -(-(b' / b) * (a * x i)) ∧
            (a' / a) * (a * x i) ≠ 0) := fun ⟨he, _⟩ ↦ h1 <| ((div_eq_div_iff ha_pos.ne'
          hb_pos.ne').mp (mul_right_cancel₀ hcond.2 (by simpa using he))).trans (mul_comm b' a)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, boxLerp_of_not_neg_ne hne,
          mul_comm (a' / a), mul_comm (-(b' / b)), ← mul_boxplus, mul_comm]
    rw [hval a₁ b₁ c₁, hval a₂ b₂ c₂, mul_comm (κ a₁ _ _) _, mul_comm (κ a₂ _ _) _, ← mul_boxplus,
      mul_comm]
  · rw [boxLerp_of_not_neg_ne hcond]
    rcases lt_trichotomy |a * x i| |b * y i| with hlt | heq_abs | hgt
    · rw [boxplus_of_abs_lt hlt, boxLerp_swap (a₁ * x i), boxLerp_swap (a₂ * x i)]
      exact boxplus_boxLerp_of_not_opp hb₁0 hb₂0 ha₁0 ha₂0
        (by linarith) (by linarith) (by linarith) (by linarith) (Or.inr hlt)
    · have heq : a * x i = b * y i := eq_of_abs_eq_not_neg heq_abs hcond
      rw [heq, boxplus_self, ← heq]
      exact boxplus_boxLerp_of_not_opp ha₁0 ha₂0 hb₁0 hb₂0 hc₁0 hc₁1 hc₂0 hc₂1 (Or.inl heq)
    · rw [boxplus_of_abs_gt hgt]
      exact boxplus_boxLerp_of_not_opp ha₁0 ha₂0 hb₁0 hb₂0 hc₁0 hc₁1 hc₂0 hc₂1 (Or.inr hgt)
/-- Minimality: `boxSegment x y` is contained in every idempotent symmetric convex set containing
`x` and `y`. -/
theorem boxSegment_subset_of_isIdempotentSymmConvex {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsIdempotentSymmConvex C) {x y : Fin n → ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    boxSegment x y ⊆ C := (isIdempotentSymmConvex_iff_boxSegment_subset C).mp hC x hx y hy
end Convexity
end Papers.arxiv_2401_07317
