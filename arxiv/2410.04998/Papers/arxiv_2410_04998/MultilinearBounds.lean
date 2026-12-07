module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas DeFilippis, Shari Moskow, John C
   Schotland, "Nonlinearity helps the convergence of the inverse Born series", arXiv:2410.04998v1,
   https://arxiv.org/abs/2410.04998v1, DOI: https://doi.org/10.1088/1361-6420/ad92a1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Multilinear Tensor Operations and Majorant Sequences (`arXiv:2410.04998` §§3, 5)

This module formalizes the abstract continuous multilinear operator algebra and the cubic and
general polynomial majorant sequences from Sections 3 and 5 of DeFilippis–Moskow–Schotland
(`arXiv:2410.04998`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Multilinear Tensor Operations**: `multilinearZero`, binary/ternary/arbitrary-arity tensor
   products `multilinearMul`, `multilinearMul3`, `multilinearProd`, right-extension `extendLast`,
   operator-norm bounds, diagonal identities, and `opNorm_eq_iSup_nonzero`.
2. **Cubic Majorant Sequence**: `cubicCompositions`, `cubicSeq`, `cubicSeq_le`, and the
   generating-function identities and ODE (`cubicGenFun_summable`, `cubicGenFun_poly_eq`,
   `cubicGenFun_lt`, `cubicGenFun_three_mul_eq`, `cubicGenFun_three_mul_lt_one`,
   `cubicGenFun_hasDerivAt`).
3. **Weighted & General Polynomial Majorant Sequences**: `weightedPolyQ`, `polyQ`,
   `polyCompositions`, `weightedPolySeq`, `polySeq`, `weightedPolySeq_le`, `polySeq_le`, and
   generating-function results (`polyGenFun_summable`, `polyGenFun_poly_eq`, `polyGenFun_lt`).

## Source correspondence

* `nonlninearonly.tex` (`arXiv:2410.04998`, Section 3,
  lines 121–169, and Section 5, lines 242–266).
-/

public section

namespace Papers.arxiv_2410_04998

open scoped Topology

noncomputable section

section MultilinearOps

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section ZeroAndExtend

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The `0`-multilinear map on `E` taking constant value `a : A`. -/
def multilinearZero (a : A) : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) A :=
  ContinuousMultilinearMap.uncurry0 ℝ E a

theorem multilinearZero_def (a : A) :
    multilinearZero (E := E) a = ContinuousMultilinearMap.uncurry0 ℝ E a := by
  rw [multilinearZero]

@[simp]
theorem multilinearZero_apply (a : A) (m : Fin 0 → E) :
    multilinearZero (E := E) a m = a := by
  rw [multilinearZero, ContinuousMultilinearMap.uncurry0_apply]

@[simp]
theorem norm_multilinearZero (a : A) :
    ‖multilinearZero (E := E) a‖ = ‖a‖ := by
  rw [multilinearZero]
  exact ContinuousMultilinearMap.norm_constOfIsEmpty ℝ (fun _ : Fin 0 ↦ E) a

/-- Extend a continuous `n`-multilinear map `T` to an `(n + 1)`-multilinear map via a
continuous bilinear map `b : A →L[ℝ] E →L[ℝ] A`. -/
def extendLast (b : A →L[ℝ] E →L[ℝ] A) {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ E) A :=
  (b.compContinuousMultilinearMap T).uncurryRight

@[simp]
theorem extendLast_apply (b : A →L[ℝ] E →L[ℝ] A) {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) (m : Fin (n + 1) → E) :
    extendLast b T m = b (T (Fin.init m)) (m (Fin.last n)) := by
  rw [extendLast, ContinuousMultilinearMap.uncurryRight_apply]
  rfl

theorem extendLast_diag (b : A →L[ℝ] E →L[ℝ] A) {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) (β : E) :
    extendLast b T (fun _ ↦ β) = b (T (fun _ ↦ β)) β := by
  rw [extendLast_apply]
  rfl

theorem norm_extendLast_le_of_bound (b : A →L[ℝ] E →L[ℝ] A) {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) {μ : ℝ} (hμ : 0 ≤ μ)
    (hb : ∀ v β, ‖b v β‖ ≤ μ * ‖β‖ * ‖v‖) :
    ‖extendLast b T‖ ≤ μ * ‖T‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hμ (norm_nonneg T)) fun m ↦ ?_
  rw [extendLast_apply]
  calc
    ‖b (T (Fin.init m)) (m (Fin.last n))‖
        ≤ μ * ‖m (Fin.last n)‖ * ‖T (Fin.init m)‖ := hb _ _
    _ ≤ μ * ‖m (Fin.last n)‖ * (‖T‖ * ∏ i : Fin n, ‖Fin.init m i‖) := by
        gcongr; exact T.le_opNorm _
    _ = μ * ‖T‖ * ((∏ i : Fin n, ‖m (Fin.castSucc i)‖) * ‖m (Fin.last n)‖) := by
        simp only [Fin.init]; ring
    _ = μ * ‖T‖ * ∏ i : Fin (n + 1), ‖m i‖ := by rw [Fin.prod_univ_castSucc]

theorem extendLast_add (b : A →L[ℝ] E →L[ℝ] A) {n : ℕ}
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) :
    extendLast b (T₁ + T₂) = extendLast b T₁ + extendLast b T₂ := by
  ext m; simp

theorem extendLast_sum {ι : Type*} (b : A →L[ℝ] E →L[ℝ] A) {n : ℕ} (s : Finset ι)
    (T : ι → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) :
    extendLast b (∑ i ∈ s, T i) = ∑ i ∈ s, extendLast b (T i) := by
  ext m; simp [map_sum]

/-- Bridge `ContinuousMultilinearMap.opNorm` to the supremum over nonzero coordinate tuples
when `E` is nontrivial. -/
theorem opNorm_eq_iSup_nonzero [Nontrivial E] {n : ℕ} (_hn : 1 ≤ n)
    (K : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) :
    ‖K‖ = ⨆ (m : Fin n → {x : E // x ≠ 0}), ‖K (fun i ↦ (m i).1)‖ / ∏ i, ‖(m i).1‖ := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let m₀ : Fin n → {x : E // x ≠ 0} := fun _ ↦ ⟨x₀, hx₀⟩
  have : Nonempty (Fin n → {x : E // x ≠ 0}) := ⟨m₀⟩
  have hbdd : BddAbove (Set.range fun m : Fin n → {x : E // x ≠ 0} ↦
      ‖K (fun i ↦ (m i).1)‖ / ∏ i, ‖(m i).1‖) :=
    ⟨‖K‖, fun _ ⟨m, hm⟩ ↦ hm ▸ K.ratio_le_opNorm _⟩
  have hnonneg : 0 ≤ ⨆ m : Fin n → {x : E // x ≠ 0},
      ‖K (fun i ↦ (m i).1)‖ / ∏ i, ‖(m i).1‖ :=
    le_trans (div_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      (le_ciSup hbdd m₀)
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound hnonneg fun m ↦ ?_
    by_cases hm : ∃ i, m i = 0
    · obtain ⟨i, hi⟩ := hm
      rw [K.map_coord_zero i hi, norm_zero]
      exact mul_nonneg hnonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · push Not at hm
      have hprod_pos : 0 < ∏ i : Fin n, ‖m i‖ :=
        Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hm i)
      have hle : ‖K m‖ / ∏ i, ‖m i‖ ≤
          ⨆ m' : Fin n → {x : E // x ≠ 0}, ‖K (fun i ↦ (m' i).1)‖ / ∏ i, ‖(m' i).1‖ :=
        le_ciSup hbdd (fun i ↦ ⟨m i, hm i⟩)
      exact (div_le_iff₀ hprod_pos).mp hle
  · exact ciSup_le fun m ↦ K.ratio_le_opNorm _

end ZeroAndExtend

section TensorProducts

variable [NormedCommRing A] [NormedAlgebra ℝ A]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := fun h ↦ by
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma update_castAdd {m n : ℕ} [DecidableEq (Fin (m + n))]
    (v : Fin (m + n) → E) (i : Fin m) (z : E) :
    (fun i' ↦ Function.update v (Fin.castAdd n i) z (Fin.castAdd n i')) =
      Function.update (fun a ↦ v (Fin.castAdd n a)) i z := by
  ext i'; by_cases h : i' = i <;> simp [h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma update_natAdd {m n : ℕ} [DecidableEq (Fin (m + n))]
    (v : Fin (m + n) → E) (j : Fin n) (z : E) :
    (fun j' ↦ Function.update v (Fin.natAdd m j) z (Fin.natAdd m j')) =
      Function.update (fun b ↦ v (Fin.natAdd m b)) j z := by
  ext j'; by_cases h : j' = j <;> simp [h]

/-- Binary tensor product of continuous multilinear maps taking values in a normed algebra `A`:
`(T ⊗ U)(v₁, ..., v_{m+n}) = T(v₁, ..., v_m) * U(v_{m+1}, ..., v_{m+n})`. -/
def multilinearMul {m n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) A)
    (U : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (m + n) ↦ E) A :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ T (fun i ↦ v (Fin.castAdd n i)) * U (fun j ↦ v (Fin.natAdd m j))
      map_update_add' := fun v k x y ↦ by
        cases k using Fin.addCases with
        | left i =>
          have hj : ∀ z, (fun j : Fin n ↦
              Function.update v (Fin.castAdd n i) z (Fin.natAdd m j)) =
              fun j ↦ v (Fin.natAdd m j) := fun z ↦
            funext fun j ↦ Function.update_of_ne (castAdd_ne_natAdd i j).symm z v
          simp only [update_castAdd, hj, T.map_update_add, add_mul]
        | right j =>
          have hi : ∀ z, (fun i : Fin m ↦
              Function.update v (Fin.natAdd m j) z (Fin.castAdd n i)) =
              fun i ↦ v (Fin.castAdd n i) := fun z ↦
            funext fun i ↦ Function.update_of_ne (castAdd_ne_natAdd i j) z v
          simp only [hi, update_natAdd, U.map_update_add, mul_add]
      map_update_smul' := fun v k c x ↦ by
        cases k using Fin.addCases with
        | left i =>
          have hj : ∀ z, (fun j : Fin n ↦
              Function.update v (Fin.castAdd n i) z (Fin.natAdd m j)) =
              fun j ↦ v (Fin.natAdd m j) := fun z ↦
            funext fun j ↦ Function.update_of_ne (castAdd_ne_natAdd i j).symm z v
          simp only [update_castAdd, hj, T.map_update_smul, smul_mul_assoc, RingHom.id_apply]
        | right j =>
          have hi : ∀ z, (fun i : Fin m ↦
              Function.update v (Fin.natAdd m j) z (Fin.castAdd n i)) =
              fun i ↦ v (Fin.castAdd n i) := fun z ↦
            funext fun i ↦ Function.update_of_ne (castAdd_ne_natAdd i j) z v
          simp only [hi, update_natAdd, U.map_update_smul, mul_smul_comm, RingHom.id_apply] }
    (‖T‖ * ‖U‖)
    (fun v ↦ by
      calc
        ‖T (fun i ↦ v (Fin.castAdd n i)) * U (fun j ↦ v (Fin.natAdd m j))‖
            ≤ ‖T (fun i ↦ v (Fin.castAdd n i))‖ * ‖U (fun j ↦ v (Fin.natAdd m j))‖ :=
              norm_mul_le _ _
        _ ≤ (‖T‖ * ∏ i : Fin m, ‖v (Fin.castAdd n i)‖) *
              (‖U‖ * ∏ j : Fin n, ‖v (Fin.natAdd m j)‖) := by
            gcongr <;> exact ContinuousMultilinearMap.le_opNorm _ _
        _ = (‖T‖ * ‖U‖) *
              ((∏ i : Fin m, ‖v (Fin.castAdd n i)‖) * ∏ j : Fin n, ‖v (Fin.natAdd m j)‖) := by
            ring
        _ = (‖T‖ * ‖U‖) * ∏ k : Fin (m + n), ‖v k‖ := by rw [Fin.prod_univ_add])

@[simp]
theorem multilinearMul_apply {m n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) A)
    (U : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) (v : Fin (m + n) → E) :
    multilinearMul T U v =
      T (fun i ↦ v (Fin.castAdd n i)) * U (fun j ↦ v (Fin.natAdd m j)) := by
  rw [multilinearMul]; rfl

theorem multilinearMul_diag {m n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) A)
    (U : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) (β : E) :
    multilinearMul T U (fun _ ↦ β) = T (fun _ ↦ β) * U (fun _ ↦ β) := by
  rw [multilinearMul_apply]

theorem norm_multilinearMul_le {m n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) A)
    (U : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) A) :
    ‖multilinearMul T U‖ ≤ ‖T‖ * ‖U‖ := by
  rw [multilinearMul]
  exact MultilinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _

/-- Ternary tensor product `T₁ ⊗ T₂ ⊗ T₃` of continuous multilinear maps. -/
def multilinearMul3 {i₁ i₂ i₃ : ℕ}
    (T₁ : ContinuousMultilinearMap ℝ (fun _ : Fin i₁ ↦ E) A)
    (T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin i₂ ↦ E) A)
    (T₃ : ContinuousMultilinearMap ℝ (fun _ : Fin i₃ ↦ E) A) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (i₁ + i₂ + i₃) ↦ E) A :=
  multilinearMul (multilinearMul T₁ T₂) T₃

theorem multilinearMul3_def {i₁ i₂ i₃ : ℕ}
    (T₁ : ContinuousMultilinearMap ℝ (fun _ : Fin i₁ ↦ E) A)
    (T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin i₂ ↦ E) A)
    (T₃ : ContinuousMultilinearMap ℝ (fun _ : Fin i₃ ↦ E) A) :
    multilinearMul3 T₁ T₂ T₃ = multilinearMul (multilinearMul T₁ T₂) T₃ := by
  rw [multilinearMul3]

@[simp]
theorem multilinearMul3_apply {i₁ i₂ i₃ : ℕ}
    (T₁ : ContinuousMultilinearMap ℝ (fun _ : Fin i₁ ↦ E) A)
    (T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin i₂ ↦ E) A)
    (T₃ : ContinuousMultilinearMap ℝ (fun _ : Fin i₃ ↦ E) A)
    (v : Fin (i₁ + i₂ + i₃) → E) :
    multilinearMul3 T₁ T₂ T₃ v =
      (T₁ (fun a ↦ v (Fin.castAdd i₃ (Fin.castAdd i₂ a))) *
        T₂ (fun b ↦ v (Fin.castAdd i₃ (Fin.natAdd i₁ b)))) *
        T₃ (fun c ↦ v (Fin.natAdd (i₁ + i₂) c)) := by
  rw [multilinearMul3, multilinearMul_apply, multilinearMul_apply]

theorem multilinearMul3_diag {i₁ i₂ i₃ : ℕ}
    (T₁ : ContinuousMultilinearMap ℝ (fun _ : Fin i₁ ↦ E) A)
    (T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin i₂ ↦ E) A)
    (T₃ : ContinuousMultilinearMap ℝ (fun _ : Fin i₃ ↦ E) A) (β : E) :
    multilinearMul3 T₁ T₂ T₃ (fun _ ↦ β) =
      T₁ (fun _ ↦ β) * T₂ (fun _ ↦ β) * T₃ (fun _ ↦ β) := by
  rw [multilinearMul3_apply]

theorem norm_multilinearMul3_le {i₁ i₂ i₃ : ℕ}
    (T₁ : ContinuousMultilinearMap ℝ (fun _ : Fin i₁ ↦ E) A)
    (T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin i₂ ↦ E) A)
    (T₃ : ContinuousMultilinearMap ℝ (fun _ : Fin i₃ ↦ E) A) :
    ‖multilinearMul3 T₁ T₂ T₃‖ ≤ ‖T₁‖ * ‖T₂‖ * ‖T₃‖ := by
  rw [multilinearMul3_def]
  calc
    ‖multilinearMul (multilinearMul T₁ T₂) T₃‖
        ≤ ‖multilinearMul T₁ T₂‖ * ‖T₃‖ := norm_multilinearMul_le _ _
    _ ≤ (‖T₁‖ * ‖T₂‖) * ‖T₃‖ := by gcongr; exact norm_multilinearMul_le _ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma prod_update_same {l : ℕ} {ns : Fin l → ℕ}
    [DecidableEq (Fin (∑ j, ns j))]
    (m : Fin (∑ j, ns j) → E) (p : (j : Fin l) × Fin (ns j)) (z : E) :
    (fun k ↦ Function.update m (finSigmaFinEquiv p) z (finSigmaFinEquiv ⟨p.1, k⟩)) =
      Function.update (fun k ↦ m (finSigmaFinEquiv ⟨p.1, k⟩)) p.2 z := by
  rcases p with ⟨j, k₀⟩
  ext k
  by_cases hk : k = k₀
  · simp [hk]
  · have hne : finSigmaFinEquiv ⟨j, k⟩ ≠ finSigmaFinEquiv ⟨j, k₀⟩ := by
      intro h; exact hk (by simpa using finSigmaFinEquiv.injective h)
    simp [hne, hk]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma prod_update_ne {l : ℕ} {ns : Fin l → ℕ}
    [DecidableEq (Fin (∑ j, ns j))]
    (m : Fin (∑ j, ns j) → E) (p : (j : Fin l) × Fin (ns j)) (z : E)
    {j : Fin l} (hj : j ≠ p.1) :
    (fun k ↦ Function.update m (finSigmaFinEquiv p) z (finSigmaFinEquiv ⟨j, k⟩)) =
      fun k ↦ m (finSigmaFinEquiv ⟨j, k⟩) := by
  ext k
  have hne : finSigmaFinEquiv ⟨j, k⟩ ≠ finSigmaFinEquiv p := by
    intro h; exact hj (congrArg Sigma.fst (finSigmaFinEquiv.injective h))
  simp [hne]

private lemma multilinearProd_bound_pos {l : ℕ} (hl : 0 < l) {ns : Fin l → ℕ}
    (T : ∀ j, ContinuousMultilinearMap ℝ (fun _ : Fin (ns j) ↦ E) A)
    (m : Fin (∑ j, ns j) → E) :
    ‖∏ j : Fin l, T j (fun k ↦ m (finSigmaFinEquiv ⟨j, k⟩))‖ ≤
      (∏ j : Fin l, ‖T j‖) * ∏ i : Fin (∑ j, ns j), ‖m i‖ := by
  have hne : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl⟩, Finset.mem_univ _⟩
  calc
    ‖∏ j : Fin l, T j (fun k ↦ m (finSigmaFinEquiv ⟨j, k⟩))‖
        ≤ ∏ j : Fin l, ‖T j (fun k ↦ m (finSigmaFinEquiv ⟨j, k⟩))‖ :=
          Finset.norm_prod_le' _ hne _
    _ ≤ ∏ j : Fin l, (‖T j‖ * ∏ k : Fin (ns j), ‖m (finSigmaFinEquiv ⟨j, k⟩)‖) := by
        gcongr with j; exact (T j).le_opNorm _
    _ = (∏ j : Fin l, ‖T j‖) *
          ∏ j : Fin l, ∏ k : Fin (ns j), ‖m (finSigmaFinEquiv ⟨j, k⟩)‖ :=
        Finset.prod_mul_distrib
    _ = (∏ j : Fin l, ‖T j‖) * ∏ i : Fin (∑ j, ns j), ‖m i‖ := by
        congr 1
        rw [← Fintype.prod_sigma']
        exact Equiv.prod_comp finSigmaFinEquiv (fun i ↦ ‖m i‖)

/-- `l`-fold tensor product `T₀ ⊗ ⋯ ⊗ T_{l-1}` of continuous multilinear maps. -/
def multilinearProd {l : ℕ} {ns : Fin l → ℕ}
    (T : ∀ j, ContinuousMultilinearMap ℝ (fun _ : Fin (ns j) ↦ E) A) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (∑ j, ns j) ↦ E) A :=
  MultilinearMap.mkContinuous
    { toFun := fun m ↦ ∏ j : Fin l, T j (fun k ↦ m (finSigmaFinEquiv ⟨j, k⟩))
      map_update_add' := fun m idx x y ↦ by
        obtain ⟨p, rfl⟩ := finSigmaFinEquiv.surjective idx
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1)]
        simp_rw [prod_update_same]
        have hother : ∀ z,
            ∏ j ∈ Finset.univ.erase p.1,
              T j (fun k ↦
                Function.update m (finSigmaFinEquiv p) z (finSigmaFinEquiv ⟨j, k⟩)) =
            ∏ j ∈ Finset.univ.erase p.1, T j (fun k ↦ m (finSigmaFinEquiv ⟨j, k⟩)) := fun z ↦
          Finset.prod_congr rfl fun j hj ↦ by
            rw [prod_update_ne m p z (Finset.mem_erase.mp hj).1]
        rw [hother (x + y), hother x, hother y, (T p.1).map_update_add, add_mul]
      map_update_smul' := fun m idx c x ↦ by
        obtain ⟨p, rfl⟩ := finSigmaFinEquiv.surjective idx
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1)]
        simp_rw [prod_update_same]
        have hother : ∀ z,
            ∏ j ∈ Finset.univ.erase p.1,
              T j (fun k ↦
                Function.update m (finSigmaFinEquiv p) z (finSigmaFinEquiv ⟨j, k⟩)) =
            ∏ j ∈ Finset.univ.erase p.1, T j (fun k ↦ m (finSigmaFinEquiv ⟨j, k⟩)) := fun z ↦
          Finset.prod_congr rfl fun j hj ↦ by
            rw [prod_update_ne m p z (Finset.mem_erase.mp hj).1]
        rw [hother (c • x), hother x, (T p.1).map_update_smul, smul_mul_assoc]
        simp only [RingHom.id_apply] }
    (if 0 < l then ∏ j, ‖T j‖ else ‖(1 : A)‖)
    (fun m ↦ by
      split_ifs with hl
      · exact multilinearProd_bound_pos hl T m
      · obtain rfl : l = 0 := Nat.eq_zero_of_not_pos hl
        simp)

@[simp]
theorem multilinearProd_apply {l : ℕ} {ns : Fin l → ℕ}
    (T : ∀ j, ContinuousMultilinearMap ℝ (fun _ : Fin (ns j) ↦ E) A)
    (m : Fin (∑ j, ns j) → E) :
    multilinearProd T m =
      ∏ j : Fin l, T j (fun k : Fin (ns j) ↦ m (finSigmaFinEquiv ⟨j, k⟩)) := by
  rw [multilinearProd]; rfl

theorem multilinearProd_diag {l : ℕ} {ns : Fin l → ℕ}
    (T : ∀ j, ContinuousMultilinearMap ℝ (fun _ : Fin (ns j) ↦ E) A) (β : E) :
    multilinearProd T (fun _ ↦ β) = ∏ j : Fin l, T j (fun _ ↦ β) := by
  rw [multilinearProd_apply]

theorem norm_multilinearProd_le {l : ℕ} (hl : 0 < l) {ns : Fin l → ℕ}
    (T : ∀ j, ContinuousMultilinearMap ℝ (fun _ : Fin (ns j) ↦ E) A) :
    ‖multilinearProd T‖ ≤ ∏ j : Fin l, ‖T j‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [multilinearProd_apply]
  exact multilinearProd_bound_pos hl T m

theorem norm_multilinearProd_le_of_norm_one_le (h1 : ‖(1 : A)‖ ≤ 1) {l : ℕ} {ns : Fin l → ℕ}
    (T : ∀ j, ContinuousMultilinearMap ℝ (fun _ : Fin (ns j) ↦ E) A) :
    ‖multilinearProd T‖ ≤ ∏ j : Fin l, ‖T j‖ := by
  by_cases hl : 0 < l
  · exact norm_multilinearProd_le hl T
  · obtain rfl : l = 0 := Nat.eq_zero_of_not_pos hl
    refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m ↦ ?_
    simp [h1]

end TensorProducts

end MultilinearOps

section PolynomialMajorant

/-- Weighted degree-`[2, L]` polynomial `∑ l ∈ [2, L], m l * x ^ l`. -/
def weightedPolyQ (m : ℕ → ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 L, m l * x ^ l

theorem weightedPolyQ_def (m : ℕ → ℝ) (L : ℕ) (x : ℝ) :
    weightedPolyQ m L x = ∑ l ∈ Finset.Icc 2 L, m l * x ^ l := by
  rw [weightedPolyQ]

/-- Unweighted degree-`[2, L]` polynomial `Q(x) = ∑_{l=2}^L x^l` from eq. (254). -/
def polyQ (L : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 L, x ^ l

theorem polyQ_def (L : ℕ) (x : ℝ) :
    polyQ L x = ∑ l ∈ Finset.Icc 2 L, x ^ l := by
  rw [polyQ]

theorem polyQ_eq_weightedPolyQ (L : ℕ) (x : ℝ) :
    polyQ L x = weightedPolyQ (fun _ ↦ 1) L x := by
  simp [polyQ_def, weightedPolyQ_def]

theorem weightedPolyQ_nonneg {m : ℕ → ℝ} {L : ℕ} {x : ℝ}
    (hm : ∀ l ∈ Finset.Icc 2 L, 0 ≤ m l) (hx : 0 ≤ x) :
    0 ≤ weightedPolyQ m L x := by
  rw [weightedPolyQ_def]
  exact Finset.sum_nonneg fun l hl ↦ mul_nonneg (hm l hl) (pow_nonneg hx l)

theorem polyQ_pos {L : ℕ} {x : ℝ} (hL : 2 ≤ L) (hx : 0 < x) : 0 < polyQ L x := by
  rw [polyQ_def]
  exact Finset.sum_pos' (fun l _ ↦ pow_nonneg hx.le l)
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, pow_pos hx 2⟩

private lemma eq_zero_of_weightedPolyQ_eq_zero {m : ℕ → ℝ} {L : ℕ} {M : ℝ}
    (hm : ∀ l ∈ Finset.Icc 2 L, 0 ≤ m l) (hM : 0 < M) (hQ : weightedPolyQ m L M = 0) :
    ∀ l ∈ Finset.Icc 2 L, m l = 0 := by
  intro l hl
  rw [weightedPolyQ_def] at hQ
  have hprod0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k hk ↦ mul_nonneg (hm k hk) (pow_nonneg hM.le k))).mp hQ l hl
  exact (mul_eq_zero.mp hprod0).resolve_right (pow_pos hM l).ne'

/-- Weak `l`-compositions of `n`: tuples `(i₀, …, i_{l-1})` with `∑ j, i j = n`. -/
def polyCompositions (l n : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset fun _ : Fin l ↦ Finset.range (n + 1)).filter (fun i ↦ ∑ j, i j = n)

theorem polyCompositions_def (l n : ℕ) :
    polyCompositions l n =
      (Fintype.piFinset fun _ : Fin l ↦ Finset.range (n + 1)).filter
        (fun i ↦ ∑ j, i j = n) := by
  rw [polyCompositions]

@[simp]
theorem mem_polyCompositions {l n : ℕ} {i : Fin l → ℕ} :
    i ∈ polyCompositions l n ↔ ∑ j, i j = n := by
  rw [polyCompositions_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  calc
    i j ≤ ∑ j', i j' := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    _ = n := h
    _ < n + 1 := Nat.lt_succ_self n

/-- Weighted polynomial majorant sequence `ν₀, ν₁, ...` with degree weights `m l`. -/
def weightedPolySeq (m : ℕ → ℝ) (L : ℕ) (ν₀ : ℝ) : ℕ → ℝ
  | 0 => ν₀
  | n + 1 =>
      ∑ l ∈ Finset.Icc 2 L, m l *
        ∑ i ∈ (polyCompositions l n).attach, ∏ j : Fin l, weightedPolySeq m L ν₀ (i.1 j)
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp i.2).1) j)

@[simp]
theorem weightedPolySeq_zero (m : ℕ → ℝ) (L : ℕ) (ν₀ : ℝ) :
    weightedPolySeq m L ν₀ 0 = ν₀ := by
  rw [weightedPolySeq]

theorem weightedPolySeq_succ (m : ℕ → ℝ) (L : ℕ) (ν₀ : ℝ) (n : ℕ) :
    weightedPolySeq m L ν₀ (n + 1) =
      ∑ l ∈ Finset.Icc 2 L, m l *
        ∑ i ∈ polyCompositions l n, ∏ j : Fin l, weightedPolySeq m L ν₀ (i j) := by
  rw [weightedPolySeq]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (m l * ·) ?_
  exact Finset.sum_attach (polyCompositions l n)
    (fun i ↦ ∏ j : Fin l, weightedPolySeq m L ν₀ (i j))

theorem weightedPolySeq_nonneg {m : ℕ → ℝ} {L : ℕ} {ν₀ : ℝ}
    (hm : ∀ l ∈ Finset.Icc 2 L, 0 ≤ m l) (hν : 0 ≤ ν₀) (n : ℕ) :
    0 ≤ weightedPolySeq m L ν₀ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using hν
    | succ k =>
      rw [weightedPolySeq_succ]
      refine Finset.sum_nonneg fun l hl ↦ mul_nonneg (hm l hl) ?_
      refine Finset.sum_nonneg fun i hi ↦ Finset.prod_nonneg fun j _ ↦ ?_
      exact ih (i j) (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hi).1 j))

theorem weightedPolySeq_zero_base (m : ℕ → ℝ) {L : ℕ} (n : ℕ) :
    weightedPolySeq m L 0 n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [weightedPolySeq_succ]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl0 : 0 < l := Nat.lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp hl).1
      have hsum0 : ∑ i ∈ polyCompositions l k, ∏ j : Fin l, weightedPolySeq m L 0 (i j) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hl0⟩) ?_
        exact ih _ (Finset.mem_range.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hi).1 ⟨0, hl0⟩))
      rw [hsum0, mul_zero]

private lemma sum_range_polyCompositions_le {l N : ℕ} {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ Finset.range (N + 1), ∑ i ∈ polyCompositions l k, ∏ j : Fin l, f (i j) ≤
      (∑ k ∈ Finset.range (N + 1), f k) ^ l := by
  let S : Finset (Fin l → ℕ) := Fintype.piFinset fun _ : Fin l ↦ Finset.range (N + 1)
  have hfilter : ∀ k ∈ Finset.range (N + 1),
      polyCompositions l k = S.filter (fun i ↦ ∑ j, i j = k) := by
    intro k hk
    ext i
    simp only [mem_polyCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, S]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, h⟩, fun h ↦ h.2⟩
    calc
      i j ≤ ∑ j', i j' := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      _ = k := h
      _ < N + 1 := Finset.mem_range.mp hk
  have hfib :
      ∑ k ∈ Finset.range (N + 1), ∑ i ∈ polyCompositions l k, ∏ j : Fin l, f (i j) =
        ∑ i ∈ S with (∑ j, i j) ∈ Finset.range (N + 1), ∏ j : Fin l, f (i j) := by
    calc
      ∑ k ∈ Finset.range (N + 1), ∑ i ∈ polyCompositions l k, ∏ j : Fin l, f (i j)
          = ∑ k ∈ Finset.range (N + 1), ∑ i ∈ S with ∑ j, i j = k, ∏ j : Fin l, f (i j) :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hfilter k hk]
      _ = ∑ i ∈ S with (∑ j, i j) ∈ Finset.range (N + 1), ∏ j : Fin l, f (i j) :=
            Finset.sum_fiberwise_eq_sum_filter S (Finset.range (N + 1)) (fun i ↦ ∑ j, i j) _
  rw [hfib, Finset.sum_pow']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i _ _ ↦ Finset.prod_nonneg fun j _ ↦ hf (i j)

private lemma weightedPolySeq_partialSum_le {m : ℕ → ℝ} {L : ℕ} {ν₀ : ℝ}
    (hL : 2 ≤ L) (hν : 0 < ν₀) (hm : ∀ l ∈ Finset.Icc 2 L, 0 ≤ m l)
    (hQ : 0 < weightedPolyQ m L ((L : ℝ) / ((L : ℝ) - 1) * ν₀)) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
        weightedPolySeq m L ν₀ n *
          (ν₀ / (((L : ℝ) - 1) * weightedPolyQ m L ((L : ℝ) / ((L : ℝ) - 1) * ν₀))) ^ n ≤
      (L : ℝ) / ((L : ℝ) - 1) * ν₀ := by
  let M : ℝ := (L : ℝ) / ((L : ℝ) - 1) * ν₀
  let Q : ℝ := weightedPolyQ m L M
  let x₀ : ℝ := ν₀ / (((L : ℝ) - 1) * Q)
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hx₀ : 0 < x₀ := div_pos hν (mul_pos hL1 hQ)
  have hQne : Q ≠ 0 := hQ.ne'
  have hcrit : ν₀ + x₀ * Q = M := by
    have hmul : x₀ * Q = ν₀ / ((L : ℝ) - 1) := by
      dsimp [x₀]; field_simp [hL1.ne', hQne]
    rw [hmul]
    dsimp [M]; field_simp [hL1.ne']; ring
  have hν_le_M : ν₀ ≤ M := by
    have : ν₀ ≤ ν₀ + x₀ * Q := le_add_of_nonneg_right (mul_nonneg hx₀.le hQ.le)
    linarith
  induction N with
  | zero => simpa [x₀, M] using hν_le_M
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, weightedPolySeq_zero]
    have hshift :
        ∑ k ∈ Finset.range (N + 1), weightedPolySeq m L ν₀ (k + 1) * x₀ ^ (k + 1) =
          x₀ * ∑ l ∈ Finset.Icc 2 L, m l *
            ∑ k ∈ Finset.range (N + 1), ∑ i ∈ polyCompositions l k,
              ∏ j : Fin l, (weightedPolySeq m L ν₀ (i j) * x₀ ^ (i j)) := by
      have hterm : ∀ k, weightedPolySeq m L ν₀ (k + 1) * x₀ ^ (k + 1) =
          ∑ l ∈ Finset.Icc 2 L, x₀ * (m l * ∑ i ∈ polyCompositions l k,
            ∏ j : Fin l, (weightedPolySeq m L ν₀ (i j) * x₀ ^ (i j))) := by
        intro k
        rw [weightedPolySeq_succ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mem_polyCompositions.mp hi,
          pow_succ']
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [← Finset.mul_sum]
    rw [add_comm, hshift]
    have hterm_nonneg : ∀ k, 0 ≤ weightedPolySeq m L ν₀ k * x₀ ^ k :=
      fun k ↦ mul_nonneg (weightedPolySeq_nonneg hm hν.le k) (pow_nonneg hx₀.le k)
    have hS_nonneg : 0 ≤ ∑ k ∈ Finset.range (N + 1), weightedPolySeq m L ν₀ k * x₀ ^ k :=
      Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
    calc
      ν₀ + x₀ * ∑ l ∈ Finset.Icc 2 L, m l *
          ∑ k ∈ Finset.range (N + 1), ∑ i ∈ polyCompositions l k,
            ∏ j : Fin l, (weightedPolySeq m L ν₀ (i j) * x₀ ^ (i j))
          ≤ ν₀ + x₀ * ∑ l ∈ Finset.Icc 2 L, m l *
              (∑ k ∈ Finset.range (N + 1), weightedPolySeq m L ν₀ k * x₀ ^ k) ^ l := by
            gcongr with l hl
            · exact hm l hl
            · exact sum_range_polyCompositions_le hterm_nonneg
      _ ≤ ν₀ + x₀ * ∑ l ∈ Finset.Icc 2 L, m l * M ^ l := by
            gcongr with l hl
            exact hm l hl
      _ = ν₀ + x₀ * Q := rfl
      _ = M := hcrit

/-- Unified weighted polynomial majorant bound covering both Section 5 and the
complex-conjugate multiplicity remark (`arXiv:2410.04998`, Section 5, lines 249–266). -/
theorem weightedPolySeq_le {m : ℕ → ℝ} {L : ℕ} {ν₀ : ℝ}
    (hL : 2 ≤ L) (hν : 0 ≤ ν₀) (hm : ∀ l ∈ Finset.Icc 2 L, 0 ≤ m l) (n : ℕ) :
    weightedPolySeq m L ν₀ n ≤
      ((L : ℝ) / ((L : ℝ) - 1) * ν₀) *
        (((L : ℝ) - 1) * weightedPolyQ m L ((L : ℝ) / ((L : ℝ) - 1) * ν₀) / ν₀) ^ n := by
  rcases eq_or_lt_of_le hν with rfl | hνpos
  · rw [weightedPolySeq_zero_base]; simp
  · let M : ℝ := (L : ℝ) / ((L : ℝ) - 1) * ν₀
    let Q : ℝ := weightedPolyQ m L M
    have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hMpos : 0 < M := mul_pos (div_pos (by positivity) hL1) hνpos
    have hQnn : 0 ≤ Q := weightedPolyQ_nonneg hm hMpos.le
    rcases eq_or_lt_of_le hQnn with hQ0 | hQpos
    · have hm0 := eq_zero_of_weightedPolyQ_eq_zero hm hMpos hQ0.symm
      cases n with
      | zero =>
        simp only [weightedPolySeq_zero, pow_zero, mul_one]
        have h1 : (1 : ℝ) ≤ (L : ℝ) / ((L : ℝ) - 1) := by rw [le_div_iff₀ hL1]; linarith
        nlinarith
      | succ k =>
        rw [weightedPolySeq_succ]
        have hzero : ∀ l ∈ Finset.Icc 2 L,
            m l * ∑ i ∈ polyCompositions l k, ∏ j : Fin l, weightedPolySeq m L ν₀ (i j) = 0 :=
          fun l hl ↦ by rw [hm0 l hl, zero_mul]
        rw [Finset.sum_eq_zero hzero, show weightedPolyQ m L M = 0 from hQ0.symm]
        simp
    · let x₀ : ℝ := ν₀ / (((L : ℝ) - 1) * Q)
      have hx₀ : 0 < x₀ := div_pos hνpos (mul_pos hL1 hQpos)
      have hterm_le : weightedPolySeq m L ν₀ n * x₀ ^ n ≤ M := by
        have hS := weightedPolySeq_partialSum_le hL hνpos hm hQpos n
        have hle : weightedPolySeq m L ν₀ n * x₀ ^ n ≤
            ∑ k ∈ Finset.range (n + 1), weightedPolySeq m L ν₀ k * x₀ ^ k :=
          Finset.single_le_sum (fun k _ ↦ mul_nonneg
            (weightedPolySeq_nonneg hm hν k) (pow_nonneg hx₀.le k))
            (Finset.mem_range.mpr (Nat.lt_succ_self n))
        exact hle.trans hS
      have hinv : x₀⁻¹ = ((L : ℝ) - 1) * Q / ν₀ := by dsimp [x₀]; rw [inv_div]
      calc
        weightedPolySeq m L ν₀ n = (weightedPolySeq m L ν₀ n * x₀ ^ n) * (x₀⁻¹) ^ n := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx₀.ne', one_pow, mul_one]
        _ ≤ M * (x₀⁻¹) ^ n := by gcongr
        _ = M * (((L : ℝ) - 1) * Q / ν₀) ^ n := by rw [hinv]

/-- General polynomial majorant sequence (`arXiv:2410.04998`, eq. (249)). -/
def polySeq (L : ℕ) (ν₀ : ℝ) : ℕ → ℝ :=
  weightedPolySeq (fun _ ↦ 1) L ν₀

theorem polySeq_def (L : ℕ) (ν₀ : ℝ) :
    polySeq L ν₀ = weightedPolySeq (fun _ ↦ 1) L ν₀ := by
  rw [polySeq]

@[simp]
theorem polySeq_zero (L : ℕ) (ν₀ : ℝ) : polySeq L ν₀ 0 = ν₀ :=
  weightedPolySeq_zero _ _ _

theorem polySeq_succ (L : ℕ) (ν₀ : ℝ) (n : ℕ) :
    polySeq L ν₀ (n + 1) =
      ∑ l ∈ Finset.Icc 2 L, ∑ i ∈ polyCompositions l n, ∏ j : Fin l, polySeq L ν₀ (i j) := by
  simp [polySeq_def, weightedPolySeq_succ]

theorem polySeq_nonneg {L : ℕ} {ν₀ : ℝ} (hν : 0 ≤ ν₀) (n : ℕ) : 0 ≤ polySeq L ν₀ n :=
  weightedPolySeq_nonneg (fun _ _ ↦ zero_le_one) hν n

/-- General polynomial majorant bound (`arXiv:2410.04998`, Section 5, line 254). -/
theorem polySeq_le {L : ℕ} {ν₀ : ℝ} (hL : 2 ≤ L) (hν : 0 ≤ ν₀) (n : ℕ) :
    polySeq L ν₀ n ≤
      ((L : ℝ) / ((L : ℝ) - 1) * ν₀) *
        (((L : ℝ) - 1) * polyQ L ((L : ℝ) / ((L : ℝ) - 1) * ν₀) / ν₀) ^ n := by
  rw [polySeq_def, polyQ_eq_weightedPolyQ]
  exact weightedPolySeq_le hL hν (fun _ _ ↦ zero_le_one) n

end PolynomialMajorant

section GeneratingFunctions

private lemma summable_norm_pi_prod {a : ℕ → ℝ} (ha : Summable fun n ↦ ‖a n‖) (l : ℕ) :
    Summable fun i : Fin l → ℕ ↦ ‖∏ j : Fin l, a (i j)‖ := by
  induction l with
  | zero => exact (hasSum_fintype _).summable
  | succ l ih =>
    let e : (Fin (l + 1) → ℕ) ≃ ℕ × (Fin l → ℕ) :=
      { toFun := fun i ↦ (i 0, Fin.tail i)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun i ↦ Fin.cons_self_tail i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hmul : Summable fun p : ℕ × (Fin l → ℕ) ↦
        ‖a p.1‖ * ‖∏ j : Fin l, a (p.2 j)‖ :=
      ha.mul_of_nonneg ih (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine (e.summable_iff.mpr hmul).congr fun i ↦ ?_
    change ‖a (i 0)‖ * ‖∏ j : Fin l, a (Fin.tail i j)‖ = ‖∏ j : Fin (l + 1), a (i j)‖
    rw [← norm_mul, Fin.prod_univ_succ]; rfl

private lemma tsum_pow_eq_pi_prod {a : ℕ → ℝ} (ha : Summable fun n ↦ ‖a n‖) (l : ℕ) :
    (∑' n, a n) ^ l = ∑' i : Fin l → ℕ, ∏ j : Fin l, a (i j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have ihs := summable_norm_pi_prod ha l
    let e : (Fin (l + 1) → ℕ) ≃ ℕ × (Fin l → ℕ) :=
      { toFun := fun i ↦ (i 0, Fin.tail i)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun i ↦ Fin.cons_self_tail i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [pow_succ', ih, tsum_mul_tsum_of_summable_norm (f := a)
      (g := fun i : Fin l → ℕ ↦ ∏ j : Fin l, a (i j)) ha ihs]
    refine (e.tsum_eq (fun p ↦ a p.1 * ∏ j : Fin l, a (p.2 j))).symm.trans ?_
    refine tsum_congr fun i ↦ ?_
    change a (i 0) * ∏ j : Fin l, a (Fin.tail i j) = ∏ j : Fin (l + 1), a (i j)
    rw [Fin.prod_univ_succ]; rfl

private lemma tsum_pow_eq_tsum_sum_polyCompositions {a : ℕ → ℝ} (ha : Summable fun n ↦ ‖a n‖)
    (l : ℕ) :
    Summable (fun n ↦ ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j)) ∧
      (∑' n, a n) ^ l = ∑' n, ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j) := by
  have hs := summable_norm_pi_prod ha l
  have hp := tsum_pow_eq_pi_prod ha l
  let equiv : (Σ n : ℕ, polyCompositions l n) ≃ (Fin l → ℕ) :=
    { toFun := fun p ↦ p.2.1
      invFun := fun i ↦ ⟨∑ j, i j, ⟨i, mem_polyCompositions.mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨i, hi⟩⟩ ↦ by
        have hn : ∑ j, i j = n := mem_polyCompositions.mp hi
        subst hn; rfl
      right_inv := fun _ ↦ rfl }
  have hsum_sig :
      Summable (fun p : Σ n : ℕ, polyCompositions l n ↦ ∏ j : Fin l, a (p.2.1 j)) :=
    equiv.summable_iff.mpr hs.of_norm
  have hfib_sum : ∀ n : ℕ,
      (∑' i : polyCompositions l n, ∏ j : Fin l, a (i.1 j)) =
        ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j) := by
    intro n
    rw [tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (polyCompositions l n) (fun i ↦ ∏ j : Fin l, a (i j))
  refine ⟨(hsum_sig.sigma' fun _ ↦ (hasSum_fintype _).summable).congr hfib_sum, ?_⟩
  rw [hp, ← equiv.tsum_eq (fun i ↦ ∏ j : Fin l, a (i j))]
  change (∑' p : Σ n : ℕ, polyCompositions l n, ∏ j : Fin l, a (p.2.1 j)) = _
  rw [Summable.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable) hsum_sig]
  exact tsum_congr hfib_sum

theorem weightedPolyGenFun_summable_of_abs_lt {m : ℕ → ℝ} {L : ℕ} {ν₀ x : ℝ}
    (hL : 2 ≤ L) (hν : 0 < ν₀) (hm : ∀ l ∈ Finset.Icc 2 L, 0 ≤ m l)
    (hx : |x| * (((L : ℝ) - 1) * weightedPolyQ m L ((L : ℝ) / ((L : ℝ) - 1) * ν₀)) < ν₀) :
    Summable fun n ↦ ‖weightedPolySeq m L ν₀ n * x ^ n‖ := by
  let M : ℝ := (L : ℝ) / ((L : ℝ) - 1) * ν₀
  let Q : ℝ := weightedPolyQ m L M
  let q : ℝ := (((L : ℝ) - 1) * Q / ν₀) * |x|
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hMpos : 0 < M := mul_pos (div_pos (by positivity) hL1) hν
  have hQnn : 0 ≤ Q := weightedPolyQ_nonneg hm hMpos.le
  have hq0 : 0 ≤ q := mul_nonneg (div_nonneg (mul_nonneg hL1.le hQnn) hν.le) (abs_nonneg x)
  have hq1 : q < 1 := by dsimp [q]; rw [div_mul_eq_mul_div, div_lt_one hν]; linarith
  refine (summable_geometric_of_lt_one hq0 hq1 |>.mul_left M).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weightedPolySeq_nonneg hm hν.le n), abs_pow]
  calc
    weightedPolySeq m L ν₀ n * |x| ^ n
        ≤ (M * (((L : ℝ) - 1) * Q / ν₀) ^ n) * |x| ^ n := by
          gcongr; exact weightedPolySeq_le hL hν.le hm n
    _ = M * q ^ n := by rw [mul_assoc, ← mul_pow]

theorem weightedPolyGenFun_summable {m : ℕ → ℝ} {L : ℕ} {ν₀ x : ℝ}
    (hL : 2 ≤ L) (hν : 0 < ν₀) (hm : ∀ l ∈ Finset.Icc 2 L, 0 ≤ m l) (hx0 : 0 ≤ x)
    (hx : x * (((L : ℝ) - 1) * weightedPolyQ m L ((L : ℝ) / ((L : ℝ) - 1) * ν₀)) < ν₀) :
    Summable fun n ↦ weightedPolySeq m L ν₀ n * x ^ n :=
  (weightedPolyGenFun_summable_of_abs_lt hL hν hm (by rwa [abs_of_nonneg hx0])).of_norm

theorem weightedPolyGenFun_poly_eq_of_abs_lt {m : ℕ → ℝ} {L : ℕ} {ν₀ x : ℝ}
    (hL : 2 ≤ L) (hν : 0 < ν₀) (hm : ∀ l ∈ Finset.Icc 2 L, 0 ≤ m l)
    (hx : |x| * (((L : ℝ) - 1) * weightedPolyQ m L ((L : ℝ) / ((L : ℝ) - 1) * ν₀)) < ν₀) :
    x * weightedPolyQ m L (∑' n, weightedPolySeq m L ν₀ n * x ^ n) -
      (∑' n, weightedPolySeq m L ν₀ n * x ^ n) + ν₀ = 0 := by
  let a : ℕ → ℝ := fun n ↦ weightedPolySeq m L ν₀ n * x ^ n
  have ha_norm : Summable fun n ↦ ‖a n‖ := weightedPolyGenFun_summable_of_abs_lt hL hν hm hx
  have ha : Summable a := ha_norm.of_norm
  let P : ℝ := ∑' n, a n
  have hpow := fun l ↦ tsum_pow_eq_tsum_sum_polyCompositions ha_norm l
  have hprod : ∀ l n,
      ∑ i ∈ polyCompositions l n, ∏ j : Fin l, a (i j) =
        (∑ i ∈ polyCompositions l n, ∏ j : Fin l, weightedPolySeq m L ν₀ (i j)) * x ^ n := by
    intro l n; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [a, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      mem_polyCompositions.mp hi]
  have hterm_summ : ∀ l ∈ Finset.Icc 2 L,
      Summable fun n ↦
        (x * m l) * ((∑ i ∈ polyCompositions l n, ∏ j : Fin l, weightedPolySeq m L ν₀ (i j)) *
          x ^ n) := fun l _ ↦ ((hpow l).1.congr (hprod l)).mul_left (x * m l)
  have hsplit : P = ν₀ + ∑' n, a (n + 1) := by
    dsimp [P]; rw [ha.tsum_eq_zero_add]; simp [a]
  have hQ_eq : x * weightedPolyQ m L P = P - ν₀ := by
    rw [weightedPolyQ_def, Finset.mul_sum]
    calc
      ∑ l ∈ Finset.Icc 2 L, x * (m l * P ^ l)
          = ∑ l ∈ Finset.Icc 2 L, (x * m l) * ∑' n,
              (∑ i ∈ polyCompositions l n, ∏ j : Fin l, weightedPolySeq m L ν₀ (i j)) * x ^ n := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_assoc, (hpow l).2]; congr 2; exact tsum_congr (hprod l)
      _ = ∑ l ∈ Finset.Icc 2 L, ∑' n, (x * m l) *
            ((∑ i ∈ polyCompositions l n, ∏ j : Fin l, weightedPolySeq m L ν₀ (i j)) *
              x ^ n) :=
            Finset.sum_congr rfl fun l _ ↦
              ((hpow l).1.congr (hprod l)).tsum_mul_left _ |>.symm
      _ = ∑' n, ∑ l ∈ Finset.Icc 2 L, (x * m l) *
            ((∑ i ∈ polyCompositions l n, ∏ j : Fin l, weightedPolySeq m L ν₀ (i j)) *
              x ^ n) :=
            (Summable.tsum_finsetSum hterm_summ).symm
      _ = ∑' n, a (n + 1) := by
            refine tsum_congr fun n ↦ ?_
            dsimp [a]
            rw [weightedPolySeq_succ, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [pow_succ']; ring
      _ = P - ν₀ := by linarith
  linarith

theorem weightedPolyGenFun_lt {m : ℕ → ℝ} {L : ℕ} {ν₀ x : ℝ}
    (hL : 2 ≤ L) (hν : 0 < ν₀) (hm : ∀ l ∈ Finset.Icc 2 L, 0 ≤ m l) (hx0 : 0 ≤ x)
    (hx : x * (((L : ℝ) - 1) * weightedPolyQ m L ((L : ℝ) / ((L : ℝ) - 1) * ν₀)) < ν₀) :
    ∑' n, weightedPolySeq m L ν₀ n * x ^ n < (L : ℝ) / ((L : ℝ) - 1) * ν₀ := by
  let M : ℝ := (L : ℝ) / ((L : ℝ) - 1) * ν₀
  let Q : ℝ := weightedPolyQ m L M
  let P : ℝ := ∑' n, weightedPolySeq m L ν₀ n * x ^ n
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hMpos : 0 < M := mul_pos (div_pos (by positivity) hL1) hν
  have hQnn : 0 ≤ Q := weightedPolyQ_nonneg hm hMpos.le
  have hsumm := weightedPolyGenFun_summable hL hν hm hx0 hx
  have hP_le : P ≤ M := by
    rcases eq_or_lt_of_le hQnn with hQ0 | hQpos
    · have hm0 := eq_zero_of_weightedPolyQ_eq_zero hm hMpos hQ0.symm
      have hPe : P = ν₀ := by
        dsimp [P]; rw [hsumm.tsum_eq_zero_add]
        have htail : ∀ n, weightedPolySeq m L ν₀ (n + 1) * x ^ (n + 1) = 0 := by
          intro n; rw [weightedPolySeq_succ]
          have h0 : ∑ l ∈ Finset.Icc 2 L, m l *
              ∑ i ∈ polyCompositions l n, ∏ j : Fin l, weightedPolySeq m L ν₀ (i j) = 0 :=
            Finset.sum_eq_zero fun l hl ↦ by rw [hm0 l hl, zero_mul]
          rw [h0, zero_mul]
        simp [htail]
      rw [hPe]
      have h1 : (1 : ℝ) ≤ (L : ℝ) / ((L : ℝ) - 1) := by rw [le_div_iff₀ hL1]; linarith
      nlinarith
    · let x₀ : ℝ := ν₀ / (((L : ℝ) - 1) * Q)
      have hx_le : x ≤ x₀ := (le_div_iff₀ (mul_pos hL1 hQpos)).mpr hx.le
      refine hsumm.tsum_le_of_sum_range_le fun N ↦ ?_
      cases N with
      | zero => exact hMpos.le
      | succ k =>
        calc
          ∑ n ∈ Finset.range (k + 1), weightedPolySeq m L ν₀ n * x ^ n
              ≤ ∑ n ∈ Finset.range (k + 1), weightedPolySeq m L ν₀ n * x₀ ^ n := by
                gcongr with n _; exact weightedPolySeq_nonneg hm hν.le n
          _ ≤ M := weightedPolySeq_partialSum_le hL hν hm hQpos k
  refine lt_of_le_of_ne hP_le fun hPM ↦ ?_
  have heq := weightedPolyGenFun_poly_eq_of_abs_lt hL hν hm (by rwa [abs_of_nonneg hx0])
  have hPM' : (∑' n, weightedPolySeq m L ν₀ n * x ^ n) = M := hPM
  rw [hPM'] at heq
  have hQ_eq : x * Q = M - ν₀ := by linarith
  have hM_sub : ((L : ℝ) - 1) * (M - ν₀) = ν₀ := by
    dsimp [M]; field_simp [hL1.ne']; ring
  have hcontra : x * (((L : ℝ) - 1) * Q) = ν₀ := by
    calc
      x * (((L : ℝ) - 1) * Q) = ((L : ℝ) - 1) * (x * Q) := by ring
      _ = ((L : ℝ) - 1) * (M - ν₀) := by rw [hQ_eq]
      _ = ν₀ := hM_sub
  linarith

private lemma polyGenFun_cond {L : ℕ} {ν₀ x : ℝ} (hL : 2 ≤ L) (hν : 0 < ν₀)
    (hx : x < ν₀ / (((L : ℝ) - 1) * polyQ L ((L : ℝ) / ((L : ℝ) - 1) * ν₀))) :
    x * (((L : ℝ) - 1) * weightedPolyQ (fun _ ↦ 1) L ((L : ℝ) / ((L : ℝ) - 1) * ν₀)) < ν₀ := by
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hMpos : 0 < (L : ℝ) / ((L : ℝ) - 1) * ν₀ := mul_pos (div_pos (by positivity) hL1) hν
  have hQpos := polyQ_pos hL hMpos
  rw [← polyQ_eq_weightedPolyQ]
  exact (lt_div_iff₀ (mul_pos hL1 hQpos)).mp hx

theorem polyGenFun_summable {L : ℕ} {ν₀ x : ℝ} (hL : 2 ≤ L) (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < ν₀ / (((L : ℝ) - 1) * polyQ L ((L : ℝ) / ((L : ℝ) - 1) * ν₀))) :
    Summable fun n ↦ polySeq L ν₀ n * x ^ n :=
  weightedPolyGenFun_summable hL hν (fun _ _ ↦ zero_le_one) hx0 (polyGenFun_cond hL hν hx)

theorem polyGenFun_poly_eq {L : ℕ} {ν₀ x : ℝ} (hL : 2 ≤ L) (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < ν₀ / (((L : ℝ) - 1) * polyQ L ((L : ℝ) / ((L : ℝ) - 1) * ν₀))) :
    x * polyQ L (∑' n, polySeq L ν₀ n * x ^ n) - (∑' n, polySeq L ν₀ n * x ^ n) + ν₀ = 0 := by
  simpa only [polyQ_eq_weightedPolyQ, polySeq_def] using
    weightedPolyGenFun_poly_eq_of_abs_lt hL hν (fun _ _ ↦ zero_le_one)
      (by rw [abs_of_nonneg hx0]; exact polyGenFun_cond hL hν hx)

theorem polyGenFun_lt {L : ℕ} {ν₀ x : ℝ} (hL : 2 ≤ L) (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < ν₀ / (((L : ℝ) - 1) * polyQ L ((L : ℝ) / ((L : ℝ) - 1) * ν₀))) :
    ∑' n, polySeq L ν₀ n * x ^ n < (L : ℝ) / ((L : ℝ) - 1) * ν₀ :=
  weightedPolyGenFun_lt hL hν (fun _ _ ↦ zero_le_one) hx0 (polyGenFun_cond hL hν hx)

end GeneratingFunctions

section CubicMajorant

private def mCubic (l : ℕ) : ℝ := if l = 3 then 1 else 0

private lemma mCubic_nonneg : ∀ l ∈ Finset.Icc 2 3, 0 ≤ mCubic l := fun _ _ ↦ by
  dsimp [mCubic]; split_ifs <;> norm_num

private lemma weightedPolyQ_mCubic (x : ℝ) : weightedPolyQ mCubic 3 x = x ^ 3 := by
  rw [weightedPolyQ_def, show Finset.Icc 2 3 = {2, 3} from by decide, Finset.sum_pair (by decide)]
  simp [mCubic]

private lemma cubic_threshold_eq (ν₀ : ℝ) :
    (((3 : ℕ) : ℝ) - 1) * weightedPolyQ mCubic 3 (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) * ν₀) =
      (27 / 4 : ℝ) * ν₀ ^ 3 := by
  rw [weightedPolyQ_mCubic]; norm_num; ring

private lemma cubic_abs_lt_cond {ν₀ t : ℝ} (hν : 0 < ν₀) (ht : |t| < 4 / (27 * ν₀ ^ 2)) :
    |t| * ((((3 : ℕ) : ℝ) - 1) *
      weightedPolyQ mCubic 3 (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) * ν₀)) < ν₀ := by
  rw [cubic_threshold_eq]
  have hden : (0 : ℝ) < 27 * ν₀ ^ 2 := by positivity
  nlinarith [(lt_div_iff₀ hden).mp ht]

/-- Weak `3`-compositions of `n`: triples `(i₀, i₁, i₂)` summing to `n`. -/
def cubicCompositions (n : ℕ) : Finset (Fin 3 → ℕ) :=
  polyCompositions 3 n

theorem cubicCompositions_def (n : ℕ) :
    cubicCompositions n =
      (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n + 1)).filter
        (fun i ↦ ∑ j, i j = n) := by
  rw [cubicCompositions, polyCompositions_def]

@[simp]
theorem mem_cubicCompositions {n : ℕ} {i : Fin 3 → ℕ} :
    i ∈ cubicCompositions n ↔ ∑ j, i j = n :=
  mem_polyCompositions

/-- Cubic majorant sequence `ν₀, ν₁, ...` (`arXiv:2410.04998`, eq. (148)). -/
def cubicSeq (ν₀ : ℝ) : ℕ → ℝ :=
  weightedPolySeq mCubic 3 ν₀

@[simp]
theorem cubicSeq_zero (ν₀ : ℝ) : cubicSeq ν₀ 0 = ν₀ :=
  weightedPolySeq_zero _ _ _

theorem cubicSeq_succ (ν₀ : ℝ) (n : ℕ) :
    cubicSeq ν₀ (n + 1) = ∑ i ∈ cubicCompositions n, ∏ j : Fin 3, cubicSeq ν₀ (i j) := by
  rw [cubicSeq, weightedPolySeq_succ, show Finset.Icc 2 3 = {2, 3} from by decide,
    Finset.sum_pair (by decide)]
  simp [mCubic, cubicCompositions]

theorem cubicSeq_nonneg {ν₀ : ℝ} (hν : 0 ≤ ν₀) (n : ℕ) : 0 ≤ cubicSeq ν₀ n :=
  weightedPolySeq_nonneg mCubic_nonneg hν n

/-- Exponential bound `ν_n ≤ (3 / 2) * ν₀ * ((27 / 4) * ν₀ ^ 2) ^ n`
(`arXiv:2410.04998`, Proposition 2 proof, line 169). -/
theorem cubicSeq_le {ν₀ : ℝ} (hν : 0 ≤ ν₀) (n : ℕ) :
    cubicSeq ν₀ n ≤ (3 / 2 : ℝ) * ν₀ * ((27 / 4 : ℝ) * ν₀ ^ 2) ^ n := by
  have hle := weightedPolySeq_le (m := mCubic) (L := 3) (by decide) hν mCubic_nonneg n
  rw [cubic_threshold_eq] at hle
  have h1 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) * ν₀ = (3 / 2 : ℝ) * ν₀ := by norm_num
  have h2 : (27 / 4 : ℝ) * ν₀ ^ 3 / ν₀ = (27 / 4 : ℝ) * ν₀ ^ 2 := by
    rcases eq_or_lt_of_le hν with rfl | hνpos
    · simp
    · field_simp [hνpos.ne']
  rw [h1, h2] at hle
  exact hle

theorem cubicGenFun_summable_of_abs_lt {ν₀ x : ℝ} (hν : 0 < ν₀) (hx : |x| < 4 / (27 * ν₀ ^ 2)) :
    Summable fun n ↦ ‖cubicSeq ν₀ n * x ^ n‖ :=
  weightedPolyGenFun_summable_of_abs_lt (by decide) hν mCubic_nonneg (cubic_abs_lt_cond hν hx)

theorem cubicGenFun_summable {ν₀ x : ℝ} (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < 4 / (27 * ν₀ ^ 2)) :
    Summable fun n ↦ cubicSeq ν₀ n * x ^ n :=
  (cubicGenFun_summable_of_abs_lt hν (by rwa [abs_of_nonneg hx0])).of_norm

theorem cubicGenFun_poly_eq_of_abs_lt {ν₀ x : ℝ} (hν : 0 < ν₀)
    (hx : |x| < 4 / (27 * ν₀ ^ 2)) :
    x * (∑' n, cubicSeq ν₀ n * x ^ n) ^ 3 - (∑' n, cubicSeq ν₀ n * x ^ n) + ν₀ = 0 := by
  have heq := weightedPolyGenFun_poly_eq_of_abs_lt (by decide) hν mCubic_nonneg
    (cubic_abs_lt_cond hν hx)
  rwa [weightedPolyQ_mCubic] at heq

/-- Generating-function cubic equation `x * P ^ 3 - P + ν₀ = 0` (`arXiv:2410.04998`, eq. (160)). -/
theorem cubicGenFun_poly_eq {ν₀ x : ℝ} (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < 4 / (27 * ν₀ ^ 2)) :
    x * (∑' n, cubicSeq ν₀ n * x ^ n) ^ 3 - (∑' n, cubicSeq ν₀ n * x ^ n) + ν₀ = 0 :=
  cubicGenFun_poly_eq_of_abs_lt hν (by rwa [abs_of_nonneg hx0])

theorem cubicGenFun_lt {ν₀ x : ℝ} (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < 4 / (27 * ν₀ ^ 2)) :
    ∑' n, cubicSeq ν₀ n * x ^ n < (3 / 2 : ℝ) * ν₀ := by
  have hxabs := cubic_abs_lt_cond hν (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0] at hxabs
  have hlt := weightedPolyGenFun_lt (by decide) hν mCubic_nonneg hx0 hxabs
  have h1 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) * ν₀ = (3 / 2 : ℝ) * ν₀ := by norm_num
  rwa [h1] at hlt

theorem cubicGenFun_pos {ν₀ x : ℝ} (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < 4 / (27 * ν₀ ^ 2)) :
    0 < ∑' n, cubicSeq ν₀ n * x ^ n := by
  have hs := cubicGenFun_summable hν hx0 hx
  have h0 : ν₀ ≤ ∑' n, cubicSeq ν₀ n * x ^ n := by
    have := hs.le_tsum 0 (fun n _ ↦ mul_nonneg (cubicSeq_nonneg hν.le n) (pow_nonneg hx0 n))
    simpa using this
  linarith

/-- Algebraic identity `3 * x * P ^ 2 - 1 = -(3 * ν₀ / P) + 2` (`arXiv:2410.04998`, eq. (166)). -/
theorem cubicGenFun_three_mul_eq {ν₀ x : ℝ} (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < 4 / (27 * ν₀ ^ 2)) :
    3 * x * (∑' n, cubicSeq ν₀ n * x ^ n) ^ 2 - 1 =
      -(3 * ν₀ / (∑' n, cubicSeq ν₀ n * x ^ n)) + 2 := by
  have hPpos := cubicGenFun_pos hν hx0 hx
  have hpoly := cubicGenFun_poly_eq hν hx0 hx
  field_simp [hPpos.ne']
  linarith

/-- Bound `3 * x * P ^ 2 < 1` on `0 ≤ x < 4 / (27 * ν₀ ^ 2)` (`arXiv:2410.04998`, eq. (166)). -/
theorem cubicGenFun_three_mul_lt_one {ν₀ x : ℝ} (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < 4 / (27 * ν₀ ^ 2)) :
    3 * x * (∑' n, cubicSeq ν₀ n * x ^ n) ^ 2 < 1 := by
  have hPpos := cubicGenFun_pos hν hx0 hx
  have hPlt := cubicGenFun_lt hν hx0 hx
  have heq := cubicGenFun_three_mul_eq hν hx0 hx
  have hgt : 2 < 3 * ν₀ / (∑' n, cubicSeq ν₀ n * x ^ n) := by
    rw [lt_div_iff₀ hPpos]; linarith
  linarith

/-- Generating-function differential equation `P'(x) = -(P(x) ^ 3 / (3 * x * P(x) ^ 2 - 1))`
(`arXiv:2410.04998`, eq. (162)). -/
theorem cubicGenFun_hasDerivAt {ν₀ x : ℝ} (hν : 0 < ν₀) (hx0 : 0 ≤ x)
    (hx : x < 4 / (27 * ν₀ ^ 2)) :
    HasDerivAt (fun t ↦ ∑' n, cubicSeq ν₀ n * t ^ n)
      (-((∑' n, cubicSeq ν₀ n * x ^ n) ^ 3 /
        (3 * x * (∑' n, cubicSeq ν₀ n * x ^ n) ^ 2 - 1))) x := by
  let R : ℝ := 4 / (27 * ν₀ ^ 2)
  let r : ℝ := (x + R) / 2
  have hxr : x < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrpos : 0 < r := lt_of_le_of_lt hx0 hxr
  let K : ℝ := (27 / 4 : ℝ) * ν₀ ^ 2
  have hq0 : 0 ≤ K * r := by positivity
  have hq1 : K * r < 1 := by
    have hKR : K * R = 1 := by dsimp [K, R]; field_simp [hν.ne']
    have hKpos : 0 < K := by positivity
    nlinarith
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else ((3 / 2 : ℝ) * ν₀ * K) * ((n : ℝ) * (K * r) ^ (n - 1))
  have hu : Summable u := by
    have hnorm : ‖K * r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
    have hpow1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * (K * r) ^ k := by
      have hcomb := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).add
        (summable_geometric_of_lt_one hq0 hq1)
      exact hcomb.congr fun k ↦ by simp only [pow_one]; ring
    rw [← summable_nat_add_iff 1]
    refine (hpow1.mul_left ((3 / 2 : ℝ) * ν₀ * K)).congr fun k ↦ ?_
    simp [u, Nat.cast_add]
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℝ) r →
      HasDerivAt (fun t ↦ cubicSeq ν₀ n * t ^ n)
        (cubicSeq ν₀ n * ((n : ℝ) * y ^ (n - 1))) y := fun n y _ ↦
    (hasDerivAt_pow n y).const_mul (cubicSeq ν₀ n)
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℝ) r →
      ‖cubicSeq ν₀ n * ((n : ℝ) * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [u]
    | succ k =>
      have hyr : |y| ≤ r := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy; exact hy.le
      simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (cubicSeq_nonneg hν.le (k + 1)),
        abs_of_nonneg (by positivity), abs_pow]
      have hseq := cubicSeq_le hν.le (k + 1)
      calc
        cubicSeq ν₀ (k + 1) * ((↑(k + 1) : ℝ) * |y| ^ k)
            ≤ ((3 / 2 : ℝ) * ν₀ * K ^ (k + 1)) * ((↑(k + 1) : ℝ) * r ^ k) := by gcongr
        _ = ((3 / 2 : ℝ) * ν₀ * K) * ((↑(k + 1) : ℝ) * (K * r) ^ k) := by
              dsimp [K]; rw [pow_succ', mul_pow]; ring
  have hx_mem : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx0]; exact hxr
  have hf_deriv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hg hg' (Metric.mem_ball_self hrpos)
    (cubicGenFun_summable hν le_rfl (by positivity)) hx_mem
  have hf_poly := (((hasDerivAt_id x).mul (hf_deriv.pow 3)).sub hf_deriv).add_const ν₀
  have hzero :
      (fun t ↦ t * (∑' n, cubicSeq ν₀ n * t ^ n) ^ 3 - (∑' n, cubicSeq ν₀ n * t ^ n) + ν₀)
        =ᶠ[𝓝 x] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_mem] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact cubicGenFun_poly_eq_of_abs_lt hν (ht.trans hrR)
  have hderiv_eq := hf_poly.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero)
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub] at hderiv_eq
  have hdenom_lt : 3 * x * (∑' n, cubicSeq ν₀ n * x ^ n) ^ 2 - 1 < 0 :=
    sub_neg.mpr (cubicGenFun_three_mul_lt_one hν hx0 hx)
  have hP'_eq :
      ∑' n, cubicSeq ν₀ n * ((n : ℝ) * x ^ (n - 1)) =
        -((∑' n, cubicSeq ν₀ n * x ^ n) ^ 3 /
          (3 * x * (∑' n, cubicSeq ν₀ n * x ^ n) ^ 2 - 1)) := by
    rw [← neg_div, eq_div_iff hdenom_lt.ne]; linarith
  rwa [hP'_eq] at hf_deriv

end CubicMajorant

end

end Papers.arxiv_2410_04998
