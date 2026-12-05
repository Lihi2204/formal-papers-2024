module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08792.Characterizations
public import Papers.arxiv_2401_08792.EnvelopingNorm

import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Sections 4.2 and 4.3: Domination of d-Limited, d-Andrews, and Almost Variants

Formalization of Sections 4.2 and 4.3 (`\label{ws-seq-Lim-dom}` through
`\label{d-aLim-aAnd-dom}`) of Emelyanov, Erkurşun-Özcan, and Gorokhova,
*d-Operators in Banach Lattices* (`arXiv:2401.08792`), under standard Lean axioms:

- **Dual sequential lattice continuity & property `(d)` (`\cite[Definition 1]{Elbour}`)**:
  `HasSeqWeakStarContinuousLatticeOps`, `HasSeqWeakContinuousLatticeOps`, `HasPropertyD`,
  and `HasSeqWeakStarContinuousLatticeOps.hasPropertyD`.
- **Positive-functional domination inequality (Formula (4))**:
  `norm_ofOrderedDual_apply_le_of_isPositiveOperator`,
  `ofOrderedDual_abs_apply_le_of_operatorLe`,
  `norm_ofOrderedDual_apply_le_abs_apply_of_operatorLe`.
- **Theorem 5 & Theorem 6**:
  `IsDLimited.of_nonneg_le_of_hasSeqWeakStarContinuousLatticeOps` and
  `IsDAndrews.of_nonneg_le_of_hasSeqWeakContinuousLatticeOps`.
- **Disjoint weakly null modulus (`\cite[Theorem 4.34]{AB1}`) & Theorem 7**:
  `tendsto_toWeakSpace_abs_zero_of_isDisjointSeq_of_tendsto_toWeakSpace_zero`,
  `IsDAlmostLimited.of_nonneg_le_of_hasPropertyD`, and `IsDAlmostAndrews.of_nonneg_le`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2401_08792

/-! ### Dual Sequential Lattice Continuity and Property (d) -/

section DualLatticeContinuity

/-- A normed Riesz space `F` has *sequentially weak*-continuous lattice operations in `F'`* if
every weak*-null sequence `(f_n)` in `OrderedDual F` has weak*-null modulus `(|f_n|)`. -/
def HasSeqWeakStarContinuousLatticeOps (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] : Prop :=
  ∀ f : ℕ → OrderedDual F,
    Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n))) atTop (nhds 0) →
    Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual |f n|)) atTop (nhds 0)

theorem hasSeqWeakStarContinuousLatticeOps_def (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] :
    HasSeqWeakStarContinuousLatticeOps F ↔ ∀ f : ℕ → OrderedDual F,
      Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n))) atTop (nhds 0) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual |f n|)) atTop (nhds 0) :=
  Iff.rfl

@[simp, grind =]
theorem hasSeqWeakStarContinuousLatticeOps_iff (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] :
    HasSeqWeakStarContinuousLatticeOps F ↔ ∀ f : ℕ → OrderedDual F,
      Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n))) atTop (nhds 0) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual |f n|)) atTop (nhds 0) :=
  Iff.rfl

/-- A normed Riesz space `F` has *sequentially weakly continuous lattice operations in `F'`* if
every weakly null sequence `(f_n)` in `OrderedDual F` has weakly null modulus `(|f_n|)`. -/
def HasSeqWeakContinuousLatticeOps (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] : Prop :=
  ∀ f : ℕ → OrderedDual F,
    Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
      atTop (nhds 0) →
    Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual |f n|))
      atTop (nhds 0)

theorem hasSeqWeakContinuousLatticeOps_def (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] :
    HasSeqWeakContinuousLatticeOps F ↔ ∀ f : ℕ → OrderedDual F,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
        atTop (nhds 0) →
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual |f n|))
        atTop (nhds 0) := Iff.rfl

@[simp, grind =]
theorem hasSeqWeakContinuousLatticeOps_iff (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] :
    HasSeqWeakContinuousLatticeOps F ↔ ∀ f : ℕ → OrderedDual F,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
        atTop (nhds 0) →
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual |f n|))
        atTop (nhds 0) := Iff.rfl

/-- A normed Riesz space `F` has *property `(d)`* (`\cite[Definition 1]{Elbour}`) if `|f_n| → 0`
weak* for every disjoint weak*-null sequence `(f_n)` in `OrderedDual F`. -/
def HasPropertyD (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] : Prop :=
  ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
    Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n))) atTop (nhds 0) →
    Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual |f n|)) atTop (nhds 0)

theorem hasPropertyD_def (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] :
    HasPropertyD F ↔ ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
      Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n))) atTop (nhds 0) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual |f n|)) atTop (nhds 0) :=
  Iff.rfl

@[simp, grind =]
theorem hasPropertyD_iff (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] :
    HasPropertyD F ↔ ∀ f : ℕ → OrderedDual F, IsDisjointSeq f →
      Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n))) atTop (nhds 0) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual |f n|)) atTop (nhds 0) :=
  Iff.rfl

/-- Sequential weak*-continuity of lattice operations in `OrderedDual F` implies property `(d)`. -/
theorem HasSeqWeakStarContinuousLatticeOps.hasPropertyD {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    (hF : HasSeqWeakStarContinuousLatticeOps F) : HasPropertyD F := fun f _ hf ↦ hF f hf

end DualLatticeContinuity

/-! ### Positive-Functional Domination Inequality (Formula (4)) -/

section DominationInequality

private lemma ofOrderedDual_apply_le_abs_apply_abs {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    (f : OrderedDual F) (y : F) :
    OrderedDual.ofOrderedDual f y ≤ OrderedDual.ofOrderedDual |f| |y| := by
  have h1 := le_abs_self f y⁺ (posPart_nonneg y)
  have h2 : -(OrderedDual.ofOrderedDual f y⁻) ≤ OrderedDual.ofOrderedDual |f| y⁻ := by
    simpa using neg_le_abs f y⁻ (negPart_nonneg y)
  have h3 : OrderedDual.ofOrderedDual f y =
      OrderedDual.ofOrderedDual f y⁺ - OrderedDual.ofOrderedDual f y⁻ := by
    rw [← map_sub, posPart_sub_negPart]
  have h4 : OrderedDual.ofOrderedDual |f| |y| =
      OrderedDual.ofOrderedDual |f| y⁺ + OrderedDual.ofOrderedDual |f| y⁻ := by
    rw [← map_add, posPart_add_negPart]
  linarith

/-- For any `f : OrderedDual F` and `y : F`, `‖f y‖ ≤ |f| |y|`. -/
theorem norm_ofOrderedDual_apply_le_abs_apply_abs {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    (f : OrderedDual F) (y : F) :
    ‖OrderedDual.ofOrderedDual f y‖ ≤ OrderedDual.ofOrderedDual |f| |y| := by
  rw [Real.norm_eq_abs, abs_le]; refine ⟨?_, ofOrderedDual_apply_le_abs_apply_abs f y⟩
  have hneg := ofOrderedDual_apply_le_abs_apply_abs (-f) y
  rw [abs_neg, map_neg, neg_apply] at hneg; linarith

/-- First half of Formula (4): for `0 ≤ S`, `‖f (S d)‖ ≤ |f| (S |d|)`. -/
theorem norm_ofOrderedDual_apply_le_of_isPositiveOperator {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {S : E →L[ℝ] F} (hS : IsPositiveOperator S) (f : OrderedDual F) (d : E) :
    ‖OrderedDual.ofOrderedDual f (S d)‖ ≤ OrderedDual.ofOrderedDual |f| (S |d|) := by
  refine (norm_ofOrderedDual_apply_le_abs_apply_abs f (S d)).trans ?_
  have habs_le : |S d| ≤ S |d| :=
    sup_le (hS.mono (le_abs_self d)) (by rw [← map_neg]; exact hS.mono (neg_le_abs d))
  have hnonneg := OrderedDual.nonneg_iff.mp (abs_nonneg f) _ (sub_nonneg.mpr habs_le)
  rw [map_sub] at hnonneg; linarith

/-- Second half of Formula (4): for `S ≤ T`, `|f| (S |d|) ≤ |f| (T |d|)`. -/
theorem ofOrderedDual_abs_apply_le_of_operatorLe {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hST : OperatorLe S T) (f : OrderedDual F) (d : E) :
    OrderedDual.ofOrderedDual |f| (S |d|) ≤ OrderedDual.ofOrderedDual |f| (T |d|) := by
  have hnonneg := OrderedDual.nonneg_iff.mp (abs_nonneg f) _
    (sub_nonneg.mpr ((operatorLe_iff S T).mp hST (abs_nonneg d)))
  rw [map_sub] at hnonneg; linarith

/-- Combined Formula (4): for `0 ≤ S ≤ T`, `‖f (S d)‖ ≤ |f| (T |d|)`. -/
theorem norm_ofOrderedDual_apply_le_abs_apply_of_operatorLe {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : IsPositiveOperator S) (hST : OperatorLe S T)
    (f : OrderedDual F) (d : E) :
    ‖OrderedDual.ofOrderedDual f (S d)‖ ≤ OrderedDual.ofOrderedDual |f| (T |d|) :=
  (norm_ofOrderedDual_apply_le_of_isPositiveOperator hS f d).trans
    (ofOrderedDual_abs_apply_le_of_operatorLe hST f d)

end DominationInequality

/-! ### Theorems 5 and 6: Domination of d-Limited and d-Andrews Operators -/

section DominationTheorems56

private lemma tendstoUniformlyZeroOn_of_operatorLe_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : IsPositiveOperator S) (hST : OperatorLe S T)
    {D : Set E} (hD_nonneg : ∀ d ∈ D, 0 ≤ d) {f : ℕ → OrderedDual F}
    (hunif : TendstoUniformlyZeroOn (fun n y ↦ OrderedDual.ofOrderedDual |f n| y) (T '' D)) :
    TendstoUniformlyZeroOn (fun n y ↦ OrderedDual.ofOrderedDual (f n) y) (S '' D) := by
  refine tendstoUniformlyZeroOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := tendstoUniformlyZeroOn_iff.mp hunif ε hε
  refine ⟨N, ?_⟩; rintro n hn _ ⟨d, hd, rfl⟩
  have hdom := norm_ofOrderedDual_apply_le_abs_apply_of_operatorLe hS hST (f n) d
  rw [abs_of_nonneg (hD_nonneg d hd)] at hdom
  exact hdom.trans_lt ((Real.le_norm_self _).trans_lt (hN n hn (T d) (mem_image_of_mem T hd)))

/-- **Theorem 5**: If `0 ≤ S ≤ T`, `T` is d-limited, and `F'` has
sequentially weak*-continuous lattice operations, then `S` is d-limited. -/
theorem IsDLimited.of_nonneg_le_of_hasSeqWeakStarContinuousLatticeOps {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : IsPositiveOperator S) (hST : OperatorLe S T)
    (hT : IsDLimited T) (hF : HasSeqWeakStarContinuousLatticeOps F) : IsDLimited S := by
  refine ((isDLimited_tfae S).out 2 1).mp fun D hD hnorm ↦ ?_
  have hDbdd : IsDisjointBounded D := isDisjointBounded_iff.mpr
    ⟨hD, isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ (hnorm x hx).2.le⟩⟩
  refine isLimitedSet_iff.mpr ⟨S.lipschitzWith.isBounded_image hDbdd.isBounded, fun g hg ↦ ?_⟩
  let f : ℕ → OrderedDual F := fun n ↦ OrderedDual.toOrderedDual (g n)
  have hf : Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n)))
      atTop (nhds 0) := by simpa [f] using hg
  have hunif := (isLimitedSet_iff.mp ((isDLimited_iff.mp hT) D hDbdd)).2
    (fun n ↦ OrderedDual.ofOrderedDual |f n|) (hF f hf)
  simpa [f] using
    tendstoUniformlyZeroOn_of_operatorLe_nonneg hS hST (fun x hx ↦ (hnorm x hx).1) hunif

/-- **Theorem 6**: If `0 ≤ S ≤ T`, `T` is d-Andrews, and `F'` has
sequentially weakly continuous lattice operations, then `S` is d-Andrews. -/
theorem IsDAndrews.of_nonneg_le_of_hasSeqWeakContinuousLatticeOps {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : IsPositiveOperator S) (hST : OperatorLe S T)
    (hT : IsDAndrews T) (hF : HasSeqWeakContinuousLatticeOps F) : IsDAndrews S := by
  refine ((isDAndrews_tfae S).out 2 1).mp fun D hD hnorm ↦ ?_
  have hDbdd : IsDisjointBounded D := isDisjointBounded_iff.mpr
    ⟨hD, isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ (hnorm x hx).2.le⟩⟩
  refine isDunfordPettisSet_iff.mpr ⟨S.lipschitzWith.isBounded_image hDbdd.isBounded, fun g hg ↦ ?_⟩
  let f : ℕ → OrderedDual F := fun n ↦ OrderedDual.toOrderedDual (g n)
  have hf : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
      atTop (nhds 0) := by simpa [f] using hg
  have hunif := (isDunfordPettisSet_iff.mp ((isDAndrews_iff.mp hT) D hDbdd)).2
    (fun n ↦ OrderedDual.ofOrderedDual |f n|) (hF f hf)
  simpa [f] using
    tendstoUniformlyZeroOn_of_operatorLe_nonneg hS hST (fun x hx ↦ (hnorm x hx).1) hunif

end DominationTheorems56

/-! ### Disjoint Weakly Null Sequences in Dual Banach Lattices (`\cite[Theorem 4.34]{AB1}`) -/

section DisjointWeaklyNullModulus

private lemma lpOne_summable_norm (y : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k : ℕ ↦ ‖y k‖) := by
  simpa [ENNReal.toReal_one] using
    (memℓp_gen_iff (by rw [ENNReal.toReal_one]; exact zero_lt_one)).mp y.2

private lemma lpOne_norm_eq_tsum (y : lp (fun _ : ℕ ↦ ℝ) 1) : ‖y‖ = ∑' k : ℕ, ‖y k‖ := by
  simpa [ENNReal.toReal_one] using
    lp.norm_eq_tsum_rpow (by rw [ENNReal.toReal_one]; exact zero_lt_one) y

private lemma norm_mul_le_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) : ‖a * b‖ ≤ ‖b‖ := by
  rw [norm_mul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg b)).trans_eq (one_mul ‖b‖)

private noncomputable def lpOneDualOfBound (c : ℕ → ℝ) (hc : ∀ k, |c k| ≤ 1) :
    StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∑' k : ℕ, c k * y k
      map_add' := fun y₁ y₂ ↦ by
        have h1 := Summable.of_norm_bounded (lpOne_summable_norm y₁)
          fun k ↦ norm_mul_le_of_abs_le_one (hc k)
        have h2 := Summable.of_norm_bounded (lpOne_summable_norm y₂)
          fun k ↦ norm_mul_le_of_abs_le_one (hc k)
        simpa only [lp.coeFn_add, Pi.add_apply, mul_add] using h1.tsum_add h2
      map_smul' := fun r y ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hs := Summable.of_norm_bounded (lpOne_summable_norm y)
          fun k ↦ norm_mul_le_of_abs_le_one (hc k)
        have hmul : (fun k ↦ c k * (r * y k)) = fun k ↦ r * (c k * y k) := by ext k; ring
        rw [hmul, hs.tsum_mul_left] } 1
    fun y ↦ by
      have hs : Summable (fun k ↦ ‖c k * y k‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_mul_le_of_abs_le_one (hc k)) (lpOne_summable_norm y)
      calc ‖∑' k : ℕ, c k * y k‖ ≤ ∑' k : ℕ, ‖c k * y k‖ := norm_tsum_le_tsum_norm hs
        _ ≤ ∑' k : ℕ, ‖y k‖ :=
            hs.tsum_le_tsum (fun k ↦ norm_mul_le_of_abs_le_one (hc k)) (lpOne_summable_norm y)
        _ = 1 * ‖y‖ := by rw [one_mul, lpOne_norm_eq_tsum]

private lemma tendsto_norm_zero_of_tendsto_weak_lpOne {y : ℕ → lp (fun _ : ℕ ↦ ℝ) 1}
    (hy : ∀ Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1), Tendsto (fun n ↦ Λ (y n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ ‖y n‖) atTop (nhds 0) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  have hge_freq : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ‖y n‖ := fun N ↦ by
    obtain ⟨n, hn, hd⟩ := hex N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd; exact ⟨n, hn, hd⟩
  have hcoord : ∀ k : ℕ, Tendsto (fun n ↦ ‖y n k‖) atTop (nhds 0) := fun k ↦ by
    let ek : ℕ → ℝ := Pi.single k 1
    have hek : ∀ j, |ek j| ≤ 1 := fun j ↦ by
      dsimp [ek]; by_cases hjk : j = k <;> simp [Pi.single_eq_of_ne, hjk]
    have hlim := hy (lpOneDualOfBound ek hek)
    have heq : (fun n ↦ lpOneDualOfBound ek hek (y n)) = fun n ↦ y n k := by
      ext n; change ∑' j, ek j * y n j = y n k
      have hterm : (fun j ↦ ek j * y n j) = Pi.single k (y n k) := by
        ext j; by_cases hjk : j = k <;> simp [ek, Pi.single_eq_of_ne, hjk]
      rw [hterm, tsum_pi_single]
    rw [heq] at hlim; simpa [Real.norm_eq_abs] using hlim.norm
  have hhead : ∀ M : ℕ, Tendsto (fun n ↦ ∑ k ∈ Finset.range M, ‖y n k‖) atTop (nhds 0) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => simp only [Finset.sum_range_succ]; simpa using ih.add (hcoord M)
  have htail : ∀ n : ℕ, Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ‖y n (k + M)‖) atTop (nhds 0) := fun n ↦ by
    have hs := lpOne_summable_norm (y n)
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, ‖y n k‖)).sub hs.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    exact hsub.congr fun M ↦ by rw [← hs.sum_add_tsum_nat_add M, add_sub_cancel_left]
  let S := {p : ℕ × ℕ // ε ≤ ‖y p.1‖ ∧ ∑ k ∈ Finset.range p.2, ‖y p.1 k‖ < ε / 5}
  have hinit : ∃ p : S, True := by
    obtain ⟨n₀, _, hn₀⟩ := hge_freq 0; exact ⟨⟨⟨n₀, 0⟩, hn₀, by simp [hε]⟩, trivial⟩
  have hstep : ∀ p : S, ∃ q : S, p.1.1 < q.1.1 ∧ p.1.2 < q.1.2 ∧
      ∑' k : ℕ, ‖y p.1.1 (k + q.1.2)‖ < ε / 5 := by
    rintro ⟨⟨n, K⟩, _, _⟩
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (htail n) (ε / 5) (by positivity)
    let K' := max (K + 1) M₀
    have hK'tail : ∑' k : ℕ, ‖y n (k + K')‖ < ε / 5 := by
      have hk := hM₀ K' (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at hk
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hhead K') (ε / 5) (by positivity)
    obtain ⟨n', hn'ge, hn'norm⟩ := hge_freq (max (n + 1) N₁)
    have hn'head : ∑ k ∈ Finset.range K', ‖y n' k‖ < ε / 5 := by
      have hk := hN₁ n' ((le_max_right _ _).trans hn'ge)
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hk
    exact ⟨⟨⟨n', K'⟩, hn'norm, hn'head⟩, Nat.lt_of_succ_le ((le_max_left _ _).trans hn'ge),
      Nat.lt_of_succ_le (le_max_left _ _), hK'tail⟩
  let seq : ℕ → S := fun m ↦
    Nat.rec (Classical.choose hinit) (fun _ ih ↦ Classical.choose (hstep ih)) m
  let n : ℕ → ℕ := fun m ↦ (seq m).1.1; let K : ℕ → ℕ := fun m ↦ (seq m).1.2
  have hK_mono : StrictMono K :=
    strictMono_nat_of_lt_succ fun m ↦ (Classical.choose_spec (hstep (seq m))).2.1
  classical
  let c : ℕ → ℝ := fun k ↦ if h : ∃ m : ℕ, K m ≤ k ∧ k < K (m + 1) then
    if (0 : ℝ) ≤ y (n (Classical.choose h)) k then 1 else -1 else 0
  have hc_bound : ∀ k, |c k| ≤ 1 := fun k ↦ by dsimp [c]; split_ifs <;> norm_num
  have hc_block : ∀ (m k : ℕ), K m ≤ k → k < K (m + 1) → c k * y (n m) k = ‖y (n m) k‖ := by
    intro m k hkm hkm1; have hex_m : ∃ m' : ℕ, K m' ≤ k ∧ k < K (m' + 1) := ⟨m, hkm, hkm1⟩
    have hm_eq : Classical.choose hex_m = m := by
      obtain ⟨h1, h2⟩ := Classical.choose_spec hex_m; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (h2.trans_le (hK_mono.monotone (Nat.succ_le_of_lt hlt))).not_ge hkm
      · exact (hkm1.trans_le (hK_mono.monotone (Nat.succ_le_of_lt hgt))).not_ge h1
    by_cases hnonneg : (0 : ℝ) ≤ y (n m) k
    · simp [c, hex_m, hm_eq, hnonneg, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    · push Not at hnonneg
      simp [c, hex_m, hm_eq, not_le.mpr hnonneg, Real.norm_eq_abs, abs_of_neg hnonneg]
  let Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := lpOneDualOfBound c hc_bound
  have hΛ_ge : ∀ m : ℕ, ε / 5 ≤ Λ (y (n m)) := fun m ↦ by
    change ε / 5 ≤ ∑' k, c k * y (n m) k; have hs_norm := lpOne_summable_norm (y (n m))
    have hs_prod := Summable.of_norm_bounded hs_norm fun k ↦ norm_mul_le_of_abs_le_one (hc_bound k)
    have hsplit_norm := lpOne_norm_eq_tsum (y (n m))
    rw [← hs_norm.sum_add_tsum_nat_add (K (m + 1)),
      ← Finset.sum_range_add_sum_Ico _ (hK_mono.monotone (Nat.le_succ m))] at hsplit_norm
    have hmid : 3 * ε / 5 ≤ ∑ k ∈ Finset.Ico (K m) (K (m + 1)), ‖y (n m) k‖ := by
      linarith [(seq m).2.1, (seq m).2.2, (Classical.choose_spec (hstep (seq m))).2.2]
    have hsplit_prod := hs_prod.sum_add_tsum_nat_add (K (m + 1))
    rw [← Finset.sum_range_add_sum_Ico _ (hK_mono.monotone (Nat.le_succ m))] at hsplit_prod
    have hmid_eq : ∑ k ∈ Finset.Ico (K m) (K (m + 1)), c k * y (n m) k =
        ∑ k ∈ Finset.Ico (K m) (K (m + 1)), ‖y (n m) k‖ := Finset.sum_congr rfl fun k hk ↦
      hc_block m k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    have hhead_b : |∑ k ∈ Finset.range (K m), c k * y (n m) k| ≤
        ∑ k ∈ Finset.range (K m), ‖y (n m) k‖ := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ norm_mul_le_of_abs_le_one (hc_bound k))
    have htail_norm : Summable (fun k : ℕ ↦ ‖y (n m) (k + K (m + 1))‖) :=
      hs_norm.comp_injective fun _ _ h ↦ Nat.add_right_cancel h
    have htail_prod : Summable (fun k : ℕ ↦ ‖c (k + K (m + 1)) * y (n m) (k + K (m + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_mul_le_of_abs_le_one (hc_bound _)) htail_norm
    have htail_b : |∑' k : ℕ, c (k + K (m + 1)) * y (n m) (k + K (m + 1))| ≤
        ∑' k : ℕ, ‖y (n m) (k + K (m + 1))‖ := (norm_tsum_le_tsum_norm htail_prod).trans
      (htail_prod.tsum_le_tsum (fun k ↦ norm_mul_le_of_abs_le_one (hc_bound _)) htail_norm)
    rw [← hsplit_prod, hmid_eq]; have h1 := (abs_le.mp hhead_b).1; have h2 := (abs_le.mp htail_b).1
    linarith [(seq m).2.2, (Classical.choose_spec (hstep (seq m))).2.2]
  have hn_mono : StrictMono n :=
    strictMono_nat_of_lt_succ fun m ↦ (Classical.choose_spec (hstep (seq m))).1
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp ((hy Λ).comp hn_mono.tendsto_atTop)
    (ε / 5) (by positivity)
  have hmm := hm m le_rfl; rw [Function.comp_apply, Real.dist_eq, sub_zero,
    abs_of_nonneg ((by positivity : (0 : ℝ) ≤ ε / 5).trans (hΛ_ge m))] at hmm
  linarith [hΛ_ge m]

section LatticeInfBounds

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

private lemma add_inf_le_inf_add_inf {a b c : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ (a ⊓ c) + (b ⊓ c) := by
  have h1 : (a + b) ⊓ c ≤ (a ⊓ c) + b :=
    (inf_le_inf_left _ (le_add_of_nonneg_right hb)).trans (sub_le_iff_le_add.mp
      (le_inf (sub_le_iff_le_add.mpr inf_le_left) (sub_le_iff_le_add.mpr inf_le_right)))
  have h2 : (a + b) ⊓ c ≤ (a ⊓ c) + c := inf_le_right.trans (le_add_of_nonneg_left (le_inf ha hc))
  exact (le_inf h1 h2).trans (sub_le_iff_le_add'.mp
    (le_inf (sub_le_iff_le_add'.mpr inf_le_left) (sub_le_iff_le_add'.mpr inf_le_right)))

private lemma disjoint_sum_right {s : Finset ℕ} {a : ℕ → X} {z : X}
    (hdisj : ∀ i ∈ s, VectorLattice.Disjoint z (a i)) :
    VectorLattice.Disjoint z (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m u hm ih =>
    rw [Finset.sum_insert hm]
    exact VectorLattice.disjoint_add_right (hdisj m (Finset.mem_insert_self m u))
      (ih fun i hi ↦ hdisj i (Finset.mem_insert_of_mem hi))

private lemma sum_le_of_pairwise_disjoint_le {s : Finset ℕ} {a : ℕ → X} {ψ : X} (hψ : 0 ≤ ψ)
    (ha_nonneg : ∀ i ∈ s, 0 ≤ a i) (ha_le : ∀ i ∈ s, a i ≤ ψ)
    (ha_disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → VectorLattice.Disjoint (a i) (a j)) :
    ∑ i ∈ s, a i ≤ ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hψ
  | @insert k t hk ih =>
    rw [Finset.sum_insert hk, VectorLattice.add_eq_sup_of_disjoint_of_nonneg
      (ha_nonneg k (Finset.mem_insert_self k t))
      (Finset.sum_nonneg fun i hi ↦ ha_nonneg i (Finset.mem_insert_of_mem hi))
      (disjoint_sum_right fun i hi ↦ ha_disj k (Finset.mem_insert_self k t)
        i (Finset.mem_insert_of_mem hi) (fun h ↦ hk (h ▸ hi)))]
    exact sup_le (ha_le k (Finset.mem_insert_self k t))
      (ih (fun i hi ↦ ha_nonneg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha_le i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦ ha_disj i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij))

end LatticeInfBounds

section OrderedModuleInfBounds

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [IsOrderedModule ℝ X]

omit [IsOrderedAddMonoid X] in
private lemma smul_inf_of_pos {c : ℝ} (hc : 0 < c) (a b : X) :
    c • (a ⊓ b) = (c • a) ⊓ (c • b) := by
  refine le_antisymm (le_inf (smul_le_smul_of_nonneg_left inf_le_left hc.le)
    (smul_le_smul_of_nonneg_left inf_le_right hc.le)) ?_
  have h1 := (smul_le_smul_of_nonneg_left (inf_le_left : (c • a) ⊓ (c • b) ≤ c • a)
    (inv_nonneg.mpr hc.le)).trans_eq (inv_smul_smul₀ hc.ne' a)
  have h2 := (smul_le_smul_of_nonneg_left (inf_le_right : (c • a) ⊓ (c • b) ≤ c • b)
    (inv_nonneg.mpr hc.le)).trans_eq (inv_smul_smul₀ hc.ne' b)
  simpa [smul_inv_smul₀ hc.ne'] using smul_le_smul_of_nonneg_left (le_inf h1 h2) hc.le

private lemma abs_posOrNeg_smul_nonneg_le {M : ℝ} (hM : 0 ≤ M) (x : X) (b : Bool) :
    |if b then M • x⁺ else M • x⁻| ≤ |M • x| := by
  rw [abs_of_nonneg (by cases b <;> simp [smul_nonneg hM, posPart_nonneg, negPart_nonneg])]
  have hle : (if b then M • x⁺ else M • x⁻) ≤ M • |x| := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact smul_le_smul_of_nonneg_left (sup_le (neg_le_abs x) (abs_nonneg x)) hM
    · exact smul_le_smul_of_nonneg_left (sup_le (le_abs_self x) (abs_nonneg x)) hM
  refine hle.trans ?_; rcases eq_or_lt_of_le hM with rfl | hMpos
  · simp
  · have h1 := (inv_smul_smul₀ hMpos.ne' x).symm.trans_le
      (smul_le_smul_of_nonneg_left (le_abs_self (M • x)) (inv_nonneg.mpr hMpos.le))
    have h2 : -x ≤ M⁻¹ • |M • x| := by
      rw [← inv_smul_smul₀ hMpos.ne' (-x), smul_neg]
      exact smul_le_smul_of_nonneg_left (neg_le_abs (M • x)) (inv_nonneg.mpr hMpos.le)
    change M • (x ⊔ -x) ≤ |M • x|
    simpa [smul_inv_smul₀ hMpos.ne'] using smul_le_smul_of_nonneg_left (sup_le h1 h2) hMpos.le

private lemma disjoint_posOrNeg_smul {f : ℕ → X} (hf : IsDisjointSeq f)
    {M : ℝ} (hM : 0 ≤ M) (i j : ℕ) (hij : i ≠ j) :
    VectorLattice.Disjoint
      (if Even i then M • (f (i / 2))⁺ else M • (f (i / 2))⁻)
      (if Even j then M • (f (j / 2))⁺ else M • (f (j / 2))⁻) := by
  by_cases hdiv : i / 2 = j / 2
  · have hpar : Even i ↔ ¬ Even j := by rw [Nat.even_iff, Nat.even_iff]; omega
    by_cases hi : Even i
    · simp only [hi, ↓reduceIte, hpar.mp hi, hdiv]
      exact VectorLattice.disjoint_smul_left M
        (VectorLattice.disjoint_smul_right M (VectorLattice.disjoint_posPart_negPart (f (j / 2))))
    · simp only [hi, ↓reduceIte, not_not.mp (hpar.not.mp hi), hdiv]
      exact VectorLattice.disjoint_smul_left M
        (VectorLattice.disjoint_smul_right M
          (VectorLattice.disjoint_posPart_negPart (f (j / 2))).symm)
  · classical
    have h1 : |if Even i then M • (f (i / 2))⁺ else M • (f (i / 2))⁻| ≤ |M • f (i / 2)| := by
      simpa [decide_eq_true_eq] using abs_posOrNeg_smul_nonneg_le hM (f (i / 2)) (decide (Even i))
    have h2 : |if Even j then M • (f (j / 2))⁺ else M • (f (j / 2))⁻| ≤ |M • f (j / 2)| := by
      simpa [decide_eq_true_eq] using abs_posOrNeg_smul_nonneg_le hM (f (j / 2)) (decide (Even j))
    exact VectorLattice.disjoint_of_abs_le_left h1 (VectorLattice.disjoint_of_abs_le_right h2
      (VectorLattice.disjoint_smul_left M
        (VectorLattice.disjoint_smul_right M ((isDisjointSeq_iff.mp hf) hdiv))))

end OrderedModuleInfBounds

section CarrierProjection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] [HasSolidNorm X]

omit [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] [HasSolidNorm X] in
private noncomputable def carrierProjCone (Φ : StrongDual ℝ X) (u ψ : X) : ℝ :=
  sSup (Set.range fun N : ℕ ↦ Φ (ψ ⊓ (N : ℝ) • u))

omit [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] [HasSolidNorm X] in
private lemma carrierProjCone_zero_mem (Φ : StrongDual ℝ X) {u ψ : X} (hψ : 0 ≤ ψ) :
    (0 : ℝ) ∈ Set.range fun N : ℕ ↦ Φ (ψ ⊓ (N : ℝ) • u) :=
  ⟨0, by simp [zero_smul, inf_of_le_right hψ]⟩

omit [IsOrderedModule ℝ X] [HasSolidNorm X] in
private lemma carrierProjCone_bddAbove (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    (u ψ : X) : BddAbove (Set.range fun N : ℕ ↦ Φ (ψ ⊓ (N : ℝ) • u)) := by
  refine ⟨Φ ψ, ?_⟩; rintro _ ⟨N, rfl⟩
  have hpos := hΦ _ (sub_nonneg.mpr (inf_le_left : ψ ⊓ (N : ℝ) • u ≤ ψ))
  rw [map_sub] at hpos; linarith

omit [IsOrderedModule ℝ X] [HasSolidNorm X] in
private lemma carrierProjCone_nonneg (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    {u ψ : X} (hψ : 0 ≤ ψ) : 0 ≤ carrierProjCone Φ u ψ :=
  le_csSup (carrierProjCone_bddAbove Φ hΦ u ψ) (carrierProjCone_zero_mem Φ hψ)

omit [IsOrderedModule ℝ X] [HasSolidNorm X] in
private lemma carrierProjCone_le (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    {u ψ : X} (hψ : 0 ≤ ψ) : carrierProjCone Φ u ψ ≤ Φ ψ := by
  refine csSup_le ⟨0, carrierProjCone_zero_mem Φ hψ⟩ ?_; rintro _ ⟨N, rfl⟩
  have hpos := hΦ _ (sub_nonneg.mpr (inf_le_left : ψ ⊓ (N : ℝ) • u ≤ ψ))
  rw [map_sub] at hpos; linarith

omit [HasSolidNorm X] in
private lemma carrierProjCone_mono_nat (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    {u : X} (hu : 0 ≤ u) (ψ : X) {M N : ℕ} (hMN : M ≤ N) :
    Φ (ψ ⊓ (M : ℝ) • u) ≤ Φ (ψ ⊓ (N : ℝ) • u) := by
  have hcast : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
  have hpos := hΦ _ (sub_nonneg.mpr (inf_le_inf_left ψ (smul_le_smul_of_nonneg_right hcast hu)))
  rw [map_sub] at hpos; linarith

omit [HasSolidNorm X] in
private lemma carrierProjCone_add (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    {u ψ₁ ψ₂ : X} (hu : 0 ≤ u) (hψ₁ : 0 ≤ ψ₁) (hψ₂ : 0 ≤ ψ₂) :
    carrierProjCone Φ u (ψ₁ + ψ₂) = carrierProjCone Φ u ψ₁ + carrierProjCone Φ u ψ₂ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, carrierProjCone_zero_mem Φ (add_nonneg hψ₁ hψ₂)⟩ ?_; rintro _ ⟨N, rfl⟩
    have hpos := hΦ _ (sub_nonneg.mpr
      (add_inf_le_inf_add_inf hψ₁ hψ₂ (smul_nonneg (Nat.cast_nonneg (α := ℝ) N) hu)))
    rw [map_sub, map_add] at hpos
    have h1 := le_csSup (carrierProjCone_bddAbove Φ hΦ u ψ₁) ⟨N, rfl⟩
    have h2 := le_csSup (carrierProjCone_bddAbove Φ hΦ u ψ₂) ⟨N, rfl⟩
    dsimp only at h1 h2; change Φ _ ≤ carrierProjCone Φ u ψ₁ at h1
    change Φ _ ≤ carrierProjCone Φ u ψ₂ at h2; linarith
  · have hstep : ∀ M N : ℕ,
        Φ (ψ₁ ⊓ (M : ℝ) • u) + Φ (ψ₂ ⊓ (N : ℝ) • u) ≤
          carrierProjCone Φ u (ψ₁ + ψ₂) := fun M N ↦ by
      have hle : (ψ₁ ⊓ (M : ℝ) • u) + (ψ₂ ⊓ (N : ℝ) • u) ≤
          (ψ₁ + ψ₂) ⊓ ((M + N : ℕ) : ℝ) • u :=
        le_inf (add_le_add inf_le_left inf_le_left)
          (by rw [Nat.cast_add, add_smul]; exact add_le_add inf_le_right inf_le_right)
      have hpos := hΦ _ (sub_nonneg.mpr hle); rw [map_sub, map_add] at hpos
      have hsup := le_csSup (carrierProjCone_bddAbove Φ hΦ u (ψ₁ + ψ₂)) ⟨M + N, rfl⟩
      dsimp only at hsup; change Φ _ ≤ carrierProjCone Φ u (ψ₁ + ψ₂) at hsup; linarith
    have h1 : ∀ M : ℕ,
        Φ (ψ₁ ⊓ (M : ℝ) • u) ≤
          carrierProjCone Φ u (ψ₁ + ψ₂) - carrierProjCone Φ u ψ₂ := fun M ↦ by
      suffices h : carrierProjCone Φ u ψ₂ ≤
          carrierProjCone Φ u (ψ₁ + ψ₂) - Φ (ψ₁ ⊓ (M : ℝ) • u) by linarith
      refine csSup_le ⟨0, carrierProjCone_zero_mem Φ hψ₂⟩ ?_
      rintro _ ⟨N, rfl⟩; linarith [hstep M N]
    suffices h : carrierProjCone Φ u ψ₁ ≤
        carrierProjCone Φ u (ψ₁ + ψ₂) - carrierProjCone Φ u ψ₂ by linarith
    refine csSup_le ⟨0, carrierProjCone_zero_mem Φ hψ₁⟩ ?_; rintro _ ⟨M, rfl⟩; exact h1 M

omit [HasSolidNorm X] in
private lemma carrierProjCone_smul (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    {u ψ : X} (hu : 0 ≤ u) (hψ : 0 ≤ ψ) {c : ℝ} (hc : 0 ≤ c) :
    carrierProjCone Φ u (c • ψ) = c * carrierProjCone Φ u ψ := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [carrierProjCone, inf_of_le_left (smul_nonneg (Nat.cast_nonneg (α := ℝ) _) hu)]
  · refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, carrierProjCone_zero_mem Φ (smul_nonneg hcpos.le hψ)⟩ ?_
      rintro _ ⟨N, rfl⟩; dsimp only; obtain ⟨M, hM⟩ := exists_nat_ge (c⁻¹ * (N : ℝ))
      have heq : (c • ψ) ⊓ (N : ℝ) • u = c • (ψ ⊓ (c⁻¹ * (N : ℝ)) • u) := by
        rw [smul_inf_of_pos hcpos, smul_smul, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
      have hpos := hΦ _ (sub_nonneg.mpr (inf_le_inf_left ψ (smul_le_smul_of_nonneg_right hM hu)))
      rw [map_sub] at hpos; rw [heq, map_smul, smul_eq_mul]
      have hsup := le_csSup (carrierProjCone_bddAbove Φ hΦ u ψ) ⟨M, rfl⟩
      dsimp only at hsup; change Φ _ ≤ carrierProjCone Φ u ψ at hsup; nlinarith
    · suffices h : carrierProjCone Φ u ψ ≤ c⁻¹ * carrierProjCone Φ u (c • ψ) by
        exact (mul_le_mul_of_nonneg_left h hcpos.le).trans_eq (mul_inv_cancel_left₀ hcpos.ne' _)
      refine csSup_le ⟨0, carrierProjCone_zero_mem Φ hψ⟩ ?_; rintro _ ⟨M, rfl⟩; dsimp only
      obtain ⟨N, hN⟩ := exists_nat_ge (c * (M : ℝ))
      have hpos := hΦ _ (sub_nonneg.mpr
        (inf_le_inf_left (c • ψ) (smul_le_smul_of_nonneg_right hN hu)))
      have heq : (c • ψ) ⊓ (c * (M : ℝ)) • u = c • (ψ ⊓ (M : ℝ) • u) := by
        rw [smul_inf_of_pos hcpos, smul_smul]
      rw [map_sub, heq, map_smul, smul_eq_mul] at hpos
      have hsup := le_csSup (carrierProjCone_bddAbove Φ hΦ u (c • ψ)) ⟨N, rfl⟩
      dsimp only at hsup; change Φ _ ≤ carrierProjCone Φ u (c • ψ) at hsup
      exact (le_inv_mul_iff₀ hcpos).mpr (by linarith)

private noncomputable def carrierProj (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    (u : X) (hu : 0 ≤ u) : StrongDual ℝ X :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ carrierProjCone Φ u ψ⁺ - carrierProjCone Φ u ψ⁻
      map_add' := fun ψ₁ ψ₂ ↦ by
        have hdecomp : (ψ₁ + ψ₂)⁺ + ψ₁⁻ + ψ₂⁻ = (ψ₁ + ψ₂)⁻ + ψ₁⁺ + ψ₂⁺ := by
          have h0 := posPart_sub_negPart (ψ₁ + ψ₂)
          have h1 := posPart_sub_negPart ψ₁; have h2 := posPart_sub_negPart ψ₂
          calc (ψ₁ + ψ₂)⁺ + ψ₁⁻ + ψ₂⁻
              = ((ψ₁ + ψ₂)⁺ - (ψ₁ + ψ₂)⁻) + (ψ₁ + ψ₂)⁻ + ψ₁⁻ + ψ₂⁻ := by abel
            _ = (ψ₁⁺ - ψ₁⁻) + (ψ₂⁺ - ψ₂⁻) + (ψ₁ + ψ₂)⁻ + ψ₁⁻ + ψ₂⁻ := by rw [h0, h1, h2]
            _ = (ψ₁ + ψ₂)⁻ + ψ₁⁺ + ψ₂⁺ := by abel
        have hL : carrierProjCone Φ u ((ψ₁ + ψ₂)⁺ + ψ₁⁻ + ψ₂⁻) =
            carrierProjCone Φ u (ψ₁ + ψ₂)⁺ + carrierProjCone Φ u ψ₁⁻ +
              carrierProjCone Φ u ψ₂⁻ := by
          rw [carrierProjCone_add Φ hΦ hu (add_nonneg (posPart_nonneg _) (negPart_nonneg _))
            (negPart_nonneg _), carrierProjCone_add Φ hΦ hu (posPart_nonneg _) (negPart_nonneg _)]
        have hR : carrierProjCone Φ u ((ψ₁ + ψ₂)⁻ + ψ₁⁺ + ψ₂⁺) =
            carrierProjCone Φ u (ψ₁ + ψ₂)⁻ + carrierProjCone Φ u ψ₁⁺ +
              carrierProjCone Φ u ψ₂⁺ := by
          rw [carrierProjCone_add Φ hΦ hu (add_nonneg (negPart_nonneg _) (posPart_nonneg _))
            (posPart_nonneg _), carrierProjCone_add Φ hΦ hu (negPart_nonneg _) (posPart_nonneg _)]
        rw [hdecomp, hR] at hL; linarith
      map_smul' := fun c ψ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]; rcases le_total 0 c with hc | hc
        · have hp : (c • ψ)⁺ = c • ψ⁺ := posPart_smul_nonneg hc
          have hn : (c • ψ)⁻ = c • ψ⁻ := by
            change (-(c • ψ))⁺ = c • (-ψ)⁺; rw [← smul_neg]; exact posPart_smul_nonneg hc
          rw [hp, hn, carrierProjCone_smul Φ hΦ hu (posPart_nonneg ψ) hc,
            carrierProjCone_smul Φ hΦ hu (negPart_nonneg ψ) hc]; ring
        · have hnegc : 0 ≤ -c := neg_nonneg.mpr hc
          have hp : (c • ψ)⁺ = (-c) • ψ⁻ := by
            have heq : c • ψ = (-c) • (-ψ) := by rw [neg_smul, smul_neg, neg_neg]
            rw [heq]; exact posPart_smul_nonneg hnegc
          have hn : (c • ψ)⁻ = (-c) • ψ⁺ := by
            change (-(c • ψ))⁺ = (-c) • ψ⁺; rw [← neg_smul]; exact posPart_smul_nonneg hnegc
          rw [hp, hn, carrierProjCone_smul Φ hΦ hu (negPart_nonneg ψ) hnegc,
            carrierProjCone_smul Φ hΦ hu (posPart_nonneg ψ) hnegc]; ring } ‖Φ‖
    fun ψ ↦ by
      have hp0 := carrierProjCone_nonneg Φ hΦ (u := u) (posPart_nonneg ψ)
      have hn0 := carrierProjCone_nonneg Φ hΦ (u := u) (negPart_nonneg ψ)
      have hple := carrierProjCone_le Φ hΦ (u := u) (posPart_nonneg ψ)
      have hnle := carrierProjCone_le Φ hΦ (u := u) (negPart_nonneg ψ)
      have habs : |carrierProjCone Φ u ψ⁺ - carrierProjCone Φ u ψ⁻| ≤ Φ |ψ| := by
        rw [← posPart_add_negPart ψ, map_add, abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs]; exact habs.trans ((Real.le_norm_self _).trans
        ((Φ.le_opNorm |ψ|).trans_eq (by rw [norm_abs_eq_norm])))
where
  posPart_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {x : X} : (c • x)⁺ = c • x⁺ := by
    change (c • x) ⊔ 0 = c • (x ⊔ 0); rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp
    · refine le_antisymm ?_ ?_
      · exact sup_le (smul_le_smul_of_nonneg_left le_sup_left hcpos.le)
          (smul_nonneg hcpos.le le_sup_right)
      · have h1 := (inv_smul_smul₀ hcpos.ne' x).symm.trans_le
          (smul_le_smul_of_nonneg_left (le_sup_left : c • x ≤ (c • x) ⊔ 0)
            (inv_nonneg.mpr hcpos.le))
        have h2 := (smul_zero c⁻¹).symm.trans_le
          (smul_le_smul_of_nonneg_left (le_sup_right : (0 : X) ≤ (c • x) ⊔ 0)
            (inv_nonneg.mpr hcpos.le))
        simpa [smul_inv_smul₀ hcpos.ne'] using smul_le_smul_of_nonneg_left (sup_le h1 h2) hcpos.le

private lemma carrierProj_apply_of_nonneg (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    {u ψ : X} (hu : 0 ≤ u) (hψ : 0 ≤ ψ) : carrierProj Φ hΦ u hu ψ = carrierProjCone Φ u ψ := by
  change carrierProjCone Φ u ψ⁺ - carrierProjCone Φ u ψ⁻ = carrierProjCone Φ u ψ
  rw [posPart_eq_self.mpr hψ, negPart_eq_zero.mpr hψ]
  simp [carrierProjCone, inf_of_le_left (smul_nonneg (Nat.cast_nonneg (α := ℝ) _) hu)]

private lemma carrierProj_nonneg (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    {u ψ : X} (hu : 0 ≤ u) (hψ : 0 ≤ ψ) : 0 ≤ carrierProj Φ hΦ u hu ψ := by
  rw [carrierProj_apply_of_nonneg Φ hΦ hu hψ]; exact carrierProjCone_nonneg Φ hΦ hψ

private lemma carrierProj_self (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    {u : X} (hu : 0 ≤ u) : carrierProj Φ hΦ u hu u = Φ u := by
  rw [carrierProj_apply_of_nonneg Φ hΦ hu hu]
  exact le_antisymm (carrierProjCone_le Φ hΦ hu)
    (le_csSup_of_le (carrierProjCone_bddAbove Φ hΦ u u) ⟨1, rfl⟩ (by simp))

private lemma carrierProj_eq_zero_of_disjoint (Φ : StrongDual ℝ X) (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ)
    {u v : X} (hu : 0 ≤ u) (hv : 0 ≤ v) (hdisj : VectorLattice.Disjoint u v) :
    carrierProj Φ hΦ u hu v = 0 := by
  rw [carrierProj_apply_of_nonneg Φ hΦ hu hv]
  refine le_antisymm ?_ (carrierProjCone_nonneg Φ hΦ hv)
  refine csSup_le ⟨0, carrierProjCone_zero_mem Φ hv⟩ ?_; rintro _ ⟨N, rfl⟩; dsimp only
  have hdv := VectorLattice.disjoint_smul_right (N : ℝ) hdisj.symm
  rw [(VectorLattice.disjoint_iff_of_nonneg hv
    (smul_nonneg (Nat.cast_nonneg (α := ℝ) N) hu)).mp hdv, map_zero]

private noncomputable def disjointCarrierOp (Φ : StrongDual ℝ X)
    (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ) {f : ℕ → X} (hf : IsDisjointSeq f) :
    X →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  let Ψp : ℕ → StrongDual ℝ X := fun n ↦ carrierProj Φ hΦ (f n)⁺ (posPart_nonneg (f n))
  let Ψm : ℕ → StrongDual ℝ X := fun n ↦ carrierProj Φ hΦ (f n)⁻ (negPart_nonneg (f n))
  let Ψ : ℕ → StrongDual ℝ X := fun n ↦ Ψp n - Ψm n
  have hsum_nonneg : ∀ (s : Finset ℕ) {ψ : X}, 0 ≤ ψ →
      ∑ n ∈ s, (Ψp n ψ + Ψm n ψ) ≤ Φ ψ := by
    intro s ψ hψ; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := ε / (2 * (s.card + 1 : ℝ)); have hδ : 0 < δ := by positivity
    have hexM : ∀ n ∈ s, ∃ M : ℕ, Ψp n ψ ≤ Φ (ψ ⊓ (M : ℝ) • (f n)⁺) + δ ∧
        Ψm n ψ ≤ Φ (ψ ⊓ (M : ℝ) • (f n)⁻) + δ := fun n _ ↦ by
      have hp_eq := carrierProj_apply_of_nonneg Φ hΦ (posPart_nonneg (f n)) hψ
      have hm_eq := carrierProj_apply_of_nonneg Φ hΦ (negPart_nonneg (f n)) hψ
      obtain ⟨_, ⟨M₁, rfl⟩, hM₁⟩ := (lt_csSup_iff (carrierProjCone_bddAbove Φ hΦ _ ψ)
        ⟨0, carrierProjCone_zero_mem Φ hψ⟩).mp (hp_eq ▸ sub_lt_self (Ψp n ψ) hδ)
      obtain ⟨_, ⟨M₂, rfl⟩, hM₂⟩ := (lt_csSup_iff (carrierProjCone_bddAbove Φ hΦ _ ψ)
        ⟨0, carrierProjCone_zero_mem Φ hψ⟩).mp (hm_eq ▸ sub_lt_self (Ψm n ψ) hδ)
      exact ⟨max M₁ M₂,
        by linarith [carrierProjCone_mono_nat Φ hΦ (posPart_nonneg (f n)) ψ (le_max_left M₁ M₂)],
        by linarith [carrierProjCone_mono_nat Φ hΦ (negPart_nonneg (f n)) ψ (le_max_right M₁ M₂)]⟩
    choose M hM using fun n (hn : n ∈ s) ↦ hexM n hn; classical
    let M₀ : ℕ := s.sup fun n ↦ if hn : n ∈ s then M n hn else 0
    have hM₀_ge : ∀ n (hn : n ∈ s), M n hn ≤ M₀ := fun n hn ↦ by
      simpa [hn] using Finset.le_sup (f := fun n ↦ if hn : n ∈ s then M n hn else 0) hn
    let c : ℕ → X := fun k ↦
      if Even k then ψ ⊓ (M₀ : ℝ) • (f (k / 2))⁺ else ψ ⊓ (M₀ : ℝ) • (f (k / 2))⁻
    let t : Finset ℕ := s.biUnion fun n ↦ {2 * n, 2 * n + 1}
    have hc_le_ψ : ∑ k ∈ t, c k ≤ ψ := by
      refine sum_le_of_pairwise_disjoint_le hψ
        (fun k _ ↦ by dsimp [c]; split_ifs <;>
          exact le_inf hψ (smul_nonneg (Nat.cast_nonneg (α := ℝ) _) (posPart_nonneg _)))
        (fun k _ ↦ by dsimp [c]; split_ifs <;> exact inf_le_left) fun i _ j _ hij ↦ ?_
      have hbound : ∀ k : ℕ, |c k| ≤
          |if Even k then (M₀ : ℝ) • (f (k / 2))⁺ else (M₀ : ℝ) • (f (k / 2))⁻| := fun k ↦ by
        dsimp [c]; split_ifs with hk
        · rw [abs_of_nonneg (le_inf hψ (smul_nonneg (Nat.cast_nonneg (α := ℝ) _)
              (posPart_nonneg _))),
            abs_of_nonneg (smul_nonneg (Nat.cast_nonneg (α := ℝ) _) (posPart_nonneg _))]
          exact inf_le_right
        · rw [abs_of_nonneg (le_inf hψ (smul_nonneg (Nat.cast_nonneg (α := ℝ) _)
              (negPart_nonneg _))),
            abs_of_nonneg (smul_nonneg (Nat.cast_nonneg (α := ℝ) _) (negPart_nonneg _))]
          exact inf_le_right
      exact VectorLattice.disjoint_of_abs_le_left (hbound i)
        (VectorLattice.disjoint_of_abs_le_right (hbound j)
          (disjoint_posOrNeg_smul hf (Nat.cast_nonneg (α := ℝ) M₀) i j hij))
    have ht_eq : ∑ k ∈ t, c k =
        ∑ n ∈ s, ((ψ ⊓ (M₀ : ℝ) • (f n)⁺) + (ψ ⊓ (M₀ : ℝ) • (f n)⁻)) := by
      dsimp [t]; rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.sum_pair (by omega)]
        have hev : Even (2 * n) := ⟨n, two_mul n⟩
        have hodd : ¬ Even (2 * n + 1) := by rw [Nat.even_iff]; omega
        simp [c, hev, hodd, Nat.mul_div_right n two_pos, (by omega : (2 * n + 1) / 2 = n)]
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
        intro k hk1 hk2; simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2; omega
    have hΦ_le : Φ (∑ k ∈ t, c k) ≤ Φ ψ := by
      have hpos := hΦ _ (sub_nonneg.mpr hc_le_ψ); rw [map_sub] at hpos; linarith
    rw [ht_eq, map_sum] at hΦ_le
    have hterm : ∀ n (hn : n ∈ s),
        Ψp n ψ + Ψm n ψ ≤
          Φ ((ψ ⊓ (M₀ : ℝ) • (f n)⁺) + (ψ ⊓ (M₀ : ℝ) • (f n)⁻)) + 2 * δ := fun n hn ↦ by
      have hp_le := (hM n hn).1.trans
        (add_le_add_left (carrierProjCone_mono_nat Φ hΦ (posPart_nonneg (f n)) ψ (hM₀_ge n hn)) δ)
      have hm_le := (hM n hn).2.trans
        (add_le_add_left (carrierProjCone_mono_nat Φ hΦ (negPart_nonneg (f n)) ψ (hM₀_ge n hn)) δ)
      rw [map_add]; linarith
    calc ∑ n ∈ s, (Ψp n ψ + Ψm n ψ)
        ≤ ∑ n ∈ s, (Φ ((ψ ⊓ (M₀ : ℝ) • (f n)⁺) + (ψ ⊓ (M₀ : ℝ) • (f n)⁻)) + 2 * δ) :=
          Finset.sum_le_sum fun n hn ↦ hterm n hn
      _ = (∑ n ∈ s, Φ ((ψ ⊓ (M₀ : ℝ) • (f n)⁺) + (ψ ⊓ (M₀ : ℝ) • (f n)⁻))) +
            (s.card : ℝ) * (2 * δ) := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Φ ψ + ε := by
          have hcard : (s.card : ℝ) * (2 * δ) ≤ ε := by
            have h1 : (s.card : ℝ) * (2 * δ) = 2 * (s.card : ℝ) * ε / (2 * ((s.card : ℝ) + 1)) := by
              dsimp [δ]; ring
            rw [h1, div_le_iff₀ (by positivity)]; nlinarith
          linarith
  have hsum_all : ∀ (s : Finset ℕ) (ψ : X), ∑ n ∈ s, ‖Ψ n ψ‖ ≤ ‖Φ‖ * ‖ψ‖ := fun s ψ ↦ by
    have h1 : ∀ n : ℕ, ‖Ψ n ψ‖ ≤ (Ψp n ψ⁺ + Ψm n ψ⁺) + (Ψp n ψ⁻ + Ψm n ψ⁻) := fun n ↦ by
      have hp0 := carrierProj_nonneg Φ hΦ (posPart_nonneg (f n)) (posPart_nonneg ψ)
      have hm0 := carrierProj_nonneg Φ hΦ (negPart_nonneg (f n)) (posPart_nonneg ψ)
      have hp0' := carrierProj_nonneg Φ hΦ (posPart_nonneg (f n)) (negPart_nonneg ψ)
      have hm0' := carrierProj_nonneg Φ hΦ (negPart_nonneg (f n)) (negPart_nonneg ψ)
      have heq : Ψ n ψ = (Ψp n ψ⁺ - Ψm n ψ⁺) - (Ψp n ψ⁻ - Ψm n ψ⁻) := by
        calc Ψ n ψ = Ψ n (ψ⁺ - ψ⁻) := by rw [posPart_sub_negPart]
          _ = (Ψp n ψ⁺ - Ψm n ψ⁺) - (Ψp n ψ⁻ - Ψm n ψ⁻) := by rw [map_sub]; rfl
      rw [heq, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    calc ∑ n ∈ s, ‖Ψ n ψ‖
        ≤ ∑ n ∈ s, ((Ψp n ψ⁺ + Ψm n ψ⁺) + (Ψp n ψ⁻ + Ψm n ψ⁻)) := Finset.sum_le_sum fun n _ ↦ h1 n
      _ = (∑ n ∈ s, (Ψp n ψ⁺ + Ψm n ψ⁺)) + (∑ n ∈ s, (Ψp n ψ⁻ + Ψm n ψ⁻)) := Finset.sum_add_distrib
      _ ≤ Φ ψ⁺ + Φ ψ⁻ := add_le_add (hsum_nonneg s (posPart_nonneg ψ))
            (hsum_nonneg s (negPart_nonneg ψ))
      _ = Φ |ψ| := by rw [← map_add, posPart_add_negPart]
      _ ≤ ‖Φ |ψ|‖ := Real.le_norm_self _
      _ ≤ ‖Φ‖ * ‖|ψ|‖ := Φ.le_opNorm |ψ|
      _ = ‖Φ‖ * ‖ψ‖ := by rw [norm_abs_eq_norm]
  have hmem : ∀ ψ : X, Memℓp (fun n ↦ Ψ n ψ) 1 := fun ψ ↦
    (memℓp_gen_iff'' (by rw [ENNReal.toReal_one]; exact zero_lt_one)).mpr
      ⟨‖Φ‖ * ‖ψ‖, mul_nonneg (norm_nonneg Φ) (norm_nonneg ψ), fun s ↦ by
        simpa [ENNReal.toReal_one] using hsum_all s ψ⟩
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun n ↦ Ψ n ψ, hmem ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦ by ext n; exact map_add (Ψ n) ψ₁ ψ₂
      map_smul' := fun c ψ ↦ by ext n; exact map_smul (Ψ n) c ψ } ‖Φ‖
    fun ψ ↦ by
      rw [lpOne_norm_eq_tsum]
      exact (lpOne_summable_norm ⟨fun n ↦ Ψ n ψ, hmem ψ⟩).tsum_le_of_sum_le fun s ↦ hsum_all s ψ

private lemma disjointCarrierOp_apply_diag (Φ : StrongDual ℝ X)
    (hΦ : ∀ ψ : X, 0 ≤ ψ → 0 ≤ Φ ψ) {f : ℕ → X} (hf : IsDisjointSeq f) (n : ℕ) :
    disjointCarrierOp Φ hΦ hf (f n) n = Φ |f n| := by
  have hdecomp : f n = (f n)⁺ - (f n)⁻ := (posPart_sub_negPart (f n)).symm
  have hdisj := VectorLattice.disjoint_posPart_negPart (f n)
  have happly : disjointCarrierOp Φ hΦ hf (f n) n =
      carrierProj Φ hΦ (f n)⁺ (posPart_nonneg (f n)) (f n) -
        carrierProj Φ hΦ (f n)⁻ (negPart_nonneg (f n)) (f n) := rfl
  calc disjointCarrierOp Φ hΦ hf (f n) n
      = carrierProj Φ hΦ (f n)⁺ (posPart_nonneg (f n)) ((f n)⁺ - (f n)⁻) -
          carrierProj Φ hΦ (f n)⁻ (negPart_nonneg (f n)) ((f n)⁺ - (f n)⁻) := by
        rw [happly, ← hdecomp]
    _ = (carrierProj Φ hΦ (f n)⁺ (posPart_nonneg (f n)) (f n)⁺ -
          carrierProj Φ hΦ (f n)⁺ (posPart_nonneg (f n)) (f n)⁻) -
        (carrierProj Φ hΦ (f n)⁻ (negPart_nonneg (f n)) (f n)⁺ -
          carrierProj Φ hΦ (f n)⁻ (negPart_nonneg (f n)) (f n)⁻) := by rw [map_sub, map_sub]
    _ = (Φ (f n)⁺ - 0) - (0 - Φ (f n)⁻) := by
        rw [carrierProj_self Φ hΦ (posPart_nonneg (f n)),
          carrierProj_eq_zero_of_disjoint Φ hΦ (posPart_nonneg (f n)) (negPart_nonneg (f n)) hdisj,
          carrierProj_eq_zero_of_disjoint Φ hΦ (negPart_nonneg (f n)) (posPart_nonneg (f n))
            hdisj.symm,
          carrierProj_self Φ hΦ (negPart_nonneg (f n))]
    _ = Φ |f n| := by rw [← posPart_add_negPart (f n), map_add]; ring

end CarrierProjection

/-- **Aliprantis–Burkinshaw Theorem 4.34 (`\cite[Theorem 4.34]{AB1}`)**: In any real Banach
lattice `F`, every disjoint weakly null sequence `(f_n)` in `OrderedDual F` has weakly null
modulus `(|f_n|)`. -/
theorem tendsto_toWeakSpace_abs_zero_of_isDisjointSeq_of_tendsto_toWeakSpace_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {f : ℕ → OrderedDual F} (hf_disj : IsDisjointSeq f)
    (hf_w : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
      atTop (nhds 0)) :
    Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual |f n|))
      atTop (nhds 0) := by
  have hf_w0 : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
      atTop (nhds (toWeakSpace ℝ (StrongDual ℝ F) 0)) := by rwa [map_zero]
  have hweak_dual : ∀ Ω : StrongDual ℝ (OrderedDual F),
      Tendsto (fun n ↦ Ω (f n)) atTop (nhds 0) := fun Ω ↦ by
    let Ω' : StrongDual ℝ (StrongDual ℝ F) :=
      { toLinearMap :=
          { toFun := fun g ↦ Ω (OrderedDual.toOrderedDual g)
            map_add' := fun g₁ g₂ ↦ by rw [map_add, map_add]
            map_smul' := fun r g ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
        cont := Ω.continuous.comp OrderedDual.toOrderedDual.continuous }
    simpa [Ω'] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto
      (𝕜 := ℝ) (E := StrongDual ℝ F) (x := 0)).mp hf_w0 Ω'
  have hpos_eval : ∀ (Φ : StrongDual ℝ (OrderedDual F)),
      (∀ ψ : OrderedDual F, 0 ≤ ψ → 0 ≤ Φ ψ) → Tendsto (fun n ↦ Φ |f n|) atTop (nhds 0) :=
    fun Φ hΦ ↦ by
      let T : OrderedDual F →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := disjointCarrierOp Φ hΦ hf_disj
      have hT_norm : Tendsto (fun n ↦ ‖T (f n)‖) atTop (nhds 0) :=
        tendsto_norm_zero_of_tendsto_weak_lpOne fun Λ ↦ hweak_dual (Λ.comp T)
      refine squeeze_zero (fun n ↦ hΦ |f n| (abs_nonneg _)) (fun n ↦ ?_) hT_norm
      calc Φ |f n| = T (f n) n := (disjointCarrierOp_apply_diag Φ hΦ hf_disj n).symm
        _ ≤ ‖T (f n) n‖ := Real.le_norm_self _
        _ ≤ ‖T (f n)‖ := lp.norm_apply_le_norm one_ne_zero (T (f n)) n
  rw [← map_zero (toWeakSpace ℝ (StrongDual ℝ F)),
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro Θ
  let Ψ : OrderedDual (OrderedDual F) := OrderedDual.toOrderedDual
    { toLinearMap :=
        { toFun := fun φ ↦ Θ (OrderedDual.ofOrderedDual φ)
          map_add' := fun φ₁ φ₂ ↦ by rw [map_add, map_add]
          map_smul' := fun r φ ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
      cont := Θ.continuous.comp OrderedDual.ofOrderedDual.continuous }
  have hp := hpos_eval (OrderedDual.ofOrderedDual Ψ⁺) fun ψ hψ ↦
    OrderedDual.nonneg_iff.mp (posPart_nonneg Ψ) ψ hψ
  have hm := hpos_eval (OrderedDual.ofOrderedDual Ψ⁻) fun ψ hψ ↦
    OrderedDual.nonneg_iff.mp (negPart_nonneg Ψ) ψ hψ
  have hsub := hp.sub hm; rw [sub_self] at hsub; have hΘ0 : Θ 0 = 0 := map_zero Θ; rw [hΘ0]
  refine hsub.congr fun n ↦ ?_
  have heq : OrderedDual.ofOrderedDual Ψ⁺ |f n| - OrderedDual.ofOrderedDual Ψ⁻ |f n| =
      OrderedDual.ofOrderedDual Ψ |f n| := by rw [← sub_apply, ← map_sub, posPart_sub_negPart]
  simpa [Ψ] using heq

end DisjointWeaklyNullModulus

/-! ### Theorem 7: Domination of d-Almost Limited and d-Almost Andrews Operators -/

section DominationTheorem7

/-- **Theorem 7(i)**: If `0 ≤ S ≤ T`, `T` is d-almost limited, and
`F` has property `(d)`, then `S` is d-almost limited. -/
theorem IsDAlmostLimited.of_nonneg_le_of_hasPropertyD {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : IsPositiveOperator S) (hST : OperatorLe S T)
    (hT : IsDAlmostLimited T) (hF : HasPropertyD F) : IsDAlmostLimited S :=
  isDAlmostLimited_iff.mpr fun D hD ↦ isAlmostLimitedSet_iff.mpr
    ⟨S.lipschitzWith.isBounded_image hD.isBounded, fun f hf_disj hf_ws ↦
      tendstoUniformlyZeroOn_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := tendstoUniformlyZeroOn_iff.mp
          ((isAlmostLimitedSet_iff.mp ((isDAlmostLimited_iff.mp hT)
            ((fun d : E ↦ |d|) '' D) hD.abs_image)).2
            (fun n ↦ |f n|) hf_disj.abs (hF f hf_disj hf_ws)) ε hε
        refine ⟨N, ?_⟩; rintro n hn _ ⟨d, hd, rfl⟩
        exact (norm_ofOrderedDual_apply_le_abs_apply_of_operatorLe hS hST (f n) d).trans_lt
          ((Real.le_norm_self _).trans_lt (hN n hn (T |d|) (mem_image_of_mem T ⟨d, hd, rfl⟩)))⟩

/-- **Theorem 7(ii)**: If `0 ≤ S ≤ T` and `T` is d-almost Andrews,
then `S` is d-almost Andrews. -/
theorem IsDAlmostAndrews.of_nonneg_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : IsPositiveOperator S) (hST : OperatorLe S T)
    (hT : IsDAlmostAndrews T) : IsDAlmostAndrews S :=
  isDAlmostAndrews_iff.mpr fun D hD ↦ isAlmostDunfordPettisSet_iff.mpr
    ⟨S.lipschitzWith.isBounded_image hD.isBounded, fun f hf_disj hf_w ↦
      tendstoUniformlyZeroOn_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := tendstoUniformlyZeroOn_iff.mp
          ((isAlmostDunfordPettisSet_iff.mp ((isDAlmostAndrews_iff.mp hT)
            ((fun d : E ↦ |d|) '' D) hD.abs_image)).2
            (fun n ↦ |f n|) hf_disj.abs
            (tendsto_toWeakSpace_abs_zero_of_isDisjointSeq_of_tendsto_toWeakSpace_zero
              hf_disj hf_w)) ε hε
        refine ⟨N, ?_⟩; rintro n hn _ ⟨d, hd, rfl⟩
        exact (norm_ofOrderedDual_apply_le_abs_apply_of_operatorLe hS hST (f n) d).trans_lt
          ((Real.le_norm_self _).trans_lt (hN n hn (T |d|) (mem_image_of_mem T ⟨d, hd, rfl⟩)))⟩

end DominationTheorem7

end Papers.arxiv_2401_08792
