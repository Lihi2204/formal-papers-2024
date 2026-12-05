module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipnit Biswas, Irfan Habib, R. Venkatesh,
   "On the characterization of chordal graphs using Horn hypergeometric series",
   arXiv:2406.02244v2, https://arxiv.org/abs/2406.02244, DOI:
   https://doi.org/10.1007/s40993-024-00612-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02244.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.Order.SupIndep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Read's Cycle Formula, Diagonal Evaluation, and Upper-Limit Verification

This module establishes Read's (1981) generalized chromatic polynomial formula for cycle graphs
$C_n$ ($n \ge 3$) from first principles using Johnson-scheme inclusion and disjointness matrices
over $\mathbb{Q}$, derives the falling-factorial form at $-q$ for $q \notin -\mathbb{Z}_+$ with
the repaired upper summation limit $\min_i m_i$ (Theorems 4 and 5 and Corollary 3 in
`arXiv:2406.02244v2`), proves the exact diagonal formula at $q = -1$, and witnesses why the
printed upper summation limit $k = n$ in `arXiv:2406.02244v2` fails when $\min_i m_i > n$
(`erratum_keyresultcycle_upper_limit_counterexample`), together with supplementary sanity checks
on the falling-factorial notation and factorial prefactor. All results are proved under standard
Lean axioms.

## Main declarations

* `readV`, `minMultiplicity`, `cycleDiagMultiplicity`, `readCyclePoly`
* `card_multiColoring_cycleGraph_eq_eval_readCyclePoly` — Read's 1981 formula for
  `MultiColoring (cycleGraph n) m q`
* `eval_map_readCyclePoly_neg` — falling-factorial evaluation at `-q` summed up to `min_i m_i`
* `eval_map_readCyclePoly_neg_one_diag` — exact diagonal evaluation at `-1`
* `erratum_keyresultcycle_upper_limit_counterexample` — witness that summing to `n` instead of
  `min_i m_i` fails on `C_4` at `m = (5, 5, 5, 5)`, `q = 1`
-/

public section

namespace Papers.arxiv_2406_02244

open scoped BigOperators Matrix
open SimpleGraph

/-! ### Auxiliary Polynomials and Multiplicity Helpers -/

/-- Read's dimension polynomial $v_k(q) = \binom{q}{k} - \binom{q}{k-1}$ for $k \ge 1$ and
$v_0(q) = 1$ (`arXiv:2406.02244v2`, Theorem 4 and Theorem 5). -/
noncomputable def readV (k : ℕ) : Polynomial ℚ :=
  if k = 0 then 1 else polyChoose k - polyChoose (k - 1)

/-- Definitional expansion of `readV`. -/
theorem readV_def (k : ℕ) :
    readV k = if k = 0 then 1 else polyChoose k - polyChoose (k - 1) := by
  rfl

/-- `readV 0` is the constant polynomial `1`. -/
@[simp]
theorem readV_zero : readV 0 = 1 := by
  rw [readV_def]; simp

/-- Successor formula for `readV`. -/
theorem readV_succ (k : ℕ) : readV (k + 1) = polyChoose (k + 1) - polyChoose k := by
  rw [readV_def]; simp

/-- Evaluation of `readV 0` at any rational number is `1`. -/
theorem eval_readV_zero (q : ℚ) : (readV 0).eval q = 1 := by
  simp [readV_zero]

/-- Evaluation of `readV (k + 1)` at a rational number. -/
theorem eval_readV_succ (k : ℕ) (q : ℚ) :
    (readV (k + 1)).eval q = Ring.choose q (k + 1) - Ring.choose q k := by
  rw [readV_succ, Polynomial.eval_sub, eval_polyChoose, eval_polyChoose]

/-- Evaluation of `readV 0` mapped into any characteristic-zero field `F`. -/
theorem eval_map_readV_zero {F : Type*} [Field F] [CharZero F] (q : F) :
    ((readV 0).map (Rat.castHom F)).eval q = 1 := by
  simp [readV_zero]

/-- Evaluation of `readV (k + 1)` mapped into any characteristic-zero field `F`. -/
theorem eval_map_readV_succ {F : Type*} [Field F] [CharZero F] (k : ℕ) (q : F) :
    ((readV (k + 1)).map (Rat.castHom F)).eval q = Ring.choose q (k + 1) - Ring.choose q k := by
  rw [readV_succ, Polynomial.map_sub, Polynomial.eval_sub, eval_map_polyChoose, eval_map_polyChoose]

private theorem negOnePow_smul {F : Type*} [Field F] (k : ℕ) (x : F) :
    (k : ℤ).negOnePow • x = (-1 : F) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Int.negOnePow_succ]
    simp only [Units.smul_def, Units.val_neg, neg_smul]
    rw [← Units.smul_def, ih, pow_succ]
    ring

private theorem ringChoose_neg_one {F : Type*} [Field F] [CharZero F] (k : ℕ) :
    Ring.choose (-1 : F) k = (-1 : F) ^ k := by
  rw [Ring.choose_neg, negOnePow_smul, show (1 : F) + (k : F) - 1 = (k : F) by ring,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one]

/-- Evaluation of `readV k` at `-1` in any characteristic-zero field `F` for `k ≥ 1`:
$v_k(-1) = 2 (-1)^k$. -/
theorem eval_map_readV_neg_one {F : Type*} [Field F] [CharZero F] {k : ℕ} (hk : 1 ≤ k) :
    ((readV k).map (Rat.castHom F)).eval (-1) = 2 * (-1 : F) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [eval_map_readV_succ, ringChoose_neg_one, ringChoose_neg_one, pow_succ]
  ring

/-- The minimum entry $\min_{i \in \mathrm{Fin}\, n} m_i$ of a multiplicity vector on a nonempty
cycle. -/
def minMultiplicity {n : ℕ} (hn : 0 < n) (m : Fin n →₀ ℕ) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i => m i)

/-- Every entry `m i` is at least `minMultiplicity hn m`. -/
theorem minMultiplicity_le {n : ℕ} (hn : 0 < n) (m : Fin n →₀ ℕ) (i : Fin n) :
    minMultiplicity hn m ≤ m i :=
  Finset.inf'_le (f := fun j => m j) (Finset.mem_univ i)

/-- The minimum multiplicity `minMultiplicity hn m` is attained at some vertex `i : Fin n`. -/
theorem exists_eq_minMultiplicity {n : ℕ} (hn : 0 < n) (m : Fin n →₀ ℕ) :
    ∃ i : Fin n, m i = minMultiplicity hn m := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j => m j)
  exact ⟨i, hi.symm⟩

/-- The constant diagonal multiplicity vector $(a, \dots, a)$ on `Fin n`. -/
noncomputable def cycleDiagMultiplicity (n a : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => a)

/-- Evaluation of `cycleDiagMultiplicity n a` at any vertex is `a`. -/
@[simp]
theorem cycleDiagMultiplicity_apply (n a : ℕ) (i : Fin n) :
    cycleDiagMultiplicity n a i = a := by
  rfl

/-- The minimum multiplicity of `cycleDiagMultiplicity n a` is `a`. -/
@[simp]
theorem minMultiplicity_cycleDiagMultiplicity {n : ℕ} (hn : 0 < n) (a : ℕ) :
    minMultiplicity hn (cycleDiagMultiplicity n a) = a := by
  apply le_antisymm (minMultiplicity_le hn _ ⟨0, hn⟩)
  obtain ⟨i, hi⟩ := exists_eq_minMultiplicity hn (cycleDiagMultiplicity n a)
  simpa [cycleDiagMultiplicity_apply] using hi.le

/-- Read's (1981) explicit cycle chromatic polynomial $\pi_{C_n}^{\mathbf{m}}(q) \in \mathbb{Q}[X]$:
$$\sum_{k=0}^{\min_i m_i} (-1)^{kn} v_k(q)
  \prod_{r \in \mathrm{Fin}\, n} \binom{q - m_r - k}{m_{r+1} - k}.$$ -/
noncomputable def readCyclePoly {n : ℕ} (hn : 3 ≤ n) (m : Fin n →₀ ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (minMultiplicity (by omega) m + 1),
    Polynomial.C ((-1 : ℚ) ^ (k * n)) * readV k *
      ∏ r : Fin n, (polyChoose (m (r + ⟨1, by omega⟩) - k)).comp
        (Polynomial.X - Polynomial.C ((m r + k : ℕ) : ℚ))

/-- Definitional expansion of `readCyclePoly`. -/
theorem readCyclePoly_def {n : ℕ} (hn : 3 ≤ n) (m : Fin n →₀ ℕ) :
    readCyclePoly hn m =
      ∑ k ∈ Finset.range (minMultiplicity (by omega) m + 1),
        Polynomial.C ((-1 : ℚ) ^ (k * n)) * readV k *
          ∏ r : Fin n, (polyChoose (m (r + ⟨1, by omega⟩) - k)).comp
            (Polynomial.X - Polynomial.C ((m r + k : ℕ) : ℚ)) := by
  rfl

/-- Evaluation of `readCyclePoly` mapped into any characteristic-zero field `F`. -/
theorem eval_map_readCyclePoly {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 3 ≤ n)
    (m : Fin n →₀ ℕ) (x : F) :
    ((readCyclePoly hn m).map (Rat.castHom F)).eval x =
      ∑ k ∈ Finset.range (minMultiplicity (by omega) m + 1),
        (-1 : F) ^ (k * n) * ((readV k).map (Rat.castHom F)).eval x *
          ∏ r : Fin n, Ring.choose (x - ((m r + k : ℕ) : F)) (m (r + ⟨1, by omega⟩) - k) := by
  rw [readCyclePoly_def, Polynomial.map_sum]
  change Polynomial.evalRingHom x _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ((Polynomial.C ((-1 : ℚ) ^ (k * n)) * readV k *
    ∏ r : Fin n, (polyChoose (m (r + ⟨1, by omega⟩) - k)).comp
      (Polynomial.X - Polynomial.C ((m r + k : ℕ) : ℚ))).map (Rat.castHom F)).eval x = _
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C, map_pow, map_neg, map_one, Polynomial.map_prod]
  congr 1
  change Polynomial.evalRingHom x _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  change (((polyChoose (m (r + ⟨1, by omega⟩) - k)).comp
    (Polynomial.X - Polynomial.C ((m r + k : ℕ) : ℚ))).map (Rat.castHom F)).eval x = _
  rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    eval_map_polyChoose]
  simp [Rat.castHom]

private theorem map_ratCastHom_rat (p : Polynomial ℚ) : p.map (Rat.castHom ℚ) = p := by
  have hid : Rat.castHom ℚ = RingHom.id ℚ := by ext; simp
  rw [hid, Polynomial.map_id]

/-! ### Johnson-Scheme Linear Algebra for Read's 1981 Formula -/

private abbrev Subsets (q a : ℕ) := {S : Finset (Fin q) // S.card = a}

private theorem card_subsets (q a : ℕ) : Fintype.card (Subsets q a) = q.choose a := by
  have h1 : Fintype.card (Subsets q a) = ((Finset.univ : Finset (Fin q)).powersetCard a).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_fin]

private theorem sum_ite_mul_ite {ι : Type*} [Fintype ι] (P Q : ι → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ∑ i : ι, (if P i then (1 : ℚ) else 0) * (if Q i then 1 else 0) =
      ((Finset.univ.filter (fun i => P i ∧ Q i)).card : ℚ) := by
  have h : ∀ i : ι, (if P i then (1 : ℚ) else 0) * (if Q i then 1 else 0) =
      if P i ∧ Q i then 1 else 0 := fun i => by split_ifs <;> simp_all
  simp_rw [h, Finset.sum_boole]

private def incMat (q k a : ℕ) : Matrix (Subsets q k) (Subsets q a) ℚ :=
  Matrix.of fun K S => if K.1 ⊆ S.1 then 1 else 0

private def disjMat (q a b : ℕ) : Matrix (Subsets q a) (Subsets q b) ℚ :=
  Matrix.of fun S T => if Disjoint S.1 T.1 then 1 else 0

private theorem incMat_self (q k : ℕ) : incMat q k k = 1 := by
  ext K S
  simp only [incMat, Matrix.of_apply, Matrix.one_apply]
  have hiff : K.1 ⊆ S.1 ↔ K = S :=
    ⟨fun h => Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [K.2, S.2])),
     fun h => h ▸ Finset.Subset.refl _⟩
  simp [hiff]

private theorem incMat_mul_incMat (q : ℕ) {r s a : ℕ} (hrs : r ≤ s) (_hsa : s ≤ a) :
    incMat q r s * incMat q s a = (((a - r).choose (s - r) : ℕ) : ℚ) • incMat q r a := by
  ext R S
  simp only [Matrix.mul_apply, incMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hRS : R.1 ⊆ S.1
  · rw [ite_eq_left_iff.mpr (fun h => (h hRS).elim), mul_one, sum_ite_mul_ite]
    have hcard : (Finset.univ.filter fun T : Subsets q s => R.1 ⊆ T.1 ∧ T.1 ⊆ S.1).card =
        ((S.1 \ R.1).powersetCard (s - r)).card := by
      refine Finset.card_bij (fun T _ => T.1 \ R.1) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hT.2 (Finset.Subset.refl _),
          by rw [Finset.card_sdiff_of_subset hT.1, T.2, R.2]⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
        exact Subtype.ext (by rw [← Finset.sdiff_union_of_subset hT₁.1,
          ← Finset.sdiff_union_of_subset hT₂.1, heq])
      · intro U hU
        rw [Finset.mem_powersetCard] at hU
        have hdisj : Disjoint U R.1 := Finset.disjoint_sdiff.symm.mono_left hU.1
        refine ⟨⟨U ∪ R.1, by rw [Finset.card_union_of_disjoint hdisj, hU.2, R.2]; omega⟩, ?_,
          Finset.union_sdiff_cancel_right hdisj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.subset_union_right,
          Finset.union_subset (hU.1.trans Finset.sdiff_subset) hRS⟩
    rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset hRS, S.2, R.2]
  · rw [ite_eq_right_iff.mpr (fun h => (hRS h).elim), mul_zero]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases h1 : R.1 ⊆ T.1
    · simp [h1, show ¬ T.1 ⊆ S.1 from fun h => hRS (h1.trans h)]
    · simp [h1]

private theorem disjMat_mul_incMat_transpose (q a : ℕ) {k b : ℕ} (hkb : k ≤ b) :
    disjMat q a b * (incMat q k b)ᵀ =
      (((q - a - k).choose (b - k) : ℕ) : ℚ) • disjMat q a k := by
  ext S K
  simp only [Matrix.mul_apply, disjMat, incMat, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hSK : Disjoint S.1 K.1
  · rw [ite_eq_left_iff.mpr (fun h => (h hSK).elim), mul_one, sum_ite_mul_ite]
    have hcard : (Finset.univ.filter fun T : Subsets q b => Disjoint S.1 T.1 ∧ K.1 ⊆ T.1).card =
        ((Finset.univ \ (S.1 ∪ K.1)).powersetCard (b - k)).card := by
      refine Finset.card_bij (fun T _ => T.1 \ K.1) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_,
          by rw [Finset.card_sdiff_of_subset hT.2, T.2, K.2]⟩
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨Finset.mem_univ x, fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with hxS | hxK
        · exact Finset.disjoint_left.mp hT.1 hxS hx.1
        · exact hx.2 hxK
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
        exact Subtype.ext (by rw [← Finset.sdiff_union_of_subset hT₁.2,
          ← Finset.sdiff_union_of_subset hT₂.2, heq])
      · intro U hU
        rw [Finset.mem_powersetCard] at hU
        have hUS : Disjoint S.1 U := Finset.disjoint_left.mpr fun x hxS hxU =>
          (Finset.mem_sdiff.mp (hU.1 hxU)).2 (Finset.mem_union_left _ hxS)
        have hUK : Disjoint U K.1 := Finset.disjoint_left.mpr fun x hxU hxK =>
          (Finset.mem_sdiff.mp (hU.1 hxU)).2 (Finset.mem_union_right _ hxK)
        refine ⟨⟨U ∪ K.1, by rw [Finset.card_union_of_disjoint hUK, hU.2, K.2]; omega⟩, ?_,
          Finset.union_sdiff_cancel_right hUK⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.disjoint_union_right.mpr ⟨hUS, hSK⟩, Finset.subset_union_right⟩
    rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hSK, S.2, K.2,
      Nat.sub_add_eq]
  · rw [ite_eq_right_iff.mpr (fun h => (hSK h).elim), mul_zero]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases h1 : Disjoint S.1 T.1
    · simp [h1, show ¬ K.1 ⊆ T.1 from fun h => hSK (h1.mono_right h)]
    · simp [h1]

private theorem disjMat_eq_sum_incMat (q a k : ℕ) :
    disjMat q a k =
      ∑ r ∈ Finset.range (min a k + 1), (-1 : ℚ) ^ r • ((incMat q r a)ᵀ * incMat q r k) := by
  ext S K
  simp only [disjMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, incMat, smul_eq_mul]
  have hinner : ∀ r : ℕ,
      ∑ R : Subsets q r,
        (if R.1 ⊆ S.1 then (1 : ℚ) else 0) * (if R.1 ⊆ K.1 then (1 : ℚ) else 0) =
      (((S.1 ∩ K.1).card.choose r : ℕ) : ℚ) := by
    intro r
    rw [sum_ite_mul_ite, ← Finset.card_powersetCard]
    congr 1
    refine Finset.card_bij (fun R _ => R.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_inter hR.1 hR.2, R.2⟩
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      exact ⟨⟨U, hU.2⟩, by simp [Finset.subset_inter_iff.mp hU.1], rfl⟩
  simp_rw [hinner]
  set d := (S.1 ∩ K.1).card
  have hd_le : d ≤ min a k :=
    le_min ((Finset.card_le_card Finset.inter_subset_left).trans_eq S.2)
      ((Finset.card_le_card Finset.inter_subset_right).trans_eq K.2)
  have htrunc :
      ∑ r ∈ Finset.range (min a k + 1), (-1 : ℚ) ^ r * ((d.choose r : ℕ) : ℚ) =
      ∑ r ∈ Finset.range (d + 1), (-1 : ℚ) ^ r * ((d.choose r : ℕ) : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
    rw [Finset.mem_range] at hr
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have halt : ∑ r ∈ Finset.range (d + 1), (-1 : ℚ) ^ r * ((d.choose r : ℕ) : ℚ) =
      ((-1 : ℚ) + 1) ^ d := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun r _ => by simp [mul_comm]
  rw [htrunc, halt, neg_add_cancel]
  by_cases hd0 : d = 0
  · have hdisj : Disjoint S.1 K.1 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hd0)
    simp [hdisj, hd0]
  · have hndisj : ¬ Disjoint S.1 K.1 := fun h =>
      hd0 (Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp h))
    rw [ite_eq_right_iff.mpr (fun h => (hndisj h).elim), zero_pow hd0]

private def harmSub (q k : ℕ) : Submodule ℚ (Subsets q k → ℚ) :=
  if k = 0 then ⊤ else LinearMap.ker (incMat q (k - 1) k).mulVecLin

private def liftSub (q k a : ℕ) : Submodule ℚ (Subsets q a → ℚ) :=
  Submodule.map (incMat q k a)ᵀ.mulVecLin (harmSub q k)

private theorem incMat_mulVec_eq_zero_of_mem_harmSub {q r k : ℕ} (hrk : r < k)
    {v : Subsets q k → ℚ} (hv : v ∈ harmSub q k) :
    incMat q r k *ᵥ v = 0 := by
  have hvker : incMat q (k - 1) k *ᵥ v = 0 := by simpa [harmSub, show k ≠ 0 by omega] using hv
  have hcomp := incMat_mul_incMat q (r := r) (s := k - 1) (a := k) (by omega) (by omega)
  have hch : (k - r).choose (k - 1 - r) = k - r := by
    rw [show k - 1 - r = (k - r) - 1 by omega, Nat.choose_symm (by omega : 1 ≤ k - r),
      Nat.choose_one_right]
  rw [hch] at hcomp
  have hmul : (((k - r : ℕ) : ℚ)) • (incMat q r k *ᵥ v) = 0 := by
    rw [← Matrix.smul_mulVec, ← hcomp, ← Matrix.mulVec_mulVec, hvker, Matrix.mulVec_zero]
  exact (smul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (by omega))

private theorem disjMat_mulVec_incMat_transpose_of_le {q a b k : ℕ}
    (hka : k ≤ a) (hkb : k ≤ b) {v : Subsets q k → ℚ} (hv : v ∈ harmSub q k) :
    disjMat q a b *ᵥ ((incMat q k b)ᵀ *ᵥ v) =
      ((-1 : ℚ) ^ k * (((q - a - k).choose (b - k) : ℕ) : ℚ)) • ((incMat q k a)ᵀ *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, disjMat_mul_incMat_transpose q a hkb, Matrix.smul_mulVec,
    disjMat_eq_sum_incMat q a k, Matrix.sum_mulVec, min_eq_right hka, Finset.sum_range_succ]
  have hzero : ∑ r ∈ Finset.range k,
      ((-1 : ℚ) ^ r • ((incMat q r a)ᵀ * incMat q r k)) *ᵥ v = 0 :=
    Finset.sum_eq_zero fun r hr => by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        incMat_mulVec_eq_zero_of_mem_harmSub (Finset.mem_range.mp hr) hv,
        Matrix.mulVec_zero, smul_zero]
  rw [hzero, zero_add, incMat_self, Matrix.mul_one, Matrix.smul_mulVec, smul_smul, mul_comm]

private theorem disjMat_mulVec_incMat_transpose_of_lt {q a b k : ℕ}
    (hak : a < k) (hkb : k ≤ b) {v : Subsets q k → ℚ} (hv : v ∈ harmSub q k) :
    disjMat q a b *ᵥ ((incMat q k b)ᵀ *ᵥ v) = 0 := by
  rw [Matrix.mulVec_mulVec, disjMat_mul_incMat_transpose q a hkb, Matrix.smul_mulVec,
    disjMat_eq_sum_incMat q a k, Matrix.sum_mulVec, min_eq_left hak.le]
  have hzero : ∑ r ∈ Finset.range (a + 1),
      ((-1 : ℚ) ^ r • ((incMat q r a)ᵀ * incMat q r k)) *ᵥ v = 0 :=
    Finset.sum_eq_zero fun r hr => by
      have := Finset.mem_range.mp hr
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        incMat_mulVec_eq_zero_of_mem_harmSub (by omega) hv, Matrix.mulVec_zero, smul_zero]
  rw [hzero, smul_zero]

private theorem incMat_transpose_injOn_harmSub {q k a : ℕ} (hka : k ≤ a) (hqa : 2 * a ≤ q)
    {v : Subsets q k → ℚ} (hv : v ∈ harmSub q k) (h0 : (incMat q k a)ᵀ *ᵥ v = 0) :
    v = 0 := by
  have hact := disjMat_mulVec_incMat_transpose_of_le (q := q) (a := k) (b := a) (k := k)
    le_rfl hka hv
  rw [h0, Matrix.mulVec_zero, incMat_self, Matrix.transpose_one, Matrix.one_mulVec] at hact
  have hcoeff : (-1 : ℚ) ^ k * (((q - k - k).choose (a - k) : ℕ) : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  exact (smul_eq_zero.mp hact.symm).resolve_left hcoeff

private theorem finrank_liftSub {q k a : ℕ} (hka : k ≤ a) (hqa : 2 * a ≤ q) :
    Module.finrank ℚ (liftSub q k a) = Module.finrank ℚ (harmSub q k) := by
  let f : harmSub q k →ₗ[ℚ] liftSub q k a :=
    (incMat q k a)ᵀ.mulVecLin.restrict (fun x hx => ⟨x, hx, rfl⟩)
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    have h' : (incMat q k a)ᵀ *ᵥ x.1 = (incMat q k a)ᵀ *ᵥ y.1 := congrArg Subtype.val hxy
    have hsub : (incMat q k a)ᵀ *ᵥ (x.1 - y.1) = 0 := by
      rw [Matrix.mulVec_sub, h', sub_self]
    exact Subtype.ext (sub_eq_zero.mp
      (incMat_transpose_injOn_harmSub hka hqa (Submodule.sub_mem _ x.2 y.2) hsub))
  exact (LinearEquiv.ofBijective f hbij).finrank_eq.symm

private def johnsonEig (q a k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * (((q - a - k).choose (a - k) : ℕ) : ℚ)

private theorem johnsonEig_abs_strictAnti {q a : ℕ} (hq : 2 * a + 1 ≤ q) :
    StrictAnti (fun k : Fin (a + 1) => (q - a - k.1).choose (a - k.1)) := by
  have hstep : ∀ t : ℕ, t < a →
      (q - a - (t + 1)).choose (a - (t + 1)) < (q - a - t).choose (a - t) := by
    intro t ht
    rw [show q - a - t = (q - a - (t + 1)) + 1 by omega,
      show a - t = (a - (t + 1)) + 1 by omega, Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
  have hnat : ∀ d j : ℕ, 0 < d → j + d ≤ a →
      (q - a - (j + d)).choose (a - (j + d)) < (q - a - j).choose (a - j) := by
    intro d
    induction d with
    | zero => intro _ h; omega
    | succ d ih =>
      intro j _ hj
      cases d with
      | zero => exact hstep j (by omega)
      | succ d' =>
        calc (q - a - (j + (d' + 1 + 1))).choose (a - (j + (d' + 1 + 1)))
            < (q - a - (j + (d' + 1))).choose (a - (j + (d' + 1))) :=
              hstep (j + (d' + 1)) (by omega)
          _ < (q - a - j).choose (a - j) := ih j (by omega) (by omega)
  intro j k hjk
  have h := hnat (k.1 - j.1) j.1 (by omega) (by omega)
  rwa [show j.1 + (k.1 - j.1) = k.1 by omega] at h

private theorem johnsonEig_injective {q a : ℕ} (hq : 2 * a + 1 ≤ q) :
    Function.Injective (fun k : Fin (a + 1) => johnsonEig q a k.1) := by
  intro j k heq
  have habs : |johnsonEig q a j.1| = |johnsonEig q a k.1| := congrArg abs heq
  simp only [johnsonEig, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast] at habs
  exact (johnsonEig_abs_strictAnti hq).injective (Nat.cast_injective habs)

private theorem liftSub_le_eigenspace {q a : ℕ} (k : Fin (a + 1)) :
    liftSub q k.1 a ≤ Module.End.eigenspace (disjMat q a a).mulVecLin (johnsonEig q a k.1) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [Module.End.mem_eigenspace_iff]
  exact disjMat_mulVec_incMat_transpose_of_le (a := a) (b := a) (k := k.1) (by omega) (by omega) hv

private theorem liftSub_iSupIndep {q a : ℕ} (hq : 2 * a + 1 ≤ q) :
    iSupIndep (fun k : Fin (a + 1) => liftSub q k.1 a) :=
  ((Module.End.eigenspaces_iSupIndep (disjMat q a a).mulVecLin).comp
    (johnsonEig_injective hq)).mono (fun k => liftSub_le_eigenspace k)

private theorem eq_zero_of_sum_eq_zero_of_iSupIndep {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V] {U : ι → Submodule ℚ V} (hU : iSupIndep U)
    {z : ι → V} (hz : ∀ i, z i ∈ U i) (hsum : ∑ i : ι, z i = 0) (i₀ : ι) :
    z i₀ = 0 := by
  classical
  have hsplit : z i₀ = - ∑ i ∈ Finset.univ.erase i₀, z i :=
    eq_neg_of_add_eq_zero_left
      ((Finset.add_sum_erase Finset.univ z (Finset.mem_univ i₀)).trans hsum)
  have hmem_sup : z i₀ ∈ ⨆ i ∈ ({i : ι | i ≠ i₀} : Set ι), U i := by
    rw [hsplit]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hi) (hz i)))
  have hbot : z i₀ ∈ (⊥ : Submodule ℚ V) := by
    rw [← (hU.disjoint_biSup (x := i₀) (y := {i : ι | i ≠ i₀}) (by simp)).eq_bot]
    exact ⟨hz i₀, hmem_sup⟩
  simpa using hbot

private theorem exists_sum_of_mem_iSup {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V] {U : ι → Submodule ℚ V} {x : V}
    (hx : x ∈ ⨆ i : ι, U i) :
    ∃ y : ι → V, (∀ i, y i ∈ U i) ∧ ∑ i : ι, y i = x := by
  classical
  have hfin : ∀ s : Finset ι, ∀ w ∈ s.sup U,
      ∃ y : ι → V, (∀ i, y i ∈ U i) ∧ ∑ i ∈ s, y i = w := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w hw
      rw [Finset.sup_empty, Submodule.mem_bot] at hw
      exact ⟨0, fun _ => Submodule.zero_mem _, by simp [hw]⟩
    | @insert a s ha ih =>
      intro w hw
      rw [Finset.sup_insert, Submodule.mem_sup] at hw
      rcases hw with ⟨u, hu, v, hv, rfl⟩
      rcases ih v hv with ⟨y, hy, rfl⟩
      refine ⟨Function.update y a u, fun i => ?_, ?_⟩
      · by_cases hi : i = a
        · subst hi; simpa using hu
        · simpa [Function.update_of_ne hi] using hy i
      · rw [Finset.sum_insert ha, Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by
          simp [Function.update_of_ne (show i ≠ a from fun h => ha (h ▸ hi))]
  rw [← Finset.sup_univ_eq_iSup] at hx
  exact hfin Finset.univ x hx

private theorem finrank_harmSub_and_iSup_liftSub (q : ℕ) :
    ∀ a : ℕ, 2 * a + 1 ≤ q →
      (∀ j ≤ a,
        Module.finrank ℚ (harmSub q j) = if j = 0 then 1 else q.choose j - q.choose (j - 1)) ∧
      (∀ j ≤ a, 1 ≤ j → q.choose (j - 1) ≤ q.choose j) ∧
      (⨆ k : Fin (a + 1), liftSub q k.1 a) = ⊤ := by
  intro a
  induction a with
  | zero =>
    intro _
    have h0 : harmSub q 0 = ⊤ := by simp [harmSub]
    refine ⟨fun j hj => ?_, fun j hj1 hj2 => by omega, ?_⟩
    · obtain rfl : j = 0 := by omega
      simp only [↓reduceIte]
      rw [h0, finrank_top, Module.finrank_pi, card_subsets, Nat.choose_zero_right]
    · rw [eq_top_iff]
      intro x _
      exact Submodule.mem_iSup_of_mem ⟨0, by omega⟩
        ⟨x, by rw [h0]; trivial, by simp [incMat_self]⟩
  | succ a ih =>
    intro hq
    obtain ⟨hfin_ih, hle_ih, htop_ih⟩ := ih (by omega)
    have hinj : Function.Injective (incMat q a (a + 1))ᵀ.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hxtop : x ∈ ⨆ k : Fin (a + 1), liftSub q k.1 a := by rw [htop_ih]; trivial
      obtain ⟨y, hy, hysum⟩ := exists_sum_of_mem_iSup hxtop
      have hdecomp : ∀ k : Fin (a + 1), ∃ v ∈ harmSub q k.1, (incMat q k.1 a)ᵀ *ᵥ v = y k :=
        fun k => hy k
      choose v hv hv_eq using hdecomp
      have hmap : ∀ k : Fin (a + 1),
          (incMat q a (a + 1))ᵀ *ᵥ y k =
            (((a + 1 - k.1 : ℕ) : ℚ)) • ((incMat q k.1 (a + 1))ᵀ *ᵥ v k) := by
        intro k
        rw [← hv_eq k, Matrix.mulVec_mulVec]
        have hcomp := incMat_mul_incMat q (r := k.1) (s := a) (a := a + 1) (by omega) (by omega)
        have hch : (a + 1 - k.1).choose (a - k.1) = a + 1 - k.1 := by
          rw [show a - k.1 = (a + 1 - k.1) - 1 by omega,
            Nat.choose_symm (by omega : 1 ≤ a + 1 - k.1), Nat.choose_one_right]
        rw [hch] at hcomp
        rw [← Matrix.transpose_mul, hcomp, Matrix.transpose_smul, Matrix.smul_mulVec]
      have hsum0 : ∑ k : Fin (a + 1), (incMat q a (a + 1))ᵀ *ᵥ y k = 0 := by
        have h1 : (incMat q a (a + 1))ᵀ.mulVecLin (∑ k : Fin (a + 1), y k) = 0 := by
          rw [hysum]; exact hx
        rw [map_sum] at h1
        exact h1
      have hindep_sub : iSupIndep (fun k : Fin (a + 1) => liftSub q k.1 (a + 1)) := by
        simpa [Function.comp_def] using (liftSub_iSupIndep hq).comp (Fin.castSucc_injective (a + 1))
      rw [← hysum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz0 := eq_zero_of_sum_eq_zero_of_iSupIndep hindep_sub
        (fun j => by rw [hmap j]; exact Submodule.smul_mem _ _ ⟨v j, hv j, rfl⟩) hsum0 k
      rw [hmap k] at hz0
      have hw0 : (incMat q k.1 (a + 1))ᵀ *ᵥ v k = 0 :=
        (smul_eq_zero.mp hz0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      rw [← hv_eq k, incMat_transpose_injOn_harmSub (by omega) (by omega) (hv k) hw0,
        Matrix.mulVec_zero]
    have hrank : (incMat q a (a + 1)).rank = q.choose a := by
      rw [← Matrix.rank_transpose]
      have hrn := LinearMap.finrank_range_add_finrank_ker (incMat q a (a + 1))ᵀ.mulVecLin
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi,
        card_subsets] at hrn
      simpa [Matrix.rank] using hrn
    have hrn := LinearMap.finrank_range_add_finrank_ker (incMat q a (a + 1)).mulVecLin
    have hrange : Module.finrank ℚ (LinearMap.range (incMat q a (a + 1)).mulVecLin) =
        q.choose a := by simpa [Matrix.rank] using hrank
    rw [hrange, Module.finrank_pi, card_subsets] at hrn
    have hker_eq : harmSub q (a + 1) = LinearMap.ker (incMat q a (a + 1)).mulVecLin := by
      simp [harmSub]
    have hfin_all : ∀ j ≤ a + 1,
        Module.finrank ℚ (harmSub q j) = if j = 0 then 1 else q.choose j - q.choose (j - 1) := by
      intro j hj
      by_cases hja : j ≤ a
      · exact hfin_ih j hja
      · obtain rfl : j = a + 1 := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hker_eq]
        omega
    have hle_all : ∀ j ≤ a + 1, 1 ≤ j → q.choose (j - 1) ≤ q.choose j := by
      intro j hj1 hj2
      by_cases hja : j ≤ a
      · exact hle_ih j hja hj2
      · obtain rfl : j = a + 1 := by omega
        simp only [Nat.add_sub_cancel]
        omega
    have htop_succ : (⨆ k : Fin (a + 2), liftSub q k.1 (a + 1)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (liftSub_iSupIndep hq)]
      have hsum_eq : ∑ k : Fin (a + 2), Module.finrank ℚ (liftSub q k.1 (a + 1)) =
          ∑ k ∈ Finset.range (a + 2), Module.finrank ℚ (harmSub q k) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ => finrank_liftSub (by omega) (by omega)
      rw [hsum_eq, Module.finrank_pi, card_subsets]
      have htel : ∀ t ≤ a + 1,
          ∑ k ∈ Finset.range (t + 1), Module.finrank ℚ (harmSub q k) = q.choose t := by
        intro t
        induction t with
        | zero =>
          intro _
          simpa using hfin_all 0 (by omega)
        | succ t iht =>
          intro ht
          rw [Finset.sum_range_succ, iht (by omega)]
          have hft := hfin_all (t + 1) (by omega)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at hft
          have htle := hle_all (t + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at htle
          omega
      exact htel (a + 1) le_rfl
    exact ⟨hfin_all, hle_all, htop_succ⟩

private theorem finrank_liftSub_cast_eq_eval_readV {q k a : ℕ} (hka : k ≤ a)
    (hq : 2 * a + 1 ≤ q) :
    (Module.finrank ℚ (liftSub q k a) : ℚ) = (readV k).eval (q : ℚ) := by
  obtain ⟨hfin, hle, _⟩ := finrank_harmSub_and_iSup_liftSub q a hq
  rw [finrank_liftSub hka (by omega), hfin k hka]
  cases k with
  | zero => simp
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hjle : q.choose j ≤ q.choose (j + 1) := by simpa using hle (j + 1) hka (by omega)
    rw [Nat.cast_sub hjle, eval_readV_succ, Ring.choose_natCast, Ring.choose_natCast]

private theorem trace_eq_sum_of_isInternal_scalar {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {U : ι → Submodule ℚ V} (hU : DirectSum.IsInternal U)
    (f : V →ₗ[ℚ] V) (c : ι → ℚ) (hf : ∀ i, ∀ x ∈ U i, f x = c i • x) :
    LinearMap.trace ℚ V f = ∑ i : ι, (Module.finrank ℚ (U i) : ℚ) * c i := by
  let bU : ∀ i : ι, Module.Basis (Fin (Module.finrank ℚ (U i))) ℚ (U i) :=
    fun i => Module.finBasis ℚ (U i)
  let b := hU.collectedBasis bU
  rw [LinearMap.trace_eq_matrix_trace ℚ b f, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : ∀ j : Fin (Module.finrank ℚ (U i)),
      LinearMap.toMatrix b b f ⟨i, j⟩ ⟨i, j⟩ = c i := by
    intro j
    rw [LinearMap.toMatrix_apply, hf i (b ⟨i, j⟩) (hU.collectedBasis_mem bU ⟨i, j⟩),
      map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one]
  simp [hdiag]

/-! ### Cycle Transfer Matrix, Trace Bijection, and Read's 1981 Formula -/

private def walkMat (q : ℕ) {n : ℕ} [NeZero n] (m : Fin n →₀ ℕ) :
    (t : ℕ) → Matrix (Subsets q (m 0)) (Subsets q (m (Fin.ofNat n t))) ℚ
  | 0 => 1
  | t + 1 => walkMat q m t * disjMat q (m (Fin.ofNat n t)) (m (Fin.ofNat n (t + 1)))

private def cycleEndoMat (q : ℕ) {n : ℕ} [NeZero n] (m : Fin n →₀ ℕ) :
    Matrix (Subsets q (m 0)) (Subsets q (m 0)) ℚ :=
  walkMat q m (n - 1) * disjMat q (m (Fin.ofNat n (n - 1))) (m 0)

private abbrev WalkTuple (q : ℕ) {n : ℕ} [NeZero n] (m : Fin n →₀ ℕ) (t : ℕ)
    (S₀ : Subsets q (m 0)) (St : Subsets q (m (Fin.ofNat n t))) :=
  {f : Fin (t + 1) → Finset (Fin q) //
    f 0 = S₀.1 ∧ f (Fin.last t) = St.1 ∧
    (∀ j : Fin (t + 1), (f j).card = m (Fin.ofNat n j.1)) ∧
    (∀ j : Fin t, Disjoint (f j.castSucc) (f j.succ))}

private theorem walkMat_apply_eq_card (q : ℕ) {n : ℕ} [NeZero n] (m : Fin n →₀ ℕ) :
    ∀ (t : ℕ) (S₀ : Subsets q (m 0)) (St : Subsets q (m (Fin.ofNat n t))),
      walkMat q m t S₀ St = (Fintype.card (WalkTuple q m t S₀ St) : ℚ) := by
  intro t
  induction t with
  | zero =>
    intro S₀ St
    simp only [walkMat, Matrix.one_apply]
    by_cases h : S₀ = St
    · subst h
      rw [ite_eq_left_iff.mpr (fun hn => (hn rfl).elim)]
      have : Unique (WalkTuple q m 0 S₀ S₀) :=
        { default := ⟨fun _ => S₀.1, rfl, rfl,
            fun j => by simpa [Fin.eq_zero j] using S₀.2, fun j => j.elim0⟩
          uniq := fun ⟨f, hf0, _, _, _⟩ =>
            Subtype.ext (funext fun j => by change f j = S₀.1; rw [Fin.eq_zero j, hf0]) }
      simp
    · rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)]
      have : IsEmpty (WalkTuple q m 0 S₀ St) :=
        ⟨fun ⟨_, hf0, hflast, _, _⟩ => h (Subtype.ext (hf0.symm.trans hflast))⟩
      simp
  | succ t ih =>
    intro S₀ St1
    simp only [walkMat, Matrix.mul_apply, disjMat, Matrix.of_apply]
    simp_rw [ih]
    have hsum :
        ∑ St : Subsets q (m (Fin.ofNat n t)),
          (Fintype.card (WalkTuple q m t S₀ St) : ℚ) * (if Disjoint St.1 St1.1 then 1 else 0) =
        (∑ St : Subsets q (m (Fin.ofNat n t)),
          Fintype.card {w : WalkTuple q m t S₀ St // Disjoint St.1 St1.1} : ℕ) := by
      push_cast
      refine Finset.sum_congr rfl fun St _ => ?_
      by_cases hd : Disjoint St.1 St1.1
      · rw [ite_eq_left_iff.mpr (fun h => (h hd).elim), mul_one]
        congr 1
        exact Fintype.card_congr
          { toFun := fun w => ⟨w, hd⟩, invFun := fun w => w.1,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      · rw [ite_eq_right_iff.mpr (fun h => (hd h).elim), mul_zero]
        have : IsEmpty {w : WalkTuple q m t S₀ St // Disjoint St.1 St1.1} := ⟨fun w => hd w.2⟩
        simp
    rw [hsum, ← Fintype.card_sigma]
    congr 1
    refine Fintype.card_congr
      { toFun := fun ⟨St, ⟨f, hf0, hflast, hcard, hadj⟩, hd⟩ =>
          ⟨Fin.snoc f St1.1, by simp [hf0], by simp,
            fun j => Fin.lastCases (by simpa using St1.2) (fun i => by simpa using hcard i) j,
            fun j => Fin.lastCases (by simpa [hflast] using hd)
              (fun i => by
                have hsc : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
                rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hadj i) j⟩
        invFun := fun ⟨g, hg0, hglast, hcard, hadj⟩ =>
          ⟨⟨g (Fin.last t).castSucc, hcard (Fin.last t).castSucc⟩,
            ⟨fun j => g j.castSucc, by simpa using hg0, rfl, fun j => hcard j.castSucc,
              fun (j : Fin t) => by
                dsimp only
                have hsc : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
                rw [← hsc]
                exact hadj j.castSucc⟩,
            by simpa [hglast] using hadj (Fin.last t)⟩
        left_inv := by
          rintro ⟨⟨S, hS⟩, ⟨f, hf0, hflast, hcard, hadj⟩, hd⟩
          dsimp at hflast
          subst hflast
          have hheq : ∀ (S' : Subsets q (m (Fin.ofNat n t)))
              (hS' : S' = ⟨f (Fin.last t), hS⟩)
              (p : {w : WalkTuple q m t S₀ S' // Disjoint S'.1 St1.1}),
              (∀ j, p.1.1 j = f j) →
              HEq p (⟨⟨f, hf0, rfl, hcard, hadj⟩, hd⟩ :
                {w : WalkTuple q m t S₀ ⟨f (Fin.last t), hS⟩ //
                  Disjoint (⟨f (Fin.last t), hS⟩ : Subsets q (m (Fin.ofNat n t))).1 St1.1}) := by
            intro S' hS' p hp
            subst hS'
            exact heq_of_eq (Subtype.ext (Subtype.ext (funext hp)))
          refine Sigma.ext (Subtype.ext (by simp)) ?_
          exact hheq _ (Subtype.ext (by simp)) _ (fun j => by simp)
        right_inv := by
          rintro ⟨g, hg0, hglast, hcard, hadj⟩
          apply Subtype.ext
          funext j
          refine Fin.lastCases (by simpa using hglast.symm) (fun i => by simp) j }

private theorem trace_cycleEndoMat_eq_card_multiColoring {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (m : Fin n →₀ ℕ) (q : ℕ) :
    (cycleEndoMat q m).trace = (Nat.card (MultiColoring (cycleGraph n) m q) : ℚ) := by
  simp only [Matrix.trace, Matrix.diag_apply, cycleEndoMat, Matrix.mul_apply, disjMat,
    Matrix.of_apply]
  simp_rw [walkMat_apply_eq_card]
  have hsum :
      ∑ S₀ : Subsets q (m 0), ∑ Sl : Subsets q (m (Fin.ofNat n (n - 1))),
        (Fintype.card (WalkTuple q m (n - 1) S₀ Sl) : ℚ) *
          (if Disjoint Sl.1 S₀.1 then 1 else 0) =
      (∑ S₀ : Subsets q (m 0), ∑ Sl : Subsets q (m (Fin.ofNat n (n - 1))),
        Fintype.card {w : WalkTuple q m (n - 1) S₀ Sl // Disjoint Sl.1 S₀.1} : ℕ) := by
    push_cast
    refine Finset.sum_congr rfl fun S₀ _ => Finset.sum_congr rfl fun Sl _ => ?_
    by_cases hd : Disjoint Sl.1 S₀.1
    · rw [ite_eq_left_iff.mpr (fun h => (h hd).elim), mul_one]
      congr 1
      exact Fintype.card_congr
        { toFun := fun w => ⟨w, hd⟩, invFun := fun w => w.1,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    · rw [ite_eq_right_iff.mpr (fun h => (hd h).elim), mul_zero]
      have : IsEmpty {w : WalkTuple q m (n - 1) S₀ Sl // Disjoint Sl.1 S₀.1} := ⟨fun w => hd w.2⟩
      simp
  rw [hsum]
  congr 1
  simp_rw [← Fintype.card_sigma]
  rw [← Nat.card_eq_fintype_card]
  let eFin : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
  have hofNat : ∀ j : Fin (n - 1 + 1), Fin.ofNat n j.1 = eFin j := fun j =>
    Fin.ext (by simp [eFin, Fin.ofNat, Nat.mod_eq_of_lt (by omega : j.1 < n)])
  have hadj_iff : ∀ u v : Fin n, (cycleGraph n).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
    intro u v
    rw [SimpleGraph.cycleGraph_adj']
    have hsub1 : ∀ a b : Fin n, (a - b).1 = 1 ↔ a = b + 1 := fun a b =>
      ⟨fun h => by
        have h1 : a - b = 1 := Fin.ext (by simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using h)
        rw [← h1, add_comm, sub_add_cancel],
       fun h => by subst h; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]⟩
    rw [hsub1 u v, hsub1 v u, or_comm]
  let φ : (Σ S₀ : Subsets q (m 0), Σ Sl : Subsets q (m (Fin.ofNat n (n - 1))),
      {w : WalkTuple q m (n - 1) S₀ Sl // Disjoint Sl.1 S₀.1}) →
      MultiColoring (cycleGraph n) m q :=
    fun ⟨_, _, ⟨f, hf0, hflast, hcard, hadj⟩, hd⟩ =>
      { color := fun i => f (eFin.symm i)
        card_eq := fun i => by
          have hc := hcard (eFin.symm i)
          rwa [hofNat, Equiv.apply_symm_apply] at hc
        disjoint_of_adj := fun i j hij => by
          have hstep : ∀ u : Fin n, Disjoint (f (eFin.symm u)) (f (eFin.symm (u + 1))) := by
            intro u
            by_cases hu : u.1 < n - 1
            · have h1 : eFin.symm u = (⟨u.1, hu⟩ : Fin (n - 1)).castSucc :=
                Fin.ext (by simp [eFin])
              have h2 : eFin.symm (u + 1) = (⟨u.1, hu⟩ : Fin (n - 1)).succ :=
                Fin.ext (by
                  simp [eFin, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
                    Nat.mod_eq_of_lt (by omega : u.1 + 1 < n)])
              rw [h1, h2]; exact hadj ⟨u.1, hu⟩
            · have hul : u.1 = n - 1 := by omega
              have h1 : eFin.symm u = Fin.last (n - 1) := Fin.ext (by simp [eFin, hul])
              have h2 : eFin.symm (u + 1) = 0 := Fin.ext (by
                simp [eFin, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), hul,
                  show n - 1 + 1 = n by omega])
              rw [h1, h2, hflast, hf0]; exact hd
          rcases (hadj_iff i j).mp hij with rfl | rfl
          · exact hstep i
          · exact (hstep j).symm }
  refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
  · rintro ⟨⟨S₀, hS₀⟩, ⟨Sl, hSl⟩, ⟨f, hf0, hflast, hcard, hadj⟩, hd⟩
      ⟨⟨S₀', hS₀'⟩, ⟨Sl', hSl'⟩, ⟨f', hf0', hflast', hcard', hadj'⟩, hd'⟩ hφ
    have hff : f = f' := by
      funext j
      have hc := congrFun (congrArg MultiColoring.color hφ) (eFin j)
      simpa [φ] using hc
    dsimp at hf0 hflast hf0' hflast'
    subst hff; subst hf0; subst hflast; subst hf0'; subst hflast'
    rfl
  · intro τ
    refine ⟨⟨⟨τ.color 0, τ.card_eq 0⟩, ⟨τ.color (Fin.ofNat n (n - 1)), τ.card_eq _⟩,
      ⟨fun j => τ.color (eFin j),
        congrArg τ.color (Fin.ext (by simp [eFin])),
        congrArg τ.color (Fin.ext (by
          simp [eFin, Fin.ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < n)])),
        fun j => by rw [hofNat]; exact τ.card_eq (eFin j),
        fun j => τ.disjoint_of_adj ((hadj_iff _ _).mpr (Or.inl (Fin.ext (by
          simp [eFin, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.mod_eq_of_lt (by omega : j.1 + 1 < n)]))))⟩,
      τ.disjoint_of_adj ((hadj_iff _ _).mpr (Or.inl (Fin.ext (by
        simp [Fin.val_add, Fin.ofNat, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : n - 1 < n), show n - 1 + 1 = n by omega]))))⟩, ?_⟩
    ext i c
    simp [φ]

private theorem walkMat_mulVec_of_all_ge {q n k : ℕ} [NeZero n] (m : Fin n →₀ ℕ)
    {v : Subsets q k → ℚ} (hv : v ∈ harmSub q k) :
    ∀ t : ℕ, (∀ j ≤ t, k ≤ m (Fin.ofNat n j)) →
      walkMat q m t *ᵥ ((incMat q k (m (Fin.ofNat n t)))ᵀ *ᵥ v) =
        (∏ j ∈ Finset.range t,
          ((-1 : ℚ) ^ k * (((q - m (Fin.ofNat n j) - k).choose
            (m (Fin.ofNat n (j + 1)) - k) : ℕ) : ℚ))) •
          ((incMat q k (m 0))ᵀ *ᵥ v) := by
  intro t
  induction t with
  | zero =>
    intro _
    change (1 : Matrix _ _ ℚ) *ᵥ ((incMat q k (m (Fin.ofNat n 0)))ᵀ *ᵥ v) =
      (1 : ℚ) • ((incMat q k (m 0))ᵀ *ᵥ v)
    rw [Matrix.one_mulVec, one_smul]
    rfl
  | succ t ih =>
    intro hge
    rw [walkMat, ← Matrix.mulVec_mulVec,
      disjMat_mulVec_incMat_transpose_of_le (hge t (by omega)) (hge (t + 1) le_rfl) hv,
      Matrix.mulVec_smul, ih (fun j hj => hge j (by omega)), smul_smul,
      Finset.prod_range_succ, mul_comm]

private theorem walkMat_mulVec_of_exists_lt {q n k : ℕ} [NeZero n] (m : Fin n →₀ ℕ)
    {v : Subsets q k → ℚ} (hv : v ∈ harmSub q k) :
    ∀ t : ℕ, k ≤ m (Fin.ofNat n t) → (∃ j < t, m (Fin.ofNat n j) < k) →
      walkMat q m t *ᵥ ((incMat q k (m (Fin.ofNat n t)))ᵀ *ᵥ v) = 0 := by
  intro t
  induction t with
  | zero => intro _ ⟨j, hj, _⟩; omega
  | succ t ih =>
    intro hkt ⟨j, hj, hmj⟩
    rw [walkMat, ← Matrix.mulVec_mulVec]
    by_cases ht : m (Fin.ofNat n t) < k
    · rw [disjMat_mulVec_incMat_transpose_of_lt ht hkt hv, Matrix.mulVec_zero]
    · have hge : k ≤ m (Fin.ofNat n t) := by omega
      have hjne : j ≠ t := fun h => ht (h ▸ hmj)
      have hjlt : j < t := by omega
      rw [disjMat_mulVec_incMat_transpose_of_le hge hkt hv, Matrix.mulVec_smul,
        ih hge ⟨j, hjlt, hmj⟩, smul_zero]

private theorem cycleEndoMat_mulVec_liftSub {q n k : ℕ} (hn : 3 ≤ n) [NeZero n]
    (m : Fin n →₀ ℕ) (hk0 : k ≤ m 0) {x : Subsets q (m 0) → ℚ} (hx : x ∈ liftSub q k (m 0)) :
    cycleEndoMat q m *ᵥ x =
      (if k ≤ minMultiplicity (by omega) m then
        (-1 : ℚ) ^ (k * n) *
          ∏ r : Fin n, (((q - m r - k).choose (m (r + ⟨1, by omega⟩) - k) : ℕ) : ℚ)
      else 0) • x := by
  rcases hx with ⟨v, hv, rfl⟩
  simp only [Matrix.mulVecLin_apply]
  rw [cycleEndoMat, ← Matrix.mulVec_mulVec]
  by_cases hmin : k ≤ minMultiplicity (by omega) m
  · rw [ite_eq_left_iff.mpr (fun h => (h hmin).elim)]
    have hall : ∀ i : Fin n, k ≤ m i := fun i => hmin.trans (minMultiplicity_le (by omega) m i)
    rw [disjMat_mulVec_incMat_transpose_of_le (hall _) hk0 hv, Matrix.mulVec_smul,
      walkMat_mulVec_of_all_ge m hv (n - 1) (fun j _ => hall _), smul_smul]
    congr 1
    have hprod_fin :
        ((-1 : ℚ) ^ k * (((q - m (Fin.ofNat n (n - 1)) - k).choose (m 0 - k) : ℕ) : ℚ)) *
          ∏ j ∈ Finset.range (n - 1),
            ((-1 : ℚ) ^ k * (((q - m (Fin.ofNat n j) - k).choose
              (m (Fin.ofNat n (j + 1)) - k) : ℕ) : ℚ)) =
        ∏ j ∈ Finset.range n,
          ((-1 : ℚ) ^ k * (((q - m (Fin.ofNat n j) - k).choose
            (m (Fin.ofNat n (j + 1)) - k) : ℕ) : ℚ)) := by
      have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
      rw [hrange, Finset.prod_range_succ, mul_comm,
        show Fin.ofNat n (n - 1 + 1) = (0 : Fin n) from
          Fin.ext (by simp [Fin.ofNat, show n - 1 + 1 = n by omega])]
    rw [hprod_fin, ← Fin.prod_univ_eq_prod_range, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [show Fin.ofNat n r.1 = r from Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt r.2]),
      show Fin.ofNat n (r.1 + 1) = r + ⟨1, by omega⟩ from
        Fin.ext (by simp [Fin.ofNat, Fin.val_add])]
  · rw [ite_eq_right_iff.mpr (fun h => (hmin h).elim), zero_smul]
    obtain ⟨i₀, hi₀⟩ := exists_eq_minMultiplicity (by omega : 0 < n) m
    have hlt : m i₀ < k := by omega
    by_cases hlast : m (Fin.ofNat n (n - 1)) < k
    · rw [disjMat_mulVec_incMat_transpose_of_lt hlast hk0 hv, Matrix.mulVec_zero]
    · have hge_last : k ≤ m (Fin.ofNat n (n - 1)) := by omega
      have hi₀_lt : i₀.1 < n - 1 := by
        by_contra h
        have heq : i₀ = Fin.ofNat n (n - 1) := Fin.ext (by
          simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega)
        subst heq; omega
      have hi₀_eq : Fin.ofNat n i₀.1 = i₀ :=
        Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt i₀.2])
      rw [disjMat_mulVec_incMat_transpose_of_le hge_last hk0 hv, Matrix.mulVec_smul,
        walkMat_mulVec_of_exists_lt m hv (n - 1) hge_last ⟨i₀.1, hi₀_lt, by rwa [hi₀_eq]⟩,
        smul_zero]

/-- **Read's (1981) Formula for Multi-Colorings of the Cycle Graph $C_n$**:
For $n \ge 3$, any multiplicity vector $\mathbf{m} : \mathrm{Fin}\, n \to_0 \mathbb{N}$, and any
$q \ge 2 \max_i m_i + 1$, the number of proper $\mathbf{m}$-multi-colorings of $C_n$ using at most
$q$ colors equals `(readCyclePoly hn m).eval (q : ℚ)`. -/
theorem card_multiColoring_cycleGraph_eq_eval_readCyclePoly {n : ℕ} (hn : 3 ≤ n)
    (m : Fin n →₀ ℕ) (q : ℕ) (hq : 2 * (Finset.univ.sup fun i : Fin n => m i) + 1 ≤ q) :
    (Nat.card (MultiColoring (cycleGraph n) m q) : ℚ) = (readCyclePoly hn m).eval (q : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  rw [← trace_cycleEndoMat_eq_card_multiColoring hn m q]
  have hm0 : 2 * m 0 + 1 ≤ q := by
    have := Finset.le_sup (f := fun i : Fin n => m i) (Finset.mem_univ (0 : Fin n))
    omega
  have hint : DirectSum.IsInternal (fun k : Fin (m 0 + 1) => liftSub q k.1 (m 0)) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨liftSub_iSupIndep hm0, (finrank_harmSub_and_iSup_liftSub q (m 0) hm0).2.2⟩
  let c : Fin (m 0 + 1) → ℚ := fun k =>
    if k.1 ≤ minMultiplicity (by omega) m then
      (-1 : ℚ) ^ (k.1 * n) *
        ∏ r : Fin n, (((q - m r - k.1).choose (m (r + ⟨1, by omega⟩) - k.1) : ℕ) : ℚ)
    else 0
  have htr : (cycleEndoMat q m).trace =
      ∑ k : Fin (m 0 + 1), (Module.finrank ℚ (liftSub q k.1 (m 0)) : ℚ) * c k := by
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_apply']
    exact trace_eq_sum_of_isInternal_scalar hint (cycleEndoMat q m).mulVecLin c
      (fun k x hx => cycleEndoMat_mulVec_liftSub hn m (by omega) hx)
  rw [htr]
  simp_rw [fun k : Fin (m 0 + 1) =>
    finrank_liftSub_cast_eq_eval_readV (k := k.1) (a := m 0) (by omega) hm0]
  have hmin_le : minMultiplicity (by omega) m ≤ m 0 := minMultiplicity_le (by omega) m 0
  have hsum_clean :
      ∑ k : Fin (m 0 + 1), (readV k.1).eval (q : ℚ) * c k =
        ∑ k ∈ Finset.range (minMultiplicity (by omega) m + 1),
          (-1 : ℚ) ^ (k * n) * (readV k).eval (q : ℚ) *
            ∏ r : Fin n, (((q - m r - k).choose (m (r + ⟨1, by omega⟩) - k) : ℕ) : ℚ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (readV k).eval (q : ℚ) *
      (if k ≤ minMultiplicity (by omega) m then
        (-1 : ℚ) ^ (k * n) *
          ∏ r : Fin n, (((q - m r - k).choose (m (r + ⟨1, by omega⟩) - k) : ℕ) : ℚ)
      else 0))]
    rw [← Finset.sum_subset
      (Finset.range_mono (by omega : minMultiplicity (by omega) m + 1 ≤ m 0 + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_left_iff.mpr (fun h => by omega)]
      ring
    · intro k _ hk
      rw [Finset.mem_range] at hk
      rw [ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
  rw [hsum_clean]
  have heval := eval_map_readCyclePoly (F := ℚ) hn m (q : ℚ)
  rw [map_ratCastHom_rat] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [map_ratCastHom_rat]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  have hmr := Finset.le_sup (f := fun i : Fin n => m i) (Finset.mem_univ r)
  have hkr : k ≤ m r := (by omega : k ≤ minMultiplicity (by omega) m).trans
    (minMultiplicity_le (by omega) m r)
  rw [show (q : ℚ) - ((m r + k : ℕ) : ℚ) = ((q - m r - k : ℕ) : ℚ) by
    rw [← Nat.cast_sub (by omega : m r + k ≤ q), Nat.sub_add_eq], Ring.choose_natCast]

/-! ### Repaired Falling-Factorial Formula at `-q` (Corollary 3 in `arXiv:2406.02244v2`) -/

private theorem descPochhammer_eval_add {F : Type*} [Field F] (x : F) (a b : ℕ) :
    (descPochhammer F (a + b)).eval x =
      (descPochhammer F a).eval x * (descPochhammer F b).eval (x - (a : F)) := by
  simp only [descPochhammer_eval_eq_prod_range, Finset.prod_range_add]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by push_cast; ring

private theorem descPochhammer_eval_neg_ne_zero {F : Type*} [Field F] (q : F)
    (hq : ∀ d : ℕ, q ≠ -(d : F)) (m : ℕ) :
    (descPochhammer F m).eval (-q) ≠ 0 := by
  rw [descPochhammer_eval_eq_prod_range]
  exact Finset.prod_ne_zero_iff.mpr fun j _ hzero => hq j (by linear_combination -hzero)

private theorem factorial_eq_mul_descFactorial {M k : ℕ} (hk : k ≤ M) :
    M.factorial = (M - k).factorial * M.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : M - k = (M - (k + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ, ← mul_assoc, mul_comm (M - (k + 1)).factorial (M - k),
      h1, ← Nat.factorial_succ, ← h1]
    exact ih (by omega)

/-- **Repaired Falling-Factorial Cycle Formula** (Corollary 3 in `arXiv:2406.02244v2`):
For $n \ge 3$, $\mathbf{m} : \mathrm{Fin}\, n \to_0 \mathbb{N}$, and $q \notin -\mathbb{Z}_+$ in any
characteristic-zero field `F`,
$$\pi_{C_n}^{\mathbf{m}}(-q) = \frac{1}{\prod_i m_i!}
  \left(\prod_{r \in \mathrm{Fin}\, n} (-q)_{m_r + m_{r+1}}\right)
  \sum_{k=0}^{\min_i m_i} (-1)^{kn} v_k(-q)
    \prod_{i \in \mathrm{Fin}\, n} \frac{(m_i)_k}{(-q)_{m_i + k}}.$$ -/
theorem eval_map_readCyclePoly_neg {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 3 ≤ n)
    (m : Fin n →₀ ℕ) (q : F) (hq : ∀ d : ℕ, q ≠ -(d : F)) :
    ((readCyclePoly hn m).map (Rat.castHom F)).eval (-q) =
      (∏ i : Fin n, ((m i).factorial : F))⁻¹ *
        (∏ r : Fin n, (descPochhammer F (m r + m (r + ⟨1, by omega⟩))).eval (-q)) *
        ∑ k ∈ Finset.range (minMultiplicity (by omega) m + 1),
          (-1 : F) ^ (k * n) * ((readV k).map (Rat.castHom F)).eval (-q) *
            ∏ i : Fin n,
              ((descPochhammer F k).eval (m i : F) / (descPochhammer F (m i + k)).eval (-q)) := by
  have : NeZero n := ⟨by omega⟩
  rw [eval_map_readCyclePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk_le : ∀ r : Fin n, k ≤ m r := fun r =>
    (by omega : k ≤ minMultiplicity (by omega) m).trans (minMultiplicity_le (by omega) m r)
  have hfactor : ∀ r : Fin n,
      Ring.choose (-q - ((m r + k : ℕ) : F)) (m (r + ⟨1, by omega⟩) - k) =
        (((m (r + ⟨1, by omega⟩)).factorial : F))⁻¹ *
          (descPochhammer F (m r + m (r + ⟨1, by omega⟩))).eval (-q) *
          ((descPochhammer F k).eval (m (r + ⟨1, by omega⟩) : F) /
            (descPochhammer F (m r + k)).eval (-q)) := by
    intro r
    have hkr1 : k ≤ m (r + ⟨1, by omega⟩) := hk_le (r + ⟨1, by omega⟩)
    rw [ringChoose_eq_descPochhammer_div]
    have hsplit := descPochhammer_eval_add (-q) (m r + k) (m (r + ⟨1, by omega⟩) - k)
    have hidx : m r + k + (m (r + ⟨1, by omega⟩) - k) = m r + m (r + ⟨1, by omega⟩) := by omega
    rw [hidx] at hsplit
    have hfac : ((m (r + ⟨1, by omega⟩)).factorial : F) =
        (((m (r + ⟨1, by omega⟩) - k).factorial : ℕ) : F) *
          (descPochhammer F k).eval (m (r + ⟨1, by omega⟩) : F) := by
      rw [descPochhammer_eval_eq_descFactorial, ← Nat.cast_mul,
        ← factorial_eq_mul_descFactorial hkr1]
    have hne1 := descPochhammer_eval_neg_ne_zero q hq (m r + k)
    have hne2 : (((m (r + ⟨1, by omega⟩) - k).factorial : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((m (r + ⟨1, by omega⟩)).factorial : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne1, hne2, hne3]
    rw [hsplit, hfac]
    ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_div_distrib]
  let eShift : Fin n ≃ Fin n := Equiv.addRight (⟨1, by omega⟩ : Fin n)
  have hshift1 : ∏ r : Fin n, ((m (r + ⟨1, by omega⟩)).factorial : F) =
      ∏ i : Fin n, ((m i).factorial : F) :=
    Fintype.prod_equiv eShift _ _ (fun _ => rfl)
  have hshift2 : ∏ r : Fin n, (descPochhammer F k).eval (m (r + ⟨1, by omega⟩) : F) =
      ∏ i : Fin n, (descPochhammer F k).eval (m i : F) :=
    Fintype.prod_equiv eShift _ _ (fun _ => rfl)
  rw [hshift1, hshift2, ← Finset.prod_div_distrib]
  ring

/-! ### Exact Diagonal Formula at `q = -1` (Corollary 3 in `arXiv:2406.02244v2`) -/

private theorem ringChoose_neg_natCast_sub_one {F : Type*} [Field F] [CharZero F] (m k : ℕ) :
    Ring.choose (-1 - (m : F)) k = (-1 : F) ^ k * (((m + k).choose k : ℕ) : F) := by
  rw [show (-1 : F) - (m : F) = -((m : F) + 1) by ring, Ring.choose_neg, negOnePow_smul,
    show (m : F) + 1 + (k : F) - 1 = ((m + k : ℕ) : F) by push_cast; ring,
    Ring.choose_natCast]

/-- **Exact Diagonal Evaluation at `q = -1`** (Corollary 3 in `arXiv:2406.02244v2`):
For $n \ge 3$ and any $a \in \mathbb{N}$ with diagonal multiplicity $\mathbf{a} = (a, \dots, a)$,
$$\pi_{C_n}^{\mathbf{a}}(-1) = (-1)^{na} \sum_{|k| \le a} (-1)^{|k|} \binom{2a}{a + k}^n.$$ -/
theorem eval_map_readCyclePoly_neg_one_diag {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 3 ≤ n) (a : ℕ) :
    ((readCyclePoly hn (cycleDiagMultiplicity n a)).map (Rat.castHom F)).eval (-1) =
      (-1 : F) ^ (n * a) *
        ∑ k ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          (-1 : F) ^ k.natAbs * (((2 * a).choose (a + k).toNat : ℕ) : F) ^ n := by
  rw [eval_map_readCyclePoly, minMultiplicity_cycleDiagMultiplicity]
  have hterm : ∀ k ∈ Finset.range (a + 1),
      (-1 : F) ^ (k * n) * ((readV k).map (Rat.castHom F)).eval (-1) *
        ∏ r : Fin n,
          Ring.choose (-1 - ((cycleDiagMultiplicity n a r + k : ℕ) : F))
            (cycleDiagMultiplicity n a (r + ⟨1, by omega⟩) - k) =
      (-1 : F) ^ (n * a) *
        (((readV k).map (Rat.castHom F)).eval (-1) *
          (((2 * a).choose (a + k) : ℕ) : F) ^ n) := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [cycleDiagMultiplicity_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ringChoose_neg_natCast_sub_one (F := F), mul_pow, ← pow_mul,
      show a + k + (a - k) = 2 * a by omega,
      ← Nat.choose_symm (by omega : a - k ≤ 2 * a), show 2 * a - (a - k) = a + k by omega]
    have hpow : (-1 : F) ^ (k * n) * (-1 : F) ^ ((a - k) * n) = (-1 : F) ^ (n * a) := by
      rw [← pow_add, show k * n + (a - k) * n = n * a by
        rw [← add_mul, show k + (a - k) = a by omega, mul_comm]]
    calc (-1 : F) ^ (k * n) * ((readV k).map (Rat.castHom F)).eval (-1) *
          ((-1 : F) ^ ((a - k) * n) * (((2 * a).choose (a + k) : ℕ) : F) ^ n)
        = ((-1 : F) ^ (k * n) * (-1 : F) ^ ((a - k) * n)) *
            (((readV k).map (Rat.castHom F)).eval (-1) *
              (((2 * a).choose (a + k) : ℕ) : F) ^ n) := by ring
      _ = _ := by rw [hpow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [eval_map_readV_zero, one_mul, add_zero]
  have hpos_sum :
      ∑ k ∈ Finset.range a,
        ((readV (k + 1)).map (Rat.castHom F)).eval (-1) *
          (((2 * a).choose (a + (k + 1)) : ℕ) : F) ^ n =
      2 * ∑ k ∈ Finset.range a,
        (-1 : F) ^ (k + 1) * (((2 * a).choose (a + (k + 1)) : ℕ) : F) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [eval_map_readV_neg_one (by omega)]; ring
  rw [hpos_sum]
  let g : ℤ → F := fun k => (-1 : F) ^ k.natAbs * (((2 * a).choose (a + k).toNat : ℕ) : F) ^ n
  let posS := (Finset.range a).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ))
  let negS := (Finset.range a).image (fun k : ℕ => -((k + 1 : ℕ) : ℤ))
  have hIcc : Finset.Icc (-(a : ℤ)) (a : ℤ) = insert (0 : ℤ) (posS ∪ negS) := by
    ext z
    simp only [posS, negS, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro ⟨_, _⟩
      by_cases hz : z = 0
      · exact Or.inl hz
      · right
        by_cases hpos : 0 < z
        · exact Or.inl ⟨(z - 1).toNat, by omega, by omega⟩
        · exact Or.inr ⟨(-z - 1).toNat, by omega, by omega⟩
    · rintro (rfl | ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) <;> omega
  have h0not : (0 : ℤ) ∉ posS ∪ negS := by
    simp only [posS, negS, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or,
      not_exists, not_and]
    exact ⟨fun k _ => by omega, fun k _ => by omega⟩
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_left]
    simp only [posS, negS, Finset.mem_image, Finset.mem_range]
    rintro _ ⟨k₁, _, rfl⟩ ⟨k₂, _, h⟩; omega
  change 2 * ∑ k ∈ Finset.range a,
      (-1 : F) ^ (k + 1) * (((2 * a).choose (a + (k + 1)) : ℕ) : F) ^ n +
      (((2 * a).choose a : ℕ) : F) ^ n =
    ∑ k ∈ Finset.Icc (-(a : ℤ)) (a : ℤ), g k
  rw [hIcc, Finset.sum_insert h0not, Finset.sum_union hdisj]
  have hsum_pos : ∑ z ∈ posS, g z =
      ∑ k ∈ Finset.range a, (-1 : F) ^ (k + 1) * (((2 * a).choose (a + (k + 1)) : ℕ) : F) ^ n := by
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [g, Int.natAbs_natCast,
        show ((a : ℤ) + ((k + 1 : ℕ) : ℤ)).toNat = a + (k + 1) by omega]
  have hsum_neg : ∑ z ∈ negS, g z =
      ∑ k ∈ Finset.range a, (-1 : F) ^ (k + 1) * (((2 * a).choose (a + (k + 1)) : ℕ) : F) ^ n := by
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [g, Int.natAbs_neg, Int.natAbs_natCast]
    rw [show ((a : ℤ) + -((k + 1 : ℕ) : ℤ)).toNat = a - (k + 1) by omega,
      ← Nat.choose_symm (by omega : a - (k + 1) ≤ 2 * a),
      show 2 * a - (a - (k + 1)) = a + (k + 1) by omega]
  have hg0 : g 0 = (((2 * a).choose a : ℕ) : F) ^ n := by simp [g]
  rw [hsum_pos, hsum_neg, hg0]
  ring

/-! ### Upper-Limit Counterexample and Supplementary Formula Checks -/

/-- Supplementary check confirming the necessity of falling factorials $(m_i)_{(k)} /
(-q)_{(m_i+k)}$
(used in `arXiv:2406.02244v2`) rather than literal powers $(m_i)^k / (-q)^{m_i+k}$: on $C_4$ with
$\mathbf{m} = (1, 1, 1, 1)$ and $q = 1$, literal powers yield $16 \ne 14 =
\pi_{C_4}^{(1,1,1,1)}(-1)$. -/
theorem erratum_keyresultcycle_powers_counterexample :
    let m := cycleDiagMultiplicity 4 1
    (∏ i : Fin 4, ((m i).factorial : ℚ))⁻¹ *
      (∏ r : Fin 4, (descPochhammer ℚ (m r + m (r + ⟨1, by omega⟩))).eval (-1)) *
      (∑ k ∈ Finset.range (4 + 1),
        (-1 : ℚ) ^ (k * 4) * (readV k).eval (-1) *
          ∏ i : Fin 4, ((m i : ℚ) ^ k / (-1 : ℚ) ^ (m i + k))) ≠
    (readCyclePoly (by omega : 3 ≤ 4) m).eval (-1) := by
  intro m
  have hv : ∀ k : ℕ, 1 ≤ k → (readV k).eval (-1) = 2 * (-1 : ℚ) ^ k := fun k hk => by
    have h := eval_map_readV_neg_one (F := ℚ) hk
    rwa [map_ratCastHom_rat] at h
  have hpoch : (descPochhammer ℚ 2).eval (-1) = 2 := by
    rw [descPochhammer_eval_eq_prod_range]; simp [Finset.prod_range_succ]; norm_num
  have hlhs :
      (∏ i : Fin 4, ((m i).factorial : ℚ))⁻¹ *
        (∏ r : Fin 4, (descPochhammer ℚ (m r + m (r + ⟨1, by omega⟩))).eval (-1)) *
        (∑ k ∈ Finset.range (4 + 1),
          (-1 : ℚ) ^ (k * 4) * (readV k).eval (-1) *
            ∏ i : Fin 4, ((m i : ℚ) ^ k / (-1 : ℚ) ^ (m i + k))) = 16 := by
    simp only [m, cycleDiagMultiplicity_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.factorial_one, Nat.cast_one, one_pow, inv_one, one_mul, hpoch,
      Finset.sum_range_succ, Finset.sum_range_zero, eval_readV_zero,
      hv 1 (by omega), hv 2 (by omega), hv 3 (by omega), hv 4 (by omega)]
    norm_num
  have hrhs : (readCyclePoly (by omega : 3 ≤ 4) m).eval (-1) = 14 := by
    have hd := eval_map_readCyclePoly_neg_one_diag (F := ℚ) (by omega : 3 ≤ 4) 1
    rw [map_ratCastHom_rat] at hd
    rw [hd]
    simp only [Nat.cast_one]
    rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
    norm_num [Nat.choose]
  rw [hlhs, hrhs]; norm_num

/-- Counterexample to the upper summation limit $\sum_{k=0}^n$ in Theorem 4, Theorem 5, and
Corollary 3 of `arXiv:2406.02244v2`: on $C_4$ with $\mathbf{m} = (5, 5, 5, 5)$ and $q = 1$,
truncating the sum at $k = n = 4$ instead of $\min_i m_i = 5$ misses the $k = 5$ term
(value $-2 \ne 0$). -/
theorem erratum_keyresultcycle_upper_limit_counterexample :
    let m := cycleDiagMultiplicity 4 5
    (∏ i : Fin 4, ((m i).factorial : ℚ))⁻¹ *
      (∏ r : Fin 4, (descPochhammer ℚ (m r + m (r + ⟨1, by omega⟩))).eval (-1)) *
      (∑ k ∈ Finset.range (4 + 1),
        (-1 : ℚ) ^ (k * 4) * (readV k).eval (-1) *
          ∏ i : Fin 4,
            ((descPochhammer ℚ k).eval (m i : ℚ) / (descPochhammer ℚ (m i + k)).eval (-1))) ≠
    (readCyclePoly (by omega : 3 ≤ 4) m).eval (-1) := by
  intro m hEq
  have htrue := eval_map_readCyclePoly_neg (F := ℚ) (by omega : 3 ≤ 4) m (1 : ℚ)
    (fun d hd => by linarith [Nat.cast_nonneg (α := ℚ) d])
  simp_rw [map_ratCastHom_rat] at htrue
  simp only [m, minMultiplicity_cycleDiagMultiplicity] at htrue
  rw [htrue] at hEq
  conv_rhs at hEq => rw [Finset.sum_range_succ, mul_add]
  have hterm0 :
      (∏ i : Fin 4, ((cycleDiagMultiplicity 4 5 i).factorial : ℚ))⁻¹ *
        (∏ r : Fin 4, (descPochhammer ℚ
          (cycleDiagMultiplicity 4 5 r + cycleDiagMultiplicity 4 5 (r + ⟨1, by omega⟩))).eval
            (-1)) *
        ((-1 : ℚ) ^ (5 * 4) * (readV 5).eval (-1) *
          ∏ i : Fin 4,
            ((descPochhammer ℚ 5).eval (cycleDiagMultiplicity 4 5 i : ℚ) /
              (descPochhammer ℚ (cycleDiagMultiplicity 4 5 i + 5)).eval (-1))) = 0 := by
    change _ = _ at hEq
    linarith
  have hv5 : (readV 5).eval (-1) = -2 := by
    have h := eval_map_readV_neg_one (F := ℚ) (k := 5) (by omega)
    rw [map_ratCastHom_rat] at h; rw [h]; norm_num
  have hpoch5 : (descPochhammer ℚ 5).eval ((5 : ℕ) : ℚ) = (Nat.factorial 5 : ℚ) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
  have hpoch10 : (descPochhammer ℚ 10).eval (-1) ≠ 0 :=
    descPochhammer_eval_neg_ne_zero (1 : ℚ)
      (fun d hd => by linarith [Nat.cast_nonneg (α := ℚ) d]) 10
  have hfac5 : (Nat.factorial 5 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 5)
  simp only [cycleDiagMultiplicity_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hv5] at hterm0
  rw [show (5 : ℕ) + 5 = 10 from rfl, hpoch5] at hterm0
  have hsimp :
      ((Nat.factorial 5 : ℚ) ^ 4)⁻¹ * ((descPochhammer ℚ 10).eval (-1)) ^ 4 *
        ((-1 : ℚ) ^ (5 * 4) * (-2) *
          ((Nat.factorial 5 : ℚ) / (descPochhammer ℚ 10).eval (-1)) ^ 4) = -2 := by
    rw [div_pow]; field_simp [hfac5, hpoch10]; norm_num
  rw [hsimp] at hterm0; norm_num at hterm0

/-- Supplementary check confirming the necessity of the prefactor $1 / \prod_i m_i!$ (present in
Theorems 4 and 5 and Corollary 3 of `arXiv:2406.02244v2`): on $C_3$ with $\mathbf{m} = (2, 0, 0)$
and $q = 5$, omitting $1 / \prod_i m_i!$ yields $20 \ne 10 = |\mathrm{MultiColoring}(C_3,
\mathbf{m}, 5)|$. -/
theorem erratum_keyexample_cycle_missing_factorial_counterexample :
    let m : Fin 3 →₀ ℕ := Finsupp.single 0 2
    (∀ k ∈ Finset.range (3 + 1), ∀ i : Fin 3,
      (descPochhammer ℚ (m i + k)).eval (5 : ℚ) ≠ 0) ∧
    (∏ r : Fin 3, (descPochhammer ℚ (m r + m (r + ⟨1, by omega⟩))).eval 5) *
      (∑ k ∈ Finset.range (3 + 1),
        (-1 : ℚ) ^ (k * 3) * (readV k).eval 5 *
          ∏ i : Fin 3,
            ((descPochhammer ℚ k).eval (m i : ℚ) / (descPochhammer ℚ (m i + k)).eval 5)) ≠
    (Nat.card (MultiColoring (cycleGraph 3) m 5) : ℚ) := by
  intro m
  refine ⟨fun k hk i => ?_, ?_⟩
  · rw [Finset.mem_range] at hk
    rw [descPochhammer_eval_eq_prod_range]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hmi : m i ≤ 2 := by fin_cases i <;> simp [m]
    have hlt : j < 5 := by omega
    intro hzero
    have hcast : ((j : ℕ) : ℚ) = (5 : ℚ) := by linarith
    have : j = 5 := by exact_mod_cast hcast
    omega
  · have hcard : Nat.card (MultiColoring (cycleGraph 3) m 5) = 10 := by
      have heq : MultiColoring (cycleGraph 3) m 5 ≃ Subsets 5 2 :=
        { toFun := fun τ => ⟨τ.color 0, by simpa [m] using τ.card_eq 0⟩
          invFun := fun S =>
            { color := fun i => if i = 0 then S.1 else ∅
              card_eq := fun i => by fin_cases i <;> simp [m, S.2]
              disjoint_of_adj := fun i j hij => by
                have hne : i ≠ j := hij.ne
                fin_cases i <;> fin_cases j <;> simp_all }
          left_inv := fun τ => by
            ext i c
            fin_cases i
            · simp
            · simp [Finset.card_eq_zero.mp (by simpa [m] using τ.card_eq 1)]
            · simp [Finset.card_eq_zero.mp (by simpa [m] using τ.card_eq 2)]
          right_inv := fun _ => Subtype.ext (by simp) }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, card_subsets]
      decide
    have hlhs :
        (∏ r : Fin 3, (descPochhammer ℚ (m r + m (r + ⟨1, by omega⟩))).eval 5) *
          (∑ k ∈ Finset.range (3 + 1),
            (-1 : ℚ) ^ (k * 3) * (readV k).eval 5 *
              ∏ i : Fin 3,
                ((descPochhammer ℚ k).eval (m i : ℚ) /
                  (descPochhammer ℚ (m i + k)).eval 5)) = 20 := by
      have hzero_k : ∀ k ∈ Finset.range 3,
          (-1 : ℚ) ^ ((k + 1) * 3) * (readV (k + 1)).eval 5 *
            ∏ i : Fin 3,
              ((descPochhammer ℚ (k + 1)).eval (m i : ℚ) /
                (descPochhammer ℚ (m i + (k + 1))).eval 5) = 0 := by
        intro k _
        have hfactor0 :
            (descPochhammer ℚ (k + 1)).eval (m 1 : ℚ) /
              (descPochhammer ℚ (m 1 + (k + 1))).eval 5 = 0 := by
          rw [show m 1 = 0 by simp [m], Nat.cast_zero, descPochhammer_eval_zero]; simp
        rw [Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3)) hfactor0, mul_zero]
      rw [Finset.sum_range_succ', Finset.sum_eq_zero hzero_k, zero_add]
      have hpoch2 : (descPochhammer ℚ 2).eval (5 : ℚ) = 20 := by
        rw [descPochhammer_eval_eq_prod_range]; simp [Finset.prod_range_succ]; norm_num
      simp only [Fin.prod_univ_three, m, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
        add_zero, zero_add, descPochhammer_zero, Polynomial.eval_one, eval_readV_zero]
      norm_num [hpoch2]
    rw [hlhs, hcard]; norm_num

/-- Supplementary check on $C_3$ with $\mathbf{m} = (1, 1, 1)$ and $q = 5$ showing that replacing
falling factorials by literal powers yields $193664 / 3125 \ne 60 = |\mathrm{MultiColoring}(C_3,
\mathbf{m}, 5)|$. -/
theorem erratum_keyexample_cycle_literal_powers_counterexample :
    let m : Fin 3 →₀ ℕ := cycleDiagMultiplicity 3 1
    (∏ r : Fin 3, (descPochhammer ℚ (m r + m (r + ⟨1, by omega⟩))).eval 5) *
      (∑ k ∈ Finset.range (3 + 1),
        (-1 : ℚ) ^ (k * 3) * (readV k).eval 5 *
          ∏ i : Fin 3, ((m i : ℚ) ^ k / (5 : ℚ) ^ (m i + k))) ≠
    (Nat.card (MultiColoring (cycleGraph 3) m 5) : ℚ) := by
  intro m
  have hcard : (Nat.card (MultiColoring (cycleGraph 3) m 5) : ℚ) = 60 := by
    have hq : 2 * (Finset.univ.sup fun i : Fin 3 => m i) + 1 ≤ 5 := by
      have hsup : (Finset.univ.sup fun i : Fin 3 => m i) ≤ 1 :=
        Finset.sup_le fun i _ => by simp [m, cycleDiagMultiplicity_apply]
      omega
    rw [card_multiColoring_cycleGraph_eq_eval_readCyclePoly (by omega) m 5 hq]
    have hmap := eval_map_readCyclePoly (F := ℚ) (by omega : 3 ≤ 3) m (5 : ℚ)
    simp only [show Rat.castHom ℚ = RingHom.id ℚ from RingHom.ext (fun _ => rfl),
      Polynomial.map_id] at hmap
    rw [show ((5 : ℕ) : ℚ) = (5 : ℚ) by norm_num, hmap]
    have hmin : minMultiplicity (by omega : 0 < 3) m = 1 :=
      minMultiplicity_cycleDiagMultiplicity (by omega) 1
    rw [hmin]
    have hv0 : (readV 0).eval (5 : ℚ) = 1 := eval_readV_zero 5
    have hv1 : (readV 1).eval (5 : ℚ) = 4 := by
      rw [eval_readV_succ, ringChoose_eq_descPochhammer_div, ringChoose_eq_descPochhammer_div]
      norm_num
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Fin.prod_univ_three, m, cycleDiagMultiplicity_apply, hv0, hv1]
    have hc1 : Ring.choose ((5 : ℚ) - ((1 + 0 : ℕ) : ℚ)) (1 - 0) = 4 := by
      rw [ringChoose_eq_descPochhammer_div]; norm_num
    have hc0 : Ring.choose ((5 : ℚ) - ((1 + 1 : ℕ) : ℚ)) (1 - 1) = 1 := by
      rw [ringChoose_eq_descPochhammer_div]; norm_num
    rw [hc1, hc0]
    norm_num
  have hpoch2 : (descPochhammer ℚ 2).eval (5 : ℚ) = 20 := by
    rw [descPochhammer_eval_eq_prod_range]; simp [Finset.prod_range_succ]; norm_num
  have hv1 : (readV 1).eval (5 : ℚ) = 4 := by
    rw [eval_readV_succ, ringChoose_eq_descPochhammer_div, ringChoose_eq_descPochhammer_div]
    norm_num
  have hv2 : (readV 2).eval (5 : ℚ) = 5 := by
    rw [eval_readV_succ, ringChoose_eq_descPochhammer_div, ringChoose_eq_descPochhammer_div,
      descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_prod_range]
    simp [Finset.prod_range_succ]; norm_num
  have hv3 : (readV 3).eval (5 : ℚ) = 0 := by
    rw [eval_readV_succ, ringChoose_eq_descPochhammer_div, ringChoose_eq_descPochhammer_div,
      descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_prod_range]
    simp [Finset.prod_range_succ]; norm_num [Nat.factorial]
  rw [hcard]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Fin.prod_univ_three, m, cycleDiagMultiplicity_apply, eval_readV_zero, hv1, hv2, hv3, hpoch2]
  norm_num

end Papers.arxiv_2406_02244

end
