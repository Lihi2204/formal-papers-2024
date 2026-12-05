module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Modern Analysis of
   Sparse Random Projections", arXiv:2407.14518 (v1), https://arxiv.org/abs/2407.14518v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14518.SparseMatrixModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Step 1: I.I.D. Moment and MGF Majorization for Sparse JLT

Formalizes Step 1 (equations `\eqref{eq:majorize}` and `\eqref{eq:MGF_bound}`) of Maciej Skórski,
*"Modern Analysis of Sparse Random Projections"* (`arXiv:2407.14518v1`):

- **Sampling without replacement vs. independent Bernoulli domination**
  (`card_powersetCard_superset_div_le`, `integral_prod_rowSelected_le`): the probability that
  uniform `s`-subsets per column hit every entry of a subset `E ⊆ Fin m × Fin n` is bounded by
  `(s / m) ^ E.card`.
- **Rademacher monomial parity and majorization**
  (`integral_prod_signedRow_eq_zero_of_odd`, `integral_prod_signedRow_le_surrogate`): odd-exponent
  signed monomials vanish by sign-flip symmetry, while even-exponent signed monomials are
  non-negative and dominated by their expectations under the i.i.d. row-surrogate measure.
- **Raw moment majorization (`\eqref{eq:majorize}`)** (`moment_quadraticForm_nonneg`,
  `moment_quadraticForm_le_surrogate`): every integer moment `q` of `∑ k, rowOffDiagQuad s ω k x`
  lies between `0` and the `q`-th moment of the normalized i.i.d. surrogate row sum.
- **Exponential moment bound (`\eqref{eq:MGF_bound}`)** (`mgf_quadraticForm_le_surrogate_pow`):
  expanding `exp` in power series bounds the MGF at `t` by the `m`-th power of the single-row
  surrogate MGF at `|t| / s`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2407_14518

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Sampling Without Replacement vs. Independent Bernoulli Domination -/

/-- Exact count of `s`-element subsets of `Fin m` containing a given subset `K`:
`Nat.choose (m - K.card) (s - K.card)` when `K.card ≤ s`, and `0` otherwise. -/
theorem card_powersetCard_superset {m s : ℕ} (K : Finset (Fin m)) :
    (((Finset.univ : Finset (Fin m)).powersetCard s).filter (fun S ↦ K ⊆ S)).card =
      if K.card ≤ s then Nat.choose (m - K.card) (s - K.card) else 0 := by
  split_ifs with hk
  · have hbij :
        (((Finset.univ : Finset (Fin m)).powersetCard s).filter (fun S ↦ K ⊆ S)).card =
          ((Finset.univ \ K).powersetCard (s - K.card)).card := by
      refine Finset.card_bij (fun S _ ↦ S \ K) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl K), ?_⟩
        rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hdisj : Disjoint T K :=
          Finset.disjoint_left.mpr fun x hxT hxK ↦ (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxK
        refine ⟨T ∪ K, ?_, Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hT.2, Nat.sub_add_cancel hk]
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ K),
      Finset.card_univ, Fintype.card_fin]
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun S hS hKS ↦ hk ?_)
    rw [Finset.mem_powersetCard] at hS
    simpa [hS.2] using Finset.card_le_card hKS

private lemma choose_sub_mul_pow_le {m s k : ℕ} (_hs1 : 1 ≤ s) (hsm : s ≤ m) (hk : k ≤ s) :
    Nat.choose (m - k) (s - k) * m ^ k ≤ Nat.choose m s * s ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ s := Nat.le_of_succ_le hk
    have hkm : k ≤ m := hk_le.trans hsm
    have hb_pos : 1 ≤ s - k := Nat.le_sub_of_add_le (by omega)
    have ha_pos : 1 ≤ m - k := hb_pos.trans (Nat.sub_le_sub_right hsm k)
    have habs : (m - k) * Nat.choose (m - (k + 1)) (s - (k + 1)) =
        (s - k) * Nat.choose (m - k) (s - k) := by
      have hm1 : m - k = (m - (k + 1)) + 1 := by omega
      have hs1' : s - k = (s - (k + 1)) + 1 := by omega
      rw [hm1, Nat.add_one_mul_choose_eq, ← hs1', mul_comm]
    have hratio : (s - k) * m ≤ s * (m - k) := by
      zify [hk_le, hkm]
      nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ ha_pos
    calc
      (m - k) * (Nat.choose (m - (k + 1)) (s - (k + 1)) * m ^ (k + 1))
          = ((m - k) * Nat.choose (m - (k + 1)) (s - (k + 1))) * m * m ^ k := by
              rw [pow_succ']
              ring
      _ = ((s - k) * Nat.choose (m - k) (s - k)) * m * m ^ k := by rw [habs]
      _ = ((s - k) * m) * (Nat.choose (m - k) (s - k) * m ^ k) := by ring
      _ ≤ (s * (m - k)) * (Nat.choose m s * s ^ k) :=
            Nat.mul_le_mul hratio (ih hk_le)
      _ = (m - k) * (Nat.choose m s * s ^ (k + 1)) := by
            rw [pow_succ']
            ring

/-- Sampling an `s`-element subset uniformly without replacement from `Fin m` hits a fixed
subset `K` with probability at most `(s / m) ^ K.card`. -/
theorem card_powersetCard_superset_div_le {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (K : Finset (Fin m)) :
    (((Finset.univ : Finset (Fin m)).powersetCard s).filter (fun S ↦ K ⊆ S)).card /
        (Nat.choose m s : ℝ) ≤
      ((s : ℝ) / (m : ℝ)) ^ K.card := by
  rw [card_powersetCard_superset]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hs1.trans hsm)
  have hchoose_pos : (0 : ℝ) < Nat.choose m s :=
    Nat.cast_pos.mpr (Nat.choose_pos hsm)
  split_ifs with hk
  · rw [div_pow, div_le_div_iff₀ hchoose_pos (pow_pos hm_pos K.card),
      mul_comm ((s : ℝ) ^ K.card)]
    exact_mod_cast choose_sub_mul_pow_le hs1 hsm hk
  · simp only [Nat.cast_zero, zero_div]
    positivity

private lemma pow_finset_sum {ι : Type*} (a : ℝ) (s : Finset ι) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, pow_add, ih]

private noncomputable def colSlice {m n : ℕ} (E : Finset (Fin m × Fin n)) (j : Fin n) :
    Finset (Fin m) :=
  E.preimage (fun k : Fin m ↦ (k, j)) fun _ _ _ _ h ↦ (Prod.mk.inj h).1

private lemma mem_colSlice {m n : ℕ} (E : Finset (Fin m × Fin n)) (k : Fin m) (j : Fin n) :
    k ∈ colSlice E j ↔ (k, j) ∈ E :=
  Finset.mem_preimage

private lemma sum_card_colSlice {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    ∑ j : Fin n, (colSlice E j).card = E.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.card_bij (fun k _ ↦ (k, j)) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter]
    exact ⟨(mem_colSlice E k j).mp hk, rfl⟩
  · intro _ _ _ _ h
    exact (Prod.mk.inj h).1
  · intro e he
    rw [Finset.mem_filter] at he
    have heq : (e.1, j) = e := Prod.ext rfl he.2.symm
    refine ⟨e.1, (mem_colSlice E e.1 j).mpr (heq ▸ he.1), heq⟩

private lemma prod_rowSelected_eq_prod_col {m n s : ℕ} (ω : SparseJLTOutcome m n s)
    (E : Finset (Fin m × Fin n)) :
    ∏ e ∈ E, rowSelected ω e.1 e.2 =
      ∏ j : Fin n, if colSlice E j ⊆ (ω.support j).1 then (1 : ℝ) else 0 := by
  have hfib :
      (∏ j : Fin n, ∏ e ∈ E.filter (fun e ↦ e.2 = j), rowSelected ω e.1 e.2) =
        ∏ e ∈ E, rowSelected ω e.1 e.2 :=
    Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [← hfib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hslice :
      (∏ e ∈ E.filter (fun e ↦ e.2 = j), rowSelected ω e.1 e.2) =
        ∏ k ∈ colSlice E j, rowSelected ω k j := by
    refine Finset.prod_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      rw [mem_colSlice]
      have heq : (e.1, j) = e := Prod.ext rfl he.2.symm
      exact heq ▸ he.1
    · intro e₁ he₁ e₂ he₂ h
      rw [Finset.mem_filter] at he₁ he₂
      exact Prod.ext h (he₁.2.trans he₂.2.symm)
    · intro k hk
      refine ⟨(k, j), Finset.mem_filter.mpr ⟨(mem_colSlice E k j).mp hk, rfl⟩, rfl⟩
    · intro e he
      rw [Finset.mem_filter] at he
      rw [he.2]
  rw [hslice]
  split_ifs with hsub
  · refine Finset.prod_eq_one fun k hk ↦ ?_
    exact rowSelected_of_mem (hsub hk)
  · obtain ⟨k, hkE, hkS⟩ := Finset.not_subset.mp hsub
    refine Finset.prod_eq_zero hkE ?_
    exact rowSelected_of_notMem hkS

private lemma sum_support_col_indicator (m s : ℕ) (K : Finset (Fin m)) :
    (∑ S : SparseColumnSupport m s, if K ⊆ S.1 then (1 : ℝ) else 0) =
      ((((Finset.univ : Finset (Fin m)).powersetCard s).filter (fun S ↦ K ⊆ S)).card : ℝ) := by
  have hcard :
      (∑ S : SparseColumnSupport m s, if K ⊆ S.1 then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun S : SparseColumnSupport m s ↦ K ⊆ S.1).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [hcard]
  congr 1
  refine Finset.card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩, hS.2⟩
  · intro S₁ _ S₂ _ h
    exact Subtype.ext h
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact ⟨⟨S, hS.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩, rfl⟩

/-- Joint column-wise majorization: across independent columns of `sparseJLTMeasure m n s`,
the expected product of row-selection indicators over any entry set `E ⊆ Fin m × Fin n` is
bounded above by `(s / m) ^ E.card`. -/
theorem integral_prod_rowSelected_le {m n s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (E : Finset (Fin m × Fin n)) :
    (∫ ω, ∏ e ∈ E, rowSelected ω e.1 e.2 ∂sparseJLTMeasure m n s) ≤
      ((s : ℝ) / (m : ℝ)) ^ E.card := by
  rw [integral_sparseJLTMeasure, card_sparseJLTOutcome]
  have hsum_eq :
      (∑ ω : SparseJLTOutcome m n s, ∏ e ∈ E, rowSelected ω e.1 e.2) =
        (2 : ℝ) ^ (m * n) *
          ∏ j : Fin n,
            ((((Finset.univ : Finset (Fin m)).powersetCard s).filter
              (fun S ↦ colSlice E j ⊆ S)).card : ℝ) := by
    rw [← Equiv.sum_comp (sparseJLTOutcomeEquiv m n s).symm, Fintype.sum_prod_type]
    have hinner :
        ∀ sup : Fin n → SparseColumnSupport m s,
          (∑ sgn : Fin m → Fin n → Bool,
              ∏ e ∈ E, rowSelected ((sparseJLTOutcomeEquiv m n s).symm (sup, sgn)) e.1 e.2) =
            (2 : ℝ) ^ (m * n) *
              ∏ j : Fin n, if colSlice E j ⊆ (sup j).1 then (1 : ℝ) else 0 := by
      intro sup
      have hconst :
          ∀ sgn : Fin m → Fin n → Bool,
            (∏ e ∈ E, rowSelected ((sparseJLTOutcomeEquiv m n s).symm (sup, sgn)) e.1 e.2) =
              ∏ j : Fin n, if colSlice E j ⊆ (sup j).1 then (1 : ℝ) else 0 := fun sgn ↦
        prod_rowSelected_eq_prod_col ((sparseJLTOutcomeEquiv m n s).symm (sup, sgn)) E
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm n m]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (j : Fin n) (S : SparseColumnSupport m s) ↦
      if colSlice E j ⊆ S.1 then (1 : ℝ) else 0)]
    simp_rw [sum_support_col_indicator]
  rw [hsum_eq]
  push_cast
  have h2ne : ((2 : ℝ) ^ (m * n)) ≠ 0 := by positivity
  have hpow_n : ((Nat.choose m s : ℝ)) ^ n = ∏ _j : Fin n, (Nat.choose m s : ℝ) := by simp
  rw [mul_comm (((Nat.choose m s : ℝ)) ^ n) ((2 : ℝ) ^ (m * n)),
    mul_div_mul_left _ _ h2ne, hpow_n,
    ← Finset.prod_div_distrib, ← sum_card_colSlice E, pow_finset_sum]
  gcongr with j _
  exact card_powersetCard_superset_div_le hs1 hsm (colSlice E j)

/-! ### Rademacher Monomial Parity and Surrogate Domination -/

private def flipJLTAt {m n s : ℕ} (e₀ : Fin m × Fin n) (ω : SparseJLTOutcome m n s) :
    SparseJLTOutcome m n s where
  support := ω.support
  sign k j := if (k, j) = e₀ then !(ω.sign k j) else ω.sign k j

private def flipJLTAtEquiv {m n s : ℕ} (e₀ : Fin m × Fin n) :
    Equiv.Perm (SparseJLTOutcome m n s) where
  toFun := flipJLTAt e₀
  invFun := flipJLTAt e₀
  left_inv ω := by
    cases ω with
    | mk sup sgn =>
      simp only [flipJLTAt, SparseJLTOutcome.mk.injEq, true_and]
      funext k j
      split_ifs <;> simp
  right_inv ω := by
    cases ω with
    | mk sup sgn =>
      simp only [flipJLTAt, SparseJLTOutcome.mk.injEq, true_and]
      funext k j
      split_ifs <;> simp

/-- If any entry `e` carries an odd exponent `d e`, the Rademacher sign symmetry forces the
expected monomial under `sparseJLTMeasure m n s` to vanish. -/
theorem integral_prod_signedRow_eq_zero_of_odd {m n s : ℕ}
    (d : Fin m × Fin n → ℕ) (hodd : ∃ e, Odd (d e)) :
    (∫ ω, ∏ e : Fin m × Fin n,
      (rowSelected ω e.1 e.2 * rademacherVal (ω.sign e.1 e.2)) ^ d e
      ∂sparseJLTMeasure m n s) = 0 := by
  obtain ⟨e₀, he₀⟩ := hodd
  rw [integral_sparseJLTMeasure]
  set f : SparseJLTOutcome m n s → ℝ := fun ω ↦
    ∏ e : Fin m × Fin n, (rowSelected ω e.1 e.2 * rademacherVal (ω.sign e.1 e.2)) ^ d e
  have hflip : ∀ ω : SparseJLTOutcome m n s, f (flipJLTAtEquiv e₀ ω) = -f ω := by
    intro ω
    have hsel_eq :
        ∀ a b,
          rowSelected (flipJLTAtEquiv e₀ ω) a b = rowSelected ω a b := fun _ _ ↦ rfl
    dsimp only [f]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    simp_rw [hsel_eq]
    have hrest :
        (∏ e ∈ Finset.univ.erase e₀,
            (rowSelected ω e.1 e.2 *
              rademacherVal ((flipJLTAtEquiv e₀ ω).sign e.1 e.2)) ^ d e) =
          ∏ e ∈ Finset.univ.erase e₀,
            (rowSelected ω e.1 e.2 * rademacherVal (ω.sign e.1 e.2)) ^ d e := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hne : (e.1, e.2) ≠ e₀ := (Finset.mem_erase.mp he).1
      simp [flipJLTAtEquiv, flipJLTAt, hne]
    have hrad_flip :
        rademacherVal ((flipJLTAtEquiv e₀ ω).sign e₀.1 e₀.2) =
          -rademacherVal (ω.sign e₀.1 e₀.2) := by
      simp only [flipJLTAtEquiv, flipJLTAt, Equiv.coe_fn_mk, Prod.mk.eta, ↓reduceIte,
        rademacherVal_not]
    rw [hrest, hrad_flip, mul_neg, he₀.neg_pow, neg_mul]
  have hsum_neg : ∑ ω : SparseJLTOutcome m n s, f ω = -∑ ω : SparseJLTOutcome m n s, f ω := by
    calc
      ∑ ω, f ω = ∑ ω, f (flipJLTAtEquiv e₀ ω) :=
        (Equiv.sum_comp (flipJLTAtEquiv e₀) f).symm
      _ = ∑ ω, -f ω := Finset.sum_congr rfl fun ω _ ↦ hflip ω
      _ = -∑ ω, f ω := Finset.sum_neg_distrib f
  have hsum_zero : ∑ ω : SparseJLTOutcome m n s, f ω = 0 := by linarith
  simp [f, hsum_zero]

private def flipSurrAt {m n : ℕ} (e₀ : Fin m × Fin n) (ω' : Fin m → RowSurrogateOutcome n) :
    Fin m → RowSurrogateOutcome n := fun k ↦
  { active := (ω' k).active
    sign := fun j ↦ if (k, j) = e₀ then !((ω' k).sign j) else (ω' k).sign j }

private def flipSurrAtEquiv {m n : ℕ} (e₀ : Fin m × Fin n) :
    Equiv.Perm (Fin m → RowSurrogateOutcome n) where
  toFun := flipSurrAt e₀
  invFun := flipSurrAt e₀
  left_inv ω' := by
    funext k
    simp only [flipSurrAt]
    congr 1
    funext j
    split_ifs <;> simp
  right_inv ω' := by
    funext k
    simp only [flipSurrAt]
    congr 1
    funext j
    split_ifs <;> simp

private lemma rowSurrogatePMF_flip {m n : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (e₀ : Fin m × Fin n) (ω' : Fin m → RowSurrogateOutcome n) (k : Fin m) :
    rowSurrogatePMF n p hp (flipSurrAt e₀ ω' k) = rowSurrogatePMF n p hp (ω' k) := by
  simp only [rowSurrogatePMF_apply, flipSurrAt]

private lemma integral_prod_surrSigned_eq_zero_of_odd {m n : ℕ} (p : ℝ≥0) (hp : p ≤ 1)
    (d : Fin m × Fin n → ℕ) (hodd : ∃ e, Odd (d e)) :
    (∫ ω', ∏ e : Fin m × Fin n,
      ((if (ω' e.1).active e.2 then (1 : ℝ) else 0) *
        rademacherVal ((ω' e.1).sign e.2)) ^ d e
      ∂iidRowSurrogateMeasure m n p hp) = 0 := by
  obtain ⟨e₀, he₀⟩ := hodd
  have : IsProbabilityMeasure (iidRowSurrogateMeasure m n p hp) := inferInstance
  rw [integral_fintype .of_finite]
  set g : (Fin m → RowSurrogateOutcome n) → ℝ := fun ω' ↦
    (iidRowSurrogateMeasure m n p hp).real {ω'} •
      ∏ e : Fin m × Fin n,
        ((if (ω' e.1).active e.2 then (1 : ℝ) else 0) *
          rademacherVal ((ω' e.1).sign e.2)) ^ d e
  have hmeas_eq :
      ∀ ω' : Fin m → RowSurrogateOutcome n,
        (iidRowSurrogateMeasure m n p hp).real {flipSurrAtEquiv e₀ ω'} =
          (iidRowSurrogateMeasure m n p hp).real {ω'} := by
    intro ω'
    rw [measureReal_def, measureReal_def, iidRowSurrogateMeasure_def,
      Measure.pi_singleton, Measure.pi_singleton]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [rowSurrogateMeasure_apply_singleton]
    exact rowSurrogatePMF_flip p hp e₀ ω' k
  have hflip : ∀ ω', g (flipSurrAtEquiv e₀ ω') = -g ω' := by
    intro ω'
    have hact_eq :
        ∀ k j,
          (if ((flipSurrAtEquiv e₀ ω') k).active j then (1 : ℝ) else 0) =
            if (ω' k).active j then (1 : ℝ) else 0 := fun _ _ ↦ rfl
    dsimp only [g]
    rw [hmeas_eq ω', smul_eq_mul, smul_eq_mul, ← mul_neg]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    simp_rw [hact_eq]
    have hrest :
        (∏ e ∈ Finset.univ.erase e₀,
            ((if (ω' e.1).active e.2 then (1 : ℝ) else 0) *
              rademacherVal (((flipSurrAtEquiv e₀ ω') e.1).sign e.2)) ^ d e) =
          ∏ e ∈ Finset.univ.erase e₀,
            ((if (ω' e.1).active e.2 then (1 : ℝ) else 0) *
              rademacherVal ((ω' e.1).sign e.2)) ^ d e := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hne : (e.1, e.2) ≠ e₀ := (Finset.mem_erase.mp he).1
      simp [flipSurrAtEquiv, flipSurrAt, hne]
    have hrad_flip :
        rademacherVal (((flipSurrAtEquiv e₀ ω') e₀.1).sign e₀.2) =
          -rademacherVal ((ω' e₀.1).sign e₀.2) := by
      simp only [flipSurrAtEquiv, flipSurrAt, Equiv.coe_fn_mk, Prod.mk.eta, ↓reduceIte,
        rademacherVal_not]
    rw [hrest, hrad_flip, mul_neg, he₀.neg_pow, neg_mul]
  have hsum_neg : ∑ ω', g ω' = -∑ ω', g ω' := by
    calc
      ∑ ω', g ω' = ∑ ω', g (flipSurrAtEquiv e₀ ω') :=
        (Equiv.sum_comp (flipSurrAtEquiv e₀) g).symm
      _ = ∑ ω', -g ω' := Finset.sum_congr rfl fun ω' _ ↦ hflip ω'
      _ = -∑ ω', g ω' := Finset.sum_neg_distrib g
  linarith

private lemma indicator_signed_pow_even {x : ℝ} (hx : x = 0 ∨ x = 1) (b : Bool) {k : ℕ}
    (hk : Even k) :
    (x * rademacherVal b) ^ k = if k = 0 then 1 else x := by
  obtain ⟨r, rfl⟩ := hk
  have hr : (rademacherVal b) ^ (r + r) = 1 := by
    rw [← two_mul, pow_mul, rademacherVal_sq, one_pow]
  rw [mul_pow, hr, mul_one]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hpos : r + r ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpos h)]
    rcases hx with rfl | rfl
    · exact zero_pow hpos
    · exact one_pow _

private noncomputable def rowSlice {m n : ℕ} (E : Finset (Fin m × Fin n)) (k : Fin m) :
    Finset (Fin n) :=
  E.preimage (fun j : Fin n ↦ (k, j)) fun _ _ _ _ h ↦ (Prod.mk.inj h).2

private lemma mem_rowSlice {m n : ℕ} (E : Finset (Fin m × Fin n)) (k : Fin m) (j : Fin n) :
    j ∈ rowSlice E k ↔ (k, j) ∈ E :=
  Finset.mem_preimage

private lemma sum_card_rowSlice {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    ∑ k : Fin m, (rowSlice E k).card = E.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.card_bij (fun j _ ↦ (k, j)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter]
    exact ⟨(mem_rowSlice E k j).mp hj, rfl⟩
  · intro _ _ _ _ h
    exact (Prod.mk.inj h).2
  · intro e he
    rw [Finset.mem_filter] at he
    have heq : (k, e.2) = e := Prod.ext he.2.symm rfl
    refine ⟨e.2, (mem_rowSlice E k e.2).mpr (heq ▸ he.1), heq⟩

private lemma integral_rowSurrogate_prod_active (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (J : Finset (Fin n)) :
    (∫ y : RowSurrogateOutcome n, ∏ j ∈ J, (if y.active j then (1 : ℝ) else 0)
      ∂rowSurrogateMeasure n p hp) = (p : ℝ) ^ J.card := by
  rw [integral_rowSurrogateMeasure]
  refine (Fintype.sum_equiv (rowSurrogateOutcomeEquiv n) _
    (fun q : (Fin n → Bool) × (Fin n → Bool) ↦
      ((∏ j : Fin n, if q.1 j then (p : ℝ) else 1 - (p : ℝ)) * (1 / 2 : ℝ) ^ n) *
        ∏ j ∈ J, (if q.1 j then (1 : ℝ) else 0))
    (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  have hinner :
      ∀ a : Fin n → Bool,
        (∑ _s : Fin n → Bool,
            ((∏ j : Fin n, if a j then (p : ℝ) else 1 - (p : ℝ)) * (1 / 2 : ℝ) ^ n) *
              ∏ j ∈ J, (if a j then (1 : ℝ) else 0)) =
          ∏ j : Fin n, if j ∈ J then (if a j then (p : ℝ) else 0)
            else (if a j then (p : ℝ) else 1 - (p : ℝ)) := by
    intro a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) = 1 := by
      rw [← mul_pow]
      norm_num
    have hJ :
        (∏ j ∈ J, (if a j then (1 : ℝ) else 0)) =
          ∏ j : Fin n, if j ∈ J then (if a j then (1 : ℝ) else 0) else 1 := by
      rw [← Finset.prod_subset (Finset.subset_univ J) (fun j _ hj ↦ by simp [hj])]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [hj]
    have hrearr :
        (2 : ℝ) ^ n *
            (((∏ j : Fin n, if a j then (p : ℝ) else 1 - (p : ℝ)) * (1 / 2 : ℝ) ^ n) *
              ∏ j ∈ J, (if a j then (1 : ℝ) else 0)) =
          (∏ j : Fin n, if a j then (p : ℝ) else 1 - (p : ℝ)) *
            ∏ j : Fin n, if j ∈ J then (if a j then (1 : ℝ) else 0) else 1 := by
      rw [hJ]
      calc
        (2 : ℝ) ^ n *
            (((∏ j : Fin n, if a j then (p : ℝ) else 1 - (p : ℝ)) * (1 / 2 : ℝ) ^ n) *
              ∏ j : Fin n, if j ∈ J then (if a j then (1 : ℝ) else 0) else 1)
            = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) *
                ((∏ j : Fin n, if a j then (p : ℝ) else 1 - (p : ℝ)) *
                  ∏ j : Fin n, if j ∈ J then (if a j then (1 : ℝ) else 0) else 1) := by ring
        _ = (∏ j : Fin n, if a j then (p : ℝ) else 1 - (p : ℝ)) *
              ∏ j : Fin n, if j ∈ J then (if a j then (1 : ℝ) else 0) else 1 := by
            rw [h2, one_mul]
    rw [hrearr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ J <;> cases a j <;> simp [hj]
  rw [Finset.sum_congr rfl fun a _ ↦ hinner a,
    ← Fintype.prod_sum (fun (j : Fin n) (b : Bool) ↦
      if j ∈ J then (if b then (p : ℝ) else 0) else (if b then (p : ℝ) else 1 - (p : ℝ)))]
  simp_rw [Fintype.sum_bool]
  have hprod_eq :
      (∏ j : Fin n,
          ((if j ∈ J then (if true = true then (p : ℝ) else 0)
            else if true = true then (p : ℝ) else 1 - (p : ℝ)) +
            if j ∈ J then (if false = true then (p : ℝ) else 0)
            else if false = true then (p : ℝ) else 1 - (p : ℝ))) =
        ∏ j : Fin n, if j ∈ J then (p : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ J <;> simp [hj]
  refine hprod_eq.trans ?_
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma integral_iidSurrogate_prod_active (m n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (E : Finset (Fin m × Fin n)) :
    (∫ ω', ∏ e ∈ E, (if (ω' e.1).active e.2 then (1 : ℝ) else 0)
      ∂iidRowSurrogateMeasure m n p hp) = (p : ℝ) ^ E.card := by
  have hprod :
      ∀ ω' : Fin m → RowSurrogateOutcome n,
        (∏ e ∈ E, (if (ω' e.1).active e.2 then (1 : ℝ) else 0)) =
          ∏ k : Fin m, ∏ j ∈ rowSlice E k, (if (ω' k).active j then (1 : ℝ) else 0) := by
    intro ω'
    have hfib :
        (∏ k : Fin m,
            ∏ e ∈ E.filter (fun e ↦ e.1 = k), (if (ω' e.1).active e.2 then (1 : ℝ) else 0)) =
          ∏ e ∈ E, (if (ω' e.1).active e.2 then (1 : ℝ) else 0) :=
      Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [← hfib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    refine Finset.prod_bij (fun e _ ↦ e.2) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      rw [mem_rowSlice]
      have heq : (k, e.2) = e := Prod.ext he.2.symm rfl
      exact heq ▸ he.1
    · intro e₁ he₁ e₂ he₂ h
      rw [Finset.mem_filter] at he₁ he₂
      exact Prod.ext (he₁.2.trans he₂.2.symm) h
    · intro j hj
      refine ⟨(k, j), Finset.mem_filter.mpr ⟨(mem_rowSlice E k j).mp hj, rfl⟩, rfl⟩
    · intro e he
      rw [Finset.mem_filter] at he
      rw [he.2]
  simp_rw [hprod]
  rw [iidRowSurrogateMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (k : Fin m) (y : RowSurrogateOutcome n) ↦
        ∏ j ∈ rowSlice E k, (if y.active j then (1 : ℝ) else 0)),
    ← sum_card_rowSlice E, pow_finset_sum]
  refine Finset.prod_congr rfl fun k _ ↦ integral_rowSurrogate_prod_active n p hp (rowSlice E k)

/-- When all exponents `d e` are even, the signed row monomial under `sparseJLTMeasure m n s`
has non-negative expectation. -/
theorem integral_prod_signedRow_nonneg {m n s : ℕ}
    (d : Fin m × Fin n → ℕ) (heven : ∀ e, Even (d e)) :
    0 ≤ ∫ ω, ∏ e : Fin m × Fin n,
      (rowSelected ω e.1 e.2 * rademacherVal (ω.sign e.1 e.2)) ^ d e
      ∂sparseJLTMeasure m n s := by
  refine integral_nonneg fun ω ↦ Finset.prod_nonneg fun e _ ↦ ?_
  have hsel : rowSelected ω e.1 e.2 = 0 ∨ rowSelected ω e.1 e.2 = 1 :=
    rowSelected_eq_zero_or_one ω e.1 e.2
  rw [indicator_signed_pow_even hsel _ (heven e)]
  split_ifs
  · exact zero_le_one
  · exact rowSelected_nonneg ω e.1 e.2

/-- When all exponents `d e` are even, the expected signed row monomial under
`sparseJLTMeasure m n s` is bounded above by its expectation under the i.i.d. row-surrogate
measure with parameter `p = s / m`. -/
theorem integral_prod_signedRow_le_surrogate {m n s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (d : Fin m × Fin n → ℕ) (heven : ∀ e, Even (d e)) :
    (∫ ω, ∏ e : Fin m × Fin n,
      (rowSelected ω e.1 e.2 * rademacherVal (ω.sign e.1 e.2)) ^ d e
      ∂sparseJLTMeasure m n s) ≤
    ∫ ω', ∏ e : Fin m × Fin n,
      ((if (ω' e.1).active e.2 then (1 : ℝ) else 0) *
        rademacherVal ((ω' e.1).sign e.2)) ^ d e
      ∂iidRowSurrogateMeasure m n ⟨(s : ℝ) / (m : ℝ), by positivity⟩
        (div_le_one_of_le₀ (Nat.cast_le.mpr hsm) (Nat.cast_nonneg m)) := by
  let p : ℝ≥0 := ⟨(s : ℝ) / (m : ℝ), by positivity⟩
  have hp : p ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hsm) (Nat.cast_nonneg m)
  set suppD : Finset (Fin m × Fin n) := Finset.univ.filter fun e ↦ d e ≠ 0
  have hlhs_eq :
      ∀ ω : SparseJLTOutcome m n s,
        (∏ e : Fin m × Fin n,
            (rowSelected ω e.1 e.2 * rademacherVal (ω.sign e.1 e.2)) ^ d e) =
          ∏ e ∈ suppD, rowSelected ω e.1 e.2 := by
    intro ω
    have hterm :
        ∀ e : Fin m × Fin n,
          (rowSelected ω e.1 e.2 * rademacherVal (ω.sign e.1 e.2)) ^ d e =
            if e ∈ suppD then rowSelected ω e.1 e.2 else 1 := by
      intro e
      have hsel : rowSelected ω e.1 e.2 = 0 ∨ rowSelected ω e.1 e.2 = 1 :=
        rowSelected_eq_zero_or_one ω e.1 e.2
      rw [indicator_signed_pow_even hsel _ (heven e)]
      by_cases hd0 : d e = 0
      · simp [suppD, hd0]
      · simp [suppD, hd0]
    simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter]
  have hrhs_eq :
      ∀ ω' : Fin m → RowSurrogateOutcome n,
        (∏ e : Fin m × Fin n,
            ((if (ω' e.1).active e.2 then (1 : ℝ) else 0) *
              rademacherVal ((ω' e.1).sign e.2)) ^ d e) =
          ∏ e ∈ suppD, (if (ω' e.1).active e.2 then (1 : ℝ) else 0) := by
    intro ω'
    have hterm :
        ∀ e : Fin m × Fin n,
          ((if (ω' e.1).active e.2 then (1 : ℝ) else 0) *
              rademacherVal ((ω' e.1).sign e.2)) ^ d e =
            if e ∈ suppD then (if (ω' e.1).active e.2 then (1 : ℝ) else 0) else 1 := by
      intro e
      have hact : (if (ω' e.1).active e.2 then (1 : ℝ) else 0) = 0 ∨
          (if (ω' e.1).active e.2 then (1 : ℝ) else 0) = 1 := by
        split_ifs <;> simp
      rw [indicator_signed_pow_even hact _ (heven e)]
      by_cases hd0 : d e = 0
      · simp [suppD, hd0]
      · simp [suppD, hd0]
    simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hlhs_eq, hrhs_eq]
  rw [integral_iidSurrogate_prod_active m n p hp suppD]
  exact integral_prod_rowSelected_le hs1 hsm suppD

/-! ### Moment Majorization (`\eqref{eq:majorize}`) -/

private def tupleMult {m n q : ℕ} (t : Fin q → Fin m × Fin n × Fin n) (e : Fin m × Fin n) : ℕ :=
  (Finset.univ.filter fun l : Fin q ↦ ((t l).1, (t l).2.1) = e).card +
    (Finset.univ.filter fun l : Fin q ↦ ((t l).1, (t l).2.2) = e).card

private def tupleCoeff {m n q : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (t : Fin q → Fin m × Fin n × Fin n) : ℝ :=
  if ∀ l : Fin q, (t l).2.1 ≠ (t l).2.2 then ∏ l : Fin q, x (t l).2.1 * x (t l).2.2 else 0

private lemma tupleCoeff_nonneg_of_even {m n q : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (t : Fin q → Fin m × Fin n × Fin n) (heven : ∀ e, Even (tupleMult t e)) :
    0 ≤ tupleCoeff x t := by
  dsimp only [tupleCoeff]
  split_ifs with hne
  · have hprod_x :
        (∏ l : Fin q, x (t l).2.1 * x (t l).2.2) =
          ∏ i : Fin n, x i ^ (∑ k : Fin m, tupleMult t (k, i)) := by
      rw [Finset.prod_mul_distrib]
      have hf1 :
          (∏ l : Fin q, x (t l).2.1) =
            ∏ i : Fin n, x i ^ (Finset.univ.filter fun l : Fin q ↦ (t l).2.1 = i).card := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun l ↦ (t l).2.1)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hconst :
            (∏ l ∈ Finset.univ.filter (fun l : Fin q ↦ (t l).2.1 = i), x (t l).2.1) =
              ∏ _l ∈ Finset.univ.filter (fun l : Fin q ↦ (t l).2.1 = i), x i :=
          Finset.prod_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
        rw [hconst, Finset.prod_const]
      have hf2 :
          (∏ l : Fin q, x (t l).2.2) =
            ∏ i : Fin n, x i ^ (Finset.univ.filter fun l : Fin q ↦ (t l).2.2 = i).card := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun l ↦ (t l).2.2)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hconst :
            (∏ l ∈ Finset.univ.filter (fun l : Fin q ↦ (t l).2.2 = i), x (t l).2.2) =
              ∏ _l ∈ Finset.univ.filter (fun l : Fin q ↦ (t l).2.2 = i), x i :=
          Finset.prod_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
        rw [hconst, Finset.prod_const]
      rw [hf1, hf2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add]
      congr 1
      have hcard1 :
          (∑ k : Fin m,
              (Finset.univ.filter fun l : Fin q ↦ ((t l).1, (t l).2.1) = (k, i)).card) =
            (Finset.univ.filter fun l : Fin q ↦ (t l).2.1 = i).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext l
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Prod.mk.injEq]
          exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨(t l).1, rfl, h⟩⟩
        · intro k₁ _ k₂ _ hk
          refine Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ hk ?_
          rw [Finset.mem_filter, Prod.mk.injEq] at hl₁ hl₂
          exact hl₁.2.1.symm.trans hl₂.2.1
      have hcard2 :
          (∑ k : Fin m,
              (Finset.univ.filter fun l : Fin q ↦ ((t l).1, (t l).2.2) = (k, i)).card) =
            (Finset.univ.filter fun l : Fin q ↦ (t l).2.2 = i).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext l
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
            Prod.mk.injEq]
          exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨(t l).1, rfl, h⟩⟩
        · intro k₁ _ k₂ _ hk
          refine Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ hk ?_
          rw [Finset.mem_filter, Prod.mk.injEq] at hl₁ hl₂
          exact hl₁.2.1.symm.trans hl₂.2.1
      simp only [tupleMult, Finset.sum_add_distrib, hcard1, hcard2]
    rw [hprod_x]
    refine Finset.prod_nonneg fun i _ ↦ ?_
    have hev_sum : Even (∑ k : Fin m, tupleMult t (k, i)) := by
      classical
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        rw [Finset.sum_insert hk]
        exact (heven (k, i)).add ih
    exact hev_sum.pow_nonneg (x i)
  · exact le_rfl

private lemma sum_rowQuad_pow_eq {m n : ℕ} (u : Fin m → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (q : ℕ) :
    (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then x i * x j * u k i * u k j else 0) ^ q =
      ∑ t : Fin q → Fin m × Fin n × Fin n,
        tupleCoeff x t * ∏ e : Fin m × Fin n, (u e.1 e.2) ^ tupleMult t e := by
  let term : Fin m × Fin n × Fin n → ℝ := fun α ↦
    if α.2.1 ≠ α.2.2 then x α.2.1 * x α.2.2 * u α.1 α.2.1 * u α.1 α.2.2 else 0
  have hsum_triple :
      (∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then x i * x j * u k i * u k j else 0) =
        ∑ α : Fin m × Fin n × Fin n, term α := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
  have hprod_q :
      (∑ α : Fin m × Fin n × Fin n, term α) ^ q =
        ∑ t : Fin q → Fin m × Fin n × Fin n, ∏ l : Fin q, term (t l) := by
    have hconst :
        (∑ α : Fin m × Fin n × Fin n, term α) ^ q =
          ∏ _l : Fin q, ∑ α : Fin m × Fin n × Fin n, term α := by
      simp
    rw [hconst, Fintype.prod_sum]
  rw [hsum_triple, hprod_q]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [tupleCoeff, term]
  split_ifs with hne
  · have hfac :
        ∀ l : Fin q,
          (if (t l).2.1 ≠ (t l).2.2 then
              x (t l).2.1 * x (t l).2.2 * u (t l).1 (t l).2.1 * u (t l).1 (t l).2.2
            else 0) =
            (x (t l).2.1 * x (t l).2.2) * (u (t l).1 (t l).2.1 * u (t l).1 (t l).2.2) := by
      intro l
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hne l))]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib]
    congr 1
    have hu1 :
        (∏ l : Fin q, u (t l).1 (t l).2.1) =
          ∏ e : Fin m × Fin n,
            (u e.1 e.2) ^ (Finset.univ.filter fun l : Fin q ↦ ((t l).1, (t l).2.1) = e).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun l : Fin q ↦ ((t l).1, (t l).2.1))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have hconst :
          (∏ l ∈ Finset.univ.filter (fun l : Fin q ↦ ((t l).1, (t l).2.1) = e),
              u (t l).1 (t l).2.1) =
            ∏ _l ∈ Finset.univ.filter (fun l : Fin q ↦ ((t l).1, (t l).2.1) = e), u e.1 e.2 :=
        Finset.prod_congr rfl fun l hl ↦ by
          have heq := (Finset.mem_filter.mp hl).2
          rw [← heq]
      rw [hconst, Finset.prod_const]
    have hu2 :
        (∏ l : Fin q, u (t l).1 (t l).2.2) =
          ∏ e : Fin m × Fin n,
            (u e.1 e.2) ^ (Finset.univ.filter fun l : Fin q ↦ ((t l).1, (t l).2.2) = e).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun l : Fin q ↦ ((t l).1, (t l).2.2))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have hconst :
          (∏ l ∈ Finset.univ.filter (fun l : Fin q ↦ ((t l).1, (t l).2.2) = e),
              u (t l).1 (t l).2.2) =
            ∏ _l ∈ Finset.univ.filter (fun l : Fin q ↦ ((t l).1, (t l).2.2) = e), u e.1 e.2 :=
        Finset.prod_congr rfl fun l hl ↦ by
          have heq := (Finset.mem_filter.mp hl).2
          rw [← heq]
      rw [hconst, Finset.prod_const]
    rw [hu1, hu2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← pow_add]
    rfl
  · push Not at hne
    obtain ⟨l, hl⟩ := hne
    rw [zero_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ l)
      (ite_eq_right_iff.mpr fun h ↦ False.elim (h hl))

private lemma jlt_sum_rowOffDiagQuad_pow_eq {m n s : ℕ} (ω : SparseJLTOutcome m n s)
    (x : EuclideanSpace ℝ (Fin n)) (q : ℕ) :
    (∑ k : Fin m, rowOffDiagQuad s ω k x) ^ q =
      (1 / (s : ℝ)) ^ q *
        ∑ t : Fin q → Fin m × Fin n × Fin n,
          tupleCoeff x t *
            ∏ e : Fin m × Fin n,
              (rowSelected ω e.1 e.2 * rademacherVal (ω.sign e.1 e.2)) ^ tupleMult t e := by
  have hsum :
      (∑ k : Fin m, rowOffDiagQuad s ω k x) =
        (1 / (s : ℝ)) *
          ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j then
              x i * x j * (rowSelected ω k i * rademacherVal (ω.sign k i)) *
                (rowSelected ω k j * rademacherVal (ω.sign k j))
            else 0 := by
    simp_rw [rowOffDiagQuad_def, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, mul_pow, sum_rowQuad_pow_eq]

private lemma surr_sum_singleRowZ_div_pow_eq {m n s : ℕ} (ω' : Fin m → RowSurrogateOutcome n)
    (x : EuclideanSpace ℝ (Fin n)) (q : ℕ) :
    ((∑ k : Fin m, singleRowZ x (ω' k)) / (s : ℝ)) ^ q =
      (1 / (s : ℝ)) ^ q *
        ∑ t : Fin q → Fin m × Fin n × Fin n,
          tupleCoeff x t *
            ∏ e : Fin m × Fin n,
              ((if (ω' e.1).active e.2 then (1 : ℝ) else 0) *
                rademacherVal ((ω' e.1).sign e.2)) ^ tupleMult t e := by
  have hsum :
      ((∑ k : Fin m, singleRowZ x (ω' k)) / (s : ℝ)) =
        (1 / (s : ℝ)) *
          ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j then
              x i * x j *
                ((if (ω' k).active i then (1 : ℝ) else 0) * rademacherVal ((ω' k).sign i)) *
                ((if (ω' k).active j then (1 : ℝ) else 0) * rademacherVal ((ω' k).sign j))
            else 0 := by
    rw [div_eq_inv_mul, one_div]
    congr 1
    simp_rw [singleRowZ_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, mul_pow, sum_rowQuad_pow_eq]

private lemma integral_fintype_sum {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Ω → ℝ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  have := Fintype.ofFinite Ω
  rw [integral_fintype .of_finite]
  have hterm : ∀ ω : Ω, μ.real {ω} • ∑ i ∈ s, f i ω = ∑ i ∈ s, μ.real {ω} • f i ω :=
    fun _ ↦ Finset.smul_sum
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_fintype .of_finite]

/-- Lower bound in equation `\eqref{eq:majorize}`: every `q`-th raw moment of the off-diagonal
quadratic form `∑ k, rowOffDiagQuad s ω k x` is non-negative. -/
theorem moment_quadraticForm_nonneg {m n s : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (q : ℕ) :
    0 ≤ ∫ ω, (∑ k : Fin m, rowOffDiagQuad s ω k x) ^ q ∂sparseJLTMeasure m n s := by
  have : IsFiniteMeasure (sparseJLTMeasure m n s) := by
    by_cases hemp : IsEmpty (SparseJLTOutcome m n s)
    · exact ⟨by
        rw [sparseJLTMeasure_def, Measure.uniformOfFinset_apply]
        simp⟩
    · have : Nonempty (SparseJLTOutcome m n s) := not_isEmpty_iff.mp hemp
      infer_instance
  simp_rw [jlt_sum_rowOffDiagQuad_pow_eq]
  rw [integral_const_mul, integral_fintype_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
  rw [integral_const_mul]
  by_cases heven : ∀ e, Even (tupleMult t e)
  · exact mul_nonneg (tupleCoeff_nonneg_of_even x t heven)
      (integral_prod_signedRow_nonneg (tupleMult t) heven)
  · push Not at heven
    obtain ⟨e, he⟩ := heven
    rw [integral_prod_signedRow_eq_zero_of_odd (tupleMult t) ⟨e, he⟩,
      mul_zero]

/-- Upper bound in equation `\eqref{eq:majorize}`: for every `1 ≤ s ≤ m`, `x`, and `q : ℕ`, the
`q`-th raw moment of `∑ k, rowOffDiagQuad s ω k x` is bounded above by the `q`-th raw moment of
the normalized i.i.d. surrogate row sum `(∑ k, singleRowZ x (ω' k)) / s`. -/
theorem moment_quadraticForm_le_surrogate {m n s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (x : EuclideanSpace ℝ (Fin n)) (q : ℕ) :
    (∫ ω, (∑ k : Fin m, rowOffDiagQuad s ω k x) ^ q ∂sparseJLTMeasure m n s) ≤
    ∫ ω', ((∑ k : Fin m, singleRowZ x (ω' k)) / (s : ℝ)) ^ q
      ∂iidRowSurrogateMeasure m n ⟨(s : ℝ) / (m : ℝ), by positivity⟩
        (div_le_one_of_le₀ (Nat.cast_le.mpr hsm) (Nat.cast_nonneg m)) := by
  let p : ℝ≥0 := ⟨(s : ℝ) / (m : ℝ), by positivity⟩
  have hp : p ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hsm) (Nat.cast_nonneg m)
  have : IsProbabilityMeasure (sparseJLTMeasure m n s) :=
    isProbabilityMeasure_sparseJLTMeasure_of_le hsm
  change (∫ ω, (∑ k : Fin m, rowOffDiagQuad s ω k x) ^ q ∂sparseJLTMeasure m n s) ≤
    ∫ ω', ((∑ k : Fin m, singleRowZ x (ω' k)) / (s : ℝ)) ^ q
      ∂iidRowSurrogateMeasure m n p hp
  simp_rw [jlt_sum_rowOffDiagQuad_pow_eq, surr_sum_singleRowZ_div_pow_eq]
  rw [integral_const_mul, integral_const_mul, integral_fintype_sum, integral_fintype_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
  rw [integral_const_mul, integral_const_mul]
  by_cases heven : ∀ e, Even (tupleMult t e)
  · exact mul_le_mul_of_nonneg_left
      (integral_prod_signedRow_le_surrogate hs1 hsm (tupleMult t) heven)
      (tupleCoeff_nonneg_of_even x t heven)
  · push Not at heven
    obtain ⟨e, he⟩ := heven
    have hodd : ∃ e, Odd (tupleMult t e) := ⟨e, he⟩
    rw [integral_prod_signedRow_eq_zero_of_odd (tupleMult t) hodd,
      integral_prod_surrSigned_eq_zero_of_odd p hp (tupleMult t) hodd]

/-! ### Exponential Moment Bound (`\eqref{eq:MGF_bound}`) -/

private lemma integral_exp_mul_eq_tsum_pow {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → ℝ) (c : ℝ) :
    (∫ ω, Real.exp (c * Z ω) ∂μ) =
      ∑' q : ℕ, (c ^ q / (q.factorial : ℝ)) * ∫ ω, Z ω ^ q ∂μ := by
  have := Fintype.ofFinite Ω
  have hexp :
      ∀ ω : Ω, Real.exp (c * Z ω) = ∑' q : ℕ, (c * Z ω) ^ q / (q.factorial : ℝ) := by
    intro ω
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [integral_fintype .of_finite]
  have hterm :
      ∀ ω : Ω,
        μ.real {ω} • Real.exp (c * Z ω) =
          ∑' q : ℕ, μ.real {ω} * ((c * Z ω) ^ q / (q.factorial : ℝ)) := by
    intro ω
    rw [hexp ω, smul_eq_mul, ← Summable.tsum_mul_left]
    exact Real.summable_pow_div_factorial (c * Z ω)
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum
    (f := fun (ω : Ω) (q : ℕ) ↦ μ.real {ω} * ((c * Z ω) ^ q / (q.factorial : ℝ)))
    (s := Finset.univ)
    (fun ω _ ↦ (Real.summable_pow_div_factorial (c * Z ω)).mul_left _)]
  refine tsum_congr fun q ↦ ?_
  rw [integral_fintype .of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, mul_pow]
  ring

private lemma summable_exp_mul_moment {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → ℝ) (c : ℝ) :
    Summable fun q : ℕ ↦ (c ^ q / (q.factorial : ℝ)) * ∫ ω, Z ω ^ q ∂μ := by
  have := Fintype.ofFinite Ω
  have hsum :
      Summable fun q : ℕ ↦ ∑ ω : Ω, μ.real {ω} * ((c * Z ω) ^ q / (q.factorial : ℝ)) :=
    summable_sum fun ω _ ↦ (Real.summable_pow_div_factorial (c * Z ω)).mul_left _
  refine hsum.congr fun q ↦ ?_
  rw [integral_fintype .of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, mul_pow]
  ring

/-- Exponential moment bound (`\eqref{eq:MGF_bound}`): for all `1 ≤ s ≤ m`, `x`, and `t : ℝ`,
the moment generating function of `∑ k, rowOffDiagQuad s ω k x` at `t` is bounded above by the
`m`-th power of the single-row surrogate MGF at `|t| / s`. -/
theorem mgf_quadraticForm_le_surrogate_pow {m n s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ProbabilityTheory.mgf (fun ω ↦ ∑ k : Fin m, rowOffDiagQuad s ω k x)
        (sparseJLTMeasure m n s) t ≤
      (ProbabilityTheory.mgf (singleRowZ x)
        (rowSurrogateMeasure n ⟨(s : ℝ) / (m : ℝ), by positivity⟩
          (div_le_one_of_le₀ (Nat.cast_le.mpr hsm) (Nat.cast_nonneg m)))
        (|t| / (s : ℝ))) ^ m := by
  let p : ℝ≥0 := ⟨(s : ℝ) / (m : ℝ), by positivity⟩
  have hp : p ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hsm) (Nat.cast_nonneg m)
  have : IsProbabilityMeasure (sparseJLTMeasure m n s) :=
    isProbabilityMeasure_sparseJLTMeasure_of_le hsm
  have : IsProbabilityMeasure (iidRowSurrogateMeasure m n p hp) := inferInstance
  rw [← mgf_sum_singleRowZ_div m n s p hp x |t|,
    ProbabilityTheory.mgf, ProbabilityTheory.mgf,
    integral_exp_mul_eq_tsum_pow, integral_exp_mul_eq_tsum_pow]
  refine Summable.tsum_le_tsum (fun q ↦ ?_)
    (summable_exp_mul_moment _ _ _) (summable_exp_mul_moment _ _ _)
  have hpow_le : t ^ q / (q.factorial : ℝ) ≤ |t| ^ q / (q.factorial : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q.factorial)
    calc
      t ^ q ≤ |t ^ q| := le_abs_self _
      _ = |t| ^ q := abs_pow t q
  calc
    (t ^ q / (q.factorial : ℝ)) *
        ∫ ω, (∑ k : Fin m, rowOffDiagQuad s ω k x) ^ q ∂sparseJLTMeasure m n s
      ≤ (|t| ^ q / (q.factorial : ℝ)) *
          ∫ ω, (∑ k : Fin m, rowOffDiagQuad s ω k x) ^ q ∂sparseJLTMeasure m n s :=
        mul_le_mul_of_nonneg_right hpow_le (moment_quadraticForm_nonneg x q)
    _ ≤ (|t| ^ q / (q.factorial : ℝ)) *
          ∫ ω', ((∑ k : Fin m, singleRowZ x (ω' k)) / (s : ℝ)) ^ q
            ∂iidRowSurrogateMeasure m n p hp :=
        mul_le_mul_of_nonneg_left (moment_quadraticForm_le_surrogate hs1 hsm x q) (by positivity)

end Papers.arxiv_2407_14518

end
