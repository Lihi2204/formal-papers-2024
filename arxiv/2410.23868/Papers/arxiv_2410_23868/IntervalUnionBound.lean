module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Papers.arxiv_2410_23868.LipschitzBound
public import Papers.arxiv_2410_23868.CircleApprox
public import Papers.arxiv_2410_23868.CircleIntervalComplement

/-!
# Excess Functional, Complementation Symmetry, and Special Interval-Union Bounds

This module introduces the excess functional $\eta(A) = \Phi(A) - (\xi + W(\xi) - 1)L$ on the
additive circle $\mathbb{R} / L\mathbb{Z}$ (`AddCircle L`) and proves the three intermediate
bounds preceding the variational compactness argument:

1. **Complementation invariance (`smallDiffExcess_eq_of_partition`)**: if $1 \le L$ and
   $S = A \sqcup B$ is a measurable partition of $\mathrm{AddCircle}\ L$, then $\eta(A) = \eta(B)$.
2. **Large-perimeter interval-union bound (`smallDiffExcess_nonneg_of_disjoint_union_of_large`)**:
   if $n \ge 1$, $L \ge 12n$, and $A \subseteq \mathrm{AddCircle}\ L$ is a disjoint union of $n$
   circle intervals, then $\eta(A) \ge 0$.
3. **Critical-density interval-union bound (`smallDiffExcess_nonneg_of_frontier_eq`)**: if
   $1 \le L$, $A = \bigsqcup_{i < n} I_i$ is a union of circle intervals with pairwise disjoint
   closures and density $\xi \in (0, \frac{1}{2}]$, $g_A(x) = 1 + \frac{2\xi - 1}{W(\xi)}$ on
   $\mathrm{frontier}\,A$, and $g_A(x) \ge \frac{\xi}{W(\xi)}$ on $A$, then $\eta(A) \ge 0$.

## Main declarations

* `smallDiffExcess`, `smallDiffExcess_def`, `smallDiffExcess_eq_of_volume_eq`,
  `smallDiffExcess_nonneg_iff`, `smallDiffExcess_empty`, `smallDiffExcess_vadd`,
  `smallDiffExcess_congr_ae`: the excess functional $\eta(A)$ and its basic invariance properties.
* `smallDiffExcess_eq_of_partition`: complementation invariance $\eta(A) = \eta(B)$ for a
  measurable partition $S = A \sqcup B$.
* `smallDiffExcess_nonneg_of_disjoint_union_of_large`: nonnegativity $\eta(A) \ge 0$ for a disjoint
  union of $n \ge 1$ circle intervals when $L \ge 12n$.
* `smallDiffExcess_nonneg_of_frontier_eq`: nonnegativity $\eta(A) \ge 0$ under the first-order
  boundary and interior density conditions of Lemma 3.1.

## Source correspondence

Formalizes Section 2 (Lemmas 2.2 and 2.4) and Section 3 (Lemma 3.1) of
`main.tex` (`arXiv:2410.23868`):

* Section 2 definition of $\eta(A)$ (`main.tex`, lines 460–464): `smallDiffExcess`.
* `\label{lemma:1}` (Lemma 2.2, `main.tex`, lines 467–500): `smallDiffExcess_eq_of_partition`.
* `\label{lemma:2}` (Lemma 2.4, `main.tex`, lines 562–633):
  `smallDiffExcess_nonneg_of_disjoint_union_of_large`.
* `\label{lemma:4}` (Lemma 3.1, `main.tex`, lines 938–1001):
  `smallDiffExcess_nonneg_of_frontier_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle Function
open scoped ENNReal NNReal Pointwise

/-! ### Excess functional $\eta(A)$ -/

section ExcessBasic

variable {L : ℝ} [Fact (0 < L)]

private lemma volume_real_univ_circle : volume.real (Set.univ : Set (AddCircle L)) = L := by
  have hpos : 0 < L := Fact.out
  rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal hpos.le]

private lemma exists_coe_eq_of_mem_Ioc (c' : ℝ) (x : AddCircle L) :
    ∃ t ∈ Set.Ioc c' (c' + L), (t : AddCircle L) = x := by
  have hLpos : 0 < L := Fact.out
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  let k : ℤ := ⌊(y - c') / L⌋
  have hk_le : (k : ℝ) * L ≤ y - c' := (le_div_iff₀ hLpos).mp (Int.floor_le _)
  have hk_lt : y - c' < ((k + 1 : ℤ) : ℝ) * L := by
    have h := Int.lt_floor_add_one ((y - c') / L)
    push_cast at h ⊢
    exact (div_lt_iff₀ hLpos).mp h
  have hcoe_shift : ∀ (t : ℝ) (n : ℤ),
      ((t + (n : ℝ) * L : ℝ) : AddCircle L) = (t : AddCircle L) := by
    intro t n
    have hzero : (((t + (n : ℝ) * L) - t : ℝ) : AddCircle L) = 0 :=
      (AddCircle.coe_eq_zero_iff L).mpr ⟨n, by simp [zsmul_eq_mul]⟩
    rw [AddCircle.coe_sub L, sub_eq_zero] at hzero
    exact hzero
  rcases eq_or_lt_of_le hk_le with h_eq | h_lt
  · refine ⟨c' + L, ⟨by linarith, le_rfl⟩, ?_⟩
    have hy : y = c' + L + ((k - 1 : ℤ) : ℝ) * L := by push_cast; linarith
    rw [hy]
    exact (hcoe_shift (c' + L) (k - 1)).symm
  · refine ⟨y - (k : ℝ) * L, ⟨by linarith, by push_cast at hk_lt; linarith⟩, ?_⟩
    have h := hcoe_shift y (-k)
    push_cast at h
    simpa only [sub_eq_add_neg, neg_mul] using h

private lemma measureReal_iUnion_fin :
    ∀ {n : ℕ} {I : Fin n → Set (AddCircle L)},
      (∀ i, MeasurableSet (I i)) → Pairwise (Disjoint on I) →
      volume.real (⋃ i, I i) = ∑ i, volume.real (I i)
  | 0, _, _, _ => by simp
  | n + 1, I, hI, hdisj => by
      have hsplit : (⋃ i : Fin (n + 1), I i) = I 0 ∪ ⋃ i : Fin n, I i.succ := by
        ext x; simp [Fin.exists_fin_succ]
      have hdisj0 : Disjoint (I 0) (⋃ i : Fin n, I i.succ) :=
        Set.disjoint_iUnion_right.mpr fun i ↦ hdisj (Fin.succ_ne_zero i).symm
      rw [hsplit, measureReal_union hdisj0 (MeasurableSet.iUnion fun i ↦ hI _)
        (measure_ne_top _ _) (measure_ne_top _ _), Fin.sum_univ_succ,
        measureReal_iUnion_fin (fun i ↦ hI _)
          (hdisj.comp_of_injective (Fin.succ_injective (n := n)))]

private lemma setIntegral_iUnion_fin :
    ∀ {n : ℕ} {I : Fin n → Set (AddCircle L)} {f : AddCircle L → ℝ},
      (∀ i, MeasurableSet (I i)) → Pairwise (Disjoint on I) →
      (∀ i, IntegrableOn f (I i) volume) →
      ∫ x in ⋃ i, I i, f x = ∑ i, ∫ x in I i, f x
  | 0, _, _, _, _, _ => by simp
  | n + 1, I, f, hI, hdisj, hf => by
      have hsplit : (⋃ i : Fin (n + 1), I i) = I 0 ∪ ⋃ i : Fin n, I i.succ := by
        ext x; simp [Fin.exists_fin_succ]
      have hdisj0 : Disjoint (I 0) (⋃ i : Fin n, I i.succ) :=
        Set.disjoint_iUnion_right.mpr fun i ↦ hdisj (Fin.succ_ne_zero i).symm
      have hint_tail : IntegrableOn f (⋃ i : Fin n, I i.succ) volume := by
        have hbu : (⋃ i : Fin n, I i.succ) = ⋃ i ∈ (Finset.univ : Finset (Fin n)), I i.succ := by
          simp
        rw [hbu]
        exact integrableOn_finset_iUnion.mpr fun i _ ↦ hf _
      rw [hsplit, setIntegral_union hdisj0 (MeasurableSet.iUnion fun i ↦ hI _) (hf 0) hint_tail,
        Fin.sum_univ_succ, setIntegral_iUnion_fin (fun i ↦ hI _)
          (hdisj.comp_of_injective (Fin.succ_injective (n := n))) (fun i ↦ hf _)]

end ExcessBasic

/-- The excess functional $\eta(A) = \Phi(A) - (\xi + W(\xi) - 1)L$ on $\mathrm{AddCircle}\ L$,
where $\xi = \lambda(A) / L$. -/
noncomputable def smallDiffExcess (L : ℝ) [Fact (0 < L)] (A : Set (AddCircle L)) : ℝ :=
  let ξ := volume.real A / L
  smallDiffMeasure A - (ξ + smallDiffWeight ξ - 1) * L

/-- Definitional expansion of `smallDiffExcess`. -/
theorem smallDiffExcess_def (L : ℝ) [Fact (0 < L)] (A : Set (AddCircle L)) :
    smallDiffExcess L A =
      let ξ := volume.real A / L
      smallDiffMeasure A - (ξ + smallDiffWeight ξ - 1) * L :=
  rfl

section ExcessBasic

variable {L : ℝ} [Fact (0 < L)]

/-- Evaluation of `smallDiffExcess L A` when $\lambda(A) = \xi L$ and $L > 0$. -/
theorem smallDiffExcess_eq_of_volume_eq {A : Set (AddCircle L)} {ξ : ℝ}
    (hvol : volume.real A = ξ * L) :
    smallDiffExcess L A = smallDiffMeasure A - (ξ + smallDiffWeight ξ - 1) * L := by
  have hL : (0 : ℝ) < L := Fact.out
  have hξ : volume.real A / L = ξ := by rw [hvol, mul_div_cancel_right₀ _ hL.ne']
  simp only [smallDiffExcess, hξ]

/-- Equivalence between `0 ≤ smallDiffExcess L A` and the lower bound on `smallDiffMeasure A`
when $\lambda(A) = \xi L$ and $L > 0$. -/
theorem smallDiffExcess_nonneg_iff {A : Set (AddCircle L)} {ξ : ℝ}
    (hvol : volume.real A = ξ * L) :
    0 ≤ smallDiffExcess L A ↔ (ξ + smallDiffWeight ξ - 1) * L ≤ smallDiffMeasure A := by
  rw [smallDiffExcess_eq_of_volume_eq hvol, sub_nonneg]

@[simp, grind =]
theorem smallDiffExcess_empty : smallDiffExcess L (∅ : Set (AddCircle L)) = 0 := by
  simp [smallDiffExcess]

/-- Translation invariance of `smallDiffExcess` on $\mathrm{AddCircle}\ L$. -/
@[simp, grind =]
theorem smallDiffExcess_vadd (c : AddCircle L) (A : Set (AddCircle L)) :
    smallDiffExcess L (c +ᵥ A) = smallDiffExcess L A := by
  have hvol : volume.real (c +ᵥ A) = volume.real A := by
    rw [measureReal_def, measure_vadd, ← measureReal_def]
  simp only [smallDiffExcess, smallDiffMeasure_vadd, hvol]

/-- Almost-everywhere congruence invariance of `smallDiffExcess`. -/
theorem smallDiffExcess_congr_ae {A B : Set (AddCircle L)} (h : A =ᵐ[volume] B) :
    smallDiffExcess L A = smallDiffExcess L B := by
  simp only [smallDiffExcess, smallDiffMeasure_congr_ae h, measureReal_congr h]

/-- For every subset $A \subseteq \mathrm{AddCircle}\ L$, the normalized measure
$\xi = \lambda(A) / L$ lies in $[0, 1]$. -/
theorem volume_real_div_mem_Icc {A : Set (AddCircle L)} :
    volume.real A / L ∈ Set.Icc (0 : ℝ) 1 := by
  have hL : 0 < L := Fact.out
  refine ⟨div_nonneg measureReal_nonneg hL.le, (div_le_one hL).mpr ?_⟩
  exact (measureReal_mono (subset_univ A)).trans_eq volume_real_univ_circle

/-! ### Complementation invariance (Lemma 2.2) -/

/-- If $1 \le L$ and $S = A \sqcup B$ is a partition of $\mathrm{AddCircle}\ L$ into two
measurable sets, then $\eta(A) = \eta(B)$. -/
theorem smallDiffExcess_eq_of_partition (hL : 1 ≤ L)
    {A B : Set (AddCircle L)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ) :
    smallDiffExcess L A = smallDiffExcess L B := by
  have hLpos : 0 < L := Fact.out
  let ξ := volume.real A / L
  have hvolA : volume.real A = ξ * L := (div_mul_cancel₀ _ hLpos.ne').symm
  have hB_compl : B = Aᶜ := by
    ext x
    constructor
    · intro hxB hxA
      exact Set.disjoint_left.mp hdisj hxA hxB
    · intro hxA
      have hxU : x ∈ A ∪ B := hcov.symm ▸ mem_univ x
      exact hxU.resolve_left hxA
  have hvol_sum : volume.real A + volume.real B = L := by
    rw [← measureReal_union hdisj hB (measure_ne_top _ _) (measure_ne_top _ _), hcov,
      volume_real_univ_circle]
  have hvolB : volume.real B = (1 - ξ) * L := by linarith
  have h_int_S : ∫ x : AddCircle L, forwardUnitDensity A x = ξ * L := by
    rw [integral_forwardUnitDensity hL hA, hvolA]
  have h_int_split : (∫ x in A, forwardUnitDensity A x) +
      ∫ x in B, forwardUnitDensity A x = ξ * L := by
    have hint : Integrable (forwardUnitDensity A) volume := by
      refine Integrable.of_bound ?_ L (Filter.Eventually.of_forall fun x ↦ ?_)
      · exact (continuous_forwardUnitDensity hL hA).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (forwardUnitDensity_nonneg A x)]
        exact (measureReal_mono (subset_univ _)).trans_eq volume_real_univ_circle
    rw [hB_compl, integral_add_compl hA hint, h_int_S]
  have h_int_B : (∫ x in B, forwardUnitDensity A x) +
      ∫ x in B, forwardUnitDensity B x = (1 - ξ) * L := by
    have hintA : IntegrableOn (forwardUnitDensity A) B volume :=
      (continuous_forwardUnitDensity hL hA).continuousOn.integrableOn_compact isCompact_univ
        |>.mono_set (subset_univ B)
    have hintB : IntegrableOn (forwardUnitDensity B) B volume :=
      (continuous_forwardUnitDensity hL hB).continuousOn.integrableOn_compact isCompact_univ
        |>.mono_set (subset_univ B)
    rw [← integral_add hintA hintB]
    have hfun : EqOn (fun x ↦ forwardUnitDensity A x + forwardUnitDensity B x)
        (fun _ ↦ (1 : ℝ)) B :=
      fun x _ ↦ forwardUnitDensity_add_eq_one_of_partition hL hA hB hdisj hcov x
    rw [setIntegral_congr_fun hB hfun, setIntegral_const, smul_eq_mul, mul_one, hvolB]
  have hΦ_diff : smallDiffMeasure A - smallDiffMeasure B = (2 * ξ - 1) * L := by
    rw [smallDiffMeasure_eq_setIntegral_forwardUnitDensity hA,
      smallDiffMeasure_eq_setIntegral_forwardUnitDensity hB]
    linarith
  rw [smallDiffExcess_eq_of_volume_eq hvolA, smallDiffExcess_eq_of_volume_eq hvolB,
    smallDiffWeight_one_sub]
  linarith

/-! ### Large-perimeter interval-union bound (Lemma 2.4) -/

/-- Special case of Lemma 2.4 when $\lambda(A) \le L / 2$. -/
private lemma smallDiffExcess_nonneg_of_disjoint_union_of_large_half
    {n : ℕ} (hn : 1 ≤ n) (hL : (12 * n : ℝ) ≤ L)
    {I : Fin n → Set (AddCircle L)} (hI : ∀ i, IsCircleInterval (I i))
    (hdisj : Pairwise (Disjoint on I))
    (hhalf : volume.real (⋃ i, I i) ≤ L / 2) :
    0 ≤ smallDiffExcess L (⋃ i, I i) := by
  have hLpos : 0 < L := Fact.out
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hL1 : 1 ≤ L := by linarith
  let A := ⋃ i, I i
  have hI_meas : ∀ i, MeasurableSet (I i) := fun i ↦ (hI i).measurableSet
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion hI_meas
  let ξ := volume.real A / L
  have hvolA : volume.real A = ξ * L := (div_mul_cancel₀ _ hLpos.ne').symm
  have hξ_nn : 0 ≤ ξ := div_nonneg measureReal_nonneg hLpos.le
  have hξ_half : ξ ≤ 1 / 2 := by
    rw [div_le_iff₀ hLpos]
    linarith
  let α : Fin n → ℝ := fun i ↦ volume.real (I i)
  have hsum_α : ∑ i, α i = ξ * L := by
    rw [← hvolA, measureReal_iUnion_fin hI_meas hdisj]
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 * ξ ≤ α i
  let Q : Finset (Fin n) := Finset.univ.filter fun i ↦ α i < 2 * ξ
  have hsum_PQ : (∑ i ∈ P, α i) + ∑ i ∈ Q, α i = ξ * L := by
    have hQ_eq : Q = Finset.univ.filter fun i ↦ ¬ (2 * ξ ≤ α i) := by
      ext i; simp [Q]
    dsimp only [P]
    rw [hQ_eq, Finset.sum_filter_add_sum_filter_not, hsum_α]
  have hsum_Q : ∑ i ∈ Q, α i ≤ 1 / 6 * (ξ * L) := by
    calc
      ∑ i ∈ Q, α i ≤ ∑ _i ∈ Q, (2 * ξ) :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
      _ = (Q.card : ℝ) * (2 * ξ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * ξ) := by
          gcongr
          exact_mod_cast (Finset.card_le_univ Q).trans_eq (Fintype.card_fin n)
      _ ≤ 1 / 6 * (ξ * L) := by nlinarith
  have hsum_P : 5 / 6 * (ξ * L) ≤ ∑ i ∈ P, α i := by linarith
  have hterm : ∀ i ∈ P, 2 * ξ * α i ≤ ∫ x in I i, symmUnitDensity A x := by
    intro i hi
    have hiP : 2 * ξ ≤ α i := (Finset.mem_filter.mp hi).2
    have hconst : 2 * ξ * α i = ∫ _x in I i, (2 * ξ) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    have hcont_g : Continuous (symmUnitDensity A) := continuous_symmUnitDensity hL1 hA_meas
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      (hcont_g.continuousOn.integrableOn_compact isCompact_univ |>.mono_set (subset_univ _))
      (hI_meas i) fun x hx ↦ ?_
    have h2ξ_le1 : 2 * ξ ≤ 1 := by linarith
    have hmin : 2 * ξ ≤ min (α i) 1 := le_min hiP h2ξ_le1
    exact hmin.trans ((le_symmUnitDensity_of_isCircleInterval hL1 (hI i) hx).trans
      (symmUnitDensity_mono (subset_iUnion I i) x))
  have h2Φ : 5 / 3 * (ξ ^ 2 * L) ≤ 2 * smallDiffMeasure A := by
    rw [← setIntegral_symmUnitDensity_eq_two_mul_smallDiffMeasure hA_meas]
    have hint_A : IntegrableOn (symmUnitDensity A) A volume :=
      (continuous_symmUnitDensity hL1 hA_meas).continuousOn.integrableOn_compact isCompact_univ
        |>.mono_set (subset_univ _)
    have h_iUnion :
        ∫ x in A, symmUnitDensity A x = ∑ i : Fin n, ∫ x in I i, symmUnitDensity A x :=
      setIntegral_iUnion_fin hI_meas hdisj fun i ↦ hint_A.mono_set (subset_iUnion I i)
    rw [h_iUnion]
    calc
      5 / 3 * (ξ ^ 2 * L) = 2 * ξ * (5 / 6 * (ξ * L)) := by ring
      _ ≤ 2 * ξ * ∑ i ∈ P, α i := by gcongr
      _ = ∑ i ∈ P, 2 * ξ * α i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ P, ∫ x in I i, symmUnitDensity A x := Finset.sum_le_sum hterm
      _ ≤ ∑ i : Fin n, ∫ x in I i, symmUnitDensity A x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun i _ _ ↦
            setIntegral_nonneg (hI_meas i) fun x _ ↦ symmUnitDensity_nonneg A x
  have halg : smallDiffWeight ξ + ξ - 1 ≤ 5 / 6 * ξ ^ 2 :=
    smallDiffWeight_add_sub_one_le_five_sixths_sq ⟨hξ_nn, hξ_half⟩
  rw [smallDiffExcess_nonneg_iff hvolA]
  nlinarith

/-- If $n \ge 1$, $L \ge 12n$, and $A \subseteq \mathrm{AddCircle}\ L$ is a disjoint union of
$n$ circle intervals, then $\eta(A) \ge 0$. -/
theorem smallDiffExcess_nonneg_of_disjoint_union_of_large
    {n : ℕ} (hn : 1 ≤ n) (hL : (12 * n : ℝ) ≤ L)
    {I : Fin n → Set (AddCircle L)} (hI : ∀ i, IsCircleInterval (I i))
    (hdisj : Pairwise (Disjoint on I)) :
    0 ≤ smallDiffExcess L (⋃ i, I i) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hL1 : 1 ≤ L := by linarith
  let A := ⋃ i, I i
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion fun i ↦ (hI i).measurableSet
  rcases le_or_gt (volume.real A) (L / 2) with hhalf | hgt
  · exact smallDiffExcess_nonneg_of_disjoint_union_of_large_half hn hL hI hdisj hhalf
  · obtain ⟨m, K, hm1, hmn, hK, hK_disj, hcompl⟩ :=
      compl_isDisjointCircleIntervalUnion n hn I hI hdisj
    have hL_m : (12 * m : ℝ) ≤ L := by
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hAc_meas : MeasurableSet Aᶜ := hA_meas.compl
    have hvol_sum : volume.real A + volume.real Aᶜ = L := by
      rw [← measureReal_union disjoint_compl_right hAc_meas
        (measure_ne_top _ _) (measure_ne_top _ _), union_compl_self, volume_real_univ_circle]
    have hhalf_c : volume.real (⋃ j, K j) ≤ L / 2 := by
      rw [← hcompl]
      linarith
    have hex_eq : smallDiffExcess L A = smallDiffExcess L (⋃ j, K j) := by
      rw [← hcompl]
      exact smallDiffExcess_eq_of_partition hL1 hA_meas hAc_meas disjoint_compl_right
        (union_compl_self A)
    rw [hex_eq]
    exact smallDiffExcess_nonneg_of_disjoint_union_of_large_half hm1 hL_m hK hK_disj hhalf_c

/-! ### Critical-density interval-union bound (Lemma 3.1) -/

/-- If $1 \le L$, $A = \bigsqcup_{i < n} I_i$ is a union of circle intervals with pairwise
disjoint closures and measure $\lambda(A) = \xi L$ for $\xi \in (0, 1/2]$,
$g_A(x) = 1 + \frac{2\xi - 1}{W(\xi)}$ on $\mathrm{frontier}\,A$, and
$g_A(x) \ge \frac{\xi}{W(\xi)}$ for all $x \in A$, then $\eta(A) \ge 0$. -/
theorem smallDiffExcess_nonneg_of_frontier_eq (hL : 1 ≤ L)
    {n : ℕ} {I : Fin n → Set (AddCircle L)} (hI : ∀ i, IsCircleInterval (I i))
    (hdisj : Pairwise (Disjoint on I))
    (hsep : Pairwise (Disjoint on fun i ↦ closure (I i)))
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hvol : volume.real (⋃ i, I i) = ξ * L)
    (hbdry : ∀ x ∈ frontier (⋃ i, I i),
      symmUnitDensity (⋃ i, I i) x = 1 + (2 * ξ - 1) / smallDiffWeight ξ)
    (hint : ∀ x ∈ ⋃ i, I i, ξ / smallDiffWeight ξ ≤ symmUnitDensity (⋃ i, I i) x) :
    0 ≤ smallDiffExcess L (⋃ i, I i) := by
  have hLpos : 0 < L := Fact.out
  let A := ⋃ i, I i
  let W := smallDiffWeight ξ
  have hI_meas : ∀ i, MeasurableSet (I i) := fun i ↦ (hI i).measurableSet
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion hI_meas
  have hξ_pos : 0 < ξ := hξ.1
  have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
  have hW_pos : 0 < W := smallDiffWeight_pos ξ
  have hcont_g : Continuous (symmUnitDensity A) := continuous_symmUnitDensity hL hA_meas
  have hint_A : IntegrableOn (symmUnitDensity A) A volume :=
    hcont_g.continuousOn.integrableOn_compact isCompact_univ |>.mono_set (subset_univ _)
  have h_each : ∀ i : Fin n,
      2 * volume.real (I i) * (W + ξ - 1) / ξ ≤ ∫ x in I i, symmUnitDensity A x := by
    intro i
    let α := volume.real (I i)
    have hα_nn : 0 ≤ α := measureReal_nonneg
    rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
    · have hvol0 : volume (I i) = 0 := by
        dsimp only [α] at hα0
        rw [measureReal_def] at hα0
        exact ((ENNReal.toReal_eq_zero_iff _).mp hα0.symm).resolve_right
          (measure_ne_top (volume : Measure (AddCircle L)) (I i))
      simp [α, ← hα0, Measure.restrict_eq_zero.mpr hvol0]
    · rcases le_or_gt 1 α with hα1 | hα_lt1
      · have hconst : α = ∫ _x in I i, (1 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        have hint_le : α ≤ ∫ x in I i, symmUnitDensity A x := by
          rw [hconst]
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            (hint_A.mono_set (subset_iUnion I i)) (hI_meas i) fun x hx ↦ ?_
          have hmin : (1 : ℝ) ≤ min α 1 := le_min hα1 le_rfl
          exact hmin.trans ((le_symmUnitDensity_of_isCircleInterval hL (hI i) hx).trans
            (symmUnitDensity_mono (subset_iUnion I i) x))
        have hf21 : 2 * W ≤ 2 - ξ := two_mul_smallDiffWeight_le_two_sub ⟨hξ_pos.le, hξ.2⟩
        have hcoeff : 2 * α * (W + ξ - 1) / ξ ≤ α := by
          rw [div_le_iff₀ hξ_pos]
          nlinarith
        exact hcoeff.trans hint_le
      · obtain ⟨J, hJ, hJI⟩ := hI i
        have hJ_ne : J.Nonempty := by
          by_contra hempty
          rw [not_nonempty_iff_eq_empty] at hempty
          subst hempty
          simp [α, ← hJI] at hα_pos
        have hα_lt_L : α < L := lt_of_lt_of_le hα_lt1 hL
        have hJ_bddBelow : BddBelow J := by
          by_contra hnb
          rw [not_bddBelow_iff] at hnb
          obtain ⟨y₀, hy₀⟩ := hJ_ne
          obtain ⟨y₁, hy₁, hy₁_lt⟩ := hnb (y₀ - L)
          have hsub : Set.Icc (y₀ - L) y₀ ⊆ J := hJ.out hy₁ hy₀ |>.trans'
            (Set.Icc_subset_Icc_left hy₁_lt.le)
          have huniv_eq : I i = Set.univ := by
            rw [← hJI, eq_univ_iff_forall]
            intro x
            obtain ⟨t, ht, rfl⟩ := exists_coe_eq_of_mem_Ioc (y₀ - L) x
            have ht' : t ∈ Set.Icc (y₀ - L) y₀ := by
              rw [sub_add_cancel] at ht
              exact Ioc_subset_Icc_self ht
            exact ⟨t, hsub ht', rfl⟩
          have hvol_L : α = L := by simp [α, huniv_eq, volume_real_univ_circle]
          linarith
        have hJ_bddAbove : BddAbove J := by
          by_contra hnb
          rw [not_bddAbove_iff] at hnb
          obtain ⟨y₀, hy₀⟩ := hJ_ne
          obtain ⟨y₁, hy₁, hy₁_gt⟩ := hnb (y₀ + L)
          have hsub : Set.Icc y₀ (y₀ + L) ⊆ J := hJ.out hy₀ hy₁ |>.trans'
            (Set.Icc_subset_Icc_right hy₁_gt.le)
          have huniv_eq : I i = Set.univ := by
            rw [← hJI, eq_univ_iff_forall]
            intro x
            obtain ⟨t, ht, rfl⟩ := exists_coe_eq_of_mem_Ioc y₀ x
            exact ⟨t, hsub (Ioc_subset_Icc_self ht), rfl⟩
          have hvol_L : α = L := by simp [α, huniv_eq, volume_real_univ_circle]
          linarith
        let a := sInf J
        let b := sSup J
        have hab : a ≤ b := by
          obtain ⟨y₀, hy₀⟩ := hJ_ne
          exact (csInf_le hJ_bddBelow hy₀).trans (le_csSup hJ_bddAbove hy₀)
        have hJ_Icc : J ⊆ Set.Icc a b :=
          fun t ht ↦ ⟨csInf_le hJ_bddBelow ht, le_csSup hJ_bddAbove ht⟩
        have hIoo_J : Set.Ioo a b ⊆ J := by
          rintro t ⟨hat, htb⟩
          obtain ⟨u, huJ, hut⟩ := exists_lt_of_csInf_lt hJ_ne hat
          obtain ⟨v, hvJ, htv⟩ := exists_lt_of_lt_csSup hJ_ne htb
          exact hJ.out huJ hvJ ⟨hut.le, htv.le⟩
        have hba_le_L : b - a ≤ L := by
          by_contra hgt
          push Not at hgt
          have hsub : Set.Ioc a (a + L) ⊆ J := by
            intro t ht
            exact hIoo_J ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
          have huniv_eq : I i = Set.univ := by
            rw [← hJI, eq_univ_iff_forall]
            intro x
            obtain ⟨t, ht, rfl⟩ := exists_coe_eq_of_mem_Ioc a x
            exact ⟨t, hsub ht, rfl⟩
          have hvol_L : α = L := by simp [α, huniv_eq, volume_real_univ_circle]
          linarith
        have hI_ae_Ioc : I i =ᵐ[volume] (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) := by
          have hsub1 : ((↑) : ℝ → AddCircle L) '' Set.Ioo a b ⊆ I i := by
            rw [← hJI]; exact image_mono hIoo_J
          have hsub2 : I i ⊆ ((↑) : ℝ → AddCircle L) '' Set.Icc a b := by
            rw [← hJI]; exact image_mono hJ_Icc
          have hdiff1 : (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) \ I i ⊆ {(b : AddCircle L)} := by
            rintro _ ⟨⟨t, ⟨hat, htb⟩, rfl⟩, hnot⟩
            rcases eq_or_lt_of_le htb with rfl | hlt
            · exact mem_singleton _
            · exact (hnot (hsub1 ⟨t, ⟨hat, hlt⟩, rfl⟩)).elim
          have hdiff2 : I i \ (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) ⊆ {(a : AddCircle L)} := by
            rintro _ ⟨htI, hnot⟩
            obtain ⟨t, ⟨hat, htb⟩, rfl⟩ := hsub2 htI
            rcases eq_or_lt_of_le hat with rfl | hgt
            · exact mem_singleton _
            · exact (hnot ⟨t, ⟨hgt, htb⟩, rfl⟩).elim
          have hsing0 : ∀ x : AddCircle L, volume ({x} : Set (AddCircle L)) = 0 := fun x ↦ by
            rw [← Metric.closedBall_zero, AddCircle.volume_closedBall, mul_zero,
              min_eq_right hLpos.le, ENNReal.ofReal_zero]
          exact ae_eq_set.mpr
            ⟨measure_mono_null hdiff2 (hsing0 _), measure_mono_null hdiff1 (hsing0 _)⟩
        have hba_eq_α : b - a = α := by
          have hU₀_meas : MeasurableSet (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) :=
            IsCircleInterval.measurableSet ⟨Set.Ioc a b, Set.ordConnected_Ioc, rfl⟩
          have h1 : α = volume.real (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) :=
            measureReal_congr hI_ae_Ioc
          rw [h1, measureReal_def, AddCircle.add_projection_respects_measure L a hU₀_meas]
          have hpre : ((↑) : ℝ → AddCircle L) ⁻¹' (((↑) : ℝ → AddCircle L) '' Set.Ioc a b) ∩
              Set.Ioc a (a + L) = Set.Ioc a b := by
            ext t
            simp only [mem_inter_iff, mem_preimage, mem_image, mem_Ioc]
            refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨t, ⟨h1, h2⟩, rfl⟩, h1, by linarith⟩⟩
            rintro ⟨⟨s, ⟨has, hsb⟩, hst⟩, hat, htL⟩
            have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨has, by linarith⟩ ⟨hat, htL⟩).mp hst
            exact heq ▸ ⟨has, hsb⟩
          rw [hpre, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        have hb_eq : b = a + α := by linarith
        let π : ℝ → AddCircle L := (↑)
        have h_left_closure : π a ∈ closure (I i) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
            Metric.continuous_iff.mp (AddCircle.continuous_mk' L) a ε hε
          let δ := min (r₁ / 2) (α / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (half_pos hα_pos)
          have hδ_lt_r₁ : δ < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
          have hδ_lt_α : δ < α := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hα_pos)
          refine ⟨π (a + δ), ?_, ?_⟩
          · rw [← hJI]
            exact ⟨a + δ, hIoo_J ⟨by linarith, by linarith⟩, rfl⟩
          · rw [dist_comm]
            exact hr₁_ball (a + δ) (by
              rw [Real.dist_eq, show a + δ - a = δ by ring, abs_of_pos hδ_pos]
              exact hδ_lt_r₁)
        have h_right_closure : π (a + α) ∈ closure (I i) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
            Metric.continuous_iff.mp (AddCircle.continuous_mk' L) (a + α) ε hε
          let δ := min (r₁ / 2) (α / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (half_pos hα_pos)
          have hδ_lt_r₁ : δ < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
          have hδ_lt_α : δ < α := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hα_pos)
          refine ⟨π (a + α - δ), ?_, ?_⟩
          · rw [← hJI]
            exact ⟨a + α - δ, hIoo_J ⟨by linarith, by linarith⟩, rfl⟩
          · rw [dist_comm]
            exact hr₁_ball (a + α - δ) (by
              rw [Real.dist_eq, show (a + α - δ) - (a + α) = -δ by ring,
                abs_neg, abs_of_pos hδ_pos]
              exact hδ_lt_r₁)
        have h_left_frontier : π a ∈ frontier A := by
          rw [frontier, mem_sdiff]
          refine ⟨closure_mono (subset_iUnion I i) h_left_closure, ?_⟩
          intro hintA
          have hopen_pre : IsOpen (π ⁻¹' interior A) :=
            isOpen_interior.preimage (AddCircle.continuous_mk' L)
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre a hintA
          let δ := min (r / 2) ((L - α) / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hα_lt_L))
          have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
          have hδ_lt_Lα : δ < L - α :=
            lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hα_lt_L))
          have h_not_Ii : ∀ t ∈ Set.Ioo (a - δ) a, π t ∉ I i := by
            intro t ht hti
            rw [← hJI] at hti
            obtain ⟨s, hsJ, hst⟩ := hti
            have hsIcc := hJ_Icc hsJ
            rw [hb_eq] at hsIcc
            have hzero : ((s - t : ℝ) : AddCircle L) = 0 := by
              rw [AddCircle.coe_sub L, hst, sub_self]
            obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff L).mp hzero
            rw [zsmul_eq_mul] at hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [ht.2, hsIcc.1, hk, hLpos]
            have hk_lt1 : (k : ℝ) < 1 := by nlinarith [ht.1, hsIcc.2, hk, hLpos, hδ_lt_Lα]
            have hk1 : 0 < k := by exact_mod_cast hk_pos
            have hk2 : k < 1 := by exact_mod_cast hk_lt1
            omega
          have h_in_other : ∀ t ∈ Set.Ioo (a - δ) a,
              π t ∈ ⋃ j ∈ ({j : Fin n | j ≠ i} : Set (Fin n)), closure (I j) := by
            intro t ht
            have ht_in_A : π t ∈ A := interior_subset (hr_sub (Metric.mem_ball.mpr (by
              rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]
              linarith [ht.1])))
            obtain ⟨j, htj⟩ := mem_iUnion.mp ht_in_A
            have hji : j ≠ i := fun h ↦ h_not_Ii t ht (h ▸ htj)
            exact mem_biUnion hji (subset_closure htj)
          have hclosed_other :
              IsClosed (⋃ j ∈ ({j : Fin n | j ≠ i} : Set (Fin n)), closure (I j)) :=
            (Set.toFinite _).isClosed_biUnion fun _ _ ↦ isClosed_closure
          have h_in_other_a :
              π a ∈ ⋃ j ∈ ({j : Fin n | j ≠ i} : Set (Fin n)), closure (I j) := by
            rw [← hclosed_other.closure_eq, Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
              Metric.continuous_iff.mp (AddCircle.continuous_mk' L) a ε hε
            let η₀ := min (r₀ / 2) (δ / 2)
            have hη_pos : 0 < η₀ := lt_min (half_pos hr₀_pos) (half_pos hδ_pos)
            refine ⟨π (a - η₀),
              h_in_other (a - η₀) ⟨by linarith [min_le_right (r₀ / 2) (δ / 2)], by linarith⟩, ?_⟩
            rw [dist_comm]
            exact hr₀_ball (a - η₀) (by
              rw [Real.dist_eq, show (a - η₀) - a = -η₀ by ring, abs_neg, abs_of_pos hη_pos]
              exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos))
          obtain ⟨j, hji, hja⟩ := Set.mem_iUnion₂.mp h_in_other_a
          exact Set.disjoint_left.mp (hsep hji.symm) h_left_closure hja
        have h_right_frontier : π (a + α) ∈ frontier A := by
          rw [frontier, mem_sdiff]
          refine ⟨closure_mono (subset_iUnion I i) h_right_closure, ?_⟩
          intro hintA
          have hopen_pre : IsOpen (π ⁻¹' interior A) :=
            isOpen_interior.preimage (AddCircle.continuous_mk' L)
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre (a + α) hintA
          let δ := min (r / 2) ((L - α) / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hα_lt_L))
          have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
          have hδ_lt_Lα : δ < L - α :=
            lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hα_lt_L))
          have h_not_Ii : ∀ t ∈ Set.Ioo (a + α) (a + α + δ), π t ∉ I i := by
            intro t ht hti
            rw [← hJI] at hti
            obtain ⟨s, hsJ, hst⟩ := hti
            have hsIcc := hJ_Icc hsJ
            rw [hb_eq] at hsIcc
            have hzero : ((t - s : ℝ) : AddCircle L) = 0 := by
              rw [AddCircle.coe_sub L, hst, sub_self]
            obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff L).mp hzero
            rw [zsmul_eq_mul] at hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [ht.1, hsIcc.2, hk, hLpos]
            have hk_lt1 : (k : ℝ) < 1 := by nlinarith [ht.2, hsIcc.1, hk, hLpos, hδ_lt_Lα]
            have hk1 : 0 < k := by exact_mod_cast hk_pos
            have hk2 : k < 1 := by exact_mod_cast hk_lt1
            omega
          have h_in_other : ∀ t ∈ Set.Ioo (a + α) (a + α + δ),
              π t ∈ ⋃ j ∈ ({j : Fin n | j ≠ i} : Set (Fin n)), closure (I j) := by
            intro t ht
            have ht_in_A : π t ∈ A := interior_subset (hr_sub (Metric.mem_ball.mpr (by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
              linarith [ht.2])))
            obtain ⟨j, htj⟩ := mem_iUnion.mp ht_in_A
            have hji : j ≠ i := fun h ↦ h_not_Ii t ht (h ▸ htj)
            exact mem_biUnion hji (subset_closure htj)
          have hclosed_other :
              IsClosed (⋃ j ∈ ({j : Fin n | j ≠ i} : Set (Fin n)), closure (I j)) :=
            (Set.toFinite _).isClosed_biUnion fun _ _ ↦ isClosed_closure
          have h_in_other_b :
              π (a + α) ∈ ⋃ j ∈ ({j : Fin n | j ≠ i} : Set (Fin n)), closure (I j) := by
            rw [← hclosed_other.closure_eq, Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
              Metric.continuous_iff.mp (AddCircle.continuous_mk' L) (a + α) ε hε
            let η₀ := min (r₀ / 2) (δ / 2)
            have hη_pos : 0 < η₀ := lt_min (half_pos hr₀_pos) (half_pos hδ_pos)
            refine ⟨π (a + α + η₀),
              h_in_other (a + α + η₀) ⟨by linarith, by linarith [min_le_right (r₀ / 2) (δ / 2)]⟩,
              ?_⟩
            rw [dist_comm]
            exact hr₀_ball (a + α + η₀) (by
              rw [Real.dist_eq, show (a + α + η₀) - (a + α) = η₀ by ring, abs_of_pos hη_pos]
              exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos))
          obtain ⟨j, hji, hjb⟩ := Set.mem_iUnion₂.mp h_in_other_b
          exact Set.disjoint_left.mp (hsep hji.symm) h_right_closure hjb
        let h : ℝ → ℝ := fun t ↦ symmUnitDensity A (π (a + t))
        have h_lip : LipschitzOnWith 1 h (Set.Icc 0 α) := by
          have hlip_all := lipschitzWith_symmUnitDensity_coe hL hA_meas
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro x _ y _
          have hd := hlip_all.dist_le_mul (a + x) (a + y)
          simpa only [h, Real.dist_eq, add_sub_add_left_eq_sub] using hd
        have h0_val : h 0 = 1 + (2 * ξ - 1) / W := by
          simpa only [h, add_zero] using hbdry (π a) h_left_frontier
        have hα_val : h α = 1 + (2 * ξ - 1) / W := hbdry (π (a + α)) h_right_frontier
        have h_low : ∀ t ∈ Set.Icc 0 α, max (ξ / W) α ≤ h t := by
          have hcont_h : Continuous h :=
            (lipschitzWith_symmUnitDensity_coe hL hA_meas).continuous.comp (continuous_const_add a)
          have hIoo_low : ∀ t ∈ Set.Ioo 0 α, max (ξ / W) α ≤ h t := by
            intro t ht
            have hmem_J : a + t ∈ J := hIoo_J ⟨by linarith [ht.1], by linarith [ht.2, hb_eq]⟩
            have hmem_Ii : π (a + t) ∈ I i := by rw [← hJI]; exact ⟨a + t, hmem_J, rfl⟩
            have hmem_A : π (a + t) ∈ A := mem_iUnion.mpr ⟨i, hmem_Ii⟩
            refine max_le (hint _ hmem_A) ?_
            have hmin : α ≤ min α 1 := le_min le_rfl hα_lt1.le
            exact hmin.trans ((le_symmUnitDensity_of_isCircleInterval hL (hI i) hmem_Ii).trans
              (symmUnitDensity_mono (subset_iUnion I i) _))
          have hclosed_set : IsClosed {t : ℝ | max (ξ / W) α ≤ h t} :=
            isClosed_le continuous_const hcont_h
          have hsub_cl : Set.Icc 0 α ⊆ {t : ℝ | max (ξ / W) α ≤ h t} := by
            rw [← closure_Ioo hα_pos.ne]
            exact hclosed_set.closure_subset_iff.mpr hIoo_low
          exact fun t ht ↦ hsub_cl ht
        have h_int_bound :=
          le_setIntegral_Icc_of_lipschitzOnWith hξ hα_pos.le h_lip h0_val hα_val h_low
        have h_int_eq : ∫ t in Set.Icc 0 α, h t = ∫ x in I i, symmUnitDensity A x := by
          let U₀ : Set (AddCircle L) := π '' Set.Ioc a (a + α)
          have hU₀_meas : MeasurableSet U₀ :=
            IsCircleInterval.measurableSet ⟨Set.Ioc a (a + α), Set.ordConnected_Ioc, rfl⟩
          have hI_ae' : I i =ᵐ[volume] U₀ := by simpa only [U₀, hb_eq] using hI_ae_Ioc
          rw [setIntegral_congr_set hI_ae', ← integral_indicator hU₀_meas,
            ← AddCircle.integral_preimage L a (U₀.indicator (symmUnitDensity A))]
          have hpre_U₀ : π ⁻¹' U₀ ∩ Set.Ioc a (a + L) = Set.Ioc a (a + α) := by
            ext t
            simp only [U₀, π, mem_inter_iff, mem_preimage, mem_image, mem_Ioc]
            refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨t, ⟨h1, h2⟩, rfl⟩, h1, by linarith⟩⟩
            rintro ⟨⟨s, ⟨has, hsb⟩, hst⟩, hat, htL⟩
            have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨has, by linarith⟩ ⟨hat, htL⟩).mp hst
            exact heq ▸ ⟨has, hsb⟩
          have hind_eq : EqOn (fun t : ℝ ↦ U₀.indicator (symmUnitDensity A) (π t))
              ((Set.Ioc a (a + α)).indicator (fun t : ℝ ↦ symmUnitDensity A (π t)))
              (Set.Ioc a (a + L)) := by
            intro t ht
            have hmem : π t ∈ U₀ ↔ t ∈ Set.Ioc a (a + α) := by
              have h := Set.ext_iff.mp hpre_U₀ t
              simpa only [mem_inter_iff, mem_preimage, ht, and_true] using h
            dsimp only
            by_cases htα : t ∈ Set.Ioc a (a + α)
            · rw [indicator_of_mem (hmem.mpr htα), indicator_of_mem htα]
            · rw [indicator_of_notMem (mt hmem.mp htα), indicator_of_notMem htα]
          rw [setIntegral_congr_fun measurableSet_Ioc hind_eq, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_self_of_subset_left (Ioc_subset_Ioc_right (by linarith)),
            ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          have hmp : MeasurePreserving (fun t : ℝ ↦ a + t) volume volume :=
            measurePreserving_add_left volume a
          have hpre_Icc : (fun t : ℝ ↦ a + t) ⁻¹' Set.Icc a (a + α) = Set.Icc 0 α := by
            ext t
            simp only [mem_preimage, mem_Icc]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
          rw [← hpre_Icc]
          exact hmp.setIntegral_preimage_emb (MeasurableEquiv.addLeft a).measurableEmbedding
            (fun x : ℝ ↦ symmUnitDensity A (π x)) (Set.Icc a (a + α))
        linarith
  have hsum_all : 2 * (W + ξ - 1) * L ≤ ∫ x in A, symmUnitDensity A x := by
    have h_iUnion :
        ∫ x in A, symmUnitDensity A x = ∑ i : Fin n, ∫ x in I i, symmUnitDensity A x :=
      setIntegral_iUnion_fin hI_meas hdisj fun i ↦ hint_A.mono_set (subset_iUnion I i)
    have hvol_sum : ∑ i : Fin n, volume.real (I i) = ξ * L := by
      rw [← hvol, measureReal_iUnion_fin hI_meas hdisj]
    calc
      2 * (W + ξ - 1) * L = ∑ i : Fin n, 2 * volume.real (I i) * (W + ξ - 1) / ξ := by
          simp_rw [mul_div_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hvol_sum]
          field_simp [hξ_ne]
      _ ≤ ∑ i : Fin n, ∫ x in I i, symmUnitDensity A x := Finset.sum_le_sum fun i _ ↦ h_each i
      _ = ∫ x in A, symmUnitDensity A x := h_iUnion.symm
  rw [setIntegral_symmUnitDensity_eq_two_mul_smallDiffMeasure hA_meas] at hsum_all
  rw [smallDiffExcess_nonneg_iff hvol]
  linarith

end ExcessBasic

end Papers.arxiv_2410_23868
