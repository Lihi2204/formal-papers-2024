module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.PDHGDualForm

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive-Definiteness of the Dual Form and Gauss-Seidel Component Splitting

Formalizes the positive-definiteness of the continuous dual quadratic form on `[V_h^{deg+1}]^N`
and the species-by-species Gauss-Seidel elliptic splitting of the PDHG dual proximal step from
`arXiv:2404.01586v1` (Section 3.2.1, eqs. `(3.10)` and `(3.11a)`–`(3.11b)`). All declarations
depend only on standard Lean axioms.

## Main declarations

* `eq_zero_of_continuous_dual_form_eq_zero`: positive-definiteness of the continuous dual
  quadratic form on `[V_h^{deg+1}]^N` (`N ≥ 1`).
* `gsComponentBilinear`, `gsComponentBilinear_comm`, `gsComponentBilinear_self_nonneg`:
  single-species elliptic bilinear form for the Gauss-Seidel dual solve.
* `gsComponentRHS`, `pdhgDualComponentUpdate`: Gauss-Seidel right-hand side functional and
  additive dual component increment update.
* `variational_single_iff_gsComponent`: exact algebraic equivalence (`N ≥ 2`) between testing the
  coupled elliptic equation against a single-species perturbation and the Gauss-Seidel split form.

## Source correspondence

* `arXiv:2404.01586v1`, Section 3.2.1, eqs. `(3.10)` and `(3.11a)`–`(3.11b)`:
  `eq_zero_of_continuous_dual_form_eq_zero`, `gsComponentBilinear`, `gsComponentRHS`,
  `pdhgDualComponentUpdate`, `variational_single_iff_gsComponent`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Polynomial Topology

/-! ### 1. Positive-Definiteness and Gauss-Seidel Dual Component Splitting -/

section GaussSeidelDual

variable {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {deg : ℕ}

private lemma eq_zero_of_continuous_openCell_zero {m : Fin N_T} {n : (r : Fin d) → Fin (M r)}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    {p : SpacetimeScalar d} (hp_cont : Continuous (Function.uncurry p))
    (hopen : ∀ t ∈ openTimeCell T N_T m, ∀ x ∈ openSpaceCell a b M n, p t x = 0)
    {t : ℝ} (ht : t ∈ timeCell T N_T m) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ spaceCell a b M n) : p t x = 0 := by
  let t_mid : ℝ := timeGridPoint T N_T m.val + timeStep T N_T / 2
  let x_mid : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun r ↦ (spaceCellLower a b M n r + spaceCellUpper a b M n r) / 2
  have ht_end : timeGridPoint T N_T (m.val + 1) = timeGridPoint T N_T m.val + timeStep T N_T := by
    rw [timeGridPoint_def, timeGridPoint_def, Nat.cast_add, Nat.cast_one]; ring
  let γ : ℕ → ℝ × EuclideanSpace ℝ (Fin d) := fun l ↦
    ((1 - ((l : ℝ) + 2)⁻¹) * t + ((l : ℝ) + 2)⁻¹ * t_mid,
     (1 - ((l : ℝ) + 2)⁻¹) • x + ((l : ℝ) + 2)⁻¹ • x_mid)
  have hγ_zero (l : ℕ) : Function.uncurry p (γ l) = 0 := by
    set θ : ℝ := ((l : ℝ) + 2)⁻¹
    have hθ_pos : 0 < θ := inv_pos.mpr (by positivity)
    have hθ_lt : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) l])
    refine hopen ((1 - θ) * t + θ * t_mid) ?_ ((1 - θ) • x + θ • x_mid) ?_
    · rw [mem_openTimeCell_iff, ht_end]; rw [mem_timeCell_iff, ht_end] at ht
      dsimp only [t_mid]; exact ⟨by nlinarith [ht.1, timeStep_pos hT hNT],
        by nlinarith [ht.2, timeStep_pos hT hNT]⟩
    · rw [mem_openSpaceCell_iff]; intro r; have hxr := mem_spaceCell_iff.mp hx r
      have hcoord : ((1 - θ) • x + θ • x_mid) r =
          (1 - θ) * x r + θ * ((spaceCellLower a b M n r + spaceCellUpper a b M n r) / 2) := rfl
      rw [hcoord, Set.mem_Ioo]
      exact ⟨by nlinarith [hxr.1, spaceStep_pos hab hM r,
          spaceCellUpper_sub_spaceCellLower a b M n r],
        by nlinarith [hxr.2, spaceStep_pos hab hM r,
          spaceCellUpper_sub_spaceCellLower a b M n r]⟩
  have hinv : Filter.Tendsto (fun l : ℕ ↦ ((l : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have h1 : Filter.Tendsto (fun l : ℕ ↦ 1 - ((l : ℝ) + 2)⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  exact tendsto_nhds_unique (hp_cont.continuousAt.tendsto.comp
    (Filter.Tendsto.prodMk_nhds (by simpa using (h1.mul_const t).add (hinv.mul_const t_mid))
      (by simpa using (h1.smul_const x).add (hinv.smul_const x_mid))))
    (Filter.Tendsto.congr (fun l ↦ (hγ_zero l).symm) tendsto_const_nhds)

private lemma cellwise_zero_of_spacetimeBoxIntegral_sq_eq_zero {k : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) {F : SpacetimeScalar d}
    {P : Fin N_T × ((r : Fin d) → Fin (M r)) → SpacetimeScalar d}
    (hP : ∀ idx, P idx ∈ spacetimeCoordPolySubmodule k (fun _ ↦ k))
    (heq : ∀ m n, ∀ t ∈ openTimeCell T N_T m, ∀ x ∈ openSpaceCell a b M n, F t x = P (m, n) t x)
    (hint0 : spacetimeBoxIntegral T a b (fun t x ↦ (F t x) ^ 2) = 0) :
    ∀ m n, ∀ t ∈ timeCell T N_T m, ∀ x ∈ spaceCell a b M n, P (m, n) t x = 0 := by
  let w : SpacetimeScalar d := fun t x ↦ ∑ m : Fin N_T, (partCoordCell 0 T N_T m).indicator
    (fun s ↦ ∑ n : (r : Fin d) → Fin (M r), (partSpaceCell a b M n).indicator (P (m, n) s) x) t
  have hw_cell (idx : Fin N_T × ((r : Fin d) → Fin (M r))) {t : ℝ}
      (ht : t ∈ partCoordCell 0 T N_T idx.1) {x : EuclideanSpace ℝ (Fin d)}
      (hx : x ∈ partSpaceCell a b M idx.2) : w t x = P idx t x := by
    dsimp only [w]
    rw [Finset.sum_eq_single idx.1 (fun m' _ hne ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (pairwise_disjoint_partCoordCell hT.le hne.symm) ht) _)
        (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem ht,
      Finset.sum_eq_single idx.2 (fun n' _ hne ↦ Set.indicator_of_notMem (Set.disjoint_left.mp
        (pairwise_disjoint_partSpaceCell (fun r ↦ (hab r).le) hne.symm) hx) _)
        (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hx]
  have hw_mem : w ∈ spacetimeFESpaceW T a b N_T M k := mem_spacetimeFESpaceW_iff.mpr
    ⟨fun t x hout ↦ by
      dsimp only [w]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      rcases hout with ht | hx
      · exact Set.indicator_of_notMem
          (fun hm ↦ ht (iUnion_partCoordCell_eq_Icc hT.le hNT ▸ Set.mem_iUnion.mpr ⟨m, hm⟩)) _
      · by_cases hm : t ∈ partCoordCell 0 T N_T m
        · rw [Set.indicator_of_mem hm]; exact Finset.sum_eq_zero fun n _ ↦ Set.indicator_of_notMem
            (fun hn ↦ hx (iUnion_partSpaceCell_eq_boxDomain (fun r ↦ (hab r).le) hM ▸
              Set.mem_iUnion.mpr ⟨n, hn⟩)) _
        · exact Set.indicator_of_notMem hm _,
    fun m n ↦ ⟨P (m, n), hP (m, n), fun _ ht _ hx ↦ hw_cell (m, n) ht hx⟩⟩
  have hcont_eq : spacetimeBoxIntegral T a b (fun t x ↦ (F t x) ^ 2) =
      spacetimeBoxIntegral T a b (fun t x ↦ (w t x) ^ 2) := by
    rw [spacetimeBoxIntegral_def, spacetimeBoxIntegral_def]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards [ae_mem_openTimeCell hT.le hNT] with t ht ht_Icc; obtain ⟨m, hm⟩ := ht ht_Icc
    refine integral_congr_ae ((ae_restrict_iff' (measurableSet_boxDomain a b)).mpr ?_)
    filter_upwards [ae_mem_openSpaceCell (fun r ↦ (hab r).le) hM] with x hx hx_box
    obtain ⟨n, hn⟩ := hx hx_box
    have ht_p := open_subset_partCoordCell 0 T N_T m (by
      rw [openTimeCell_def, timeGridPoint_def, timeGridPoint_def, timeStep_def] at hm
      simpa using hm)
    rw [heq m n t hm x hn, hw_cell (m, n) ht_p (openSpaceCell_subset_partSpaceCell a b M n hn)]
  have hdisc0 : discreteSpacetimeIntegral T a b N_T M k (fun t x ↦ (w t x) ^ 2) = 0 := by
    rw [discreteSpacetimeIntegral_eq_spacetimeBoxIntegral_of_cellwise_poly (deg := k) hT.le hNT
      (fun r ↦ (hab r).le) hM (P := fun idx t x ↦ P idx t x * P idx t x)
      (fun idx ↦ spacetimeCoordPolySubmodule_mono (by omega) (fun _ ↦ by dsimp; omega)
        (mul_mem_spacetimeCoordPolySubmodule (hP idx) (hP idx)))
      (fun idx _ ht _ hx ↦ by rw [hw_cell idx ht hx, sq]), ← hcont_eq, hint0]
  have hw_zero : w = 0 := congrArg Subtype.val <|
    (spacetimeFENodalEquiv k hT hNT hab hM).injective (a₁ := ⟨w, hw_mem⟩) (a₂ := 0) <| by
      ext ti xj; rw [map_zero, Pi.zero_apply, Pi.zero_apply, spacetimeFENodalEquiv_apply]
      have hti := (Finset.sum_eq_zero_iff_of_nonneg fun ti' _ ↦ Finset.sum_nonneg fun xj' _ ↦
        mul_nonneg (mul_pos (timeQuadWeight_pos hT hNT ti') (spaceQuadWeight_pos hab hM xj')).le
          (sq_nonneg _)).mp (discreteSpacetimeIntegral_def T a b N_T M k _ ▸ hdisc0) ti
        (Finset.mem_univ ti)
      have hxj := (Finset.sum_eq_zero_iff_of_nonneg fun xj' _ ↦
        mul_nonneg (mul_pos (timeQuadWeight_pos hT hNT ti) (spaceQuadWeight_pos hab hM xj')).le
          (sq_nonneg _)).mp hti xj (Finset.mem_univ xj)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hxj).resolve_left
        (mul_pos (timeQuadWeight_pos hT hNT ti) (spaceQuadWeight_pos hab hM xj)).ne')
  intro m n t ht x hx
  refine eq_zero_of_continuous_openCell_zero hT hNT hab hM
    (contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule (hP (m, n))).continuous
    (fun s hs y hy ↦ ?_) ht hx
  have hs_p := open_subset_partCoordCell 0 T N_T m (by
    rw [openTimeCell_def, timeGridPoint_def, timeGridPoint_def, timeStep_def] at hs; simpa using hs)
  rw [← hw_cell (m, n) hs_p (openSpaceCell_subset_partSpaceCell a b M n hy), hw_zero]; rfl

/-- **Positive-definiteness of the continuous dual quadratic form on `[V_h^{deg+1}]^N`**: if a
conforming tuple `δφ` has vanishing spacetime differential energy and terminal sum norm on
`[0, T] × boxDomain a b` (`N ≥ 1`), then `δφ` vanishes identically on `[0, T] × boxDomain a b`. -/
theorem eq_zero_of_continuous_dual_form_eq_zero (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) (hN : 1 ≤ N) {δφ : DualTuple d N}
    (hδφ : ∀ i, δφ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1))
    (hzero : (∑ i : Fin N,
        (spacetimeBoxIntegral T a b (fun t x ↦ (deriv (fun τ ↦ δφ i τ x) t) ^ 2) +
          spacetimeBoxIntegral T a b (fun t x ↦ ‖euclidGrad (δφ i t) x‖ ^ 2) +
          spacetimeBoxIntegral T a b (fun t x ↦ (cycDiff (δφ · t x) i) ^ 2))) +
        sliceBoxPairing a b (fun x ↦ ∑ i : Fin N, δφ i T x)
          (fun x ↦ ∑ i : Fin N, δφ i T x) = 0) :
    ∀ i : Fin N, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, δφ i t x = 0 := by
  let k := deg + 1
  have hdt_nn (i : Fin N) := spacetimeBoxIntegral_nonneg (T := T) (a := a) (b := b)
    (f := fun t x ↦ (deriv (fun τ ↦ δφ i τ x) t) ^ 2) fun _ _ _ _ ↦ sq_nonneg _
  have hgr_nn (i : Fin N) := spacetimeBoxIntegral_nonneg (T := T) (a := a) (b := b)
    (f := fun t x ↦ ‖euclidGrad (δφ i t) x‖ ^ 2) fun _ _ _ _ ↦ sq_nonneg _
  have hcy_nn (i : Fin N) := spacetimeBoxIntegral_nonneg (T := T) (a := a) (b := b)
    (f := fun t x ↦ (cycDiff (δφ · t x) i) ^ 2) fun _ _ _ _ ↦ sq_nonneg _
  have hsl_nn := sliceBoxPairing_self_nonneg a b (fun x ↦ ∑ i, δφ i T x)
  have hsum_zero : ∑ i : Fin N,
      (spacetimeBoxIntegral T a b (fun t x ↦ (deriv (fun τ ↦ δφ i τ x) t) ^ 2) +
        spacetimeBoxIntegral T a b (fun t x ↦ ‖euclidGrad (δφ i t) x‖ ^ 2) +
        spacetimeBoxIntegral T a b (fun t x ↦ (cycDiff (δφ · t x) i) ^ 2)) = 0 := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      add_nonneg (add_nonneg (hdt_nn i) (hgr_nn i)) (hcy_nn i)]
  have hsl_zero : sliceBoxPairing a b (fun x ↦ ∑ i, δφ i T x) (fun x ↦ ∑ i, δφ i T x) = 0 := by
    linarith
  have hi_zero (i : Fin N) :
      spacetimeBoxIntegral T a b (fun t x ↦ (deriv (fun τ ↦ δφ i τ x) t) ^ 2) = 0 ∧
      spacetimeBoxIntegral T a b (fun t x ↦ (cycDiff (δφ · t x) i) ^ 2) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      add_nonneg (add_nonneg (hdt_nn j) (hgr_nn j)) (hcy_nn j)).mp hsum_zero i (Finset.mem_univ i)
    exact ⟨by linarith [hdt_nn i, hgr_nn i, hcy_nn i], by linarith [hdt_nn i, hgr_nn i, hcy_nn i]⟩
  choose P hP heqP using fun (i : Fin N) (idx : Fin N_T × ((r : Fin d) → Fin (M r))) ↦
    (mem_spacetimeFESpaceV_iff.mp (hδφ i)).2 idx.1 idx.2
  obtain ⟨_, ⟨mT, rfl⟩, hmT⟩ := iUnion_timeCell_eq_Icc hT.le hNT ▸ (right_mem_Icc.mpr hT.le)
  have hsumT_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxDomain a b) :
      ∑ i : Fin N, δφ i T x = 0 := by
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := iUnion_spaceCell_eq_boxDomain (fun r ↦ (hab r).le) hM ▸ hx
    have hintT0 : spacetimeBoxIntegral T a b (fun _ y ↦ (∑ i : Fin N, δφ i T y) ^ 2) = 0 := by
      simp only [spacetimeBoxIntegral_def, sq, ← sliceBoxPairing_def, hsl_zero, integral_zero]
    have hcell := cellwise_zero_of_spacetimeBoxIntegral_sq_eq_zero (k := k) hT hNT hab hM
      (F := fun _ y ↦ ∑ i : Fin N, δφ i T y)
      (P := fun idx _ y ↦ ∑ i : Fin N, P i (mT, idx.2) T y)
      (fun idx ↦ by
        rw [show (fun _ y ↦ ∑ i, P i (mT, idx.2) T y) =
          ∑ i : Fin N, fun t y ↦ (Polynomial.C 1).eval t * P i (mT, idx.2) T y by ext; simp]
        exact Submodule.sum_mem _ fun i _ ↦ mul_eval_mem_spacetimeCoordPolySubmodule (by simp)
          (slice_mem_coordPolySubmodule (hP i (mT, idx.2)) T))
      (fun _ n' _ _ y hy ↦ Finset.sum_congr rfl fun i _ ↦ heqP i (mT, n') T hmT y
        (partSpaceCell_subset_spaceCell a b M n' (openSpaceCell_subset_partSpaceCell a b M n' hy)))
      hintT0 mT n T hmT x hxn
    simpa [Finset.sum_congr rfl fun i _ ↦ heqP i (mT, n) T hmT x hxn] using hcell
  have hcyc_zero (i : Fin N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxDomain a b) :
      cycDiff (δφ · T x) i = 0 := by
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := iUnion_spaceCell_eq_boxDomain (fun r ↦ (hab r).le) hM ▸ hx
    have hcell := cellwise_zero_of_spacetimeBoxIntegral_sq_eq_zero (k := k) hT hNT hab hM
      (P := fun idx t y ↦ P i idx t y - P (cycNext i) idx t y)
      (fun idx ↦ Submodule.sub_mem _ (hP i idx) (hP (cycNext i) idx))
      (fun m n' t ht y hy ↦ by
        have hys := partSpaceCell_subset_spaceCell a b M n'
          (openSpaceCell_subset_partSpaceCell a b M n' hy)
        have htc : t ∈ timeCell T N_T m := timeCell_def T N_T m ▸
          Set.Ioo_subset_Icc_self (openTimeCell_def T N_T m ▸ ht)
        rw [cycDiff_apply, heqP i (m, n') t htc y hys, heqP (cycNext i) (m, n') t htc y hys])
      (hi_zero i).2 mT n T hmT x hxn
    simpa [cycDiff_apply, heqP i (mT, n) T hmT x hxn, heqP (cycNext i) (mT, n) T hmT x hxn]
      using hcell
  have hT_val_zero (i : Fin N) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxDomain a b) :
      δφ i T x = 0 := by
    have heq_all := cycDiff_eq_zero_iff_eq_const.mp (fun j ↦ hcyc_zero j hx)
    have hsum_eq : (∑ j : Fin N, δφ j T x) = (N : ℝ) * δφ i T x := by
      rw [Finset.sum_congr rfl fun j _ ↦ heq_all j i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    exact (mul_eq_zero.mp (hsum_eq.symm.trans (hsumT_zero hx))).resolve_left
      (Nat.cast_ne_zero.mpr (by omega))
  intro i t ht x hx
  have hdt_cell := cellwise_zero_of_spacetimeBoxIntegral_sq_eq_zero (k := k) hT hNT hab hM
    (P := fun idx s y ↦ deriv (fun τ ↦ P i idx τ y) s)
    (fun idx ↦ spacetimeCoordPolySubmodule_mono (by omega) (fun _ ↦ le_rfl)
      (deriv_time_mem_spacetimeCoordPolySubmodule (hP i idx)))
    (fun m n s hs y hy ↦ by
      have hopen : IsOpen (openTimeCell T N_T m) := openTimeCell_def T N_T m ▸ isOpen_Ioo
      have hys := partSpaceCell_subset_spaceCell a b M n
        (openSpaceCell_subset_partSpaceCell a b M n hy)
      exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨openTimeCell T N_T m, hopen.mem_nhds hs, fun τ hτ ↦ heqP i (m, n) τ
          (timeCell_def T N_T m ▸ Set.Ioo_subset_Icc_self (openTimeCell_def T N_T m ▸ hτ)) y hys⟩))
    (hi_zero i).1
  obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := iUnion_spaceCell_eq_boxDomain (fun r ↦ (hab r).le) hM ▸ hx
  have hcell_const (m : Fin N_T) {s : ℝ} (hs : s ∈ timeCell T N_T m) :
      δφ i s x = δφ i (timeGridPoint T N_T (m.val + 1)) x := by
    have hr_mem : timeGridPoint T N_T (m.val + 1) ∈ timeCell T N_T m := mem_timeCell_iff.mpr
      ⟨by rw [timeGridPoint_def, timeGridPoint_def, Nat.cast_add, Nat.cast_one]
          linarith [timeStep_pos hT hNT], le_rfl⟩
    rw [heqP i (m, n) s hs x hxn, heqP i (m, n) _ hr_mem x hxn]
    have hdiff : Differentiable ℝ (fun τ ↦ P i (m, n) τ x) :=
      ((contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule (hP i (m, n))).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ P i (m, n) τ x) (f' := fun τ ↦ deriv (fun u ↦ P i (m, n) u x) τ)
      (a := s) (b := timeGridPoint T N_T (m.val + 1)) (fun τ _ ↦ (hdiff τ).hasDerivAt)
      (((contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule
        (deriv_time_mem_spacetimeCoordPolySubmodule (hP i (m, n)))).comp
        (contDiff_id.prodMk contDiff_const)).continuous.intervalIntegrable _ _)
    have hint_z : (∫ τ in s..timeGridPoint T N_T (m.val + 1),
        deriv (fun u ↦ P i (m, n) u x) τ) = 0 := by
      rw [intervalIntegral.integral_of_le (mem_timeCell_iff.mp hs).2]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦
        hdt_cell m n τ (mem_timeCell_iff.mpr ⟨(mem_timeCell_iff.mp hs).1.trans hτ.1.le, hτ.2⟩) x hxn
    linarith
  have hgrid_zero : ∀ d_rem r : ℕ, r ≤ N_T → N_T - r = d_rem →
      δφ i (timeGridPoint T N_T r) x = 0 := by
    intro d_rem; induction d_rem with
    | zero =>
      intro r hr hd; rw [show r = N_T by omega, timeGridPoint_last hNT]; exact hT_val_zero i hx
    | succ d' ih =>
      intro r hr hd; have hr_lt : r < N_T := by omega
      have hleft : timeGridPoint T N_T r ∈ timeCell T N_T ⟨r, hr_lt⟩ := mem_timeCell_iff.mpr
        ⟨le_rfl, by rw [timeGridPoint_def, timeGridPoint_def, Nat.cast_add, Nat.cast_one]
                    linarith [timeStep_pos hT hNT]⟩
      rw [hcell_const ⟨r, hr_lt⟩ hleft]; exact ih (r + 1) (by omega) (by omega)
  obtain ⟨_, ⟨m, rfl⟩, htm⟩ := iUnion_timeCell_eq_Icc hT.le hNT ▸ ht
  rw [hcell_const m htm]; exact hgrid_zero (N_T - (m.val + 1)) (m.val + 1) m.isLt rfl

/-- Single-species elliptic bilinear form in the Gauss-Seidel splitting of the dual solve. -/
def gsComponentBilinear (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (δφ_i ψ_i : SpacetimeScalar d) : ℝ :=
  discreteSpacetimeScalarPairing T a b N_T M deg
      (fun t x ↦ deriv (fun τ ↦ δφ_i τ x) t) (fun t x ↦ deriv (fun τ ↦ ψ_i τ x) t) +
    discreteSpacetimeVecPairing T a b N_T M deg
      (fun t x ↦ euclidGrad (δφ_i t) x) (fun t x ↦ euclidGrad (ψ_i t) x) +
    2 * discreteSpacetimeScalarPairing T a b N_T M deg δφ_i ψ_i +
    discreteSpatialIntegral a b M deg (fun x ↦ δφ_i T x * ψ_i T x)

theorem gsComponentBilinear_def (δφ_i ψ_i : SpacetimeScalar d) :
    gsComponentBilinear T a b N_T M deg δφ_i ψ_i =
      discreteSpacetimeScalarPairing T a b N_T M deg
          (fun t x ↦ deriv (fun τ ↦ δφ_i τ x) t) (fun t x ↦ deriv (fun τ ↦ ψ_i τ x) t) +
        discreteSpacetimeVecPairing T a b N_T M deg
          (fun t x ↦ euclidGrad (δφ_i t) x) (fun t x ↦ euclidGrad (ψ_i t) x) +
        2 * discreteSpacetimeScalarPairing T a b N_T M deg δφ_i ψ_i +
        discreteSpatialIntegral a b M deg (fun x ↦ δφ_i T x * ψ_i T x) := by rfl

/-- Symmetry of `gsComponentBilinear`. -/
theorem gsComponentBilinear_comm (δφ_i ψ_i : SpacetimeScalar d) :
    gsComponentBilinear T a b N_T M deg δφ_i ψ_i =
      gsComponentBilinear T a b N_T M deg ψ_i δφ_i := by
  simp only [gsComponentBilinear_def, discreteSpacetimeScalarPairing_def,
    discreteSpacetimeVecPairing_def]
  rw [dsti_congr (f₁ := fun t x ↦ deriv (fun τ ↦ δφ_i τ x) t * deriv (fun τ ↦ ψ_i τ x) t)
      (f₂ := fun t x ↦ deriv (fun τ ↦ ψ_i τ x) t * deriv (fun τ ↦ δφ_i τ x) t)
      fun _ _ ↦ mul_comm _ _,
    dsti_congr (f₁ := fun t x ↦ ⟪euclidGrad (δφ_i t) x, euclidGrad (ψ_i t) x⟫_ℝ)
      (f₂ := fun t x ↦ ⟪euclidGrad (ψ_i t) x, euclidGrad (δφ_i t) x⟫_ℝ)
      fun _ _ ↦ real_inner_comm _ _,
    dsti_congr (f₁ := fun t x ↦ δφ_i t x * ψ_i t x) (f₂ := fun t x ↦ ψ_i t x * δφ_i t x)
      fun _ _ ↦ mul_comm _ _,
    dsi_congr (g₁ := fun x ↦ δφ_i T x * ψ_i T x) (g₂ := fun x ↦ ψ_i T x * δφ_i T x)
      fun _ ↦ mul_comm _ _]

/-- Nonnegativity of `gsComponentBilinear T a b N_T M deg δφ_i δφ_i`. -/
theorem gsComponentBilinear_self_nonneg (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (δφ_i : SpacetimeScalar d) :
    0 ≤ gsComponentBilinear T a b N_T M deg δφ_i δφ_i := by
  have hst_nn (f : SpacetimeScalar d) (hf : ∀ ti xj, 0 ≤ f (timeQuadNode T N_T deg ti)
      (spaceQuadNode a b M deg xj)) : 0 ≤ discreteSpacetimeIntegral T a b N_T M deg f :=
    discreteSpacetimeIntegral_def T a b N_T M deg f ▸ Finset.sum_nonneg fun ti _ ↦
      Finset.sum_nonneg fun xj _ ↦ mul_nonneg (mul_pos (timeQuadWeight_pos hT hNT ti)
        (spaceQuadWeight_pos hab hM xj)).le (hf ti xj)
  simp only [gsComponentBilinear_def, discreteSpacetimeScalarPairing_def,
    discreteSpacetimeVecPairing_def]
  refine add_nonneg (add_nonneg (add_nonneg (hst_nn _ fun _ _ ↦ mul_self_nonneg _)
    (hst_nn _ fun _ _ ↦ real_inner_self_nonneg))
    (mul_nonneg zero_le_two (hst_nn _ fun _ _ ↦ mul_self_nonneg _))) ?_
  rw [discreteSpatialIntegral_def]; exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (spaceQuadWeight_pos hab hM j).le (mul_self_nonneg _)

/-- Right-hand side linear functional for species `i` in the Gauss-Seidel split dual solve. -/
def gsComponentRHS (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ) (σ_φ : ℝ)
    (ρ0_h : Fin N → SpaceField d) (ρ_curr : Fin N → SpacetimeScalar d)
    (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N) (ϱ_curr : SpaceField d)
    (δφ_curr δφ_next : DualTuple d N) (i : Fin N) (ψ_i : SpacetimeScalar d) : ℝ :=
  -σ_φ * discreteSpacetimeScalarPairing T a b N_T M deg (ρ_curr i)
      (fun t x ↦ deriv (fun τ ↦ ψ_i τ x) t) -
    σ_φ * discreteSpacetimeVecPairing T a b N_T M deg (m_curr i) (fun t x ↦ euclidGrad (ψ_i t) x) -
    σ_φ * discreteSpacetimeScalarPairing T a b N_T M deg
      (fun t x ↦ s_curr i t x - s_curr (cycPrev i) t x) ψ_i +
    σ_φ * discreteSpatialIntegral a b M deg (fun x ↦ ϱ_curr x * ψ_i T x) -
    σ_φ * discreteSpatialIntegral a b M deg (fun x ↦ ρ0_h i x * ψ_i 0 x) +
    discreteSpacetimeScalarPairing T a b N_T M deg
      (fun t x ↦ δφ_next (cycPrev i) t x + δφ_curr (cycNext i) t x) ψ_i -
    discreteSpatialIntegral a b M deg (fun x ↦
      ((∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), δφ_next j T x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val < j.val), δφ_curr j T x) * ψ_i T x)

theorem gsComponentRHS_def (σ_φ : ℝ) (ρ0_h : Fin N → SpaceField d)
    (ρ_curr : Fin N → SpacetimeScalar d) (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N)
    (ϱ_curr : SpaceField d) (δφ_curr δφ_next : DualTuple d N) (i : Fin N)
    (ψ_i : SpacetimeScalar d) :
    gsComponentRHS T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr δφ_curr δφ_next i ψ_i =
      -σ_φ * discreteSpacetimeScalarPairing T a b N_T M deg (ρ_curr i)
          (fun t x ↦ deriv (fun τ ↦ ψ_i τ x) t) -
        σ_φ * discreteSpacetimeVecPairing T a b N_T M deg (m_curr i)
          (fun t x ↦ euclidGrad (ψ_i t) x) -
        σ_φ * discreteSpacetimeScalarPairing T a b N_T M deg
          (fun t x ↦ s_curr i t x - s_curr (cycPrev i) t x) ψ_i +
        σ_φ * discreteSpatialIntegral a b M deg (fun x ↦ ϱ_curr x * ψ_i T x) -
        σ_φ * discreteSpatialIntegral a b M deg (fun x ↦ ρ0_h i x * ψ_i 0 x) +
        discreteSpacetimeScalarPairing T a b N_T M deg
          (fun t x ↦ δφ_next (cycPrev i) t x + δφ_curr (cycNext i) t x) ψ_i -
        discreteSpatialIntegral a b M deg (fun x ↦
          ((∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), δφ_next j T x) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val < j.val), δφ_curr j T x) *
            ψ_i T x) := by rfl

/-- Additive dual component increment update
`\phi_{i,h}^{k+1} = \phi_{i,h}^k + \delta\phi_{i,h}`. -/
def pdhgDualComponentUpdate (φ_curr δφ : DualTuple d N) (i : Fin N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := φ_curr i t x + δφ i t x

theorem pdhgDualComponentUpdate_def (φ_curr δφ : DualTuple d N) (i : Fin N) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pdhgDualComponentUpdate φ_curr δφ i t x = φ_curr i t x + δφ i t x := by rfl

@[simp, grind =] theorem pdhgDualComponentUpdate_apply (φ_curr δφ : DualTuple d N) (i : Fin N)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pdhgDualComponentUpdate φ_curr δφ i t x = φ_curr i t x + δφ i t x := by rfl

/-- For `N ≥ 2` species, testing the coupled elliptic variational equation against a single-species
perturbation `fun j t x ↦ if j = i then ψ_i t x else 0` is algebraically equivalent to the
Gauss-Seidel component variational equation at fixed increment `δφ_next = δφ_curr = δφ`. -/
theorem variational_single_iff_gsComponent (hN : 2 ≤ N) (σ_φ : ℝ)
    (ρ0_h : Fin N → SpaceField d) (ρ_curr : Fin N → SpacetimeScalar d)
    (m_curr : Fin N → SpacetimeVec d) (s_curr : DualTuple d N) (ϱ_curr : SpaceField d)
    (δφ : DualTuple d N) (i : Fin N) (ψ_i : SpacetimeScalar d) :
    (discreteDualBilinearForm T a b N_T M deg δφ (fun j t x ↦ if j = i then ψ_i t x else 0) =
      -σ_φ * discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr
          (fun j t x ↦ if j = i then ψ_i t x else 0) +
        σ_φ * discreteTerminalPairing T a b M deg ϱ_curr
          (fun j t x ↦ if j = i then ψ_i t x else 0) -
        σ_φ * discreteInitialPairing a b M deg ρ0_h
          (fun j t x ↦ if j = i then ψ_i t x else 0)) ↔
      gsComponentBilinear T a b N_T M deg (δφ i) ψ_i =
        gsComponentRHS T a b N_T M deg σ_φ ρ0_h ρ_curr m_curr s_curr ϱ_curr δφ δφ i ψ_i := by
  let Ψ : DualTuple d N := fun j t x ↦ if j = i then ψ_i t x else 0
  let tq := timeQuadNode T N_T deg; let xq := spaceQuadNode a b M deg
  have hΨ_pt (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      (fun j ↦ Ψ j t x) = Pi.single (M := fun _ : Fin N ↦ ℝ) i (ψ_i t x) := by
    ext j; simp [Ψ, Pi.single_apply, eq_comm]
  have hdt0 {p : Fin N} (hp : p ≠ i) (f : SpacetimeScalar d) :
      discreteSpacetimeScalarPairing T a b N_T M deg f (fun t x ↦ deriv (fun τ ↦ Ψ p τ x) t) = 0 :=
    by simp [discreteSpacetimeScalarPairing_def, discreteSpacetimeIntegral_def, Ψ, hp]
  have hgr0 {p : Fin N} (hp : p ≠ i) (m : SpacetimeVec d) :
      discreteSpacetimeVecPairing T a b N_T M deg m (fun t x ↦ euclidGrad (Ψ p t) x) = 0 := by
    simp [discreteSpacetimeVecPairing_def, discreteSpacetimeIntegral_def, Ψ, hp]
  have hcyc_lhs : (∑ p : Fin N, discreteSpacetimeScalarPairing T a b N_T M deg
      (fun t x ↦ cycDiff (δφ · t x) p) (fun t x ↦ cycDiff (Ψ · t x) p)) =
      2 * discreteSpacetimeScalarPairing T a b N_T M deg (δφ i) ψ_i -
        discreteSpacetimeScalarPairing T a b N_T M deg
          (fun t x ↦ δφ (cycPrev i) t x + δφ (cycNext i) t x) ψ_i := by
    simp only [discreteSpacetimeScalarPairing_def, discreteSpacetimeIntegral_def, hΨ_pt]
    rw [Finset.sum_comm]
    have hsw : (∑ ti : TimeQuadIdx N_T deg, ∑ p : Fin N, ∑ xj : SpaceQuadIdx M deg,
        timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj *
          (cycDiff (δφ · (tq ti) (xq xj)) p *
            cycDiff (Pi.single (M := fun _ ↦ ℝ) i (ψ_i (tq ti) (xq xj))) p)) =
        ∑ ti, ∑ xj, timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj *
          ((2 * δφ i (tq ti) (xq xj) - δφ (cycPrev i) (tq ti) (xq xj) -
            δφ (cycNext i) (tq ti) (xq xj)) * ψ_i (tq ti) (xq xj)) := by
      refine Finset.sum_congr rfl fun ti _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xj _ ↦ ?_
      rw [← Finset.mul_sum, sum_cycDiff_mul_cycDiff_single hN]
    change (∑ ti, ∑ p, ∑ xj, timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj *
      (cycDiff (δφ · (tq ti) (xq xj)) p *
        cycDiff (Pi.single (M := fun _ ↦ ℝ) i (ψ_i (tq ti) (xq xj))) p)) = _
    rw [hsw, Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ti _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcyc_rhs : (∑ p : Fin N, discreteSpacetimeScalarPairing T a b N_T M deg (s_curr p)
      (fun t x ↦ cycDiff (Ψ · t x) p)) =
      discreteSpacetimeScalarPairing T a b N_T M deg
        (fun t x ↦ s_curr i t x - s_curr (cycPrev i) t x) ψ_i := by
    simp only [discreteSpacetimeScalarPairing_def, discreteSpacetimeIntegral_def, hΨ_pt]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ti _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xj _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsbp := sum_sub_cycPrev_mul_eq_neg_sum_mul_cycDiff
      (fun p ↦ s_curr p (tq ti) (xq xj)) (Pi.single (M := fun _ ↦ ℝ) i (ψ_i (tq ti) (xq xj)))
    have hs1 : (∑ p : Fin N, (s_curr (cycPrev p) (tq ti) (xq xj) - s_curr p (tq ti) (xq xj)) *
        Pi.single (M := fun _ : Fin N ↦ ℝ) i (ψ_i (tq ti) (xq xj)) p) =
        (s_curr (cycPrev i) (tq ti) (xq xj) - s_curr i (tq ti) (xq xj)) * ψ_i (tq ti) (xq xj) := by
      rw [Finset.sum_eq_single i (fun p _ hp ↦ by simp [Pi.single_eq_of_ne hp])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    congr 1; dsimp only [tq, xq] at hsbp hs1; linarith
  have hsplit_T (x : EuclideanSpace ℝ (Fin d)) : (∑ j : Fin N, δφ j T x) = δφ i T x +
      ((∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), δφ j T x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val < j.val), δφ j T x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N ↦ j.val < i.val))
        (Finset.univ.filter (fun j : Fin N ↦ i.val < j.val)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.lt_asymm h1 h2
    have hunion : Finset.univ.erase i = Finset.univ.filter (fun j : Fin N ↦ j.val < i.val) ∪
        Finset.univ.filter (fun j : Fin N ↦ i.val < j.val) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, ne_eq, Fin.ext_iff]
      exact ⟨fun hne ↦ Nat.lt_or_gt_of_ne hne,
        fun h ↦ by rcases h with h | h <;> [exact h.ne; exact h.ne.symm]⟩
    rw [hunion, Finset.sum_union hdisj]
  have hterm_lhs : discreteTerminalPairing T a b M deg (fun x ↦ ∑ j : Fin N, δφ j T x) Ψ =
      discreteSpatialIntegral a b M deg (fun x ↦ δφ i T x * ψ_i T x) +
        discreteSpatialIntegral a b M deg (fun x ↦
          ((∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), δφ j T x) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val < j.val), δφ j T x) * ψ_i T x) := by
    rw [discreteTerminalPairing_def, dsi_congr (g₂ := fun x ↦ 1 * (δφ i T x * ψ_i T x) +
      1 * (((∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), δφ j T x) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val < j.val), δφ j T x) * ψ_i T x)) fun _ ↦ by
      simp only [Ψ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rw [hsplit_T]; ring,
      dsi_combo]; ring
  have hL : discreteDualBilinearForm T a b N_T M deg δφ Ψ =
      gsComponentBilinear T a b N_T M deg (δφ i) ψ_i -
        discreteSpacetimeScalarPairing T a b N_T M deg
          (fun t x ↦ δφ (cycPrev i) t x + δφ (cycNext i) t x) ψ_i +
        discreteSpatialIntegral a b M deg (fun x ↦
          ((∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.val), δφ j T x) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val < j.val), δφ j T x) * ψ_i T x) := by
    rw [discreteDualBilinearForm_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_eq_single i (fun p _ hp ↦ hdt0 hp _) (fun h ↦ absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single i (fun p _ hp ↦ hgr0 hp _) (fun h ↦ absurd (Finset.mem_univ i) h),
      hcyc_lhs, hterm_lhs, gsComponentBilinear_def]; simp only [Ψ, ↓reduceIte]; ring
  have hR : discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr Ψ =
      discreteSpacetimeScalarPairing T a b N_T M deg (ρ_curr i)
          (fun t x ↦ deriv (fun τ ↦ ψ_i τ x) t) +
        discreteSpacetimeVecPairing T a b N_T M deg (m_curr i) (fun t x ↦ euclidGrad (ψ_i t) x) +
        discreteSpacetimeScalarPairing T a b N_T M deg
          (fun t x ↦ s_curr i t x - s_curr (cycPrev i) t x) ψ_i := by
    rw [discretePDEPairing_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_eq_single i (fun p _ hp ↦ hdt0 hp _) (fun h ↦ absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single i (fun p _ hp ↦ hgr0 hp _) (fun h ↦ absurd (Finset.mem_univ i) h),
      hcyc_rhs]; simp [Ψ]
  have hT_r : discreteTerminalPairing T a b M deg ϱ_curr Ψ =
      discreteSpatialIntegral a b M deg (fun x ↦ ϱ_curr x * ψ_i T x) :=
    discreteTerminalPairing_def .. ▸ dsi_congr fun _ ↦ by simp [Ψ]
  have h0_r : discreteInitialPairing a b M deg ρ0_h Ψ =
      discreteSpatialIntegral a b M deg (fun x ↦ ρ0_h i x * ψ_i 0 x) :=
    discreteInitialPairing_def .. ▸ dsi_congr fun _ ↦ by simp [Ψ]
  change (discreteDualBilinearForm T a b N_T M deg δφ Ψ =
    -σ_φ * discretePDEPairing T a b N_T M deg ρ_curr m_curr s_curr Ψ +
      σ_φ * discreteTerminalPairing T a b M deg ϱ_curr Ψ -
      σ_φ * discreteInitialPairing a b M deg ρ0_h Ψ) ↔ _
  rw [hL, hR, hT_r, h0_r, gsComponentRHS_def]; constructor <;> intro h <;> linarith

end GaussSeidelDual

end Papers.arxiv_2404_01586
end
end
