module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19060.AdaptiveComposition

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-!
# Adaptive Privacy-Filter Composition for Trajectory-Bounded Differential Privacy

Formalizes the inhomogeneous adaptive privacy-filter / trajectory-bounded composition theorem used
in Section 3.1 (`main.tex:229, 293–310`) of Bhattacharjee and Tandon (2024), *CURATE: Scaling-up
Differentially Private Causal Graph Discovery* (`arXiv:2409.19060v1`):
- `adaptive_privacy_filter_basic_composition`: inhomogeneous adaptive composition across `m`
  steps with history-dependent budgets `(εStep j prevO, δStep j prevO)` bounded uniformly along
  every realized trajectory by `(εTot, δTot)` satisfies `(εTot, δTot)`-DP.
-/

section AdaptivePrivacyFilter

private lemma measurable_prodMk_left_kernel {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {κ : α → Measure γ} (hκ : Measurable κ)
    (hFin : ∀ a, IsFiniteMeasure (κ a)) {S : Set (α × γ)} (hS : MeasurableSet S) :
    Measurable fun a ↦ κ a (Prod.mk a ⁻¹' S) := by
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hs
    classical
    have hEq : (fun a ↦ κ a (Prod.mk a ⁻¹' (A ×ˢ B))) = A.indicator (fun a ↦ κ a B) := by
      ext a; by_cases ha : a ∈ A <;> simp [ha]
    rw [hEq]
    exact ((Measure.measurable_coe hB).comp hκ).indicator hA
  | compl s hs ihs =>
    have hEq : (fun a ↦ κ a (Prod.mk a ⁻¹' sᶜ)) =
        fun a ↦ κ a Set.univ - κ a (Prod.mk a ⁻¹' s) := by
      ext a; have _ := hFin a
      rw [Set.preimage_compl,
        measure_compl (measurable_prodMk_left hs) (measure_ne_top (κ a) _)]
    rw [hEq]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hκ).sub ihs
  | iUnion f hfd hfm ihf =>
    have hEq : (fun a ↦ κ a (Prod.mk a ⁻¹' ⋃ i, f i)) =
        fun a ↦ ∑' i, κ a (Prod.mk a ⁻¹' f i) := by
      ext a; rw [Set.preimage_iUnion, measure_iUnion]
      · exact hfd.mono fun _ _ h ↦ h.preimage _
      · exact fun i ↦ measurable_prodMk_left (hfm i)
    rw [hEq]
    exact Measurable.tsum ihf

private lemma measurable_map_prodMk_kernel {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {κ : α → Measure γ} (hκ : Measurable κ)
    (hFin : ∀ a, IsFiniteMeasure (κ a)) :
    Measurable fun a ↦ (κ a).map (Prod.mk a) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  simp_rw [Measure.map_apply measurable_prodMk_left hS]
  exact measurable_prodMk_left_kernel hκ hFin hS

private def prefixHistory {Y : ℕ → Type*} {m : ℕ} (hist : OrderHistory Y m)
    {j : ℕ} (hj : j ≤ m) : OrderHistory Y j :=
  fun r : Fin j ↦ hist ⟨r.1, Nat.lt_of_lt_of_le r.2 hj⟩

private def reindexHistory {Y : ℕ → Type*} {a b : ℕ} (hab : a = b)
    (hist : OrderHistory Y a) : OrderHistory Y b :=
  fun i : Fin b ↦ hist ⟨i.1, hab ▸ i.2⟩

private lemma measurable_reindexHistory {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)]
    {a b : ℕ} (hab : a = b) : Measurable (reindexHistory (Y := Y) hab) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, hab ▸ i.2⟩ : Fin a)

private lemma composeAdaptiveOrders_reindex {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) {a b : ℕ} (hab : a = b) :
    composeAdaptiveOrders Y b M D =
      (composeAdaptiveOrders Y a M D).map (reindexHistory hab) := by
  subst hab
  have hid : reindexHistory (Y := Y) (rfl : a = a) = id := by ext hist i; rfl
  rw [hid, Measure.map_id]

private lemma isProbabilityMeasure_composeAdaptiveOrders_fixed {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) (k : ℕ)
    (hMm : ∀ j < k, Measurable (M j D))
    (hProb : ∀ j < k, ∀ prevO, IsProbabilityMeasure (M j D prevO)) :
    IsProbabilityMeasure (composeAdaptiveOrders Y k M D) := by
  have heq : composeAdaptiveOrders Y k M D =
      composeAdaptiveOrders Y k (fun j _ prev ↦ M j D prev) D := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [composeAdaptiveOrders_succ, composeAdaptiveOrders_succ,
        ih (fun j hj ↦ hMm j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ hProb j (Nat.lt_succ_of_lt hj))]
  rw [heq]
  exact isProbabilityMeasure_composeAdaptiveOrders Y k (fun j _ prev ↦ M j D prev)
    (fun j hj _ ↦ hMm j hj) (fun j hj _ prev ↦ hProb j hj prev) D

private noncomputable def tailCompose {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) : (k r : ℕ) → OrderHistory Y k → Measure (OrderHistory Y (k + r))
  | k, 0, prev => Measure.dirac prev
  | k, r + 1, prev =>
    have hkr : (k + 1) + r = k + (r + 1) := by omega
    (M k D prev).bind fun y ↦
      (tailCompose Y M D (k + 1) r
        (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)).map
        (reindexHistory hkr)

private lemma measurable_finSnoc_of_measurable {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)]
    {k : ℕ} (prev : OrderHistory Y k) :
    Measurable (fun y : Y k ↦
      (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y : OrderHistory Y (k + 1))) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.snoc_last]; exact measurable_id
  · intro j; simp only [Fin.snoc_castSucc]; exact measurable_const

private lemma measurable_finSnoc_pair_dep {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)]
    {k : ℕ} :
    Measurable (fun p : OrderHistory Y k × Y k ↦
      (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) p.1 p.2 : OrderHistory Y (k + 1))) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · intro j; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

private lemma measurable_tailCompose {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) :
    ∀ (r k : ℕ) (_hMm : ∀ j, k ≤ j → j < k + r → Measurable (M j D))
      (_hProb : ∀ j, k ≤ j → j < k + r → ∀ prevO, IsProbabilityMeasure (M j D prevO)),
      Measurable (tailCompose Y M D k r)
  | 0, k, _, _ => Measure.measurable_dirac
  | r + 1, k, hMm, hProb => by
    have hkr : (k + 1) + r = k + (r + 1) := by omega
    have hm_tail := measurable_tailCompose Y M D r (k + 1)
      (fun j h1 h2 ↦ hMm j (by omega) (by omega))
      (fun j h1 h2 ↦ hProb j (by omega) (by omega))
    have hm_snoc_tail : ∀ prev : OrderHistory Y k,
        Measurable (fun y : Y k ↦
          (tailCompose Y M D (k + 1) r
            (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)).map
            (reindexHistory hkr)) := fun prev ↦
      (Measure.measurable_map _ (measurable_reindexHistory hkr)).comp
        (hm_tail.comp (measurable_finSnoc_of_measurable prev))
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have heq :
        (fun prev : OrderHistory Y k ↦ tailCompose Y M D k (r + 1) prev E) =
          fun prev : OrderHistory Y k ↦
            ∫⁻ y : Y k,
              ((tailCompose Y M D (k + 1) r
                (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)).map
                (reindexHistory hkr)) E ∂(M k D prev) := by
      ext prev; simp only [tailCompose]
      exact Measure.bind_apply hE (hm_snoc_tail prev).aemeasurable
    rw [heq]
    let K0 : Kernel (OrderHistory Y k) (Y k) := ⟨M k D, hMm k le_rfl (by omega)⟩
    have _ : IsMarkovKernel K0 := ⟨fun prev ↦ hProb k le_rfl (by omega) prev⟩
    have hm_prod :
        Measurable (Function.uncurry fun (prev : OrderHistory Y k) (y : Y k) ↦
          ((tailCompose Y M D (k + 1) r
            (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)).map
            (reindexHistory hkr)) E) :=
      (Measure.measurable_coe hE).comp
        ((Measure.measurable_map _ (measurable_reindexHistory hkr)).comp
          (hm_tail.comp measurable_finSnoc_pair_dep))
    exact hm_prod.lintegral_kernel_prod_right (κ := K0)

private lemma isProbabilityMeasure_tailCompose {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) :
    ∀ (r k : ℕ) (_hMm : ∀ j, k ≤ j → j < k + r → Measurable (M j D))
      (_hProb : ∀ j, k ≤ j → j < k + r → ∀ prevO, IsProbabilityMeasure (M j D prevO))
      (prev : OrderHistory Y k),
      IsProbabilityMeasure (tailCompose Y M D k r prev)
  | 0, k, _, _, prev => by simp only [tailCompose]; infer_instance
  | r + 1, k, hMm, hProb, prev => by
    have hkr : (k + 1) + r = k + (r + 1) := by omega
    have hMm_tail : ∀ j, k + 1 ≤ j → j < (k + 1) + r → Measurable (M j D) :=
      fun j h1 h2 ↦ hMm j (by omega) (by omega)
    have hProb_tail : ∀ j, k + 1 ≤ j → j < (k + 1) + r → ∀ prevO,
        IsProbabilityMeasure (M j D prevO) := fun j h1 h2 ↦ hProb j (by omega) (by omega)
    have hm_tail := measurable_tailCompose Y M D r (k + 1) hMm_tail hProb_tail
    have hm_snoc_tail :
        Measurable (fun y : Y k ↦
          (tailCompose Y M D (k + 1) r
            (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)).map
            (reindexHistory hkr)) :=
      (Measure.measurable_map _ (measurable_reindexHistory hkr)).comp
        (hm_tail.comp (measurable_finSnoc_of_measurable prev))
    have _ := hProb k le_rfl (by omega) prev
    refine ⟨?_⟩
    simp only [tailCompose]
    rw [Measure.bind_apply MeasurableSet.univ hm_snoc_tail.aemeasurable]
    have huniv : ∀ y : Y k,
        ((tailCompose Y M D (k + 1) r
          (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)).map
          (reindexHistory hkr)) Set.univ = 1 := fun y ↦ by
      have _ := isProbabilityMeasure_tailCompose Y M D r (k + 1) hMm_tail hProb_tail
        (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)
      rw [Measure.map_apply (measurable_reindexHistory hkr) MeasurableSet.univ]; simp
    simp [huniv]

private lemma composeAdaptiveOrders_eq_bind_tailCompose {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) :
    ∀ (r k : ℕ) (_hMm : ∀ j < k + r, Measurable (M j D))
      (_hProb : ∀ j < k + r, ∀ prevO, IsProbabilityMeasure (M j D prevO)),
      composeAdaptiveOrders Y (k + r) M D =
        (composeAdaptiveOrders Y k M D).bind (tailCompose Y M D k r)
  | 0, k, hMm, hProb => by
    have _ := isProbabilityMeasure_composeAdaptiveOrders_fixed Y M D k
      (fun j hj ↦ hMm j (by omega)) (fun j hj ↦ hProb j (by omega))
    simp [tailCompose]
  | r + 1, k, hMm, hProb => by
    have hkr : (k + 1) + r = k + (r + 1) := by omega
    have hMm_tail : ∀ j, k + 1 ≤ j → j < (k + 1) + r → Measurable (M j D) :=
      fun j h1 h2 ↦ hMm j (by omega)
    have hProb_tail : ∀ j, k + 1 ≤ j → j < (k + 1) + r → ∀ prevO,
        IsProbabilityMeasure (M j D prevO) := fun j h1 h2 ↦ hProb j (by omega)
    have hm_tail := measurable_tailCompose Y M D r (k + 1) hMm_tail hProb_tail
    have hm_snoc := measurable_map_finSnoc (hMm k (by omega)) (hProb k (by omega))
    have hm_unshifted : Measurable (fun prev : OrderHistory Y k ↦
        (M k D prev).bind fun y ↦
          tailCompose Y M D (k + 1) r
            (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)) := by
      refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
      have heq :
          (fun prev : OrderHistory Y k ↦
            ((M k D prev).bind fun y ↦
              tailCompose Y M D (k + 1) r
                (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)) E) =
          fun prev : OrderHistory Y k ↦
            ∫⁻ y : Y k,
              tailCompose Y M D (k + 1) r
                (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y) E ∂(M k D prev) := by
        ext prev
        exact Measure.bind_apply hE
          (hm_tail.comp (measurable_finSnoc_of_measurable prev)).aemeasurable
      rw [heq]
      let K0 : Kernel (OrderHistory Y k) (Y k) := ⟨M k D, hMm k (by omega)⟩
      have _ : IsMarkovKernel K0 := ⟨fun prev ↦ hProb k (by omega) prev⟩
      have hm_prod :
          Measurable (Function.uncurry fun (prev : OrderHistory Y k) (y : Y k) ↦
            tailCompose Y M D (k + 1) r
              (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y) E) :=
        (Measure.measurable_coe hE).comp (hm_tail.comp measurable_finSnoc_pair_dep)
      exact hm_prod.lintegral_kernel_prod_right (κ := K0)
    have hassoc :
        composeAdaptiveOrders Y ((k + 1) + r) M D =
          (composeAdaptiveOrders Y k M D).bind fun prev ↦
            (M k D prev).bind fun y ↦
              tailCompose Y M D (k + 1) r
                (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y) := by
      rw [composeAdaptiveOrders_eq_bind_tailCompose Y M D r (k + 1)
        (fun j hj ↦ hMm j (by omega)) (fun j hj ↦ hProb j (by omega)),
        composeAdaptiveOrders_succ,
        Measure.bind_bind hm_snoc.aemeasurable hm_tail.aemeasurable]
      congr 1; funext prev
      rw [Measure.bind_map (measurable_finSnoc_of_measurable prev).aemeasurable
        hm_tail.aemeasurable]
    rw [composeAdaptiveOrders_reindex Y M D hkr, hassoc,
      Measure.map_bind hm_unshifted.aemeasurable (measurable_reindexHistory hkr).aemeasurable]
    congr 1; funext prev
    have hm_inner : Measurable (fun y : Y k ↦
        tailCompose Y M D (k + 1) r
          (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)) :=
      hm_tail.comp (measurable_finSnoc_of_measurable prev)
    simp only [tailCompose]
    exact Measure.map_bind hm_inner.aemeasurable (measurable_reindexHistory hkr).aemeasurable

private lemma sum_step_snoc {Y : ℕ → Type*} (fStep : (j : ℕ) → OrderHistory Y j → ℝ)
    {k : ℕ} (prev : OrderHistory Y k) (y : Y k) :
    let snocPrev : OrderHistory Y (k + 1) :=
      Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y
    ∑ j : Fin (k + 1), fStep j.1 (prefixHistory snocPrev (Nat.le_of_lt j.2)) =
      (∑ j : Fin k, fStep j.1 (prefixHistory prev (Nat.le_of_lt j.2))) + fStep k prev := by
  intro snocPrev
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp : prefixHistory snocPrev (Nat.le_of_lt j.castSucc.2) =
        prefixHistory prev (Nat.le_of_lt j.2) := by
      ext i; dsimp [prefixHistory, snocPrev]
      exact Fin.snoc_castSucc (α := fun a : Fin (k + 1) ↦ Y a.1) y prev
        ⟨i.1, Nat.lt_trans i.2 j.2⟩
    simp only [Fin.val_castSucc, hp]
  · have hp_last : prefixHistory snocPrev (Nat.le_of_lt (Fin.last k).2) = prev := by
      ext i; dsimp [prefixHistory, snocPrev]
      exact Fin.snoc_castSucc (α := fun a : Fin (k + 1) ↦ Y a.1) y prev i
    simp only [Fin.val_last, hp_last]

private lemma tailCompose_succ_eq_map_bind_prod {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) (k r : ℕ) (prev : OrderHistory Y k)
    (hMm_tail : ∀ j, k + 1 ≤ j → j < (k + 1) + r → Measurable (M j D))
    (hProb_tail : ∀ j, k + 1 ≤ j → j < (k + 1) + r → ∀ prevO,
      IsProbabilityMeasure (M j D prevO)) :
    let hkr : (k + 1) + r = k + (r + 1) := by omega
    (((M k D prev).bind fun y ↦
        (tailCompose Y M D (k + 1) r
          (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)).map (Prod.mk y)).map
      ((reindexHistory (Y := Y) hkr) ∘ Prod.snd)) =
    tailCompose Y M D k (r + 1) prev := by
  intro _hkr
  have hkr : (k + 1) + r = k + (r + 1) := by omega
  have hm_tail := measurable_tailCompose Y M D r (k + 1) hMm_tail hProb_tail
  have hm_snoc_tail : Measurable (fun y : Y k ↦
      tailCompose Y M D (k + 1) r
        (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)) :=
    hm_tail.comp (measurable_finSnoc_of_measurable prev)
  have hProb_snoc : ∀ y : Y k, IsProbabilityMeasure
      (tailCompose Y M D (k + 1) r
        (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)) := fun y ↦
    isProbabilityMeasure_tailCompose Y M D r (k + 1) hMm_tail hProb_tail _
  have hm_prod := measurable_map_prodMk_kernel hm_snoc_tail
    (fun y ↦ by have _ := hProb_snoc y; infer_instance)
  simp only [tailCompose]
  rw [Measure.map_bind hm_prod.aemeasurable
    ((measurable_reindexHistory hkr).comp measurable_snd).aemeasurable]
  congr 1; funext y
  have _ := hProb_snoc y
  rw [Measure.map_map ((measurable_reindexHistory hkr).comp measurable_snd) measurable_prodMk_left]
  rfl

private lemma tailCompose_approxIndistinguishable {Z : Type*} {n m : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    {εStep δStep : (j : ℕ) → OrderHistory Y j → ℝ}
    {εTot δTot : ℝ}
    (hMm : ∀ j < m, ∀ D, Measurable (M j D))
    (hProb : ∀ j < m, ∀ D prevO, IsProbabilityMeasure (M j D prevO))
    (hDP : ∀ j < m, ∀ prevO,
      IsApproxDPMechanism (fun D ↦ M j D prevO) (εStep j prevO) (δStep j prevO))
    (hεNonneg : ∀ j < m, ∀ prevO, 0 ≤ εStep j prevO)
    (hδNonneg : ∀ j < m, ∀ prevO, 0 ≤ δStep j prevO)
    (hεTotNonneg : 0 ≤ εTot) (hδTotNonneg : 0 ≤ δTot)
    (hεBudget : ∀ hist : OrderHistory Y m,
      ∑ j : Fin m, εStep j.1 (prefixHistory hist (Nat.le_of_lt j.2)) ≤ εTot)
    (hδBudget : ∀ hist : OrderHistory Y m,
      ∑ j : Fin m, δStep j.1 (prefixHistory hist (Nat.le_of_lt j.2)) ≤ δTot)
    (hist₀ : OrderHistory Y m)
    {D D' : Fin n → Z} (hAdj : AdjacentDatasets D D') :
    ∀ (r k : ℕ) (_hkr : k + r ≤ m) (prev : OrderHistory Y k),
      IsApproxIndistinguishable
        (εTot - ∑ j : Fin k, εStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)))
        (δTot - ∑ j : Fin k, δStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)))
        (tailCompose Y M D k r prev) (tailCompose Y M D' k r prev)
  | 0, k, hkr, prev => by
    let fullHist : OrderHistory Y m :=
      fun i : Fin m ↦ if hi : i.1 < k then prev ⟨i.1, hi⟩ else hist₀ i
    have hpref : ∀ j : Fin k,
        prefixHistory prev (Nat.le_of_lt j.2) =
          prefixHistory fullHist (Nat.le_of_lt (Nat.lt_of_lt_of_le j.2 hkr)) := by
      intro j; ext r; simp [prefixHistory, fullHist, Nat.lt_trans r.2 j.2]
    have hsum_le : ∀ (fStep : (j : ℕ) → OrderHistory Y j → ℝ) (B : ℝ),
        (∀ j < m, ∀ prevO, 0 ≤ fStep j prevO) →
        (∀ hist : OrderHistory Y m,
          ∑ j : Fin m, fStep j.1 (prefixHistory hist (Nat.le_of_lt j.2)) ≤ B) →
        ∑ j : Fin k, fStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)) ≤ B := by
      intro fStep B hfNonneg hfBud
      have hcast :
          ∑ j : Fin k, fStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)) =
            ∑ j ∈ Finset.univ.image (Fin.castLE hkr),
              fStep j.1 (prefixHistory fullHist (Nat.le_of_lt j.2)) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hkr h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hpref j]; rfl
      rw [hcast]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ _ ↦ Finset.mem_univ _) (fun i _ _ ↦ hfNonneg i.1 i.2 _)).trans (hfBud fullHist)
    simp only [tailCompose]
    exact isApproxIndistinguishable_refl (Measure.dirac prev)
      (sub_nonneg.mpr (hsum_le εStep εTot hεNonneg hεBudget))
      (sub_nonneg.mpr (hsum_le δStep δTot hδNonneg hδBudget))
  | r + 1, k, hkr, prev => by
    have hMm_tail_D : ∀ j, k + 1 ≤ j → j < (k + 1) + r → Measurable (M j D) :=
      fun j h1 h2 ↦ hMm j (by omega) D
    have hMm_tail_D' : ∀ j, k + 1 ≤ j → j < (k + 1) + r → Measurable (M j D') :=
      fun j h1 h2 ↦ hMm j (by omega) D'
    have hProb_tail_D : ∀ j, k + 1 ≤ j → j < (k + 1) + r → ∀ prevO,
        IsProbabilityMeasure (M j D prevO) := fun j h1 h2 ↦ hProb j (by omega) D
    have hProb_tail_D' : ∀ j, k + 1 ≤ j → j < (k + 1) + r → ∀ prevO,
        IsProbabilityMeasure (M j D' prevO) := fun j h1 h2 ↦ hProb j (by omega) D'
    have hm_tail_D := measurable_tailCompose Y M D r (k + 1) hMm_tail_D hProb_tail_D
    have hm_tail_D' := measurable_tailCompose Y M D' r (k + 1) hMm_tail_D' hProb_tail_D'
    have _ := hProb k (by omega) D prev
    have _ := hProb k (by omega) D' prev
    have h1 : IsApproxIndistinguishable (εStep k prev) (δStep k prev)
        (M k D prev) (M k D' prev) :=
      ((isDifferentiallyPrivate_iff _ _ _).mp
        ((isApproxDPMechanism_iff _ _ _).mp (hDP k (by omega) prev))) D D' hAdj
    have h2 : ∀ y : Y k,
        IsApproxIndistinguishable
          (εTot - ∑ j : Fin k, εStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)) - εStep k prev)
          (δTot - ∑ j : Fin k, δStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)) - δStep k prev)
          (tailCompose Y M D (k + 1) r
            (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y))
          (tailCompose Y M D' (k + 1) r
            (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)) := fun y ↦ by
      have hih := tailCompose_approxIndistinguishable Y M hMm hProb hDP
        hεNonneg hδNonneg hεTotNonneg hδTotNonneg hεBudget hδBudget hist₀ hAdj
        r (k + 1) (by omega)
        (Fin.snoc (α := fun i : Fin (k + 1) ↦ Y i.1) prev y)
      rw [sum_step_snoc εStep prev y, sum_step_snoc δStep prev y, ← sub_sub, ← sub_sub] at hih
      exact hih
    have hbind := h1.bindProd_of_isProbabilityMeasure
      (hm_tail_D.comp (measurable_finSnoc_of_measurable prev)).aemeasurable
      (hm_tail_D'.comp (measurable_finSnoc_of_measurable prev)).aemeasurable
      (fun y ↦ isProbabilityMeasure_tailCompose Y M D r (k + 1) hMm_tail_D hProb_tail_D _)
      (fun y ↦ isProbabilityMeasure_tailCompose Y M D' r (k + 1) hMm_tail_D' hProb_tail_D' _)
      h2
    have hstep_idx : (k + 1) + r = k + (r + 1) := by omega
    have hmap := hbind.map ((measurable_reindexHistory (Y := Y) hstep_idx).comp measurable_snd)
    dsimp only [Function.comp_apply] at hmap
    rw [tailCompose_succ_eq_map_bind_prod Y M D k r prev hMm_tail_D hProb_tail_D,
      tailCompose_succ_eq_map_bind_prod Y M D' k r prev hMm_tail_D' hProb_tail_D'] at hmap
    have hε_eq :
        εStep k prev +
            (εTot - ∑ j : Fin k, εStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)) -
              εStep k prev) =
          εTot - ∑ j : Fin k, εStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)) := by ring
    have hδ_eq :
        δStep k prev +
            (δTot - ∑ j : Fin k, δStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)) -
              δStep k prev) =
          δTot - ∑ j : Fin k, δStep j.1 (prefixHistory prev (Nat.le_of_lt j.2)) := by ring
    rwa [hε_eq, hδ_eq] at hmap

/-- **Adaptive Privacy-Filter / Trajectory-Bounded Basic Composition** (Rogers et al. 2016;
Bhattacharjee and Tandon 2024, Section 3.1, `main.tex:229, 293–310`):
if `m` sequential adaptive mechanisms `M_0, ..., M_{m-1}` satisfy history-dependent
`(εStep j prevO, δStep j prevO)`-differential privacy and along every realized trajectory
`hist : OrderHistory Y m` the cumulative budgets satisfy `∑ j < m, εStep j (prefix_j hist) ≤ εTot`
and `∑ j < m, δStep j (prefix_j hist) ≤ δTot`, then `composeAdaptiveOrders Y m M` satisfies
`(εTot, δTot)`-differential privacy. -/
theorem adaptive_privacy_filter_basic_composition
    {Z : Type*} {n m : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    {εStep δStep : (j : ℕ) → OrderHistory Y j → ℝ}
    {εTot δTot : ℝ}
    (hMm : ∀ j < m, ∀ D, Measurable (M j D))
    (hProb : ∀ j < m, ∀ D prevO, IsProbabilityMeasure (M j D prevO))
    (hDP : ∀ j < m, ∀ prevO,
      IsApproxDPMechanism (fun D ↦ M j D prevO) (εStep j prevO) (δStep j prevO))
    (hεNonneg : ∀ j < m, ∀ prevO, 0 ≤ εStep j prevO)
    (hδNonneg : ∀ j < m, ∀ prevO, 0 ≤ δStep j prevO)
    (hεTotNonneg : 0 ≤ εTot)
    (hδTotNonneg : 0 ≤ δTot)
    (hεBudget : ∀ hist : OrderHistory Y m,
      ∑ j : Fin m, εStep j.1 (fun r : Fin j.1 ↦ hist ⟨r.1, Nat.lt_trans r.2 j.2⟩) ≤ εTot)
    (hδBudget : ∀ hist : OrderHistory Y m,
      ∑ j : Fin m, δStep j.1 (fun r : Fin j.1 ↦ hist ⟨r.1, Nat.lt_trans r.2 j.2⟩) ≤ δTot) :
    IsApproxDPMechanism (composeAdaptiveOrders Y m M) εTot δTot := by
  rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
  intro D D' hAdj
  have hP := isProbabilityMeasure_composeAdaptiveOrders Y m M hMm hProb D
  have hQ := isProbabilityMeasure_composeAdaptiveOrders Y m M hMm hProb D'
  have hne : Nonempty (OrderHistory Y m) := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have h1 : (composeAdaptiveOrders Y m M D) Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set (OrderHistory Y m)), measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨hist₀⟩ := hne
  let emptyHist : OrderHistory Y 0 := fun r : Fin 0 ↦ Fin.elim0 r
  have htail := tailCompose_approxIndistinguishable Y M hMm hProb hDP
    hεNonneg hδNonneg hεTotNonneg hδTotNonneg hεBudget hδBudget hist₀ hAdj
    m 0 (by omega) emptyHist
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at htail
  have hmap := htail.map (measurable_reindexHistory (Y := Y) (zero_add m))
  have heq : ∀ D₀ : Fin n → Z,
      composeAdaptiveOrders Y m M D₀ =
        (tailCompose Y M D₀ 0 m emptyHist).map (reindexHistory (zero_add m)) := by
    intro D₀
    have hb := composeAdaptiveOrders_eq_bind_tailCompose Y M D₀ m 0
      (fun j hj ↦ hMm j (by omega) D₀) (fun j hj ↦ hProb j (by omega) D₀)
    have hdir : tailCompose Y M D₀ 0 m emptyHist = composeAdaptiveOrders Y (0 + m) M D₀ := by
      rw [hb, composeAdaptiveOrders_zero, Measure.dirac_bind
        (measurable_tailCompose Y M D₀ m 0
          (fun j _ hj ↦ hMm j (by omega) D₀)
          (fun j _ hj ↦ hProb j (by omega) D₀))]
    rw [hdir, ← composeAdaptiveOrders_reindex Y M D₀ (zero_add m)]
  rwa [← heq D, ← heq D'] at hmap

end AdaptivePrivacyFilter

end

end Papers.arxiv_2409_19060
