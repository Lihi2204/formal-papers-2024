module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11314.SpdeAdjoints

/-!
# Explicit Formulae for the Linares–Otto–Tempelmayr SPDE Coproduct `Δ`

Formalization of Section 5.2 (`\label{LOT_SPDE}` and `\label{LOT_SPDE_A}`) of Y. Bruned and Y.
Hou, *Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314`), under standard
Lean axioms:

1. **BHZ bigrading and combinatorial finiteness boxes**:
   `spdeBigradingDeg1`, `spdeBigradingDeg2`, `spdeForestNBigrading1`, `spdePopulatedLe`,
   `spdeAdmissibleForests`, `spdeLotTargetBox`, `mem_support_spdeForestAdjOp_mem_spdeLotTargetBox`,
   `spdePair_spdeForestDerivOp_eq_zero_of_notMem_targetBox`, and
   `spdePair_spdePartialPow_eq_zero_of_lt_k`.
2. **SPDE LOT coproduct (`\eqref{SPDE_coproduct_BCK_1}` and `\eqref{SPDE_coproduct_BCK_2}`)**:
   `spdePrimForest`, `spdeStarTwoPair`, `spdeLotCoeff`, `spdeLotCoeffAlt`,
   `spdeLotCoeff_eq_spdeLotCoeffAlt`, `spdeLotBox`, `spdeLotBoxAlt`,
   `spdeLotBox_eq_spdeLotBoxAlt`, stabilization and `spdeStarTwoPair` duality,
   `spdeLotSpanSet`, `spdeTensorPair_eq_zero_of_forall`, and span uniqueness
   `spdeLotBox_eq_of_tensorPair_eq`.
-/

public section

namespace Papers.arxiv_2405_11314.Spde

open MvPolynomial
open scoped TensorProduct

/-! ### 1. Private Combinatorial Helpers and Coordinate Accounting -/

section PrivateHelpers

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) : (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, Finset.sum_insert hi, ih]

private lemma sum_single_inj_apply {ι α : Type*} [Fintype ι] [DecidableEq α]
    (emb : ι → α) (hemb : Function.Injective emb) (g : ι → ℕ) (a : α) :
    (∑ i : ι, Finsupp.single (emb i) (g i)) a =
      if h : ∃ i, emb i = a then g h.choose else 0 := by
  classical rw [finsupp_finset_sum_apply]; split_ifs with ha
  · rw [Finset.sum_eq_single ha.choose (fun j _ hj ↦ Finsupp.single_eq_of_ne fun h ↦
      hj (hemb (h.symm.trans ha.choose_spec.symm))) (fun h ↦ absurd (Finset.mem_univ _) h),
      ha.choose_spec, Finsupp.single_eq_same]
  · exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne fun h ↦ ha ⟨j, h.symm⟩

private lemma spdeNorm_mono {L : Type*} {d : ℕ} {α β : (L × CanonWord d) →₀ ℕ} (h : α ≤ β) :
    spdeNorm α ≤ spdeNorm β := by
  rw [spdeNorm_def, spdeNorm_def, Finsupp.degree_apply, Finsupp.degree_apply]
  exact (Finset.sum_le_sum fun x _ ↦ h x).trans
    (Finset.sum_le_sum_of_subset (Finsupp.support_mono h))

private lemma le_spdeNorm_of_mem {L : Type*} {d : ℕ} {β : (L × CanonWord d) →₀ ℕ}
    (x : L × CanonWord d) : β x ≤ spdeNorm β := by
  rw [spdeNorm_def]; exact Finsupp.le_degree x β

private lemma spdeCoordB_def {L : Type*} {d : ℕ} (i : Fin (d + 1)) (γ : (L × CanonWord d) →₀ ℕ) :
    spdeCoordB i γ = γ.sum fun x r ↦ r * x.2.1 i := rfl

private lemma spdeCoordB_zero {L : Type*} {d : ℕ} (i : Fin (d + 1)) :
    spdeCoordB i (0 : (L × CanonWord d) →₀ ℕ) = 0 := Finsupp.sum_zero_index

private lemma spdeCoordB_add {L : Type*} {d : ℕ} (i : Fin (d + 1))
    (α β : (L × CanonWord d) →₀ ℕ) :
    spdeCoordB i (α + β) = spdeCoordB i α + spdeCoordB i β :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma spdeCoordB_single {L : Type*} {d : ℕ} (i : Fin (d + 1))
    (x : L × CanonWord d) (r : ℕ) :
    spdeCoordB i (Finsupp.single x r) = r * x.2.1 i :=
  Finsupp.sum_single_index (zero_mul _)

private lemma spdeCoordB_mono {L : Type*} {d : ℕ} (i : Fin (d + 1))
    {α β : (L × CanonWord d) →₀ ℕ} (h : α ≤ β) : spdeCoordB i α ≤ spdeCoordB i β := by
  rw [← add_tsub_cancel_of_le h, spdeCoordB_add]; exact Nat.le_add_right _ _

private lemma le_spdeCoordB_of_mem {L : Type*} {d : ℕ} {β : (L × CanonWord d) →₀ ℕ}
    {x : L × CanonWord d} (hx : x ∈ β.support) (i : Fin (d + 1)) :
    x.2.1 i ≤ spdeCoordB i β := by
  have hxpos : 1 ≤ β x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
  rw [spdeCoordB_def, Finsupp.sum]
  exact (Nat.le_mul_of_pos_left _ hxpos).trans
    (Finset.single_le_sum (f := fun y ↦ β y * y.2.1 i) (fun _ _ ↦ Nat.zero_le _) hx)

private lemma mem_support_linearMap_apply {σ R : Type*} [CommSemiring R]
    (T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) {p : MvPolynomial σ R} {γ : σ →₀ ℕ}
    (hγ : γ ∈ (T p).support) : ∃ δ ∈ p.support, γ ∈ (T (monomial δ (p.coeff δ))).support := by
  classical
  have hp : T p = ∑ δ ∈ p.support, T (monomial δ (p.coeff δ)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hp] at hγ; exact Finset.mem_biUnion.mp (support_sum hγ)

private lemma eq_of_mem_support_shiftAdj {σ R : Type*} [CommSemiring R] {w b : R} {x y : σ}
    {β γ : σ →₀ ℕ} (hγ : γ ∈ (elementaryShiftAdjoint w x y (monomial β b)).support) :
    0 < β y ∧ γ = β - Finsupp.single y 1 + Finsupp.single x 1 := by
  classical
  rw [elementaryShiftAdjoint_monomial] at hγ; split_ifs at hγ with hpos
  · exact ⟨hpos, Finset.mem_singleton.mp (support_monomial_subset hγ)⟩
  · simp at hγ

private lemma spdeCoordB_sub_single_add_le {L : Type*} {d : ℕ} (i : Fin (d + 1))
    {δ : (L × CanonWord d) →₀ ℕ} {x y : L × CanonWord d} (hx : 0 < δ x) {c : ℕ}
    (hxy : y.2.1 i ≤ x.2.1 i + c) :
    spdeCoordB i (δ - Finsupp.single x 1 + Finsupp.single y 1) ≤ spdeCoordB i δ + c := by
  have hle : Finsupp.single x 1 ≤ δ := Finsupp.single_le_iff.mpr hx
  have hsplit := congrArg (spdeCoordB i) (tsub_add_cancel_of_le hle).symm
  rw [spdeCoordB_add, spdeCoordB_single, one_mul] at hsplit
  rw [spdeCoordB_add, spdeCoordB_single, one_mul, hsplit]; omega

private lemma support_sub_single_add_subset {α : Type*}
    {δ : α →₀ ℕ} {x y z : α} (hz : z ∈ (δ - Finsupp.single x 1 + Finsupp.single y 1).support) :
    z ∈ δ.support ∨ z = y := by
  classical
  by_cases hzy : z = y
  · exact Or.inr hzy
  · left; rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne hzy, add_zero] at hz
    exact Finsupp.mem_support_iff.mpr fun h0 ↦ hz (by rw [h0, zero_tsub])

private lemma noncommProd_commute_of {M ι : Type*} [Monoid M] (f : ι → M)
    (hcomm : ∀ i j, Commute (f i) (f j)) (s : Finset ι)
    {hs : Set.Pairwise ↑s (Function.onFun Commute f)} (a : ι) :
    Commute (f a) (s.noncommProd f hs) := by
  induction s using Finset.cons_induction_on with
  | empty => exact Commute.one_right (f a)
  | cons x s hx ih =>
    rw [Finset.noncommProd_cons]
    exact (hcomm a x).mul_right ih

private lemma noncommProd_univ_apply_eq_zero_of_erase {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : Fin (d + 1) → MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R)
    (hcomm : ∀ a b, Commute (f a) (f b))
    (hc : Set.Pairwise ↑(Finset.univ : Finset (Fin (d + 1))) (Function.onFun Commute f))
    (i : Fin (d + 1)) (x : MvPolynomial (L × CanonWord d) R) (hfx : f i x = 0) :
    Finset.univ.noncommProd f hc x = 0 := by
  have he : Set.Pairwise ↑((Finset.univ : Finset (Fin (d + 1))).erase i)
      (Function.onFun Commute f) := fun a _ b _ _ ↦ hcomm a b
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i) f hc he,
    (noncommProd_commute_of f hcomm ((Finset.univ : Finset (Fin (d + 1))).erase i)
      (hs := he) i).eq,
    mul_apply_eq_comp, hfx, map_zero]

private lemma spdePartialAdjPow_eq_noncommProd {L R : Type*} [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ)
    (hcomm : Set.Pairwise ↑(Finset.univ : Finset (Fin (d + 1)))
      (Function.onFun Commute fun j ↦ spdePartialAdj L R j ^ k j) :=
        fun a _ b _ _ ↦ Commute.pow_pow (commute_spdePartialAdj a b) _ _) :
    spdePartialAdjPow L R k =
      Finset.univ.noncommProd (fun j ↦ spdePartialAdj L R j ^ k j) hcomm := by
  have hcomm_list : Set.Pairwise ↑((List.finRange (d + 1)).toFinset)
      (Function.onFun Commute fun j ↦ spdePartialAdj L R j ^ k j) :=
    fun a _ b _ _ ↦ Commute.pow_pow (commute_spdePartialAdj a b) _ _
  rw [spdePartialAdjPow_def]
  refine (Finset.noncommProd_toFinset _ _ hcomm_list (List.nodup_finRange _)).symm.trans ?_
  exact Finset.noncommProd_congr (by ext; simp) (fun _ _ ↦ rfl) hcomm_list

private lemma spdePartialPow_eq_noncommProd {L R : Type*} [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ)
    (hcomm : Set.Pairwise ↑(Finset.univ : Finset (Fin (d + 1)))
      (Function.onFun Commute fun j ↦ (spdePartial L R j).toLinearMap ^ k j) :=
        fun a _ b _ _ ↦ Commute.pow_pow (LinearMap.ext fun p ↦ spdePartial_comm L R a b p) _ _) :
    spdePartialPow L R k =
      Finset.univ.noncommProd (fun j ↦ (spdePartial L R j).toLinearMap ^ k j) hcomm := by
  have hcomm_list : Set.Pairwise ↑((List.finRange (d + 1)).toFinset)
      (Function.onFun Commute fun j ↦ (spdePartial L R j).toLinearMap ^ k j) :=
    fun a _ b _ _ ↦ Commute.pow_pow (LinearMap.ext fun p ↦ spdePartial_comm L R a b p) _ _
  rw [spdePartialPow_def]
  refine (Finset.noncommProd_toFinset _ _ hcomm_list (List.nodup_finRange _)).symm.trans ?_
  exact Finset.noncommProd_congr (by ext; simp) (fun _ _ ↦ rfl) hcomm_list

private lemma spdeCoordB_of_mem_support_spdePartialAdj {L R : Type*} [CommSemiring R] {d : ℕ}
    (j i : Fin (d + 1)) {δ γ : (L × CanonWord d) →₀ ℕ} {b : R}
    (hγ : γ ∈ (spdePartialAdj L R j (monomial δ b)).support) :
    spdeCoordB i γ ≤ spdeCoordB i δ ∧
      (∀ z ∈ γ.support, ∃ y ∈ δ.support, z.1 = y.1 ∧ z.2.2 ≤ y.2.2) := by
  classical
  rw [spdePartialAdj_monomial] at hγ
  obtain ⟨x, hx, hγx⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨hxpos, rfl⟩ := eq_of_mem_support_shiftAdj hγx
  refine ⟨?_, fun z hz ↦ ?_⟩
  · simpa using spdeCoordB_sub_single_add_le i (y := (x.1, (x.2.1 - Pi.single j 1, x.2.2)))
      hxpos (c := 0) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
  · rcases support_sub_single_add_subset hz with hzd | rfl
    · exact ⟨z, hzd, rfl, le_rfl⟩
    · exact ⟨x, (Finset.mem_filter.mp hx).1, rfl, le_rfl⟩

private lemma spdeCoordB_of_mem_support_spdePartialAdj_eq {L R : Type*} [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) {δ γ : (L × CanonWord d) →₀ ℕ} {b : R}
    (hγ : γ ∈ (spdePartialAdj L R i (monomial δ b)).support) :
    spdeCoordB i γ + 1 = spdeCoordB i δ := by
  classical
  rw [spdePartialAdj_monomial] at hγ
  obtain ⟨x, hx, hγx⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨hxpos, rfl⟩ := eq_of_mem_support_shiftAdj hγx
  have hxi : 0 < x.2.1 i := (Finset.mem_filter.mp hx).2
  have hle : Finsupp.single x 1 ≤ δ := Finsupp.single_le_iff.mpr hxpos
  have hsplit := congrArg (spdeCoordB i) (tsub_add_cancel_of_le hle).symm
  rw [spdeCoordB_add, spdeCoordB_single, one_mul] at hsplit
  rw [spdeCoordB_add, spdeCoordB_single, one_mul, hsplit]
  simp only [Pi.sub_apply, Pi.single_eq_same]; omega

private lemma spdeCoordB_of_mem_support_spdePartialAdjPow {L R : Type*} [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) (i : Fin (d + 1)) {δ γ : (L × CanonWord d) →₀ ℕ} {b : R}
    (hγ : γ ∈ (spdePartialAdjPow L R k (monomial δ b)).support) :
    spdeCoordB i γ ≤ spdeCoordB i δ ∧
      (∀ z ∈ γ.support, ∃ y ∈ δ.support, z.1 = y.1 ∧ z.2.2 ≤ y.2.2) := by
  have hind : ∀ (s : Finset (Fin (d + 1)))
      (hs : Set.Pairwise ↑s
        (Function.onFun Commute fun j ↦ spdePartialAdj L R j ^ k j))
      (δ' γ' : (L × CanonWord d) →₀ ℕ) (b' : R),
      γ' ∈ ((s.noncommProd (fun j ↦ spdePartialAdj L R j ^ k j) hs) (monomial δ' b')).support →
        spdeCoordB i γ' ≤ spdeCoordB i δ' ∧
          (∀ z ∈ γ'.support, ∃ y ∈ δ'.support, z.1 = y.1 ∧ z.2.2 ≤ y.2.2) := by
    classical intro s; induction s using Finset.cons_induction_on with
    | empty =>
      intro hs δ' γ' b' hγ'
      rw [Finset.noncommProd_empty, one_apply_eq_self] at hγ'
      obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hγ')
      exact ⟨le_rfl, fun z hz ↦ ⟨z, hz, rfl, le_rfl⟩⟩
    | cons j s hj ih =>
      intro hs δ' γ' b' hγ'
      rw [Finset.noncommProd_cons, mul_apply_eq_comp] at hγ'
      obtain ⟨ε, hε, hγε⟩ := mem_support_linearMap_apply (spdePartialAdj L R j ^ k j) hγ'
      obtain ⟨hε1, hε2⟩ := ih _ δ' ε b' hε
      have hpow : ∀ (r : ℕ) (α ζ : (L × CanonWord d) →₀ ℕ) (c : R),
          ζ ∈ ((spdePartialAdj L R j ^ r) (monomial α c)).support →
            spdeCoordB i ζ ≤ spdeCoordB i α ∧
              (∀ z ∈ ζ.support, ∃ y ∈ α.support, z.1 = y.1 ∧ z.2.2 ≤ y.2.2) := by
        intro r; induction r with
        | zero =>
          intro α ζ c hζ; rw [pow_zero, one_apply_eq_self] at hζ
          obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hζ)
          exact ⟨le_rfl, fun z hz ↦ ⟨z, hz, rfl, le_rfl⟩⟩
        | succ r ihr =>
          intro α ζ c hζ; rw [pow_succ', mul_apply_eq_comp] at hζ
          obtain ⟨θ, hθ, hζθ⟩ := mem_support_linearMap_apply (spdePartialAdj L R j) hζ
          obtain ⟨hθ1, hθ2⟩ := ihr α θ c hθ
          obtain ⟨hζ1, hζ2⟩ := spdeCoordB_of_mem_support_spdePartialAdj j i hζθ
          refine ⟨hζ1.trans hθ1, fun z hz ↦ ?_⟩
          obtain ⟨w, hw, hw1, hw2⟩ := hζ2 z hz
          obtain ⟨y, hy, hy1, hy2⟩ := hθ2 w hw
          exact ⟨y, hy, hw1.trans hy1, hw2.trans hy2⟩
      obtain ⟨hγ1, hγ2⟩ := hpow (k j) ε γ' _ hγε
      refine ⟨hγ1.trans hε1, fun z hz ↦ ?_⟩
      obtain ⟨w, hw, hw1, hw2⟩ := hγ2 z hz
      obtain ⟨y, hy, hy1, hy2⟩ := hε2 w hw
      exact ⟨y, hy, hw1.trans hy1, hw2.trans hy2⟩
  rw [spdePartialAdjPow_eq_noncommProd] at hγ
  exact hind Finset.univ _ δ γ b hγ

private lemma spdeCoordB_of_mem_support_spdeDerivAdj {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (i : Fin (d + 1)) {δ γ : (L × CanonWord d) →₀ ℕ} {b : 𝕜}
    (hγ : γ ∈ (spdeDerivAdj L 𝕜 n (monomial δ b)).support) :
    spdeCoordB i γ ≤ spdeCoordB i δ + n i ∧
      (∀ z ∈ γ.support, ∃ y ∈ δ.support, z.1 = y.1 ∧ z.2.2 ≤ y.2.2) := by
  classical
  rw [spdeDerivAdj_monomial] at hγ
  obtain ⟨y, hy, hγy⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨m, _, hγm⟩ := Finset.mem_biUnion.mp (support_sum hγy)
  obtain ⟨hypos, rfl⟩ := eq_of_mem_support_shiftAdj hγm
  refine ⟨?_, fun z hz ↦ ?_⟩
  · exact spdeCoordB_sub_single_add_le i hypos
      (by simp only [Pi.add_apply]; exact Nat.add_le_add_left (Nat.sub_le _ _) _)
  · rcases support_sub_single_add_subset hz with hzd | rfl
    · exact ⟨z, hzd, rfl, le_rfl⟩
    · exact ⟨y, hy, rfl, tsub_le_self⟩

private lemma spdeCoordB_of_mem_support_spdeDerivAdjOfTrees {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) (i : Fin (d + 1))
    {δ γ : (L × CanonWord d) →₀ ℕ} {b : 𝕜}
    (hγ : γ ∈ (spdeDerivAdjOfTrees L 𝕜 t (monomial δ b)).support) :
    spdeCoordB i γ ≤ spdeCoordB i δ + (t.sum fun p r ↦ r * p.2 i) ∧
      (∀ z ∈ γ.support, ∃ y ∈ δ.support, z.1 = y.1 ∧ z.2.2 ≤ y.2.2) := by
  classical
  have hind : ∀ (s : Finset (SpdePopulated L d × (Fin (d + 1) → ℕ)))
      (hs : Set.Pairwise ↑s (Function.onFun Commute fun p ↦ spdeDerivAdj L 𝕜 p.2 ^ t p))
      (δ' γ' : (L × CanonWord d) →₀ ℕ) (b' : 𝕜),
      γ' ∈ ((s.noncommProd (fun p ↦ spdeDerivAdj L 𝕜 p.2 ^ t p) hs) (monomial δ' b')).support →
        spdeCoordB i γ' ≤ spdeCoordB i δ' + (∑ p ∈ s, t p * p.2 i) ∧
          (∀ z ∈ γ'.support, ∃ y ∈ δ'.support, z.1 = y.1 ∧ z.2.2 ≤ y.2.2) := by
    intro s; induction s using Finset.cons_induction_on with
    | empty =>
      intro hs δ' γ' b' hγ'
      rw [Finset.noncommProd_empty, one_apply_eq_self] at hγ'
      obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hγ')
      exact ⟨by simp, fun z hz ↦ ⟨z, hz, rfl, le_rfl⟩⟩
    | cons p s hp ih =>
      intro hs δ' γ' b' hγ'
      rw [Finset.noncommProd_cons, mul_apply_eq_comp] at hγ'
      obtain ⟨ε, hε, hγε⟩ := mem_support_linearMap_apply (spdeDerivAdj L 𝕜 p.2 ^ t p) hγ'
      obtain ⟨hε1, hε2⟩ := ih _ δ' ε b' hε
      have hpow : ∀ (r : ℕ) (α ζ : (L × CanonWord d) →₀ ℕ) (c : 𝕜),
          ζ ∈ ((spdeDerivAdj L 𝕜 p.2 ^ r) (monomial α c)).support →
            spdeCoordB i ζ ≤ spdeCoordB i α + r * p.2 i ∧
              (∀ z ∈ ζ.support, ∃ y ∈ α.support, z.1 = y.1 ∧ z.2.2 ≤ y.2.2) := by
        intro r; induction r with
        | zero =>
          intro α ζ c hζ; rw [pow_zero, one_apply_eq_self] at hζ
          obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hζ)
          exact ⟨by simp, fun z hz ↦ ⟨z, hz, rfl, le_rfl⟩⟩
        | succ r ihr =>
          intro α ζ c hζ; rw [pow_succ', mul_apply_eq_comp] at hζ
          obtain ⟨θ, hθ, hζθ⟩ := mem_support_linearMap_apply (spdeDerivAdj L 𝕜 p.2) hζ
          obtain ⟨hθ1, hθ2⟩ := ihr α θ c hθ
          obtain ⟨hζ1, hζ2⟩ := spdeCoordB_of_mem_support_spdeDerivAdj p.2 i hζθ
          refine ⟨by rw [Nat.succ_mul]; omega, fun z hz ↦ ?_⟩
          obtain ⟨w, hw, hw1, hw2⟩ := hζ2 z hz
          obtain ⟨y, hy, hy1, hy2⟩ := hθ2 w hw
          exact ⟨y, hy, hw1.trans hy1, hw2.trans hy2⟩
      obtain ⟨hγ1, hγ2⟩ := hpow (t p) ε γ' _ hγε
      refine ⟨by rw [Finset.sum_cons]; omega, fun z hz ↦ ?_⟩
      obtain ⟨w, hw, hw1, hw2⟩ := hγ2 z hz
      obtain ⟨y, hy, hy1, hy2⟩ := hε2 w hw
      exact ⟨y, hy, hw1.trans hy1, hw2.trans hy2⟩
  rw [spdeDerivAdjOfTrees_def] at hγ
  simpa only [Finsupp.sum] using hind t.support _ δ γ b hγ

end PrivateHelpers

/-! ### 2. BHZ Bigrading and Combinatorial Finiteness Boxes -/

section BigradingAndBoxes

/-- First BHZ bigrading component: sum of norms `|\mathbf{n}|` over all `\mathbf{n}`-letters
appearing in `β`, weighted by multiplicity. -/
def spdeBigradingDeg1 {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : ℕ :=
  β.sum fun x r ↦ r * (x.2.2.sum fun m c ↦ c * ∑ i : Fin (d + 1), m i)

/-- Definitional expansion of `spdeBigradingDeg1`. -/
theorem spdeBigradingDeg1_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    spdeBigradingDeg1 β =
      β.sum fun x r ↦ r * (x.2.2.sum fun m c ↦ c * ∑ i : Fin (d + 1), m i) := by rfl

/-- `spdeBigradingDeg1` vanishes on `0`. -/
@[simp, grind =] theorem spdeBigradingDeg1_zero {L : Type*} {d : ℕ} :
    spdeBigradingDeg1 (0 : (L × CanonWord d) →₀ ℕ) = 0 := Finsupp.sum_zero_index

/-- `spdeBigradingDeg1` evaluated on a single monomial exponent. -/
@[simp, grind =] theorem spdeBigradingDeg1_single {L : Type*} {d : ℕ}
    (x : L × CanonWord d) (r : ℕ) :
    spdeBigradingDeg1 (Finsupp.single x r) =
      r * (x.2.2.sum fun m c ↦ c * ∑ i : Fin (d + 1), m i) :=
  Finsupp.sum_single_index (zero_mul _)

/-- Additivity of `spdeBigradingDeg1`. -/
@[simp, grind =] theorem spdeBigradingDeg1_add {L : Type*} {d : ℕ}
    (α β : (L × CanonWord d) →₀ ℕ) :
    spdeBigradingDeg1 (α + β) = spdeBigradingDeg1 α + spdeBigradingDeg1 β :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Monotonicity of `spdeBigradingDeg1`. -/
theorem spdeBigradingDeg1_mono {L : Type*} {d : ℕ} {α β : (L × CanonWord d) →₀ ℕ}
    (h : α ≤ β) : spdeBigradingDeg1 α ≤ spdeBigradingDeg1 β := by
  rw [← add_tsub_cancel_of_le h, spdeBigradingDeg1_add]; exact Nat.le_add_right _ _

/-- Second BHZ bigrading component: total count of `\mathbf{n}`-letters plus node norm
`|\beta|`. -/
def spdeBigradingDeg2 {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : ℕ :=
  spdeTotalN β + spdeNorm β

/-- Definitional expansion of `spdeBigradingDeg2`. -/
theorem spdeBigradingDeg2_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    spdeBigradingDeg2 β = spdeTotalN β + spdeNorm β := by rfl

/-- `spdeBigradingDeg2` vanishes on `0`. -/
@[simp, grind =] theorem spdeBigradingDeg2_zero {L : Type*} {d : ℕ} :
    spdeBigradingDeg2 (0 : (L × CanonWord d) →₀ ℕ) = 0 := by simp [spdeBigradingDeg2_def]

/-- `spdeBigradingDeg2` evaluated on a single monomial exponent. -/
@[simp, grind =] theorem spdeBigradingDeg2_single {L : Type*} {d : ℕ}
    (x : L × CanonWord d) (r : ℕ) :
    spdeBigradingDeg2 (Finsupp.single x r) = r * canonLength x.2 + r := by
  simp [spdeBigradingDeg2_def]

/-- Additivity of `spdeBigradingDeg2`. -/
@[simp, grind =] theorem spdeBigradingDeg2_add {L : Type*} {d : ℕ}
    (α β : (L × CanonWord d) →₀ ℕ) :
    spdeBigradingDeg2 (α + β) = spdeBigradingDeg2 α + spdeBigradingDeg2 β := by
  simp only [spdeBigradingDeg2_def, spdeTotalN_add, spdeNorm_add]; ring

/-- Monotonicity of `spdeBigradingDeg2`. -/
theorem spdeBigradingDeg2_mono {L : Type*} {d : ℕ} {α β : (L × CanonWord d) →₀ ℕ}
    (h : α ≤ β) : spdeBigradingDeg2 α ≤ spdeBigradingDeg2 β := by
  rw [← add_tsub_cancel_of_le h, spdeBigradingDeg2_add]; exact Nat.le_add_right _ _

/-- Spatial adjoint `spdePartialAdj` preserves `spdeBigradingDeg1` on monomial supports. -/
theorem spdeBigradingDeg1_of_mem_support_spdePartialAdj {L R : Type*} [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) {β γ : (L × CanonWord d) →₀ ℕ} {b : R}
    (hγ : γ ∈ (spdePartialAdj L R i (monomial β b)).support) :
    spdeBigradingDeg1 γ = spdeBigradingDeg1 β := by
  classical
  rw [spdePartialAdj_monomial] at hγ
  obtain ⟨x, _, hγx⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨hxpos, rfl⟩ := eq_of_mem_support_shiftAdj hγx
  have hle : Finsupp.single x 1 ≤ β := Finsupp.single_le_iff.mpr hxpos
  have hsplit := congrArg spdeBigradingDeg1 (tsub_add_cancel_of_le hle).symm
  rw [spdeBigradingDeg1_add, spdeBigradingDeg1_single, one_mul] at hsplit
  rw [spdeBigradingDeg1_add, spdeBigradingDeg1_single, one_mul, hsplit]

/-- Spatial adjoint `spdePartialAdj` preserves `spdeBigradingDeg2` on monomial supports. -/
theorem spdeBigradingDeg2_of_mem_support_spdePartialAdj {L R : Type*} [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) {β γ : (L × CanonWord d) →₀ ℕ} {b : R}
    (hγ : γ ∈ (spdePartialAdj L R i (monomial β b)).support) :
    spdeBigradingDeg2 γ = spdeBigradingDeg2 β := by
  classical
  rw [spdePartialAdj_monomial] at hγ
  obtain ⟨x, _, hγx⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨hxpos, rfl⟩ := eq_of_mem_support_shiftAdj hγx
  have hle : Finsupp.single x 1 ≤ β := Finsupp.single_le_iff.mpr hxpos
  have hsplit := congrArg spdeBigradingDeg2 (tsub_add_cancel_of_le hle).symm
  rw [spdeBigradingDeg2_add, spdeBigradingDeg2_single, one_mul] at hsplit
  rw [spdeBigradingDeg2_add, spdeBigradingDeg2_single, one_mul, hsplit]; rfl

/-- Multi-index adjoint `spdeDerivAdj` does not increase `spdeBigradingDeg1` on supports. -/
theorem spdeBigradingDeg1_le_of_mem_support_spdeDerivAdj {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {b : 𝕜}
    (hγ : γ ∈ (spdeDerivAdj L 𝕜 n (monomial β b)).support) :
    spdeBigradingDeg1 γ ≤ spdeBigradingDeg1 β := by
  classical
  rw [spdeDerivAdj_monomial] at hγ
  obtain ⟨y, _, hγy⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨m, hm, hγm⟩ := Finset.mem_biUnion.mp (support_sum hγy)
  obtain ⟨hypos, rfl⟩ := eq_of_mem_support_shiftAdj hγm
  have hmpos : 0 < y.2.2 m :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).1)
  have hle_y : Finsupp.single y 1 ≤ β := Finsupp.single_le_iff.mpr hypos
  have hle_m : Finsupp.single m 1 ≤ y.2.2 := Finsupp.single_le_iff.mpr hmpos
  have hsplit := congrArg spdeBigradingDeg1 (tsub_add_cancel_of_le hle_y).symm
  rw [spdeBigradingDeg1_add, spdeBigradingDeg1_single, one_mul] at hsplit
  have hvy : ((y.2.2 - Finsupp.single m 1).sum fun k c ↦ c * ∑ i, k i) + ∑ i, m i =
      y.2.2.sum fun k c ↦ c * ∑ i, k i := by
    have hs := congrArg (fun v : (Fin (d + 1) → ℕ) →₀ ℕ ↦ v.sum fun k c ↦ c * ∑ i, k i)
      (tsub_add_cancel_of_le hle_m).symm
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), one_mul] at hs
    exact hs.symm
  rw [spdeBigradingDeg1_add, spdeBigradingDeg1_single, one_mul]; dsimp only
  rw [hsplit, ← hvy]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _

/-- Multi-index adjoint `spdeDerivAdj` lowers `spdeBigradingDeg2` by exactly `1` on supports. -/
theorem spdeBigradingDeg2_of_mem_support_spdeDerivAdj {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (n : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {b : 𝕜}
    (hγ : γ ∈ (spdeDerivAdj L 𝕜 n (monomial β b)).support) :
    spdeBigradingDeg2 γ + 1 = spdeBigradingDeg2 β := by
  classical
  rw [spdeDerivAdj_monomial] at hγ
  obtain ⟨y, _, hγy⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨m, hm, hγm⟩ := Finset.mem_biUnion.mp (support_sum hγy)
  obtain ⟨hypos, rfl⟩ := eq_of_mem_support_shiftAdj hγm
  have hmpos : 0 < y.2.2 m :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).1)
  have hle_y : Finsupp.single y 1 ≤ β := Finsupp.single_le_iff.mpr hypos
  have hle_m : Finsupp.single m 1 ≤ y.2.2 := Finsupp.single_le_iff.mpr hmpos
  have hsplit := congrArg spdeBigradingDeg2 (tsub_add_cancel_of_le hle_y).symm
  rw [spdeBigradingDeg2_add, spdeBigradingDeg2_single, one_mul] at hsplit
  have hlen : canonLength (y.2.1 + (n - m), y.2.2 - Finsupp.single m 1) + 1 = canonLength y.2 := by
    change (y.2.2 - Finsupp.single m 1).degree + 1 = y.2.2.degree
    simpa using congrArg Finsupp.degree (tsub_add_cancel_of_le hle_m)
  rw [spdeBigradingDeg2_add, spdeBigradingDeg2_single, one_mul, hsplit, ← hlen]; ring

/-- First BHZ bigrading component for the `\mathbf{n}`-decorations of an SPDE forest:
`\sum_p r_p \sum_i p.2(i)`. -/
noncomputable def spdeForestNBigrading1 {L : Type*} {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) : ℕ :=
  (spdeForestTrees f).sum fun p r ↦ r * (∑ i : Fin (d + 1), p.2 i)

/-- Definitional expansion of `spdeForestNBigrading1`. -/
theorem spdeForestNBigrading1_def {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestNBigrading1 f =
      (spdeForestTrees f).sum fun p r ↦ r * (∑ i : Fin (d + 1), p.2 i) := by rfl

/-- `spdeForestNBigrading1` vanishes on the empty forest `0`. -/
@[simp, grind =] theorem spdeForestNBigrading1_zero {L : Type*} {d : ℕ} :
    spdeForestNBigrading1 (0 : SpdeForestVar L d →₀ ℕ) = 0 := by
  simp [spdeForestNBigrading1_def]

/-- Additivity of `spdeForestNBigrading1`. -/
@[simp, grind =] theorem spdeForestNBigrading1_add {L : Type*} {d : ℕ}
    (f g : SpdeForestVar L d →₀ ℕ) :
    spdeForestNBigrading1 (f + g) = spdeForestNBigrading1 f + spdeForestNBigrading1 g := by
  rw [spdeForestNBigrading1_def, spdeForestNBigrading1_def, spdeForestNBigrading1_def,
    spdeForestTrees_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Value of `spdeForestNBigrading1` on `mkSpdeForest k t`. -/
@[simp, grind =] theorem spdeForestNBigrading1_mkSpdeForest {L : Type*} {d : ℕ}
    (k : Fin (d + 1) → ℕ) (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    spdeForestNBigrading1 (mkSpdeForest k t) = t.sum fun p r ↦ r * (∑ i : Fin (d + 1), p.2 i) := by
  rw [spdeForestNBigrading1_def, spdeForestTrees_mkSpdeForest]

/-- Every `\mathbf{n}`-decoration coordinate in `(spdeForestTrees f).support` is bounded by
`spdeForestNBigrading1 f`. -/
theorem coord_le_spdeForestNBigrading1 {L : Type*} {d : ℕ} {f : SpdeForestVar L d →₀ ℕ}
    {p : SpdePopulated L d × (Fin (d + 1) → ℕ)} (hp : p ∈ (spdeForestTrees f).support)
    (i : Fin (d + 1)) : p.2 i ≤ spdeForestNBigrading1 f := by
  have hpos : 1 ≤ spdeForestTrees f p :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
  have hi : p.2 i ≤ ∑ j : Fin (d + 1), p.2 j :=
    Finset.single_le_sum (f := p.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [spdeForestNBigrading1_def, Finsupp.sum]
  exact (hi.trans (Nat.le_mul_of_pos_left _ hpos)).trans
    (Finset.single_le_sum (f := fun q ↦ spdeForestTrees f q * ∑ j, q.2 j)
      (fun _ _ ↦ Nat.zero_le _) hp)

/-- Populated SPDE multi-indices `γ` satisfying `γ.1 ≤ β`, constructed without `[Fintype L]`. -/
noncomputable def spdePopulatedLe {L : Type*} {d : ℕ}
    (β : (L × CanonWord d) →₀ ℕ) : Finset (SpdePopulated L d) := (by
  classical
  exact (((Fintype.piFinset fun x : β.support ↦ Finset.range (β x.1 + 1)).image fun g ↦
    ∑ x : β.support, Finsupp.single x.1 (g x)).filter (· ≤ β)).subtype IsSpdePopulated)

/-- Definitional expansion of `spdePopulatedLe`. -/
theorem spdePopulatedLe_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    spdePopulatedLe β = (by
      classical
      exact (((Fintype.piFinset fun x : β.support ↦ Finset.range (β x.1 + 1)).image fun g ↦
        ∑ x : β.support, Finsupp.single x.1 (g x)).filter (· ≤ β)).subtype
        IsSpdePopulated) := by rfl

/-- Membership characterization for `spdePopulatedLe`. -/
@[simp, grind =] theorem mem_spdePopulatedLe_iff {L : Type*} {d : ℕ}
    (β : (L × CanonWord d) →₀ ℕ) (γ : SpdePopulated L d) :
    γ ∈ spdePopulatedLe β ↔ γ.1 ≤ β := by
  classical
  rw [spdePopulatedLe_def, Finset.mem_subtype, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun hle ↦ ⟨⟨fun x ↦ γ.1 x.1, Fintype.mem_piFinset.mpr fun x ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hle x.1)), ?_⟩, hle⟩⟩
  ext y; rw [sum_single_inj_apply _ Subtype.val_injective]; split_ifs with hy
  · exact congrArg γ.1 hy.choose_spec
  · exact (Nat.eq_zero_of_le_zero ((hle y).trans (Finsupp.notMem_support_iff.mp
      fun hm ↦ hy ⟨⟨y, hm⟩, rfl⟩).le)).symm

/-- `spdePopulatedLe 0` is empty. -/
@[simp, grind =] theorem spdePopulatedLe_zero {L : Type*} {d : ℕ} :
    spdePopulatedLe (0 : (L × CanonWord d) →₀ ℕ) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
  rw [mem_spdePopulatedLe_iff] at hγ
  exact γ.2.ne_zero (le_antisymm hγ (fun _ ↦ Nat.zero_le _))

/-- Finite box of admissible SPDE forests whose tree multi-indices sum to at most `β`, spatial
derivative exponents satisfy `k ≤ spdeCoordB _ (β - spdeForestSum f)`, and tree `\mathbf{n}`
decorations lie in `S_N`. -/
noncomputable def spdeAdmissibleForests {L : Type*} {d : ℕ}
    (β : (L × CanonWord d) →₀ ℕ) (S_N : Finset (Fin (d + 1) → ℕ)) :
    Finset (SpdeForestVar L d →₀ ℕ) := (by
  classical
  let kBox := Fintype.piFinset fun i : Fin (d + 1) ↦ Finset.range (spdeCoordB i β + 1)
  let tDom := spdePopulatedLe β ×ˢ S_N
  let tBox := (Fintype.piFinset fun _ : tDom ↦ Finset.range (spdeNorm β + 1)).image fun g ↦
    ∑ p : tDom, Finsupp.single p.1 (g p)
  exact ((kBox ×ˢ tBox).image fun kt ↦ mkSpdeForest kt.1 kt.2).filter fun f ↦
    f ≠ 0 ∧ spdeForestSum f ≤ β ∧
      (∀ i, spdeForestK f i ≤ spdeCoordB i (β - spdeForestSum f)) ∧
      (∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N))

/-- Definitional expansion of `spdeAdmissibleForests`. -/
theorem spdeAdmissibleForests_def {L : Type*} {d : ℕ}
    (β : (L × CanonWord d) →₀ ℕ) (S_N : Finset (Fin (d + 1) → ℕ)) :
    spdeAdmissibleForests β S_N = (by
      classical
      let kBox := Fintype.piFinset fun i : Fin (d + 1) ↦ Finset.range (spdeCoordB i β + 1)
      let tDom := spdePopulatedLe β ×ˢ S_N
      let tBox := (Fintype.piFinset fun _ : tDom ↦ Finset.range (spdeNorm β + 1)).image fun g ↦
        ∑ p : tDom, Finsupp.single p.1 (g p)
      exact ((kBox ×ˢ tBox).image fun kt ↦ mkSpdeForest kt.1 kt.2).filter fun f ↦
        f ≠ 0 ∧ spdeForestSum f ≤ β ∧
          (∀ i, spdeForestK f i ≤ spdeCoordB i (β - spdeForestSum f)) ∧
          (∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N)) := by rfl

/-- Membership characterization for `spdeAdmissibleForests`. -/
@[simp, grind =] theorem mem_spdeAdmissibleForests_iff {L : Type*} {d : ℕ}
    (β : (L × CanonWord d) →₀ ℕ) (S_N : Finset (Fin (d + 1) → ℕ))
    (f : SpdeForestVar L d →₀ ℕ) :
    f ∈ spdeAdmissibleForests β S_N ↔
      f ≠ 0 ∧ spdeForestSum f ≤ β ∧
        (∀ i, spdeForestK f i ≤ spdeCoordB i (β - spdeForestSum f)) ∧
        (∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N) := by
  classical
  rw [spdeAdmissibleForests_def, Finset.mem_filter]
  refine ⟨fun ⟨_, hf⟩ ↦ hf, fun ⟨hf0, hsum, hk, hsn⟩ ↦ ⟨?_, hf0, hsum, hk, hsn⟩⟩
  rw [Finset.mem_image]
  refine ⟨(spdeForestK f, spdeForestTrees f), ?_, mkSpdeForest_spdeForestK_spdeForestTrees f⟩
  rw [Finset.mem_product]
  refine ⟨?_, ?_⟩
  · rw [Fintype.mem_piFinset]; intro i
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hk i).trans (spdeCoordB_mono i tsub_le_self)))
  · rw [Finset.mem_image]
    refine ⟨fun p ↦ spdeForestTrees f p.1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]; intro p
      have hnorm : spdeForestNorm f ≤ spdeNorm β :=
        spdeNorm_spdeForestSum f ▸ spdeNorm_mono hsum
      by_cases hp : p.1 ∈ (spdeForestTrees f).support
      · have hle_sum : spdeForestTrees f p.1 * spdeNorm p.1.1.1 ≤ spdeForestNorm f := by
          rw [spdeForestNorm_def, Finsupp.sum]
          exact Finset.single_le_sum (f := fun q ↦ spdeForestTrees f q * spdeNorm q.1.1)
            (fun _ _ ↦ Nat.zero_le _) hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_mul_of_pos_right _ p.1.1.2.spdeNorm_pos).trans (hle_sum.trans hnorm)))
      · simp [Finsupp.notMem_support_iff.mp hp]
    · ext p; rw [sum_single_inj_apply _ Subtype.val_injective]; split_ifs with hp
      · exact congrArg (spdeForestTrees f) hp.choose_spec
      · refine (Finsupp.notMem_support_iff.mp fun hm ↦ hp ⟨⟨p, Finset.mem_product.mpr
          ⟨(mem_spdePopulatedLe_iff β p.1).mpr ?_, hsn p hm⟩⟩, rfl⟩).symm
        have hpos : 1 ≤ spdeForestTrees f p :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))
        intro x; calc p.1.1 x ≤ spdeForestTrees f p * p.1.1 x := Nat.le_mul_of_pos_left _ hpos
          _ = (spdeForestTrees f p • p.1.1) x := rfl
          _ ≤ spdeForestSum f x := by
            rw [spdeForestSum_def, Finsupp.sum, finsupp_finset_sum_apply]
            exact Finset.single_le_sum (f := fun q ↦ (spdeForestTrees f q • q.1.1) x)
              (fun _ _ ↦ Nat.zero_le _) hm
          _ ≤ β x := hsum x

/-- `spdeAdmissibleForests 0 S_N` is empty. -/
@[simp, grind =] theorem spdeAdmissibleForests_zero {L : Type*} {d : ℕ}
    (S_N : Finset (Fin (d + 1) → ℕ)) :
    spdeAdmissibleForests (0 : (L × CanonWord d) →₀ ℕ) S_N = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
  rw [mem_spdeAdmissibleForests_iff] at hf
  have h0 : spdeForestSum f = 0 := le_antisymm hf.2.1 (fun _ ↦ Nat.zero_le _)
  have hnorm0 : spdeForestNorm f = 0 := by rw [← spdeNorm_spdeForestSum, h0, spdeNorm_zero]
  have ht0 : spdeForestTrees f = 0 := by
    by_contra htne
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr htne
    have hppos : 0 < spdeForestTrees f p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hmul : spdeForestTrees f p * spdeNorm p.1.1 ≤ spdeForestNorm f := by
      rw [spdeForestNorm_def, Finsupp.sum]
      exact Finset.single_le_sum (f := fun q ↦ spdeForestTrees f q * spdeNorm q.1.1)
        (fun _ _ ↦ Nat.zero_le _) hp
    have := p.1.2.spdeNorm_pos; nlinarith
  have hk0 : spdeForestK f = 0 := by
    ext i; have hki := hf.2.2.1 i
    rw [h0, tsub_self, spdeCoordB_zero] at hki
    exact Nat.eq_zero_of_le_zero hki
  exact hf.1 (by rw [← mkSpdeForest_spdeForestK_spdeForestTrees f, hk0, ht0, mkSpdeForest_zero])

/-- Finite bounding box lemma under the BHZ bigrading: if `f ≠ 0`, `spdeForestSum f ≤ β.1`,
`spdeForestNBigrading1 f ≤ B`, and `∀ i, spdeForestK f i ≤ spdeCoordB i (β.1 - spdeForestSum f)`,
then every tree decoration has `p.2 i ≤ B` and `f` belongs to the `B`-box of
`spdeAdmissibleForests`. -/
theorem mem_spdeAdmissibleForests_of_bigrading {L : Type*} {d : ℕ} {β : SpdePopulated L d}
    {f : SpdeForestVar L d →₀ ℕ} {B : ℕ} (hf0 : f ≠ 0)
    (hsum : spdeForestSum f ≤ β.1) (hB : spdeForestNBigrading1 f ≤ B)
    (hk : ∀ i, spdeForestK f i ≤ spdeCoordB i (β.1 - spdeForestSum f)) :
    (∀ p ∈ (spdeForestTrees f).support, ∀ i, p.2 i ≤ B) ∧
      f ∈ spdeAdmissibleForests β.1 (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range (B + 1))
        := by
  have hpB : ∀ p ∈ (spdeForestTrees f).support, ∀ i, p.2 i ≤ B := fun p hp i ↦
    (coord_le_spdeForestNBigrading1 hp i).trans hB
  refine ⟨hpB, (mem_spdeAdmissibleForests_iff _ _ _).mpr ⟨hf0, hsum, hk, fun p hp ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hpB p hp i))⟩⟩

/-- Remainder `β.1 - spdeForestSum f` has fertility `1 - spdeForestLength f`. -/
theorem spdeFertility_sub_spdeForestSum {L : Type*} {d : ℕ} {β : SpdePopulated L d}
    {f : SpdeForestVar L d →₀ ℕ} (hsum : spdeForestSum f ≤ β.1) :
    spdeFertility (β.1 - spdeForestSum f) = 1 - (spdeForestLength f : ℤ) := by
  have hfert := congrArg spdeFertility (add_tsub_cancel_of_le hsum)
  rw [spdeFertility_add, spdeFertility_spdeForestSum, (isSpdePopulated_iff β.1).mp β.2] at hfert
  linarith

/-- Finite combinatorial target box of populated multi-indices reachable by `spdeForestAdjOp`
acting on `monomial (β - spdeForestSum f) 1`, constructed without `[Field 𝕜]`. -/
noncomputable def spdeLotTargetBox {L : Type*} {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (β : (L × CanonWord d) →₀ ℕ) : Finset (SpdePopulated L d) := (by
  classical
  let δ := β - spdeForestSum f
  let uBound : Fin (d + 1) → ℕ :=
    fun i ↦ spdeCoordB i δ + (spdeForestTrees f).sum fun p r ↦ r * p.2 i
  let uSet : Finset (Fin (d + 1) → ℕ) :=
    Fintype.piFinset fun i ↦ Finset.range (uBound i + 1)
  let vSet : Finset ((Fin (d + 1) → ℕ) →₀ ℕ) :=
    δ.support.biUnion fun y ↦
      (Fintype.piFinset fun m : y.2.2.support ↦ Finset.range (y.2.2 m.1 + 1)).image fun g ↦
        ∑ m : y.2.2.support, Finsupp.single m.1 (g m)
  let varSet : Finset (L × CanonWord d) := (δ.support.image Prod.fst) ×ˢ (uSet ×ˢ vSet)
  let rawSet := ((Fintype.piFinset fun _ : varSet ↦ Finset.range (spdeNorm δ + 1)).image fun g ↦
    ∑ x : varSet, Finsupp.single x.1 (g x)).filter fun γ ↦
      spdeNorm γ = spdeNorm δ ∧
        (∀ x ∈ γ.support, ∃ y ∈ δ.support, x.1 = y.1 ∧ x.2.2 ≤ y.2.2) ∧
        (∀ x ∈ γ.support, ∀ i, x.2.1 i ≤ uBound i)
  exact rawSet.subtype IsSpdePopulated)

/-- Definitional expansion of `spdeLotTargetBox`. -/
theorem spdeLotTargetBox_def {L : Type*} {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (β : (L × CanonWord d) →₀ ℕ) :
    spdeLotTargetBox f β = (by
      classical
      let δ := β - spdeForestSum f
      let uBound : Fin (d + 1) → ℕ :=
        fun i ↦ spdeCoordB i δ + (spdeForestTrees f).sum fun p r ↦ r * p.2 i
      let uSet : Finset (Fin (d + 1) → ℕ) :=
        Fintype.piFinset fun i ↦ Finset.range (uBound i + 1)
      let vSet : Finset ((Fin (d + 1) → ℕ) →₀ ℕ) :=
        δ.support.biUnion fun y ↦
          (Fintype.piFinset fun m : y.2.2.support ↦ Finset.range (y.2.2 m.1 + 1)).image fun g ↦
            ∑ m : y.2.2.support, Finsupp.single m.1 (g m)
      let varSet : Finset (L × CanonWord d) := (δ.support.image Prod.fst) ×ˢ (uSet ×ˢ vSet)
      let rawSet := ((Fintype.piFinset fun _ : varSet ↦
        Finset.range (spdeNorm δ + 1)).image fun g ↦
          ∑ x : varSet, Finsupp.single x.1 (g x)).filter fun γ ↦
            spdeNorm γ = spdeNorm δ ∧
              (∀ x ∈ γ.support, ∃ y ∈ δ.support, x.1 = y.1 ∧ x.2.2 ≤ y.2.2) ∧
              (∀ x ∈ γ.support, ∀ i, x.2.1 i ≤ uBound i)
      exact rawSet.subtype IsSpdePopulated) := by rfl

/-- Membership characterization for `spdeLotTargetBox`. -/
theorem mem_spdeLotTargetBox_iff {L : Type*} {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (β : (L × CanonWord d) →₀ ℕ) (γ : SpdePopulated L d) :
    γ ∈ spdeLotTargetBox f β ↔
      spdeNorm γ.1 = spdeNorm (β - spdeForestSum f) ∧
        (∀ x ∈ γ.1.support, ∃ y ∈ (β - spdeForestSum f).support, x.1 = y.1 ∧ x.2.2 ≤ y.2.2) ∧
        (∀ x ∈ γ.1.support, ∀ i, x.2.1 i ≤
          spdeCoordB i (β - spdeForestSum f) +
            (spdeForestTrees f).sum fun p r ↦ r * p.2 i) := by
  classical
  rw [spdeLotTargetBox_def, Finset.mem_subtype, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hnorm, hv, hu⟩ ↦ ?_⟩
  let δ := β - spdeForestSum f
  let uBound : Fin (d + 1) → ℕ :=
    fun i ↦ spdeCoordB i δ + (spdeForestTrees f).sum fun p r ↦ r * p.2 i
  let uSet : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun i ↦ Finset.range (uBound i + 1)
  let vSet : Finset ((Fin (d + 1) → ℕ) →₀ ℕ) :=
    δ.support.biUnion fun y ↦
      (Fintype.piFinset fun m : y.2.2.support ↦ Finset.range (y.2.2 m.1 + 1)).image fun g ↦
        ∑ m : y.2.2.support, Finsupp.single m.1 (g m)
  let varSet : Finset (L × CanonWord d) := (δ.support.image Prod.fst) ×ˢ (uSet ×ˢ vSet)
  refine ⟨⟨fun x : varSet ↦ γ.1 x.1, Fintype.mem_piFinset.mpr fun x ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((le_spdeNorm_of_mem x.1).trans hnorm.le)), ?_⟩, hnorm, hv, hu⟩
  ext x; rw [sum_single_inj_apply _ Subtype.val_injective]; split_ifs with hx
  · exact congrArg γ.1 hx.choose_spec
  · refine (Finsupp.notMem_support_iff.mp fun hm ↦ hx ⟨⟨x, ?_⟩, rfl⟩).symm
    obtain ⟨y, hy, hy1, hy2⟩ := hv x hm
    refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨y, hy, hy1.symm⟩,
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hu x hm i)), Finset.mem_biUnion.mpr ⟨y, hy,
        Finset.mem_image.mpr ⟨fun m ↦ x.2.2 m.1, Fintype.mem_piFinset.mpr fun m ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hy2 m.1)), ?_⟩⟩⟩⟩
    ext m; rw [sum_single_inj_apply _ Subtype.val_injective]; split_ifs with hm'
    · exact congrArg x.2.2 hm'.choose_spec
    · exact (Nat.eq_zero_of_le_zero ((hy2 m).trans (Finsupp.notMem_support_iff.mp
        fun hmm ↦ hm' ⟨⟨m, hmm⟩, rfl⟩).le)).symm

/-- Every monomial in `(spdeForestAdjOp L 𝕜 f (monomial (β.1 - spdeForestSum f) 1)).support`
when `spdeForestSum f ≤ β.1` is populated and belongs to
`(spdeLotTargetBox f β.1).image Subtype.val`. -/
theorem mem_support_spdeForestAdjOp_mem_spdeLotTargetBox {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    [DecidableEq ((L × CanonWord d) →₀ ℕ)]
    {f : SpdeForestVar L d →₀ ℕ} {β : SpdePopulated L d} (hsum : spdeForestSum f ≤ β.1)
    {γ : (L × CanonWord d) →₀ ℕ}
    (hγ : γ ∈ (spdeForestAdjOp L 𝕜 f (monomial (β.1 - spdeForestSum f) 1)).support) :
    IsSpdePopulated γ ∧ γ ∈ (spdeLotTargetBox f β.1).image Subtype.val := by
  have hpop : IsSpdePopulated γ := (isSpdePopulated_iff γ).mpr <| by
    rw [spdeFertility_of_mem_support_spdeForestAdjOp f hγ, spdeFertility_sub_spdeForestSum hsum]
    ring
  refine ⟨hpop, Finset.mem_image.mpr ⟨⟨γ, hpop⟩, (mem_spdeLotTargetBox_iff f β.1 ⟨γ, hpop⟩).mpr
    ⟨spdeNorm_of_mem_support_spdeForestAdjOp f hγ, ?_, ?_⟩, rfl⟩⟩
  · rw [spdeForestAdjOp_def, LinearMap.comp_apply] at hγ
    obtain ⟨δ, hδ, hγδ⟩ :=
      mem_support_linearMap_apply (spdeDerivAdjOfTrees L 𝕜 (spdeForestTrees f)) hγ
    obtain ⟨_, hv1⟩ := spdeCoordB_of_mem_support_spdePartialAdjPow (spdeForestK f) 0 hδ
    obtain ⟨_, hv2⟩ := spdeCoordB_of_mem_support_spdeDerivAdjOfTrees (spdeForestTrees f) 0 hγδ
    intro z hz; obtain ⟨w, hw, hw1, hw2⟩ := hv2 z hz; obtain ⟨y, hy, hy1, hy2⟩ := hv1 w hw
    exact ⟨y, hy, hw1.trans hy1, hw2.trans hy2⟩
  · rw [spdeForestAdjOp_def, LinearMap.comp_apply] at hγ
    obtain ⟨δ, hδ, hγδ⟩ :=
      mem_support_linearMap_apply (spdeDerivAdjOfTrees L 𝕜 (spdeForestTrees f)) hγ
    intro z hz i
    obtain ⟨hc1, _⟩ := spdeCoordB_of_mem_support_spdePartialAdjPow (spdeForestK f) i hδ
    obtain ⟨hc2, _⟩ := spdeCoordB_of_mem_support_spdeDerivAdjOfTrees (spdeForestTrees f) i hγδ
    exact (le_spdeCoordB_of_mem hz i).trans (hc2.trans (Nat.add_le_add_right hc1 _))

/-- If `βbar ∉ spdeLotTargetBox f β.1`, then `spdePair (spdeForestDerivOp L 𝕜 f (monomial βbar.1 1))
(monomial (β.1 - spdeForestSum f) 1) = 0`. -/
theorem spdePair_spdeForestDerivOp_eq_zero_of_notMem_targetBox {L 𝕜 : Type*} [Field 𝕜]
    [CharZero 𝕜] {d : ℕ} {f : SpdeForestVar L d →₀ ℕ} {βbar β : SpdePopulated L d}
    (hnot : βbar ∉ spdeLotTargetBox f β.1) :
    spdePair (spdeForestDerivOp L 𝕜 f (monomial βbar.1 1))
      (monomial (β.1 - spdeForestSum f) 1) = 0 := by
  rw [spdePair_spdeForestDerivOp_eq, spdePair_monomial_left, mul_one]
  refine mul_eq_zero_of_right _ (MvPolynomial.notMem_support_iff.mp fun hm ↦ hnot ?_)
  rw [mem_spdeLotTargetBox_iff]; refine ⟨spdeNorm_of_mem_support_spdeForestAdjOp f hm, ?_, ?_⟩
  · rw [spdeForestAdjOp_def, LinearMap.comp_apply] at hm
    obtain ⟨δ, hδ, hγδ⟩ :=
      mem_support_linearMap_apply (spdeDerivAdjOfTrees L 𝕜 (spdeForestTrees f)) hm
    obtain ⟨_, hv1⟩ := spdeCoordB_of_mem_support_spdePartialAdjPow (spdeForestK f) 0 hδ
    obtain ⟨_, hv2⟩ := spdeCoordB_of_mem_support_spdeDerivAdjOfTrees (spdeForestTrees f) 0 hγδ
    intro z hz; obtain ⟨w, hw, hw1, hw2⟩ := hv2 z hz; obtain ⟨y, hy, hy1, hy2⟩ := hv1 w hw
    exact ⟨y, hy, hw1.trans hy1, hw2.trans hy2⟩
  · rw [spdeForestAdjOp_def, LinearMap.comp_apply] at hm
    obtain ⟨δ, hδ, hγδ⟩ :=
      mem_support_linearMap_apply (spdeDerivAdjOfTrees L 𝕜 (spdeForestTrees f)) hm
    intro z hz i
    obtain ⟨hc1, _⟩ := spdeCoordB_of_mem_support_spdePartialAdjPow (spdeForestK f) i hδ
    obtain ⟨hc2, _⟩ := spdeCoordB_of_mem_support_spdeDerivAdjOfTrees (spdeForestTrees f) i hγδ
    exact (le_spdeCoordB_of_mem hz i).trans (hc2.trans (Nat.add_le_add_right hc1 _))

/-- If `∃ i, spdeCoordB i δ < k i`, then `spdePartialAdjPow L R k (monomial δ b) = 0`. -/
theorem spdePartialAdjPow_eq_zero_of_lt_k {L R : Type*} [CommSemiring R] {d : ℕ}
    {k : Fin (d + 1) → ℕ} {δ : (L × CanonWord d) →₀ ℕ} (b : R)
    (hlt : ∃ i, spdeCoordB i δ < k i) :
    spdePartialAdjPow L R k (monomial δ b) = 0 := by
  classical
  obtain ⟨i, hi⟩ := hlt
  have hind : ∀ (r : ℕ) (q : MvPolynomial (L × CanonWord d) R),
      (∀ γ ∈ q.support, spdeCoordB i γ < r) →
        ((spdePartialAdj L R i) ^ r) q = 0 := by
    intro r; induction r with
    | zero =>
      intro q hq; ext γ; by_cases hm : γ ∈ q.support
      · exact absurd (hq γ hm) (Nat.not_lt_zero _)
      · simp [MvPolynomial.notMem_support_iff.mp hm]
    | succ r ih =>
      intro q hq; rw [pow_succ, mul_apply_eq_comp]
      refine ih _ fun ζ hζ ↦ ?_
      obtain ⟨γ, hγ, hζγ⟩ := mem_support_linearMap_apply (spdePartialAdj L R i) hζ
      have := spdeCoordB_of_mem_support_spdePartialAdj_eq i hζγ
      have := hq γ hγ; omega
  have hzero : ((spdePartialAdj L R i) ^ k i) (monomial δ b) = 0 :=
    hind (k i) (monomial δ b) fun γ hγ ↦ by
      rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]; exact hi
  have hcomm : Set.Pairwise ↑(Finset.univ : Finset (Fin (d + 1)))
      (Function.onFun Commute fun j ↦ spdePartialAdj L R j ^ k j) :=
    fun a _ b _ _ ↦ Commute.pow_pow (commute_spdePartialAdj a b) _ _
  rw [spdePartialAdjPow_eq_noncommProd k hcomm]
  exact noncommProd_univ_apply_eq_zero_of_erase (fun j ↦ spdePartialAdj L R j ^ k j)
    (fun a b ↦ Commute.pow_pow (commute_spdePartialAdj a b) _ _) hcomm i (monomial δ b) hzero

/-- If `∃ i, spdeCoordB i δ < k i`, then `spdePartialAdjPow L R k (monomial δ 1) = 0` and
`spdePair (spdePartialPow L R k p) (monomial δ 1) = 0`. -/
theorem spdePair_spdePartialPow_eq_zero_of_lt_k {L R : Type*} [CommSemiring R] {d : ℕ}
    {k : Fin (d + 1) → ℕ} {δ : (L × CanonWord d) →₀ ℕ} (p : MvPolynomial (L × CanonWord d) R)
    (hlt : ∃ i, spdeCoordB i δ < k i) :
    spdePartialAdjPow L R k (monomial δ 1) = 0 ∧
      spdePair (spdePartialPow L R k p) (monomial δ 1) = 0 := by
  have h0 := spdePartialAdjPow_eq_zero_of_lt_k (L := L) (R := R) (1 : R) hlt
  exact ⟨h0, by rw [spdePair_spdePartialPow_eq, h0, map_zero]⟩

end BigradingAndBoxes

/-! ### 3. SPDE LOT Coproduct, Duality, Span Uniqueness, and Adjoint Equivalence -/

section LotCoproduct

/-- Forest representative `z^\beta` (zero spatial derivative and zero `\mathbf{n}`-decoration)
used on the left of the primitive term `z^\beta \otimes z^0`. -/
noncomputable def spdePrimForest {L : Type*} {d : ℕ} (β : SpdePopulated L d) :
    SpdeForestVar L d →₀ ℕ :=
  mkSpdeForest 0 (Finsupp.single (β, 0) 1)

/-- Definitional expansion of `spdePrimForest`. -/
theorem spdePrimForest_def {L : Type*} {d : ℕ} (β : SpdePopulated L d) :
    spdePrimForest β = mkSpdeForest 0 (Finsupp.single (β, 0) 1) := by rfl

@[simp, grind =] theorem spdeForestK_spdePrimForest {L : Type*} {d : ℕ} (β : SpdePopulated L d) :
    spdeForestK (spdePrimForest β) = 0 := by rw [spdePrimForest_def, spdeForestK_mkSpdeForest]

@[simp, grind =] theorem spdeForestTrees_spdePrimForest {L : Type*} {d : ℕ}
    (β : SpdePopulated L d) :
    spdeForestTrees (spdePrimForest β) = Finsupp.single (β, 0) 1 := by
  rw [spdePrimForest_def, spdeForestTrees_mkSpdeForest]

theorem spdeForestTrees_spdePrimForest_ne_zero {L : Type*} {d : ℕ} (β : SpdePopulated L d) :
    spdeForestTrees (spdePrimForest β) ≠ 0 := by
  rw [spdeForestTrees_spdePrimForest]; simp

theorem spdePrimForest_ne_zero {L : Type*} {d : ℕ} (β : SpdePopulated L d) :
    spdePrimForest β ≠ 0 := fun h ↦
  spdeForestTrees_spdePrimForest_ne_zero β (by rw [h, spdeForestTrees_zero])

@[simp, grind =] theorem spdeForestSum_spdePrimForest {L : Type*} {d : ℕ}
    (β : SpdePopulated L d) : spdeForestSum (spdePrimForest β) = β.1 := by
  rw [spdeForestSum_def, spdeForestTrees_spdePrimForest, Finsupp.sum_single_index (by simp),
    one_smul]

@[simp, grind =] theorem spdeForestExtSym_spdePrimForest {L : Type*} {d : ℕ}
    (β : SpdePopulated L d) : spdeForestExtSym (spdePrimForest β) = 1 := by
  rw [spdePrimForest_def, spdeForestExtSym_mkSpdeForest, multiFactorial_zero, one_mul,
    MvPolynomial.degreeFactorialProd_single, Nat.factorial_one]

@[simp, grind =] theorem spdeForestSym_spdePrimForest {L : Type*} {d : ℕ}
    (β : SpdePopulated L d) : spdeForestSym (spdePrimForest β) = spdeSym β.1 := by
  rw [spdeForestSym_def, spdeForestExtSym_spdePrimForest, spdeForestSum_spdePrimForest, one_mul]

@[simp, grind =] theorem spdeLotTargetBox_spdePrimForest {L : Type*} {d : ℕ}
    (β : SpdePopulated L d) : spdeLotTargetBox (spdePrimForest β) β.1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
  rw [mem_spdeLotTargetBox_iff, spdeForestSum_spdePrimForest, tsub_self, spdeNorm_zero] at hγ
  have := γ.2.spdeNorm_pos; omega

theorem spdePrimForest_injective {L : Type*} {d : ℕ} :
    Function.Injective (spdePrimForest (L := L) (d := d)) := fun β₁ β₂ h ↦ by
  have ht := congrArg spdeForestTrees h
  rw [spdeForestTrees_spdePrimForest, spdeForestTrees_spdePrimForest] at ht
  exact (Prod.ext_iff.mp ((Finsupp.single_left_inj one_ne_zero).mp ht)).1

/-- Extended `⋆_2` pairing incorporating the primitive right-unit convention `f ⋆_2 z^0 = f`. -/
noncomputable def spdeStarTwoPair {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (q : MvPolynomial (L × CanonWord d) R)
    (β : SpdePopulated L d) : R :=
  spdePair (spdeStarTwo f q) (monomial β.1 1) +
    constantCoeff q * spdeForestPair (spdeForestBasis f) (spdeForestBasis (spdePrimForest β))

/-- Definitional expansion of `spdeStarTwoPair`. -/
theorem spdeStarTwoPair_def {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (q : MvPolynomial (L × CanonWord d) R)
    (β : SpdePopulated L d) :
    spdeStarTwoPair f q β =
      spdePair (spdeStarTwo f q) (monomial β.1 1) +
        constantCoeff q *
          spdeForestPair (spdeForestBasis f) (spdeForestBasis (spdePrimForest β)) := by rfl

/-- On `q = 1`, `spdeStarTwoPair f 1 β` reduces to the forest pairing against `spdePrimForest β`. -/
theorem spdeStarTwoPair_one {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (β : SpdePopulated L d) :
    spdeStarTwoPair f (1 : MvPolynomial (L × CanonWord d) R) β =
      spdeForestPair (spdeForestBasis f : MvPolynomial (SpdeForestVar L d) R)
        (spdeForestBasis (spdePrimForest β)) := by
  rw [spdeStarTwoPair_def, RingHom.map_one, one_mul]
  suffices h : spdePair (spdeStarTwo f (1 : MvPolynomial (L × CanonWord d) R))
      (monomial β.1 1) = 0 by rw [h, zero_add]
  by_cases hf : f = 0
  · subst hf; classical
    rw [spdeStarTwo_zero, ← C_1, ← monomial_zero', spdePair_monomial, mul_one, mul_one]
    simp [β.2.ne_zero.symm]
  · by_cases ht : spdeForestTrees f = 0
    · have hk : spdeForestK f ≠ 0 := fun hk0 ↦ hf <| by
        rw [← mkSpdeForest_spdeForestK_spdeForestTrees f, hk0, ht, mkSpdeForest_zero]
      have hne : ∃ i, spdeForestK f i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hk (funext hnone)
      obtain ⟨i, hi⟩ := hne
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hpi : ((spdePartial L R i).toLinearMap ^ spdeForestK f i) 1 = 0 := by
        rw [hm, pow_succ, mul_apply_eq_comp,
          show (spdePartial L R i).toLinearMap 1 = 0 from Derivation.map_one_eq_zero _, map_zero]
      have hp1 : spdePartialPow L R (spdeForestK f) 1 = 0 := by
        have hcomm : Set.Pairwise ↑(Finset.univ : Finset (Fin (d + 1)))
            (Function.onFun Commute
              fun j ↦ (spdePartial L R j).toLinearMap ^ spdeForestK f j) :=
          fun a _ b _ _ ↦ Commute.pow_pow
            (LinearMap.ext fun p ↦ spdePartial_comm L R a b p) _ _
        rw [spdePartialPow_eq_noncommProd _ hcomm]
        exact noncommProd_univ_apply_eq_zero_of_erase
          (fun j ↦ (spdePartial L R j).toLinearMap ^ spdeForestK f j)
          (fun a b ↦ Commute.pow_pow (LinearMap.ext fun p ↦ spdePartial_comm L R a b p) _ _)
          hcomm i 1 hpi
      rw [spdeStarTwo_def, spdeForestDerivOp_def, LinearMap.comp_apply, ht,
        spdeDerivOfTrees_zero, hp1, mul_zero, map_zero, LinearMap.zero_apply]
    · rw [spdeStarTwo_def, spdeForestDerivOp_one_eq_zero ht, mul_zero, map_zero,
        LinearMap.zero_apply]

/-- On populated monomials `monomial βbar.1 1`, `spdeStarTwoPair` reduces to `spdePair`. -/
theorem spdeStarTwoPair_populated {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (βbar β : SpdePopulated L d) :
    spdeStarTwoPair f (monomial βbar.1 (1 : R)) β =
      spdePair (spdeStarTwo f (monomial βbar.1 (1 : R))) (monomial β.1 1) := by
  classical
  rw [spdeStarTwoPair_def, MvPolynomial.constantCoeff_monomial,
    ite_eq_right_iff.mpr (fun h ↦ absurd h βbar.2.ne_zero), zero_mul, add_zero]

/-- Explicit coefficient `C(f, βbar, β)` in the first SPDE LOT coproduct formula. -/
noncomputable def spdeLotCoeff {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (βbar β : SpdePopulated L d) : 𝕜 :=
  ((spdeSym β.1 : 𝕜) / ((spdeForestSym f : 𝕜) * (spdeSym βbar.1 : 𝕜))) *
    (spdePair (spdeForestDerivOp L 𝕜 f (monomial βbar.1 1))
      (monomial (β.1 - spdeForestSum f) 1) / (spdeSym (β.1 - spdeForestSum f) : 𝕜))

/-- Definitional expansion of `spdeLotCoeff`. -/
theorem spdeLotCoeff_def {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (βbar β : SpdePopulated L d) :
    spdeLotCoeff (𝕜 := 𝕜) f βbar β =
      ((spdeSym β.1 : 𝕜) / ((spdeForestSym f : 𝕜) * (spdeSym βbar.1 : 𝕜))) *
        (spdePair (spdeForestDerivOp L 𝕜 f (monomial βbar.1 1))
          (monomial (β.1 - spdeForestSum f) 1) / (spdeSym (β.1 - spdeForestSum f) : 𝕜)) := by rfl

/-- Alternative adjoint coefficient for `(f, βbar, β)` from `\bar{D}` and `\bar{\partial}`. -/
noncomputable def spdeLotCoeffAlt {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (βbar β : SpdePopulated L d) : 𝕜 :=
  (1 / (spdeForestExtSym f : 𝕜)) *
    (spdeForestAdjOp L 𝕜 f (monomial (β.1 - spdeForestSum f) 1)).coeff βbar.1

/-- Definitional expansion of `spdeLotCoeffAlt`. -/
theorem spdeLotCoeffAlt_def {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (βbar β : SpdePopulated L d) :
    spdeLotCoeffAlt (𝕜 := 𝕜) f βbar β =
      (1 / (spdeForestExtSym f : 𝕜)) *
        (spdeForestAdjOp L 𝕜 f (monomial (β.1 - spdeForestSum f) 1)).coeff βbar.1 := by rfl

/-- Pairing-quotient form of `spdeLotCoeffAlt` over characteristic-zero fields. -/
theorem spdeLotCoeffAlt_eq_div_spdePair {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (βbar β : SpdePopulated L d) :
    spdeLotCoeffAlt (𝕜 := 𝕜) f βbar β =
      (1 / (spdeForestExtSym f : 𝕜)) *
        (spdePair (spdeForestAdjOp L 𝕜 f (monomial (β.1 - spdeForestSum f) 1))
          (monomial βbar.1 1) / (spdeSym βbar.1 : 𝕜)) := by
  have hsym : (spdeSym βbar.1 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
  rw [spdeLotCoeffAlt_def, spdePair_monomial_right, mul_one, mul_div_cancel_left₀ _ hsym]

/-- Equality of `spdeLotCoeff` and `spdeLotCoeffAlt` whenever `spdeForestSum f ≤ β.1`. -/
theorem spdeLotCoeff_eq_spdeLotCoeffAlt {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ} (βbar β : SpdePopulated L d) (hsum : spdeForestSum f ≤ β.1) :
    spdeLotCoeff (𝕜 := 𝕜) f βbar β = spdeLotCoeffAlt (𝕜 := 𝕜) f βbar β := by
  have hsym_add : spdeSym β.1 = spdeSym (spdeForestSum f) * spdeSym (β.1 - spdeForestSum f) := by
    conv_lhs => rw [← add_tsub_cancel_of_le hsum, spdeSym_add]
  have h2 : (spdeSym (spdeForestSum f) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
  have h3 : (spdeSym βbar.1 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
  have h4 : (spdeSym (β.1 - spdeForestSum f) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
  rw [spdeLotCoeff_def, spdeLotCoeffAlt_def, spdePair_spdeForestDerivOp_eq,
    spdePair_monomial_left, mul_one, hsym_add, spdeForestSym_eq_extSym_mul_symFactor,
    Nat.cast_mul, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  calc _ = ((spdeSym (spdeForestSum f) : 𝕜) * (spdeSym (spdeForestSum f) : 𝕜)⁻¹) *
        ((spdeSym βbar.1 : 𝕜) * (spdeSym βbar.1 : 𝕜)⁻¹) *
        ((spdeSym (β.1 - spdeForestSum f) : 𝕜) * (spdeSym (β.1 - spdeForestSum f) : 𝕜)⁻¹) *
        ((spdeForestExtSym f : 𝕜)⁻¹ *
          (spdeForestAdjOp L 𝕜 f (monomial (β.1 - spdeForestSum f) 1)).coeff βbar.1) := by ring
    _ = _ := by rw [mul_inv_cancel₀ h2, mul_inv_cancel₀ h3, mul_inv_cancel₀ h4]; ring

/-- Truncation of the explicit SPDE Linares–Otto–Tempelmayr coproduct formula at decoration set
`S_N`. -/
noncomputable def spdeLotBox {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (β : SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)) :
    MvPolynomial (SpdeForestVar L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜 :=
  1 ⊗ₜ[𝕜] monomial β.1 1 + spdeForestBasis (spdePrimForest β) ⊗ₜ[𝕜] 1 +
    ∑ f ∈ spdeAdmissibleForests β.1 S_N, ∑ βbar ∈ spdeLotTargetBox f β.1,
      spdeLotCoeff (𝕜 := 𝕜) f βbar β • (spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 1)

/-- Definitional expansion of `spdeLotBox`. -/
theorem spdeLotBox_def {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (β : SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)) :
    spdeLotBox (𝕜 := 𝕜) β S_N =
      1 ⊗ₜ[𝕜] monomial β.1 1 + spdeForestBasis (spdePrimForest β) ⊗ₜ[𝕜] 1 +
        ∑ f ∈ spdeAdmissibleForests β.1 S_N, ∑ βbar ∈ spdeLotTargetBox f β.1,
          spdeLotCoeff (𝕜 := 𝕜) f βbar β • (spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 1) := by rfl

/-- Alternative adjoint form of the truncated SPDE Linares–Otto–Tempelmayr coproduct formula at
decoration set `S_N`. -/
noncomputable def spdeLotBoxAlt {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (β : SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)) :
    MvPolynomial (SpdeForestVar L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜 :=
  1 ⊗ₜ[𝕜] monomial β.1 1 + spdeForestBasis (spdePrimForest β) ⊗ₜ[𝕜] 1 +
    ∑ f ∈ spdeAdmissibleForests β.1 S_N, (1 / (spdeForestExtSym f : 𝕜)) •
      (spdeForestBasis f ⊗ₜ[𝕜] spdeForestAdjOp L 𝕜 f (monomial (β.1 - spdeForestSum f) 1))

/-- Definitional expansion of `spdeLotBoxAlt`. -/
theorem spdeLotBoxAlt_def {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (β : SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)) :
    spdeLotBoxAlt (𝕜 := 𝕜) β S_N =
      1 ⊗ₜ[𝕜] monomial β.1 1 + spdeForestBasis (spdePrimForest β) ⊗ₜ[𝕜] 1 +
        ∑ f ∈ spdeAdmissibleForests β.1 S_N, (1 / (spdeForestExtSym f : 𝕜)) •
          (spdeForestBasis f ⊗ₜ[𝕜]
            spdeForestAdjOp L 𝕜 f (monomial (β.1 - spdeForestSum f) 1)) := by rfl

/-- Equivalence of `spdeLotBox` and `spdeLotBoxAlt` over characteristic-zero fields. -/
theorem spdeLotBox_eq_spdeLotBoxAlt {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (β : SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)) :
    spdeLotBox (𝕜 := 𝕜) β S_N = spdeLotBoxAlt (𝕜 := 𝕜) β S_N := by
  classical
  rw [spdeLotBox_def, spdeLotBoxAlt_def]
  refine congrArg ((1 ⊗ₜ[𝕜] monomial β.1 1 +
    spdeForestBasis (spdePrimForest β) ⊗ₜ[𝕜] 1) + ·) (Finset.sum_congr rfl fun f hf ↦ ?_)
  have hsum : spdeForestSum f ≤ β.1 := ((mem_spdeAdmissibleForests_iff β.1 S_N f).mp hf).2.1
  set q := spdeForestAdjOp L 𝕜 f (monomial (β.1 - spdeForestSum f) 1)
  have hq : q = ∑ βbar ∈ spdeLotTargetBox f β.1,
      q.coeff βbar.1 • (monomial βbar.1 (1 : 𝕜)) := by
    simp_rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have himg : (∑ βbar ∈ spdeLotTargetBox f β.1, monomial βbar.1 (q.coeff βbar.1)) =
        ∑ γ ∈ (spdeLotTargetBox f β.1).image Subtype.val, monomial γ (q.coeff γ) := by
      symm; exact Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h
    rw [himg]
    conv_lhs => rw [q.as_sum]
    exact Finset.sum_subset
      (fun γ hγ ↦ (mem_support_spdeForestAdjOp_mem_spdeLotTargetBox hsum hγ).2)
      fun γ _ hγ ↦ by rw [MvPolynomial.notMem_support_iff.mp hγ, MvPolynomial.monomial_zero]
  conv_rhs => rw [hq]
  simp_rw [TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun βbar _ ↦ congrArg (· • _)
    ((spdeLotCoeff_eq_spdeLotCoeffAlt βbar β hsum).trans (spdeLotCoeffAlt_def f βbar β))

private lemma spdeTensorPair_lotSum_eq_zero {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ} {γ : (L × CanonWord d) →₀ ℕ}
    {β : SpdePopulated L d} {S_N : Finset (Fin (d + 1) → ℕ)}
    (h : f ∉ spdeAdmissibleForests β.1 S_N ∨ ¬ IsSpdePopulated γ) :
    spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial γ 1)
      (∑ g ∈ spdeAdmissibleForests β.1 S_N, ∑ δ ∈ spdeLotTargetBox g β.1,
        spdeLotCoeff (𝕜 := 𝕜) g δ β • (spdeForestBasis g ⊗ₜ[𝕜] monomial δ.1 1)) = 0 := by
  classical
  simp only [map_sum]; refine Finset.sum_eq_zero fun g hg ↦ Finset.sum_eq_zero fun δ _ ↦ ?_
  rw [map_smul, smul_eq_mul, spdeTensorPair_tmul, spdeForestPair_spdeForestBasis,
    spdePair_monomial]
  split_ifs with hfg hgd <;>
    [exact h.elim (fun hf ↦ absurd (hfg ▸ hg) hf) (fun hγ ↦ absurd (hgd ▸ δ.2) hγ);
      simp; simp; simp]

private lemma spdeTensorPair_lotSum_populated {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ} {β : SpdePopulated L d} {S_N : Finset (Fin (d + 1) → ℕ)}
    (hf : f ∈ spdeAdmissibleForests β.1 S_N) (βbar : SpdePopulated L d)
    [Decidable (βbar ∈ spdeLotTargetBox f β.1)] :
    spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 1)
      (∑ g ∈ spdeAdmissibleForests β.1 S_N, ∑ δ ∈ spdeLotTargetBox g β.1,
        spdeLotCoeff (𝕜 := 𝕜) g δ β • (spdeForestBasis g ⊗ₜ[𝕜] monomial δ.1 1)) =
      if βbar ∈ spdeLotTargetBox f β.1 then
        spdeLotCoeff (𝕜 := 𝕜) f βbar β * ((spdeForestSym f : 𝕜) * (spdeSym βbar.1 : 𝕜)) else 0 := by
  classical
  rw [map_sum, Finset.sum_eq_single f (fun g _ hne ↦ by
      simp only [map_sum]; exact Finset.sum_eq_zero fun δ _ ↦ by
        rw [map_smul, smul_eq_mul, spdeTensorPair_tmul, spdeForestPair_spdeForestBasis,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_mul, mul_zero])
    (fun h ↦ absurd hf h), map_sum]
  split_ifs with hmem
  · rw [Finset.sum_eq_single βbar (fun δ _ hne ↦ by
        rw [map_smul, smul_eq_mul, spdeTensorPair_tmul, spdePair_monomial,
          ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.ext h.symm) hne), mul_zero, mul_zero])
      (fun h ↦ absurd hmem h), map_smul, smul_eq_mul, spdeTensorPair_tmul,
      spdeForestPair_spdeForestBasis, spdePair_monomial,
      ite_eq_left_iff.mpr (absurd rfl), ite_eq_left_iff.mpr (absurd rfl), mul_one, mul_one]
  · exact Finset.sum_eq_zero fun δ hδ ↦ by
      rw [map_smul, smul_eq_mul, spdeTensorPair_tmul, spdePair_monomial]
      split_ifs with h <;> [exact absurd (Subtype.ext h ▸ hδ) hmem; simp]

/-- Non-primitive duality for `spdeLotBox` once all tree `\mathbf{n}`-decorations of `f`
belong to `S_N`. -/
theorem spdeTensorPair_spdeLotBox_nonprimitive {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ} (hf0 : f ≠ 0)
    {S_N : Finset (Fin (d + 1) → ℕ)} (hSN : ∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N)
    (βbar β : SpdePopulated L d) :
    spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 1) (spdeLotBox (𝕜 := 𝕜) β S_N) =
      spdePair (spdeStarTwo f (monomial βbar.1 1)) (monomial β.1 1) := by
  classical
  rw [spdeLotBox_def, map_add, map_add, spdeTensorPair_tmul, ← spdeForestBasis_zero (R := 𝕜),
    spdeForestPair_spdeForestBasis, ite_eq_right_iff.mpr (fun h ↦ absurd h hf0), zero_mul,
    zero_add, spdeTensorPair_tmul, spdePair_monomial_left, mul_one,
    coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm βbar.2.ne_zero), mul_zero, mul_zero,
    zero_add, spdePair_spdeStarTwo_monomial]
  by_cases hmem : f ∈ spdeAdmissibleForests β.1 S_N
  · have hsum : spdeForestSum f ≤ β.1 := ((mem_spdeAdmissibleForests_iff β.1 S_N f).mp hmem).2.1
    rw [spdeTensorPair_lotSum_populated hmem, ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
    split_ifs with hbox
    · have hsym : spdeSym β.1 = spdeSym (spdeForestSum f) * spdeSym (β.1 - spdeForestSum f) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hsum, spdeSym_add]
      have h1 : (spdeForestSym f : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeForestSym_ne_zero f)
      have h2 : (spdeSym βbar.1 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
      have h3 : (spdeSym (β.1 - spdeForestSum f) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (spdeSym_ne_zero _)
      rw [spdeLotCoeff_def, hsym, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv]
      calc _ = ((spdeForestSym f : 𝕜) * (spdeForestSym f : 𝕜)⁻¹) *
            ((spdeSym βbar.1 : 𝕜) * (spdeSym βbar.1 : 𝕜)⁻¹) *
            ((spdeSym (β.1 - spdeForestSum f) : 𝕜) * (spdeSym (β.1 - spdeForestSum f) : 𝕜)⁻¹) *
            ((spdeSym (spdeForestSum f) : 𝕜) *
              spdePair (spdeForestDerivOp L 𝕜 f (monomial βbar.1 1))
                (monomial (β.1 - spdeForestSum f) 1)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_inv_cancel₀ h3]; ring
    · rw [spdePair_spdeForestDerivOp_eq_zero_of_notMem_targetBox hbox, mul_zero]
  · rw [spdeTensorPair_lotSum_eq_zero (Or.inl hmem)]
    split_ifs with hsum
    · have hlt : ∃ i, spdeCoordB i (β.1 - spdeForestSum f) < spdeForestK f i := by
        by_contra hnone; push Not at hnone
        exact hmem ((mem_spdeAdmissibleForests_iff _ _ _).mpr ⟨hf0, hsum, hnone, hSN⟩)
      rw [spdeForestDerivOp_def, LinearMap.comp_apply,
        (spdePair_spdePartialPow_eq_zero_of_lt_k _ hlt).2, mul_zero]
    · rfl

/-- Non-primitive terms whose `\mathbf{n}`-decorations escape `S_N` pair to `0` against
`spdeLotBox`. -/
theorem spdeTensorPair_spdeLotBox_nonprimitive_notMem {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ} (hf0 : f ≠ 0)
    {S_N : Finset (Fin (d + 1) → ℕ)} (hout : ∃ p ∈ (spdeForestTrees f).support, p.2 ∉ S_N)
    (βbar β : SpdePopulated L d) :
    spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 1) (spdeLotBox (𝕜 := 𝕜) β S_N) =
      0 := by
  classical
  have hnot : f ∉ spdeAdmissibleForests β.1 S_N := fun hm ↦ by
    obtain ⟨p, hp, hpn⟩ := hout
    exact hpn (((mem_spdeAdmissibleForests_iff _ _ _).mp hm).2.2.2 p hp)
  rw [spdeLotBox_def, map_add, map_add, spdeTensorPair_lotSum_eq_zero (Or.inl hnot), add_zero,
    spdeTensorPair_tmul, ← spdeForestBasis_zero (R := 𝕜), spdeForestPair_spdeForestBasis,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hf0), zero_mul, zero_add, spdeTensorPair_tmul,
    spdePair_monomial_left, mul_one, coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm βbar.2.ne_zero), mul_zero, mul_zero]

/-- Empty-forest duality identity for `spdeLotBox`. -/
theorem spdeTensorPair_spdeLotBox_emptyForest {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (βbar β : SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)) :
    spdeTensorPair
        ((1 : MvPolynomial (SpdeForestVar L d) 𝕜) ⊗ₜ[𝕜] monomial βbar.1 1)
        (spdeLotBox (𝕜 := 𝕜) β S_N) =
      spdePair (spdeStarTwo 0 (monomial βbar.1 1)) (monomial β.1 1) := by
  classical
  have h0 : (0 : SpdeForestVar L d →₀ ℕ) ∉ spdeAdmissibleForests β.1 S_N := fun h ↦
    ((mem_spdeAdmissibleForests_iff _ _ _).mp h).1 rfl
  rw [spdeLotBox_def, map_add, map_add, spdeTensorPair_tmul, spdeTensorPair_tmul,
    ← spdeForestBasis_zero (L := L) (R := 𝕜) (d := d),
    spdeTensorPair_lotSum_eq_zero (Or.inl h0), add_zero,
    spdeForestPair_spdeForestBasis, spdeForestPair_spdeForestBasis,
    ite_eq_left_iff.mpr (absurd rfl), spdeForestSym_zero, Nat.cast_one, one_mul,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (spdePrimForest_ne_zero β)), zero_mul, add_zero,
    spdeStarTwo_zero]

/-- Right-unit duality identity for `spdeLotBox`. -/
theorem spdeTensorPair_spdeLotBox_unitRight {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (β : SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)) :
    spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial (L × CanonWord d) 𝕜))
        (spdeLotBox (𝕜 := 𝕜) β S_N) =
      spdeForestPair (spdeForestBasis f : MvPolynomial (SpdeForestVar L d) 𝕜)
        (spdeForestBasis (spdePrimForest β)) := by
  classical
  rw [spdeLotBox_def, map_add, map_add]
  conv_lhs => arg 2; rw [← MvPolynomial.C_1 (R := 𝕜), ← MvPolynomial.monomial_zero',
    spdeTensorPair_lotSum_eq_zero (Or.inr not_isSpdePopulated_zero)]
  rw [add_zero, spdeTensorPair_tmul, spdeTensorPair_tmul, spdePair_monomial_right, mul_one,
    coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm β.2.ne_zero), mul_zero, mul_zero,
    zero_add]
  conv_lhs => arg 2; rw [← MvPolynomial.C_1 (R := 𝕜), ← MvPolynomial.monomial_zero',
    spdePair_monomial, ite_eq_left_iff.mpr (absurd rfl), spdeSym_zero, Nat.cast_one, mul_one,
    mul_one]
  rw [mul_one]

private lemma spdePair_spdeStarTwo_monomial_eq_zero_of_not_isPopulated {L 𝕜 : Type*} [Field 𝕜]
    [CharZero 𝕜] {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) {γ : (L × CanonWord d) →₀ ℕ}
    (hnot : ¬ IsSpdePopulated γ) (β : SpdePopulated L d) :
    spdePair (spdeStarTwo f (monomial γ (1 : 𝕜))) (monomial β.1 1) = (0 : 𝕜) := by
  rw [spdePair_spdeStarTwo_monomial]; split_ifs with hsum
  · rw [spdePair_spdeForestDerivOp_eq, spdePair_monomial_left, mul_one]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (MvPolynomial.notMem_support_iff.mp
      fun hm ↦ hnot ((isSpdePopulated_iff γ).mpr ?_)))
    rw [spdeFertility_of_mem_support_spdeForestAdjOp f hm, spdeFertility_sub_spdeForestSum hsum]
    ring
  · rfl

/-- Unified duality identity for `spdeLotBox` against `spdeStarTwoPair` on any forest
`f : SpdeForestVar L d →₀ ℕ` whose tree `\mathbf{n}`-decorations lie in `S_N` (including empty
and pure spatial-derivative forests). -/
theorem spdeTensorPair_spdeLotBox_starTwoPair {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ}
    {S_N : Finset (Fin (d + 1) → ℕ)} (hSN : ∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N)
    (q : MvPolynomial (L × CanonWord d) 𝕜) (β : SpdePopulated L d) :
    spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] q) (spdeLotBox (𝕜 := 𝕜) β S_N) =
      spdeStarTwoPair f q β := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ih₁, ih₂, spdeStarTwoPair_def,
      spdeStarTwo_def, mul_add]; ring
  | monomial γ a =>
    rw [← mul_one a, ← smul_eq_mul, ← MvPolynomial.smul_monomial, TensorProduct.tmul_smul,
      map_smul, LinearMap.smul_apply, smul_eq_mul, spdeStarTwoPair_def, spdeStarTwo_def,
      map_smul, mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul,
      MvPolynomial.constantCoeff_smul, smul_eq_mul, mul_assoc, ← mul_add]
    refine congrArg (a * ·) ?_
    by_cases hγ0 : γ = 0
    · subst hγ0; rw [MvPolynomial.monomial_zero', map_one, spdeTensorPair_spdeLotBox_unitRight,
        ← spdeStarTwo_def, ← spdeStarTwoPair_def, spdeStarTwoPair_one]
    · by_cases hpop : IsSpdePopulated γ
      · rw [← spdeStarTwo_def, ← spdeStarTwoPair_def,
          show γ = (⟨γ, hpop⟩ : SpdePopulated L d).1 from rfl, spdeStarTwoPair_populated]
        by_cases hf0 : f = 0
        · subst hf0; rw [spdeForestBasis_zero, spdeTensorPair_spdeLotBox_emptyForest]
        · exact spdeTensorPair_spdeLotBox_nonprimitive hf0 hSN ⟨γ, hpop⟩ β
      · rw [MvPolynomial.constantCoeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hγ0),
          zero_mul, add_zero, ← spdeStarTwo_def,
          spdePair_spdeStarTwo_monomial_eq_zero_of_not_isPopulated f hpop β, spdeLotBox_def,
          map_add, map_add, spdeTensorPair_lotSum_eq_zero (Or.inr hpop), add_zero,
          spdeTensorPair_tmul, spdePair_monomial,
          ite_eq_right_iff.mpr (fun (h : γ = β.1) ↦ absurd (h.symm ▸ β.2) hpop), mul_zero,
          zero_add, spdeTensorPair_tmul, spdePair_monomial_left, mul_one, coeff_one,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hγ0), mul_zero, mul_zero]

/-- Unified duality identity for `spdeLotBoxAlt` against `spdeStarTwoPair` on any forest
`f : SpdeForestVar L d →₀ ℕ` whose tree `\mathbf{n}`-decorations lie in `S_N`. -/
theorem spdeTensorPair_spdeLotBoxAlt_starTwoPair {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ}
    {S_N : Finset (Fin (d + 1) → ℕ)} (hSN : ∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N)
    (q : MvPolynomial (L × CanonWord d) 𝕜) (β : SpdePopulated L d) :
    spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] q) (spdeLotBoxAlt (𝕜 := 𝕜) β S_N) =
      spdeStarTwoPair f q β := by
  rw [← spdeLotBox_eq_spdeLotBoxAlt]
  exact spdeTensorPair_spdeLotBox_starTwoPair hSN q β

/-- Series stabilization: for any forest `f : SpdeForestVar L d →₀ ℕ`, once `S_N` contains all
tree `\mathbf{n}`-decorations of `f`, enlarging `S_N ⊆ S_N'` leaves the `f`-pairing against
`spdeLotBox` unchanged. -/
theorem spdeTensorPair_spdeLotBox_stabilize {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ}
    {S_N S_N' : Finset (Fin (d + 1) → ℕ)} (hsub : S_N ⊆ S_N')
    (hSN : ∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N)
    (q : MvPolynomial (L × CanonWord d) 𝕜) (β : SpdePopulated L d) :
    spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] q) (spdeLotBox (𝕜 := 𝕜) β S_N') =
      spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] q) (spdeLotBox (𝕜 := 𝕜) β S_N) := by
  rw [spdeTensorPair_spdeLotBox_starTwoPair (fun p hp ↦ hsub (hSN p hp)) q β,
    spdeTensorPair_spdeLotBox_starTwoPair hSN q β]

/-- Generating set spanning the range of `spdeLotBox` and `spdeLotBoxAlt`. -/
def spdeLotSpanSet (L 𝕜 : Type*) [CommSemiring 𝕜] {d : ℕ} :
    Set (MvPolynomial (SpdeForestVar L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜) :=
  { t | (∃ βbar : SpdePopulated L d, t = 1 ⊗ₜ[𝕜] monomial βbar.1 (1 : 𝕜)) ∨
        (∃ f : SpdeForestVar L d →₀ ℕ, f ≠ 0 ∧
          t = spdeForestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial (L × CanonWord d) 𝕜)) ∨
        (∃ (f : SpdeForestVar L d →₀ ℕ) (βbar : SpdePopulated L d),
          f ≠ 0 ∧ t = spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 (1 : 𝕜)) }

/-- Definitional expansion of `spdeLotSpanSet`. -/
theorem spdeLotSpanSet_def (L 𝕜 : Type*) [CommSemiring 𝕜] {d : ℕ} :
    spdeLotSpanSet L 𝕜 (d := d) =
      { t | (∃ βbar : SpdePopulated L d, t = 1 ⊗ₜ[𝕜] monomial βbar.1 (1 : 𝕜)) ∨
            (∃ f : SpdeForestVar L d →₀ ℕ, f ≠ 0 ∧
              t = spdeForestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial (L × CanonWord d) 𝕜)) ∨
            (∃ (f : SpdeForestVar L d →₀ ℕ) (βbar : SpdePopulated L d),
              f ≠ 0 ∧ t = spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 (1 : 𝕜)) } :=
  by rfl

/-- `spdeLotBox β S_N` lies in the `𝕜`-span of `spdeLotSpanSet L 𝕜`. -/
theorem spdeLotBox_mem_span {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (β : SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)) :
    spdeLotBox (𝕜 := 𝕜) β S_N ∈ Submodule.span 𝕜 (spdeLotSpanSet L 𝕜) := by
  rw [spdeLotBox_def]; exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.subset_span (Or.inl ⟨β, rfl⟩)) (Submodule.subset_span (Or.inr (Or.inl
      ⟨spdePrimForest β, spdePrimForest_ne_zero β, rfl⟩))))
    (Submodule.sum_mem _ fun f hf ↦ Submodule.sum_mem _ fun βbar _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr
        ⟨f, βbar, ((mem_spdeAdmissibleForests_iff β.1 S_N f).mp hf).1, rfl⟩))))

/-- `spdeLotBoxAlt β S_N` lies in the `𝕜`-span of `spdeLotSpanSet L 𝕜`. -/
theorem spdeLotBoxAlt_mem_span {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (β : SpdePopulated L d) (S_N : Finset (Fin (d + 1) → ℕ)) :
    spdeLotBoxAlt (𝕜 := 𝕜) β S_N ∈ Submodule.span 𝕜 (spdeLotSpanSet L 𝕜) :=
  (spdeLotBox_eq_spdeLotBoxAlt (𝕜 := 𝕜) β S_N) ▸ spdeLotBox_mem_span β S_N

private lemma exists_finset_spdeForestBasis_tmul {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (x : MvPolynomial (SpdeForestVar L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜) :
    ∃ (s : Finset (SpdeForestVar L d →₀ ℕ))
      (q : (SpdeForestVar L d →₀ ℕ) → MvPolynomial (L × CanonWord d) 𝕜),
      x = ∑ f ∈ s, spdeForestBasis f ⊗ₜ[𝕜] q f := by
  classical induction x using TensorProduct.inductionOn with
  | tmul P r =>
    refine ⟨P.support, fun f ↦ P.coeff f • r, ?_⟩
    conv_lhs => rw [P.as_sum, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun f _ ↦ by
      rw [← TensorProduct.smul_tmul, spdeForestBasis_def, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
  | add x₁ x₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, q₁, rfl⟩; rcases ih₂ with ⟨s₂, q₂, rfl⟩
    refine ⟨s₁ ∪ s₂, fun f ↦ (if f ∈ s₁ then q₁ f else 0) + (if f ∈ s₂ then q₂ f else 0), ?_⟩
    have hs (a : Finset _) (hab : a ⊆ s₁ ∪ s₂)
        (r : _ → MvPolynomial (L × CanonWord d) 𝕜) :
        ∑ f ∈ s₁ ∪ s₂, (spdeForestBasis f : MvPolynomial (SpdeForestVar L d) 𝕜) ⊗ₜ[𝕜]
          (if f ∈ a then r f else 0) = ∑ f ∈ a, spdeForestBasis f ⊗ₜ[𝕜] r f :=
      (Finset.sum_subset hab fun _ _ h ↦ by simp [h]).symm.trans
        (Finset.sum_congr rfl fun _ h ↦ by simp [h])
    simp_rw [TensorProduct.tmul_add, Finset.sum_add_distrib,
      hs s₁ Finset.subset_union_left q₁, hs s₂ Finset.subset_union_right q₂]

/-- Global nondegeneracy of `spdeTensorPair` over any characteristic-zero field `𝕜`. -/
theorem spdeTensorPair_eq_zero_of_forall {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    {x : MvPolynomial (SpdeForestVar L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜}
    (hx : ∀ (f : SpdeForestVar L d →₀ ℕ) (γ : (L × CanonWord d) →₀ ℕ),
      spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial γ 1) x = 0) : x = 0 := by
  classical
  obtain ⟨s, q, rfl⟩ := exists_finset_spdeForestBasis_tmul x
  refine Finset.sum_eq_zero fun f₀ hf₀ ↦ ?_
  have hq0 : q f₀ = 0 := by
    ext γ₀; have hpair := hx f₀ γ₀
    rw [map_sum, Finset.sum_eq_single f₀ (fun f _ hne ↦ by
        simp [spdeTensorPair_tmul, spdeForestPair_spdeForestBasis, hne.symm])
      (fun h ↦ absurd hf₀ h), spdeTensorPair_tmul, spdeForestPair_spdeForestBasis,
      spdePair_monomial_left, mul_one, ite_eq_left_iff.mpr (absurd rfl)] at hpair
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hpair).resolve_left
      (Nat.cast_ne_zero.mpr (spdeForestSym_ne_zero f₀)))).resolve_left
      (Nat.cast_ne_zero.mpr (spdeSym_ne_zero γ₀))
  rw [hq0, TensorProduct.tmul_zero]

private lemma spdeTensorPair_basis_mem_spdeLotSpanSet_eq_zero {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    {f : SpdeForestVar L d →₀ ℕ} {γ : (L × CanonWord d) →₀ ℕ}
    (hnot : ¬ ((f = 0 ∧ IsSpdePopulated γ) ∨
      (f ≠ 0 ∧ (γ = 0 ∨ IsSpdePopulated γ))))
    {t : MvPolynomial (SpdeForestVar L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜}
    (ht : t ∈ spdeLotSpanSet L 𝕜) :
    spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial γ 1) t = 0 := by
  classical
  rcases ht with ⟨βbar, rfl⟩ | ⟨g, hg0, rfl⟩ | ⟨g, βbar, hg0, rfl⟩
  · rw [spdeTensorPair_tmul, ← spdeForestBasis_zero (R := 𝕜), spdeForestPair_spdeForestBasis,
      spdePair_monomial]
    split_ifs with h1 h2 <;>
      [exact absurd (Or.inl ⟨h1, h2 ▸ βbar.2⟩) hnot; simp; simp; simp]
  · rw [spdeTensorPair_tmul, spdeForestPair_spdeForestBasis, spdePair_monomial_left, mul_one,
      coeff_one]
    split_ifs with h1 h2 <;>
      [exact absurd (Or.inr ⟨h1 ▸ hg0, Or.inl h2.symm⟩) hnot; simp; simp; simp]
  · rw [spdeTensorPair_tmul, spdeForestPair_spdeForestBasis, spdePair_monomial]
    split_ifs with h1 h2 <;>
      [exact absurd (Or.inr ⟨h1 ▸ hg0, Or.inr (h2 ▸ βbar.2)⟩) hnot; simp; simp; simp]

/-- Span uniqueness for `spdeLotBox β S_N` on `Submodule.span 𝕜 (spdeLotSpanSet L 𝕜)`. -/
theorem spdeLotBox_eq_of_tensorPair_eq {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    {β : SpdePopulated L d} {S_N : Finset (Fin (d + 1) → ℕ)}
    {x : MvPolynomial (SpdeForestVar L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜}
    (hx_span : x ∈ Submodule.span 𝕜 (spdeLotSpanSet L 𝕜))
    (h_empty : ∀ βbar : SpdePopulated L d,
      spdeTensorPair ((1 : MvPolynomial (SpdeForestVar L d) 𝕜) ⊗ₜ[𝕜] monomial βbar.1 1) x =
        spdeStarTwoPair 0 (monomial βbar.1 1) β)
    (h_unit : ∀ f : SpdeForestVar L d →₀ ℕ, f ≠ 0 →
      spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial (L × CanonWord d) 𝕜)) x =
        spdeStarTwoPair f 1 β)
    (h_nonprim : ∀ (f : SpdeForestVar L d →₀ ℕ) (βbar : SpdePopulated L d),
      f ≠ 0 → (∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N) →
        spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 1) x =
          spdeStarTwoPair f (monomial βbar.1 1) β)
    (h_out : ∀ (f : SpdeForestVar L d →₀ ℕ) (βbar : SpdePopulated L d),
      f ≠ 0 → (∃ p ∈ (spdeForestTrees f).support, p.2 ∉ S_N) →
        spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 1) x = 0) :
    x = spdeLotBox (𝕜 := 𝕜) β S_N := by
  classical
  rw [← sub_eq_zero]; refine spdeTensorPair_eq_zero_of_forall fun f γ ↦ ?_
  rw [map_sub, sub_eq_zero]
  by_cases hcase : (f = 0 ∧ IsSpdePopulated γ) ∨
      (f ≠ 0 ∧ (γ = 0 ∨ IsSpdePopulated γ))
  · rcases hcase with ⟨rfl, hγ⟩ | ⟨hf0, rfl | hγ⟩
    · rw [spdeForestBasis_zero, h_empty ⟨γ, hγ⟩,
        spdeTensorPair_spdeLotBox_emptyForest ⟨γ, hγ⟩ β S_N]
      exact spdeStarTwoPair_populated 0 ⟨γ, hγ⟩ β
    · rw [MvPolynomial.monomial_zero', map_one, h_unit f hf0, spdeStarTwoPair_one,
        spdeTensorPair_spdeLotBox_unitRight]
    · by_cases hSN : ∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N
      · rw [h_nonprim f ⟨γ, hγ⟩ hf0 hSN,
          spdeTensorPair_spdeLotBox_nonprimitive hf0 hSN ⟨γ, hγ⟩ β]
        exact spdeStarTwoPair_populated f ⟨γ, hγ⟩ β
      · push Not at hSN
        rw [h_out f ⟨γ, hγ⟩ hf0 hSN,
          (spdeTensorPair_spdeLotBox_nonprimitive_notMem hf0 hSN ⟨γ, hγ⟩ β)]
  · have hzero : spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial γ 1)
        (x - spdeLotBox (𝕜 := 𝕜) β S_N) = 0 := Submodule.span_induction (p := fun t _ ↦
          spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial γ 1) t = 0)
        (fun _ ht ↦ spdeTensorPair_basis_mem_spdeLotSpanSet_eq_zero hcase ht) (map_zero _)
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha])
        (Submodule.sub_mem _ hx_span (spdeLotBox_mem_span β S_N))
    rwa [map_sub, sub_eq_zero] at hzero

/-- Span uniqueness for `spdeLotBoxAlt β S_N` on `Submodule.span 𝕜 (spdeLotSpanSet L 𝕜)`. -/
theorem spdeLotBoxAlt_eq_of_tensorPair_eq {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    {β : SpdePopulated L d} {S_N : Finset (Fin (d + 1) → ℕ)}
    {x : MvPolynomial (SpdeForestVar L d) 𝕜 ⊗[𝕜] MvPolynomial (L × CanonWord d) 𝕜}
    (hx_span : x ∈ Submodule.span 𝕜 (spdeLotSpanSet L 𝕜))
    (h_empty : ∀ βbar : SpdePopulated L d,
      spdeTensorPair ((1 : MvPolynomial (SpdeForestVar L d) 𝕜) ⊗ₜ[𝕜] monomial βbar.1 1) x =
        spdeStarTwoPair 0 (monomial βbar.1 1) β)
    (h_unit : ∀ f : SpdeForestVar L d →₀ ℕ, f ≠ 0 →
      spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] (1 : MvPolynomial (L × CanonWord d) 𝕜)) x =
        spdeStarTwoPair f 1 β)
    (h_nonprim : ∀ (f : SpdeForestVar L d →₀ ℕ) (βbar : SpdePopulated L d),
      f ≠ 0 → (∀ p ∈ (spdeForestTrees f).support, p.2 ∈ S_N) →
        spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 1) x =
          spdeStarTwoPair f (monomial βbar.1 1) β)
    (h_out : ∀ (f : SpdeForestVar L d →₀ ℕ) (βbar : SpdePopulated L d),
      f ≠ 0 → (∃ p ∈ (spdeForestTrees f).support, p.2 ∉ S_N) →
        spdeTensorPair (spdeForestBasis f ⊗ₜ[𝕜] monomial βbar.1 1) x = 0) :
    x = spdeLotBoxAlt (𝕜 := 𝕜) β S_N :=
  (spdeLotBox_eq_of_tensorPair_eq hx_span h_empty h_unit h_nonprim h_out).trans
    (spdeLotBox_eq_spdeLotBoxAlt β S_N)

end LotCoproduct

end Papers.arxiv_2405_11314.Spde
