module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waqar Mirza, Nikhil Karamchandani, Niranjan
   Balachandran, "Cascaded Group Testing", arXiv:2405.17917 (v2),
   https://arxiv.org/abs/2405.17917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17917.Characterization
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-!
# Cascaded Group Testing: Randomized Upper Bound (Claim 2)

Formalization of Appendix D (`Sec:RClaim`, Claim 2 / `Claim:UB`) of Mirza, Karamchandani, and
Balachandran, *Cascaded Group Testing* (`arXiv:2405.17917v2`), proved under standard Lean axioms.

## Main declarations

- `randomTupleDesign`: the testing design formed by a `T`-tuple of permutations in
  `Fin T → Equiv.Perm (Fin N)`.
- `optimalTests_le_floor_logb_add_one`: first upper bound of Claim 2 (`Claim:UB`),
  `T(N, K) ≤ ⌊log_{K/(K - 1)}(K * choose(N, K))⌋ + 1` for `2 ≤ K ≤ N`.
- `floor_logb_add_one_le_ceil_mul_log`: second inequality of Claim 2 (`Claim:UB`),
  `⌊log_{K/(K - 1)}(K * choose(N, K))⌋ + 1 ≤ ⌈K * log(K * choose(N, K))⌉` for `2 ≤ K ≤ N`.

## Source correspondence

- Appendix D (`Sec:RClaim`, `Claim:UB`, lines 528–564): `randomTupleDesign`,
  `optimalTests_le_floor_logb_add_one`, `floor_logb_add_one_le_ceil_mul_log`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17917

/-- The testing design on `Fin N` induced by a `T`-tuple `ω : Fin T → Equiv.Perm (Fin N)` of
full-universe permutations. -/
@[expose] def randomTupleDesign {N T : ℕ} (ω : Fin T → Equiv.Perm (Fin N)) :
    TestingDesign (Fin N) :=
  Finset.univ.image fun j : Fin T ↦ CascadedTest.ofFinPerm (ω j)

theorem randomTupleDesign_def {N T : ℕ} (ω : Fin T → Equiv.Perm (Fin N)) :
    randomTupleDesign ω = Finset.univ.image fun j : Fin T ↦ CascadedTest.ofFinPerm (ω j) :=
  rfl

theorem card_randomTupleDesign_le {N T : ℕ} (ω : Fin T → Equiv.Perm (Fin N)) :
    (randomTupleDesign ω).card ≤ T := by
  rw [randomTupleDesign_def]
  exact le_trans Finset.card_image_le (by simp)

private lemma ofFinPerm_items {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (CascadedTest.ofFinPerm σ).items = (List.finRange N).map σ :=
  rfl

private lemma outcome_ofFinPerm_swap_left {N : ℕ} (S : Finset (Fin N)) {u₁ u₂ : Fin N}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (σ : Equiv.Perm (Fin N)) :
    (CascadedTest.ofFinPerm (Equiv.swap u₁ u₂ * σ)).outcome S =
      ((CascadedTest.ofFinPerm σ).outcome S).map (Equiv.swap u₁ u₂) := by
  set τ := Equiv.swap u₁ u₂
  have hmem : ∀ x : Fin N, (τ x ∈ S) = (x ∈ S) := by
    intro x
    apply propext
    by_cases hx1 : x = u₁
    · subst hx1; simp [τ, hu₁, hu₂]
    · by_cases hx2 : x = u₂
      · subst hx2; simp [τ, hu₁, hu₂]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hfilt : ((CascadedTest.ofFinPerm (τ * σ)).items.filter (· ∈ S)) =
      ((CascadedTest.ofFinPerm σ).items.filter (· ∈ S)).map τ := by
    simp only [ofFinPerm_items, Equiv.Perm.coe_mul]
    induction List.finRange N with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.filter_cons, Function.comp_apply, decide_eq_true_eq]
      by_cases ha : σ a ∈ S
      · have hτa : τ (σ a) ∈ S := (hmem (σ a)).mpr ha
        simp [ha, hτa, ih]
      · have hτa : τ (σ a) ∉ S := fun h ↦ ha ((hmem (σ a)).mp h)
        simp [ha, hτa, ih]
  simp only [CascadedTest.outcome_def, hfilt, List.head?_map]

private def goodPerm {N : ℕ} (S : Finset (Fin N)) (v : Fin N) :
    Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ ↦ (CascadedTest.ofFinPerm σ).outcome S = some v

private def badPerm {N : ℕ} (S : Finset (Fin N)) (v : Fin N) :
    Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ ↦ (CascadedTest.ofFinPerm σ).outcome S ≠ some v

private lemma card_goodPerm_eq {N : ℕ} (S : Finset (Fin N)) {u₁ u₂ : Fin N}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) :
    (goodPerm S u₁).card = (goodPerm S u₂).card := by
  set τ := Equiv.swap u₁ u₂
  refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [goodPerm, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [outcome_ofFinPerm_swap_left S hu₁ hu₂ σ, hσ]
    simp
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [goodPerm, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨τ * σ, ?_, by simp [τ]⟩
    rw [outcome_ofFinPerm_swap_left S hu₁ hu₂ σ, hσ]
    simp

private lemma exists_outcome_ofFinPerm_eq_some {N : ℕ} {S : Finset (Fin N)}
    (hS : S.Nonempty) (σ : Equiv.Perm (Fin N)) :
    ∃ u ∈ S, (CascadedTest.ofFinPerm σ).outcome S = some u := by
  obtain ⟨w, hw⟩ := hS
  have hne_none : (CascadedTest.ofFinPerm σ).outcome S ≠ none := by
    intro hnone
    exact (CascadedTest.outcome_eq_none_iff _ S).mp hnone w (CascadedTest.mem_ofFinPerm σ w) hw
  cases hout : (CascadedTest.ofFinPerm σ).outcome S with
  | none => exact absurd hout hne_none
  | some u =>
    exact ⟨u, (CascadedTest.mem_of_outcome_eq_some hout).2, rfl⟩

private lemma card_mul_card_goodPerm {N K : ℕ} {S : Finset (Fin N)}
    (hS : S.card = K) (hK : 1 ≤ K) {v : Fin N} (hv : v ∈ S) :
    K * (goodPerm S v).card = Fintype.card (Equiv.Perm (Fin N)) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS ▸ hK)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin N))) = S.biUnion (goodPerm S) := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, goodPerm, Finset.mem_filter, true_and,
      true_iff]
    exact exists_outcome_ofFinPerm_eq_some hS_ne σ
  have hdisj : (S : Set (Fin N)).PairwiseDisjoint (goodPerm S) := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h₁ h₂
    simp only [goodPerm, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (Option.some.inj (h₁.symm.trans h₂))
  have hsum : Fintype.card (Equiv.Perm (Fin N)) = ∑ u ∈ S, (goodPerm S u).card := by
    rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj]
  rw [hsum, Finset.sum_congr rfl (fun u hu ↦ card_goodPerm_eq S hu hv),
    Finset.sum_const, hS, smul_eq_mul]

private lemma card_mul_card_badPerm {N K : ℕ} {S : Finset (Fin N)}
    (hS : S.card = K) (hK : 1 ≤ K) {v : Fin N} (hv : v ∈ S) :
    K * (badPerm S v).card = (K - 1) * Fintype.card (Equiv.Perm (Fin N)) := by
  have hsdiff : badPerm S v = (Finset.univ : Finset (Equiv.Perm (Fin N))) \ goodPerm S v := by
    ext σ
    simp [goodPerm, badPerm]
  have hpart : (goodPerm S v).card + (badPerm S v).card =
      Fintype.card (Equiv.Perm (Fin N)) := by
    rw [hsdiff, Finset.card_sdiff]
    simp only [Finset.subset_univ, inf_of_le_left, Finset.card_univ]
    have hle : (goodPerm S v).card ≤ Fintype.card (Equiv.Perm (Fin N)) :=
      (goodPerm S v).card_le_univ
    omega
  have hgood := card_mul_card_goodPerm hS hK hv
  calc
    K * (badPerm S v).card
        = K * (goodPerm S v).card + K * (badPerm S v).card - K * (goodPerm S v).card := by
          omega
    _ = K * ((goodPerm S v).card + (badPerm S v).card) - Fintype.card (Equiv.Perm (Fin N)) := by
          rw [← Nat.mul_add, hgood]
    _ = K * Fintype.card (Equiv.Perm (Fin N)) - Fintype.card (Equiv.Perm (Fin N)) := by
          rw [hpart]
    _ = (K - 1) * Fintype.card (Equiv.Perm (Fin N)) := by
          rw [Nat.sub_mul, Nat.one_mul]

private lemma card_badPerm_real {N K : ℕ} {S : Finset (Fin N)}
    (hS : S.card = K) (hK : 2 ≤ K) {v : Fin N} (hv : v ∈ S) :
    ((badPerm S v).card : ℝ) =
      (((K : ℝ) - 1) / (K : ℝ)) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  have hnat := card_mul_card_badPerm hS (by omega) hv
  have hreal : (K : ℝ) * ((badPerm S v).card : ℝ) =
      ((K : ℝ) - 1) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    have h := congrArg (fun n : ℕ ↦ (n : ℝ)) hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ K)] at h
    exact h
  have hKpos : (K : ℝ) ≠ 0 := by positivity
  calc
    ((badPerm S v).card : ℝ)
        = ((K : ℝ) * ((badPerm S v).card : ℝ)) / (K : ℝ) := by
          field_simp [hKpos]
    _ = (((K : ℝ) - 1) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) / (K : ℝ) := by
          rw [hreal]
    _ = (((K : ℝ) - 1) / (K : ℝ)) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
          ring

private lemma exists_feasible_randomTupleDesign {N K T : ℕ} (hK : 2 ≤ K) (hKN : K ≤ N)
    (hbound : (K : ℝ) * (N.choose K : ℝ) * (((K : ℝ) - 1) / (K : ℝ)) ^ T < 1) :
    ∃ ω : Fin T → Equiv.Perm (Fin N), (randomTupleDesign ω).IsFeasible K := by
  let Ω := Fin T → Equiv.Perm (Fin N)
  let badTuples : Finset Ω :=
    (Finset.powersetCard K (Finset.univ : Finset (Fin N))).biUnion fun S ↦
      S.biUnion fun v ↦ Fintype.piFinset fun _ : Fin T ↦ badPerm S v
  have hcard_le : (badTuples.card : ℝ) ≤
      (K : ℝ) * (N.choose K : ℝ) * (((K : ℝ) - 1) / (K : ℝ)) ^ T *
        (Fintype.card Ω : ℝ) := by
    have hnat : badTuples.card ≤
        ∑ S ∈ Finset.powersetCard K (Finset.univ : Finset (Fin N)),
          ∑ v ∈ S, (badPerm S v).card ^ T := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun S _ ↦ ?_)
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun v _ ↦ ?_)
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hreal : (badTuples.card : ℝ) ≤
        ∑ S ∈ Finset.powersetCard K (Finset.univ : Finset (Fin N)),
          ∑ v ∈ S, ((badPerm S v).card : ℝ) ^ T := by
      exact_mod_cast hnat
    refine le_trans hreal (le_of_eq ?_)
    have hterm : ∀ S ∈ Finset.powersetCard K (Finset.univ : Finset (Fin N)),
        ∀ v ∈ S, ((badPerm S v).card : ℝ) ^ T =
          (((K : ℝ) - 1) / (K : ℝ)) ^ T * (Fintype.card Ω : ℝ) := by
      intro S hS v hv
      have hScard : S.card = K := (Finset.mem_powersetCard.mp hS).2
      rw [card_badPerm_real hScard hK hv, mul_pow]
      simp [Ω, Fintype.card_pi]
    calc
      ∑ S ∈ Finset.powersetCard K (Finset.univ : Finset (Fin N)),
          ∑ v ∈ S, ((badPerm S v).card : ℝ) ^ T
          = ∑ S ∈ Finset.powersetCard K (Finset.univ : Finset (Fin N)),
              ∑ _v ∈ S, (((K : ℝ) - 1) / (K : ℝ)) ^ T * (Fintype.card Ω : ℝ) := by
            refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun v hv ↦ ?_
            exact hterm S hS v hv
      _ = ∑ S ∈ Finset.powersetCard K (Finset.univ : Finset (Fin N)),
            (K : ℝ) * ((((K : ℝ) - 1) / (K : ℝ)) ^ T * (Fintype.card Ω : ℝ)) := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            have hScard : S.card = K := (Finset.mem_powersetCard.mp hS).2
            simp [hScard]
      _ = (K : ℝ) * (N.choose K : ℝ) * (((K : ℝ) - 1) / (K : ℝ)) ^ T *
            (Fintype.card Ω : ℝ) := by
            simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : 0 < Fintype.card Ω := Fintype.card_pos
    positivity
  have hlt_real : (badTuples.card : ℝ) < (Fintype.card Ω : ℝ) := by
    calc
      (badTuples.card : ℝ)
          ≤ (K : ℝ) * (N.choose K : ℝ) * (((K : ℝ) - 1) / (K : ℝ)) ^ T *
              (Fintype.card Ω : ℝ) := hcard_le
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right hbound hΩ_pos
      _ = (Fintype.card Ω : ℝ) := one_mul _
  have hlt_nat : badTuples.card < (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]
    exact_mod_cast hlt_real
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  refine ⟨ω, ?_⟩
  rw [(randomTupleDesign ω).isFeasible_iff_forall_card_eq (by omega) (by simpa using hKN)]
  intro S hS v hv
  by_contra! hno
  apply hω
  simp only [badTuples, Finset.mem_biUnion, Finset.mem_powersetCard]
  refine ⟨S, ⟨Finset.subset_univ S, hS⟩, v, hv,
    Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact hno (CascadedTest.ofFinPerm (ω j)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- **Claim 2 (`Claim:UB`, first bound, Appendix D `Sec:RClaim`)**: For `2 ≤ K ≤ N`,
`T(N, K) ≤ ⌊log_{K/(K - 1)}(K * choose(N, K))⌋ + 1`. -/
theorem optimalTests_le_floor_logb_add_one {N K : ℕ} (hK : 2 ≤ K) (hKN : K ≤ N) :
    optimalTests N K ≤
      Nat.floor (Real.logb ((K : ℝ) / ((K : ℝ) - 1))
        ((K : ℝ) * (N.choose K : ℝ))) + 1 := by
  let b : ℝ := (K : ℝ) / ((K : ℝ) - 1)
  let M : ℝ := (K : ℝ) * (N.choose K : ℝ)
  let T : ℕ := Nat.floor (Real.logb b M) + 1
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hb_gt_one : 1 < b := by
    dsimp [b]
    rw [one_lt_div hKm1_pos]
    linarith
  have hb_pos : 0 < b := lt_trans zero_lt_one hb_gt_one
  have hchoose_pos : (1 : ℝ) ≤ (N.choose K : ℝ) := by
    exact_mod_cast Nat.choose_pos hKN
  have hM_ge_two : 2 ≤ M := by
    dsimp [M]
    nlinarith
  have hM_pos : 0 < M := by linarith
  have hlogb_lt : Real.logb b M < (T : ℝ) := by
    dsimp [T]
    push_cast
    exact Nat.lt_floor_add_one _
  have hM_lt_pow : M < b ^ T := by
    calc
      M = b ^ Real.logb b M := (Real.rpow_logb hb_pos (ne_of_gt hb_gt_one) hM_pos).symm
      _ < b ^ (T : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb_gt_one hlogb_lt
      _ = b ^ T := Real.rpow_natCast b T
  have hbT_pos : 0 < b ^ T := pow_pos hb_pos T
  have hratio : ((K : ℝ) - 1) / (K : ℝ) = b⁻¹ := by
    dsimp [b]
    rw [inv_div]
  have hbound : M * (((K : ℝ) - 1) / (K : ℝ)) ^ T < 1 := by
    rw [hratio, inv_pow, ← div_eq_mul_inv, div_lt_one hbT_pos]
    exact hM_lt_pow
  obtain ⟨ω, hfeas⟩ := exists_feasible_randomTupleDesign hK hKN hbound
  exact le_trans (optimalTests_le_card hKN hfeas) (card_randomTupleDesign_le ω)

/-- **Claim 2 (`Claim:UB`, second bound, Appendix D `Sec:RClaim`)**: For `2 ≤ K ≤ N`,
`⌊log_{K/(K - 1)}(K * choose(N, K))⌋ + 1 ≤ ⌈K * log(K * choose(N, K))⌉`. -/
theorem floor_logb_add_one_le_ceil_mul_log {N K : ℕ} (hK : 2 ≤ K) (hKN : K ≤ N) :
    Nat.floor (Real.logb ((K : ℝ) / ((K : ℝ) - 1))
      ((K : ℝ) * (N.choose K : ℝ))) + 1 ≤
      Nat.ceil ((K : ℝ) * Real.log ((K : ℝ) * (N.choose K : ℝ))) := by
  let M : ℝ := (K : ℝ) * (N.choose K : ℝ)
  let x : ℝ := Real.logb ((K : ℝ) / ((K : ℝ) - 1)) M
  let y : ℝ := (K : ℝ) * Real.log M
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hchoose_pos : (1 : ℝ) ≤ (N.choose K : ℝ) := by
    exact_mod_cast Nat.choose_pos hKN
  have hM_ge_two : 2 ≤ M := by
    dsimp [M]
    nlinarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlog_inv : 1 / (K : ℝ) < Real.log ((K : ℝ) / ((K : ℝ) - 1)) := by
    have hq_pos : 0 < ((K : ℝ) - 1) / (K : ℝ) := div_pos hKm1_pos hK_pos
    have hq_ne : ((K : ℝ) - 1) / (K : ℝ) ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq (ne_of_gt hK_pos)]
      linarith
    have hlt := Real.log_lt_sub_one_of_pos hq_pos hq_ne
    have hsub : ((K : ℝ) - 1) / (K : ℝ) - 1 = -(1 / (K : ℝ)) := by
      field_simp [ne_of_gt hK_pos]
      ring
    rw [hsub, Real.log_div (ne_of_gt hKm1_pos) (ne_of_gt hK_pos)] at hlt
    rw [Real.log_div (ne_of_gt hK_pos) (ne_of_gt hKm1_pos)]
    linarith
  have hxy : x < y := by
    dsimp [x, y]
    rw [Real.logb]
    have hinv_pos : 0 < 1 / (K : ℝ) := one_div_pos.mpr hK_pos
    calc
      Real.log M / Real.log ((K : ℝ) / ((K : ℝ) - 1))
          < Real.log M / (1 / (K : ℝ)) := div_lt_div_of_pos_left hlogM_pos hinv_pos hlog_inv
      _ = (K : ℝ) * Real.log M := by field_simp [ne_of_gt hK_pos]
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    apply Real.logb_nonneg
    · rw [one_lt_div hKm1_pos]
      linarith
    · linarith
  have hlt_cast : ((Nat.floor x : ℕ) : ℝ) < ((Nat.ceil y : ℕ) : ℝ) :=
    lt_of_le_of_lt (Nat.floor_le hx_nonneg) (lt_of_lt_of_le hxy (Nat.le_ceil y))
  have hlt_nat : Nat.floor x < Nat.ceil y := Nat.cast_lt.mp hlt_cast
  dsimp [x, y, M] at hlt_nat
  omega

end Papers.arxiv_2405_17917
