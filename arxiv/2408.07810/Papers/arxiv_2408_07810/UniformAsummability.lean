module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ComponentwiseOrder
public import PaperLib.Combinatorics.Matroid.Shifted
public import PaperLib.Combinatorics.Matroid.ShiftedDuality
public import PaperLib.Combinatorics.Matroid.Threshold

/-!
# Threshold Properties, Shifted Counterexample, and Uniform Asummability

Formalizes Sections 2.2, 3, and 4 of Ethan Partida, *Shifted and threshold matroids*,
`arXiv:2408.07810v2` (`submission.tex`, lines 345–537), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `\label{def:thresh}`, `\label{rem:GK}`
  (L347–366): `isThreshold_iff_exists_weight`, `isThreshold_iff_isSeparable_of_rank_pos`,
  `isThreshold_dual_iff_of_rank_pos`, `IsNonUniformThreshold`,
  `isThreshold_of_isNonUniformThreshold`, `isThreshold_lowerSchubertMatroid_246`,
  `not_isNonUniformThreshold_lowerSchubertMatroid_246`.
- `\label{lem:thresh_contract}` (L368–385): `isThreshold_of_contract_coloop`,
  `isThreshold_contract_coloop`, `isThreshold_iff_contract_coloop`,
  `isThreshold_iff_contract_coloops`, `isThreshold_of_contract_coloops_rank_eq_zero`,
  `isThreshold_of_coloops_eq_ground`.
- `\label{lem:shift->thresh}`, `\label{ex:counter}` (L391–421):
  `exists_antitone_equivFin`, `exists_weight_antitone_iso_lowerSchubertMatroid`,
  `isShifted_of_isThreshold`, `counterexample2468`, `isShifted_counterexample2468`,
  `not_isThreshold_counterexample2468`, `exists_isShifted_and_not_isThreshold`.
- `\label{defn:sorted}`, `\label{thrm:KR}` (L430–463): `sortedConcat`,
  `sortedConcatWord`, `sortedConcat_example_234_134`, `IsNonUniformAsummable`,
  `isThreshold_iff_isAllUniformAsummable_of_rank_pos`,
  `isAllUniformAsummable_lowerSchubertMatroid_246`,
  `not_isNonUniformAsummable_two_lowerSchubertMatroid_246`,
  `not_isUniformAsummable_two_counterexample2468`.
- `\label{lem:ele}`,
  `\label{lem:robust_leq}` (L465–536): `isUniformAsummable_two_iff_union_or_inter`,
  `isUniformAsummable_two_iff_set_union_or_inter`, `isUniformAsummable_iff_contract_coloop`,
  `isUniformAsummable_iff_contract_coloops`, `isShifted_of_isUniformAsummable_two`,
  `isShifted_of_isUniformAsummable_even`, `sortedConcatWord_mono`, `compLe_add_of_compLe`,
  `compLe_add_non_converse_witness`, `compLe_smul_split`,
  `lowerSchubertMatroid_isUniformAsummable_iff`.

## Formalization Notes (`arXiv:2408.07810v2`)

- `\label{lem:thresh_dual}`, `\label{lem:thresh_contract}` (L363–371): strict `w(B) > 0` excludes
  rank-`0` matroids, so duality requires `0 < M.rank` and `0 < M✶.rank` and coloop contraction
  requires `2 ≤ M.rank` (`not_isThreshold_contract_and_dual_rank_one_witness`).
- `\label{lem:assum->shifted}` (L445, L484–487): `ℓ`-uniform asummability descends along `d ∣ ℓ`
  rather than all `d < ℓ`; even `ℓ` implies `M.IsShifted`, whereas `Matroid.u12DisjointSum` is
  `ℓ`-uniform asummable for every odd `ℓ` (`u12DisjointSum_odd_asummable_not_shifted_witness`).
-/

public section

namespace Papers.arxiv_2408_07810

open Matroid

/-! ### Section 1: Threshold Matroids, Non-Uniform Thresholdness, and Coloop Contraction -/

/-- Weight-separation characterization of `M.IsThreshold` for finite-rank matroids. -/
theorem isThreshold_iff_exists_weight {α : Type*} (M : Matroid α) [M.RankFinite] :
    M.IsThreshold ↔ ∃ w : α → ℝ, ∀ B : Finset α, (B : Set α) ⊆ M.E → B.card = M.rank →
      (M.IsBase (B : Set α) ↔ 0 < ∑ b ∈ B, w b) := by
  simp [Matroid.isThreshold_iff, Matroid.isThresholdWeight_iff_of_rankFinite]
/-- For positive-rank finite matroids, thresholdness coincides with separability. -/
theorem isThreshold_iff_isSeparable_of_rank_pos {α : Type*} {M : Matroid α} [M.Finite]
    (hk : 0 < M.rank) : M.IsThreshold ↔ M.IsSeparable := Matroid.isThreshold_iff_isSeparable hk
/-- Duality invariance of thresholdness when `0 < M.rank` and `0 < M✶.rank`. -/
theorem isThreshold_dual_iff_of_rank_pos {α : Type*} {M : Matroid α} [M.Finite]
    (hk : 0 < M.rank) (hkd : 0 < M✶.rank) : M.IsThreshold ↔ M✶.IsThreshold :=
  (Matroid.isThreshold_dual_iff hk hkd).symm
/-- Giles–Kannan non-uniform thresholdness: `I ⊆ M.E` is independent iff `∑ x ∈ I, w x ≤ t`. -/
def IsNonUniformThreshold {α : Type*} (M : Matroid α) : Prop :=
  M.Finite ∧ ∃ (w : α → ℝ) (t : ℝ),
    ∀ I : Finset α, (I : Set α) ⊆ M.E → (M.Indep (I : Set α) ↔ ∑ x ∈ I, w x ≤ t)
/-- Unfolded definition of `IsNonUniformThreshold`. -/
theorem isNonUniformThreshold_def {α : Type*} (M : Matroid α) :
    IsNonUniformThreshold M = (M.Finite ∧ ∃ (w : α → ℝ) (t : ℝ),
      ∀ I : Finset α, (I : Set α) ⊆ M.E → (M.Indep (I : Set α) ↔ ∑ x ∈ I, w x ≤ t)) := by rfl
/-- Equivalence characterization of `IsNonUniformThreshold`. -/
@[simp] theorem isNonUniformThreshold_iff {α : Type*} {M : Matroid α} :
    IsNonUniformThreshold M ↔ M.Finite ∧ ∃ (w : α → ℝ) (t : ℝ),
      ∀ I : Finset α, (I : Set α) ⊆ M.E → (M.Indep (I : Set α) ↔ ∑ x ∈ I, w x ≤ t) := by rfl
/-- Every positive-rank Giles–Kannan non-uniform threshold matroid is threshold. -/
theorem isThreshold_of_isNonUniformThreshold {α : Type*} {M : Matroid α}
    (h : IsNonUniformThreshold M) (hk : 0 < M.rank) : M.IsThreshold := by
  rw [isNonUniformThreshold_iff] at h; obtain ⟨hfin, w, t, hw⟩ := h; have : M.Finite := hfin
  rw [Matroid.isThreshold_iff_isSeparable hk, Matroid.isSeparable_iff]
  refine ⟨fun x ↦ t / (M.rank : ℝ) - w x,
    (Matroid.isSeparableWeight_iff_of_rankFinite M _).mpr fun B hBE hBcard ↦ ?_⟩
  have hsum : ∑ b ∈ B, (t / (M.rank : ℝ) - w b) = t - ∑ b ∈ B, w b := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hBcard,
      mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hk.ne')]
  have hbase_iff : M.IsBase (B : Set α) ↔ M.Indep (B : Set α) :=
    ⟨Matroid.IsBase.indep, fun hind ↦ by
      obtain ⟨B', hB'base, hBB'⟩ := hind.exists_isBase_superset
      have hncard : (B : Set α).ncard = (B' : Set α).ncard := by
        rw [Set.ncard_coe_finset, hBcard, hB'base.ncard_eq_rank]
      exact Set.eq_of_subset_of_ncard_le hBB' hncard.ge
        (M.ground_finite.subset hB'base.subset_ground) ▸ hB'base⟩
  rw [hbase_iff, hw B hBE, hsum, sub_nonneg]
/-- `⟨246⟩` (`Matroid.lowerSchubertMatroid {1, 3, 5}` on `Fin 6`) is threshold via
`w = ![3, 3, 0, 0, -2, -2]`. -/
theorem isThreshold_lowerSchubertMatroid_246 :
    (Matroid.lowerSchubertMatroid ({1, 3, 5} : Finset (Fin 6))).IsThreshold := by
  let wZ : Fin 6 → ℤ := ![3, 3, 0, 0, -2, -2]
  have hcheck : ∀ B : Finset (Fin 6), B.card = 3 →
      (B.GaleLe {1, 3, 5} ↔ (0 : ℤ) < ∑ b ∈ B, wZ b) := by decide
  rw [isThreshold_iff_exists_weight]; refine ⟨fun i ↦ (wZ i : ℝ), fun B _ hBcard ↦ ?_⟩
  rw [Matroid.lowerSchubertMatroid_rank] at hBcard
  rw [Matroid.lowerSchubertMatroid_isBase_coe_iff, hcheck B (hBcard.trans (by decide)),
    ← Int.cast_sum]; exact Int.cast_pos.symm
private lemma indep_witnesses_246 :
    let M := Matroid.lowerSchubertMatroid ({1, 3, 5} : Finset (Fin 6))
    M.Indep (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) ∧
      M.Indep (({1, 3, 5} : Finset (Fin 6)) : Set (Fin 6)) ∧
      ¬ M.Indep (({4, 5} : Finset (Fin 6)) : Set (Fin 6)) ∧
      ¬ M.Indep (({0, 1, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) := by
  intro M
  simp only [M, Matroid.lowerSchubertMatroid_indep_finset_iff, ← Finset.val_compLe_iff_galeLe]
  decide
/-- `⟨246⟩` (`Matroid.lowerSchubertMatroid {1, 3, 5}` on `Fin 6`) is not Giles–Kannan non-uniform
threshold (`135 + 246 = 56 + 1234`). -/
theorem not_isNonUniformThreshold_lowerSchubertMatroid_246 :
    ¬ IsNonUniformThreshold (Matroid.lowerSchubertMatroid ({1, 3, 5} : Finset (Fin 6))) := by
  rw [isNonUniformThreshold_iff]; rintro ⟨_, w, t, hw⟩
  obtain ⟨hI1, hI2, hJ1, hJ2⟩ := indep_witnesses_246
  have hwI1 := (hw {0, 2, 4} (by simp [Matroid.lowerSchubertMatroid_ground])).mp hI1
  have hwI2 := (hw {1, 3, 5} (by simp [Matroid.lowerSchubertMatroid_ground])).mp hI2
  have hwJ1 := lt_of_not_ge
    ((hw {4, 5} (by simp [Matroid.lowerSchubertMatroid_ground])).not.mp hJ1)
  have hwJ2 := lt_of_not_ge
    ((hw {0, 1, 2, 3} (by simp [Matroid.lowerSchubertMatroid_ground])).not.mp hJ2)
  have hpart : ∑ x ∈ ({0, 2, 4} : Finset (Fin 6)), w x +
      ∑ x ∈ ({1, 3, 5} : Finset (Fin 6)), w x = ∑ x ∈ ({4, 5} : Finset (Fin 6)), w x +
      ∑ x ∈ ({0, 1, 2, 3} : Finset (Fin 6)), w x := by
    rw [← Finset.sum_union (by decide), ← Finset.sum_union (by decide)]
    exact Finset.sum_congr (by decide) fun _ _ ↦ rfl
  linarith

/-- Positive witness for `IsNonUniformThreshold`: `Matroid.unif 2 3` is Giles–Kannan non-uniform
threshold (`w = 1`, `t = 2`). -/
theorem isNonUniformThreshold_unif_two_three :
    IsNonUniformThreshold (Matroid.unif 2 3) := by
  refine (isNonUniformThreshold_iff).2 ⟨inferInstance, fun _ ↦ (1 : ℝ), 2, fun I _ ↦ ?_⟩
  rw [Matroid.unif_indep_iff]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_num
private lemma contract_coloop_isBase_finset_iff {α : Type*} [DecidableEq α] {M : Matroid α}
    {e : α} (he : M.IsColoop e) {A : Finset α} (heA : e ∉ A) :
    (M ／ {e}).IsBase (A : Set α) ↔ M.IsBase ((insert e A : Finset α) : Set α) := by
  rw [he.isNonloop.indep.contract_isBase_iff, Finset.coe_insert, Set.union_singleton]
  exact and_iff_left (Set.disjoint_singleton_right.mpr (Finset.mem_coe.not.mpr heA))
/-- If `e` is a coloop of a finite matroid `M` and `M ／ {e}` is threshold, then `M` is threshold
via `w̃(e) = (k - 1) α` and `w̃(i) = w(i) - α` for `i ≠ e` with `α = max(w) + 1`. -/
theorem isThreshold_of_contract_coloop {α : Type*} {M : Matroid α} [M.Finite] {e : α}
    (he : M.IsColoop e) (h : (M ／ {e}).IsThreshold) : M.IsThreshold := by
  classical
  have hrk_pos : 0 < (M ／ {e}).rank := h.rank_pos
  have hrk_add : (M ／ {e}).rank + 1 = M.rank := he.isNonloop.contractElem_rank_add_one_eq
  rw [isThreshold_iff_exists_weight] at h; obtain ⟨w, hw⟩ := h
  let E_rem : Finset α := (M ／ {e}).ground_finite.toFinset
  have hE_rem_ne : E_rem.Nonempty := by
    rw [← Finset.card_pos, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have := Matroid.rk_ground (M ／ {e}) ▸ Matroid.rk_le_ncard (M ／ {e}).ground_finite; omega
  let α_val : ℝ := (E_rem.image w).max' (hE_rem_ne.image w) + 1
  have hlt_α : ∀ x ∈ E_rem, w x - α_val < 0 := fun x hx ↦ by
    have := Finset.le_max' _ _ (Finset.mem_image_of_mem w hx); dsimp only [α_val]; linarith
  let w' : α → ℝ := fun i ↦ if i = e then (((M.rank : ℝ) - 1) * α_val) else w i - α_val
  rw [isThreshold_iff_exists_weight]; refine ⟨w', fun A hAE hAcard ↦ ?_⟩
  by_cases heA : e ∈ A
  · let A' : Finset α := A.erase e; have heA' : e ∉ A' := Finset.notMem_erase e A
    have hins : insert e A' = A := Finset.insert_erase heA
    have hA'_sub : (A' : Set α) ⊆ (M ／ {e}).E := by
      rw [Matroid.contract_ground, Finset.coe_erase]; exact Set.sdiff_subset_sdiff_left hAE
    have hA'_card : A'.card = (M ／ {e}).rank := by
      have : A'.card + 1 = A.card := Finset.card_erase_add_one heA; omega
    have hsum : ∑ i ∈ A, w' i = ∑ i ∈ A', w i := by
      rw [← hins, Finset.sum_insert heA', show w' e = ((M.rank : ℝ) - 1) * α_val by simp [w'],
        Finset.sum_congr rfl fun i hi ↦ (ite_eq_right_iff.mpr fun hie ↦ (heA' (hie ▸ hi)).elim :
          w' i = w i - α_val), Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hA'_card]
      have hcast : ((M ／ {e}).rank : ℝ) = (M.rank : ℝ) - 1 := by
        have : ((M ／ {e}).rank : ℝ) + 1 = (M.rank : ℝ) := by exact_mod_cast hrk_add
        linarith
      rw [hcast]; ring
    have hBase : M.IsBase (A : Set α) ↔ (M ／ {e}).IsBase (A' : Set α) := by
      rw [← hins, ← contract_coloop_isBase_finset_iff he heA']
    rw [hBase, hw A' hA'_sub hA'_card, hsum]
  · have hnotBase : ¬ M.IsBase (A : Set α) := fun hB ↦
      heA (Finset.mem_coe.mp ((Matroid.isColoop_iff_forall_mem_isBase.mp he) hB))
    have hsum_neg : ∑ i ∈ A, w' i < 0 := Finset.sum_neg (fun i hi ↦ by
      have hie : i ≠ e := fun h_eq ↦ heA (h_eq ▸ hi)
      simpa [w', hie] using hlt_α i (by
        rw [Set.Finite.mem_toFinset, Matroid.contract_ground]; exact ⟨hAE hi, hie⟩))
      (Finset.card_pos.mp (by omega))
    exact iff_of_false hnotBase (not_lt_of_ge hsum_neg.le)
/-- If `M` is threshold with `2 ≤ M.rank` and coloop `e`, then `M ／ {e}` is threshold via
`w̃(i) = w(i) + w(e) / (k - 1)`. -/
theorem isThreshold_contract_coloop {α : Type*} {M : Matroid α} [M.Finite] (hk : 2 ≤ M.rank)
    {e : α} (he : M.IsColoop e) (h : M.IsThreshold) : (M ／ {e}).IsThreshold := by
  classical
  rw [isThreshold_iff_exists_weight] at h; obtain ⟨w, hw⟩ := h
  have hrk_add : (M ／ {e}).rank + 1 = M.rank := he.isNonloop.contractElem_rank_add_one_eq
  have hk_sub_ne : (M.rank : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (M.rank : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
  rw [isThreshold_iff_exists_weight]
  refine ⟨fun i ↦ w i + w e / ((M.rank : ℝ) - 1), fun A hAE hAcard ↦ ?_⟩
  have heA : e ∉ A := fun hm ↦ ((Matroid.contract_ground M {e} ▸ hAE) hm).2 rfl
  have hins_sub : ((insert e A : Finset α) : Set α) ⊆ M.E := by
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨he.mem_ground, (Matroid.contract_ground M {e} ▸ hAE).trans Set.sdiff_subset⟩
  have hins_card : (insert e A).card = M.rank := by rw [Finset.card_insert_of_notMem heA]; omega
  have hsum : ∑ i ∈ A, (w i + w e / ((M.rank : ℝ) - 1)) = ∑ i ∈ insert e A, w i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hAcard]
    have hcast : ((M ／ {e}).rank : ℝ) = (M.rank : ℝ) - 1 := by
      have : ((M ／ {e}).rank : ℝ) + 1 = (M.rank : ℝ) := by exact_mod_cast hrk_add
      linarith
    rw [hcast, mul_div_cancel₀ _ hk_sub_ne, Finset.sum_insert heA, add_comm]
  rw [contract_coloop_isBase_finset_iff he heA, hw (insert e A) hins_sub hins_card, hsum]
/-- Coloop contraction preserves thresholdness for finite matroids of rank at least `2`. -/
theorem isThreshold_iff_contract_coloop {α : Type*} {M : Matroid α} [M.Finite]
    (hk : 2 ≤ M.rank) {e : α} (he : M.IsColoop e) : M.IsThreshold ↔ (M ／ {e}).IsThreshold :=
  ⟨isThreshold_contract_coloop hk he, isThreshold_of_contract_coloop he⟩
/-- Rank-`1` boundary counterexample: `Matroid.unif 1 1` is threshold with coloop `0`, while
neither `(Matroid.unif 1 1) ／ {0}` nor `(Matroid.unif 1 1)✶` is threshold. -/
theorem not_isThreshold_contract_and_dual_rank_one_witness :
    (Matroid.unif 1 1).IsThreshold ∧ (Matroid.unif 1 1).IsColoop (0 : Fin 1) ∧
      ¬ ((Matroid.unif 1 1) ／ {(0 : Fin 1)}).IsThreshold ∧ ¬ (Matroid.unif 1 1)✶.IsThreshold := by
  have hcol : (Matroid.unif 1 1).IsColoop (0 : Fin 1) :=
    Matroid.isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by
      obtain ⟨x, hx⟩ := Set.encard_ne_zero.mp (by
        rw [(Matroid.unif_isBase_iff (by decide)).mp hB]; decide)
      exact Subsingleton.elim x 0 ▸ hx
  have hrkC : ((Matroid.unif 1 1) ／ {(0 : Fin 1)}).rank = 0 := by
    have h1 := hcol.isNonloop.contractElem_rank_add_one_eq
    have h2 : (Matroid.unif 1 1).rank = 1 := by simp
    omega
  have hBd : (Matroid.unif 1 1)✶.IsBase (∅ : Set (Fin 1)) := by
    rw [Matroid.dual_isBase_iff (Set.empty_subset _), Matroid.unif_ground, Set.sdiff_empty,
      Matroid.unif_isBase_iff (by decide)]; simp
  exact ⟨Matroid.isThreshold_unif (by decide) (by decide), hcol,
    Matroid.not_isThreshold_of_rank_eq_zero hrkC,
    Matroid.not_isThreshold_of_rank_eq_zero (by rw [← hBd.ncard_eq_rank, Set.ncard_empty])⟩
private lemma isThreshold_iff_contract_finset_coloops {α : Type*} (S : Finset α) :
    ∀ {M : Matroid α} [M.Finite], (S : Set α) ⊆ M.coloops → 0 < (M ／ (S : Set α)).rank →
      (M.IsThreshold ↔ (M ／ (S : Set α)).IsThreshold) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro M _ _ _; simp
  | @insert e S heS ih =>
    intro M _ hsub hrk
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← Matroid.contract_contract] at hrk ⊢
    have hS_sub := (Finset.coe_subset.mpr (Finset.subset_insert e S)).trans hsub
    have he_MS : (M ／ (S : Set α)).IsColoop e :=
      Matroid.isColoop_iff_mem_coloops.mpr (Matroid.contract_coloops_eq M S ▸
        ⟨hsub (Finset.mem_coe.mpr (Finset.mem_insert_self e S)), heS⟩)
    have := he_MS.isNonloop.contractElem_rank_add_one_eq
    rw [ih hS_sub (by omega), isThreshold_iff_contract_coloop (by omega) he_MS]
/-- Contracting all coloops preserves `M.IsThreshold` whenever `0 < (M ／ M.coloops).rank`. -/
theorem isThreshold_iff_contract_coloops {α : Type*} {M : Matroid α} [M.Finite]
    (hrk : 0 < (M ／ M.coloops).rank) : M.IsThreshold ↔ (M ／ M.coloops).IsThreshold := by
  classical
  have hfin : M.coloops.Finite := M.ground_finite.subset M.coloops_subset_ground
  let S : Finset α := hfin.toFinset; have hS : (S : Set α) = M.coloops := hfin.coe_toFinset
  rw [← hS] at hrk ⊢; exact isThreshold_iff_contract_finset_coloops S hS.le hrk
/-- If `0 < M.rank` and `(M ／ M.coloops).rank = 0`, then `M` is threshold. -/
theorem isThreshold_of_contract_coloops_rank_eq_zero {α : Type*} {M : Matroid α} [M.Finite]
    (hk : 0 < M.rank) (hrk0 : (M ／ M.coloops).rank = 0) : M.IsThreshold := by
  classical
  have hbase_col : M.IsBase M.coloops := by
    obtain ⟨B, hB⟩ := (M ／ M.coloops).exists_isBase
    have hcard := hB.ncard_eq_rank.trans hrk0
    rw [Set.ncard_eq_zero ((M ／ M.coloops).ground_finite.subset hB.subset_ground)] at hcard
    exact Set.empty_union M.coloops ▸ (M.coloops_indep.contract_isBase_iff.mp (hcard ▸ hB)).1
  have hcol_ncard : M.coloops.ncard = M.rank := hbase_col.ncard_eq_rank
  let w : α → ℝ := fun x ↦ 1 - if x ∈ M.coloops then 0 else (M.rank : ℝ)
  have hw_le : ∀ x : α, w x ≤ 1 := fun x ↦ by dsimp only [w]; split_ifs <;> linarith
  rw [isThreshold_iff_exists_weight]; refine ⟨w, fun B _ hBcard ↦ ?_⟩
  by_cases hsub : (B : Set α) ⊆ M.coloops
  · have hEq : (B : Set α) = M.coloops := Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_coe_finset, hBcard, hcol_ncard])
      (M.ground_finite.subset M.coloops_subset_ground)
    have hsum : ∑ x ∈ B, w x = (M.rank : ℝ) :=
      (Finset.sum_congr rfl fun x hx ↦ (by
        dsimp only [w]
        rw [ite_eq_left_iff.mpr fun hnc ↦ (hnc (hsub hx)).elim, sub_zero] : w x = 1)).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hBcard])
    rw [hEq, hsum]; exact iff_of_true hbase_col (Nat.cast_pos.mpr hk)
  · have hnotBase : ¬ M.IsBase (B : Set α) := fun hB ↦ hsub (Set.eq_of_subset_of_ncard_le
      hB.coloops_subset (by rw [Set.ncard_coe_finset, hBcard, hcol_ncard])
      (M.ground_finite.subset hB.subset_ground)).symm.subset
    obtain ⟨x₀, hx₀B, hx₀n⟩ := Set.not_subset.mp hsub
    have hle_er : ∑ x ∈ B.erase x₀, w x ≤ ((B.erase x₀).card : ℝ) := by
      simpa using Finset.sum_le_card_nsmul (B.erase x₀) w 1 fun x _ ↦ hw_le x
    have hcard_er : ((B.erase x₀).card : ℝ) + 1 = (M.rank : ℝ) := by
      exact_mod_cast (Finset.card_erase_add_one (Finset.mem_coe.mp hx₀B)).trans hBcard
    have hw0 : w x₀ = 1 - (M.rank : ℝ) := by dsimp only [w]; simp [hx₀n]
    exact iff_of_false hnotBase (not_lt_of_ge
      (by rw [← Finset.add_sum_erase B w (Finset.mem_coe.mp hx₀B)]; linarith))
/-- Every positive-rank finite matroid with `M.coloops = M.E` is threshold. -/
theorem isThreshold_of_coloops_eq_ground {α : Type*} {M : Matroid α} [M.Finite]
    (hk : 0 < M.rank) (hcol : M.coloops = M.E) : M.IsThreshold := by
  refine isThreshold_of_contract_coloops_rank_eq_zero hk ?_
  rw [← Matroid.rk_ground, Matroid.contract_ground, hcol, Set.sdiff_self, Matroid.rk_empty]

/-! ### Section 2: Shiftedness of Threshold Matroids and Counterexample `⟨2468⟩` -/

/-- Any finite type `β` with `w : β → ℝ` admits `ψ : β ≃ Fin (Fintype.card β)` with
`ψ x ≤ ψ y → w y ≤ w x`. -/
theorem exists_antitone_equivFin {β : Type*} [Fintype β] (w : β → ℝ) :
    ∃ ψ : β ≃ Fin (Fintype.card β), ∀ x y : β, ψ x ≤ ψ y → w y ≤ w x := by
  classical
  let e₀ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let key : β → ℝᵒᵈ ×ₗ Fin (Fintype.card β) := fun x ↦ toLex (OrderDual.toDual (w x), e₀ x)
  have hkey_inj : Function.Injective key := fun x y hxy ↦
    e₀.injective (congrArg (fun p ↦ (ofLex p).2) hxy)
  let S : Finset (ℝᵒᵈ ×ₗ Fin (Fintype.card β)) := Finset.univ.image key
  have hScard : S.card = Fintype.card β := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let eKey : β ≃ S := Equiv.ofBijective
    (fun x ↦ ⟨key x, Finset.mem_image_of_mem key (Finset.mem_univ x)⟩)
    ⟨fun x y h ↦ hkey_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz; exact ⟨x, rfl⟩⟩
  let oIso : S ≃o Fin (Fintype.card β) := (S.orderIsoOfFin hScard).symm
  refine ⟨eKey.trans oIso.toEquiv, fun x y hle ↦ ?_⟩
  rcases Prod.Lex.le_iff.mp (Subtype.mk_le_mk.mp (oIso.le_iff_le.mp hle)) with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq (OrderDual.toDual.injective heq).symm
private lemma exists_finset_exchange {α : Type*} [DecidableEq α] {M : Matroid α} [M.Finite]
    {B : Set α} (hB : M.IsBase B) {b d : α} (hb : b ∈ B) (hdE : d ∈ M.E) (hdB : d ∉ B) :
    ∃ Bf : Finset α, (Bf : Set α) = B ∧ Bf.card = M.rank ∧ b ∈ Bf ∧ d ∉ Bf.erase b ∧
      ((insert d (Bf.erase b) : Finset α) : Set α) = insert d (B \ {b}) ∧
      ((insert d (Bf.erase b) : Finset α) : Set α) ⊆ M.E ∧
      (insert d (Bf.erase b)).card = M.rank := by
  have hfin : B.Finite := M.ground_finite.subset hB.subset_ground
  let Bf := hfin.toFinset; have hBf_coe : (Bf : Set α) = B := hfin.coe_toFinset
  have hBf_card : Bf.card = M.rank := by rw [← Set.ncard_coe_finset, hBf_coe, hB.ncard_eq_rank]
  have hbBf : b ∈ Bf := Finset.mem_coe.mp (hBf_coe ▸ hb)
  have hd_er : d ∉ Bf.erase b := fun hm ↦
    hdB (hBf_coe ▸ Finset.mem_coe.mpr (Finset.erase_subset b Bf hm))
  have hCf_coe : ((insert d (Bf.erase b) : Finset α) : Set α) = insert d (B \ {b}) := by
    rw [Finset.coe_insert, Finset.coe_erase, hBf_coe]
  refine ⟨Bf, hBf_coe, hBf_card, hbBf, hd_er, hCf_coe,
    hCf_coe ▸ Set.insert_subset hdE (Set.sdiff_subset.trans hB.subset_ground), ?_⟩
  rw [Finset.card_insert_of_notMem hd_er, Finset.card_erase_of_mem hbBf]
  have : 1 ≤ Bf.card := Finset.one_le_card.mpr ⟨b, hbBf⟩; omega
/-- Explicit weight-ordering isomorphism from any finite matroid carrying a threshold weight `w`
to `Matroid.lowerSchubertMatroid T`. -/
theorem exists_weight_antitone_iso_lowerSchubertMatroid {α : Type*} {M : Matroid α} [M.Finite]
    {w : α → ℝ} (hw : M.IsThresholdWeight w) :
    ∃ (n : ℕ) (ψ : M.E ≃ Fin n) (T : Finset (Fin n)) (e : M.Iso (Matroid.lowerSchubertMatroid T)),
      (∀ x y : M.E, ψ x ≤ ψ y → w y.1 ≤ w x.1) ∧ ∀ x : M.E, (e.toEquiv x : Fin n) = ψ x := by
  classical
  have hw' := (Matroid.isThresholdWeight_iff_of_rankFinite M w).mp hw
  let ft : Fintype M.E := M.ground_finite.fintype; let n : ℕ := @Fintype.card M.E ft
  obtain ⟨ψ, hψ⟩ := @exists_antitone_equivFin M.E ft (fun x : M.E ↦ w x.1)
  have hvic : ∀ x y : M.E, ψ x ≤ ψ y → M.VicinalLe x.1 y.1 := fun x y hxy ↦ by
    rw [Matroid.vicinalLe_iff_exchange]; refine ⟨x.2, y.2, fun B hB hyB hxB ↦ ?_⟩
    obtain ⟨Bf, hBf_coe, hBf_card, hyBf, hx_er, hCf_coe, hCf_sub, hCf_card⟩ :=
      exists_finset_exchange hB hyB x.2 hxB
    have hwB := (hw' Bf (hBf_coe ▸ hB.subset_ground) hBf_card).mp (hBf_coe ▸ hB)
    have h1 : ∑ b ∈ Bf, w b = w y.1 + ∑ b ∈ Bf.erase y.1, w b := by
      rw [add_comm, Finset.sum_erase_add _ _ hyBf]
    have hwC : 0 < ∑ b ∈ insert x.1 (Bf.erase y.1), w b := by
      linarith [Finset.sum_insert hx_er (f := w), hψ x y hxy]
    exact hCf_coe ▸ (hw' _ hCf_sub hCf_card).mpr hwC
  obtain ⟨T, ⟨e, he⟩, _⟩ := Matroid.existsUnique_lowerSchubertMatroid_of_vicinalMono ψ hvic
  exact ⟨n, ψ, T, e, hψ, he⟩
/-- Every finite threshold matroid is shifted. -/
theorem isShifted_of_isThreshold {α : Type*} {M : Matroid α} [M.Finite] (hM : M.IsThreshold) :
    M.IsShifted := by
  rw [Matroid.isThreshold_iff] at hM; obtain ⟨w, hw⟩ := hM
  obtain ⟨_, _, T, e, _, _⟩ := exists_weight_antitone_iso_lowerSchubertMatroid hw
  exact e.isShifted_iff.mpr (Matroid.isShifted_lowerSchubertMatroid T)
/-- The rank-`4` shifted matroid `⟨2468⟩` on `Fin 8` (in 0-indexed coordinates `{1, 3, 5, 7}`). -/
def counterexample2468 : Matroid (Fin 8) := Matroid.lowerSchubertMatroid {1, 3, 5, 7}
/-- Unfolded definition of `counterexample2468`. -/
theorem counterexample2468_def : counterexample2468 = lowerSchubertMatroid {1, 3, 5, 7} := by rfl
/-- Ground set of `counterexample2468`. -/
@[simp] theorem counterexample2468_ground : counterexample2468.E = Set.univ := by
  rw [counterexample2468_def]; exact Matroid.lowerSchubertMatroid_ground {1, 3, 5, 7}
/-- Rank of `counterexample2468`. -/
@[simp] theorem counterexample2468_rank : counterexample2468.rank = 4 := by
  rw [counterexample2468_def, Matroid.lowerSchubertMatroid_rank]; decide
/-- Basis characterization for `counterexample2468`. -/
@[simp] theorem counterexample2468_isBase_coe_iff (B : Finset (Fin 8)) :
    counterexample2468.IsBase (B : Set (Fin 8)) ↔ B.GaleLe {1, 3, 5, 7} := by
  rw [counterexample2468_def]; exact Matroid.lowerSchubertMatroid_isBase_coe_iff {1, 3, 5, 7} B
/-- `counterexample2468` is a finite matroid. -/
instance instFiniteCounterexample2468 : counterexample2468.Finite := by
  rw [counterexample2468_def]; infer_instance
/-- The matroid `counterexample2468` (`⟨2468⟩`) is shifted. -/
theorem isShifted_counterexample2468 : counterexample2468.IsShifted := by
  rw [counterexample2468_def]; exact Matroid.isShifted_lowerSchubertMatroid {1, 3, 5, 7}
/-- `{1, 3, 5, 7}` (`2468`) is a basis of `counterexample2468`. -/
theorem isBase_2468_counterexample2468 :
    counterexample2468.IsBase (({1, 3, 5, 7} : Finset (Fin 8)) : Set (Fin 8)) :=
  (counterexample2468_isBase_coe_iff _).mpr (by decide)
/-- `{0, 2, 4, 6}` (`1357`) is a basis of `counterexample2468`. -/
theorem isBase_1357_counterexample2468 :
    counterexample2468.IsBase (({0, 2, 4, 6} : Finset (Fin 8)) : Set (Fin 8)) :=
  (counterexample2468_isBase_coe_iff _).mpr (by decide)
/-- `{0, 1, 6, 7}` (`1278`) is not a basis of `counterexample2468`. -/
theorem not_isBase_1278_counterexample2468 :
    ¬ counterexample2468.IsBase (({0, 1, 6, 7} : Finset (Fin 8)) : Set (Fin 8)) :=
  (counterexample2468_isBase_coe_iff _).not.mpr (by decide)
/-- `{2, 3, 4, 5}` (`3456`) is not a basis of `counterexample2468`. -/
theorem not_isBase_3456_counterexample2468 :
    ¬ counterexample2468.IsBase (({2, 3, 4, 5} : Finset (Fin 8)) : Set (Fin 8)) :=
  (counterexample2468_isBase_coe_iff _).not.mpr (by decide)
/-- The shifted matroid `counterexample2468` (`⟨2468⟩`) is not threshold. -/
theorem not_isThreshold_counterexample2468 : ¬ counterexample2468.IsThreshold := by
  rw [isThreshold_iff_exists_weight]; rintro ⟨w, hw⟩
  have hwB1 := (hw {1, 3, 5, 7} (by simp) (by simp)).mp isBase_2468_counterexample2468
  have hwB2 := (hw {0, 2, 4, 6} (by simp) (by simp)).mp isBase_1357_counterexample2468
  have hwD1 := (hw {0, 1, 6, 7} (by simp) (by simp)).not.mp not_isBase_1278_counterexample2468
  have hwD2 := (hw {2, 3, 4, 5} (by simp) (by simp)).not.mp not_isBase_3456_counterexample2468
  have hpart : ∑ i ∈ ({1, 3, 5, 7} : Finset (Fin 8)), w i +
      ∑ i ∈ ({0, 2, 4, 6} : Finset (Fin 8)), w i = ∑ i ∈ ({0, 1, 6, 7} : Finset (Fin 8)), w i +
      ∑ i ∈ ({2, 3, 4, 5} : Finset (Fin 8)), w i := by
    rw [← Finset.sum_union (by decide), ← Finset.sum_union (by decide)]
    exact Finset.sum_congr (by decide) fun _ _ ↦ rfl
  linarith
/-- There exists a shifted matroid on `Fin 8` that is not threshold. -/
theorem exists_isShifted_and_not_isThreshold :
    ∃ M : Matroid (Fin 8), M.IsShifted ∧ ¬ M.IsThreshold :=
  ⟨counterexample2468, isShifted_counterexample2468, not_isThreshold_counterexample2468⟩
/-! ### Section 3: Sorted Concatenation, Uniform Asummability, and Strided Splitting -/
/-- Sorted concatenation of two multisets over a linearly ordered alphabet. -/
def sortedConcat {α : Type*} [LinearOrder α] (A B : Multiset α) : List α := (A + B).sort (· ≤ ·)
/-- Unfolded definition of `sortedConcat`. -/
theorem sortedConcat_def {α : Type*} [LinearOrder α] (A B : Multiset α) :
    sortedConcat A B = (A + B).sort (· ≤ ·) := by rfl
/-- Length of `sortedConcat A B`. -/
@[simp] theorem length_sortedConcat {α : Type*} [LinearOrder α] (A B : Multiset α) :
    (sortedConcat A B).length = A.card + B.card := by
  rw [sortedConcat_def, Multiset.length_sort, Multiset.card_add]
/-- `sortedConcat A B` is weakly increasing. -/
theorem pairwise_sortedConcat {α : Type*} [LinearOrder α] (A B : Multiset α) :
    (sortedConcat A B).Pairwise (· ≤ ·) := (sortedConcat_def A B).symm ▸ (A + B).pairwise_sort _
/-- Multiplicity of `x` in `sortedConcat A B`. -/
@[simp] theorem count_sortedConcat {α : Type*} [LinearOrder α] (A B : Multiset α) (x : α) :
    (sortedConcat A B).count x = A.count x + B.count x := by
  rw [sortedConcat_def, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_add]
/-- `List.countP` characterization of `sortedConcat A B`. -/
theorem countP_eq_sortedConcat {α : Type*} [LinearOrder α] (A B : Multiset α) (x : α) :
    (sortedConcat A B).countP (· == x) = A.count x + B.count x := by
  rw [← List.count_eq_countP, count_sortedConcat]
/-- Two sorted concatenations coincide if and only if their multiset sums coincide. -/
@[simp] theorem sortedConcat_eq_sortedConcat_iff {α : Type*} [LinearOrder α]
    (A B C D : Multiset α) : sortedConcat A B = sortedConcat C D ↔ A + B = C + D := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [sortedConcat_def, sortedConcat_def, h]⟩
  simpa [sortedConcat_def, Multiset.sort_eq] using congrArg Multiset.ofList h
/-- Example of sorted concatenation on `Fin 4` (`234 + 134 = 123344`). -/
theorem sortedConcat_example_234_134 :
    sortedConcat ({1, 2, 3} : Multiset (Fin 4)) {0, 2, 3} = [0, 1, 2, 2, 3, 3] := by
  have heq : ({1, 2, 3} : Multiset (Fin 4)) + {0, 2, 3} =
      ↑(List.ofFn ![(0 : Fin 4), 1, 2, 2, 3, 3]) := by decide
  have hmono : Monotone ![(0 : Fin 4), 1, 2, 2, 3, 3] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [sortedConcat_def, heq, Multiset.sort_ofFn_of_monotone hmono]; decide
/-- Sorted concatenation of weakly increasing words `A` and `B` as an order homomorphism. -/
def sortedConcatWord {k₁ k₂ n : ℕ} (A : Fin k₁ →o Fin n) (B : Fin k₂ →o Fin n) :
    Fin (k₁ + k₂) →o Fin n where
  toFun idx := (sortedConcat (Multiset.ofList (List.ofFn A))
    (Multiset.ofList (List.ofFn B)))[idx.val]'(by simp)
  monotone' i j hij := by
    rcases lt_or_eq_of_le (Fin.le_def.mp hij) with hlt | heq
    · exact List.pairwise_iff_getElem.mp (pairwise_sortedConcat (Multiset.ofList (List.ofFn A))
        (Multiset.ofList (List.ofFn B))) i.val j.val _ _ hlt
    · simp [heq]
/-- Unapplied function definition of `sortedConcatWord`. -/
theorem sortedConcatWord_def {k₁ k₂ n : ℕ} (A : Fin k₁ →o Fin n) (B : Fin k₂ →o Fin n) :
    (sortedConcatWord A B : Fin (k₁ + k₂) → Fin n) = fun idx ↦
      (sortedConcat (Multiset.ofList (List.ofFn A))
        (Multiset.ofList (List.ofFn B)))[idx.val]'(by simp) := by rfl
/-- Pointwise evaluation of `sortedConcatWord`. -/
@[simp] theorem sortedConcatWord_apply {k₁ k₂ n : ℕ} (A : Fin k₁ →o Fin n) (B : Fin k₂ →o Fin n)
    (idx : Fin (k₁ + k₂)) : sortedConcatWord A B idx =
      (sortedConcat (Multiset.ofList (List.ofFn A))
        (Multiset.ofList (List.ofFn B)))[idx.val]'(by simp) := by rfl
private lemma list_ofFn_sortedConcatWord {k₁ k₂ n : ℕ} (A : Fin k₁ →o Fin n)
    (B : Fin k₂ →o Fin n) : List.ofFn (sortedConcatWord A B) =
      sortedConcat (Multiset.ofList (List.ofFn A)) (Multiset.ofList (List.ofFn B)) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp [sortedConcatWord_apply]
/-- Fiber-cardinality identity `|(A + B)⁻¹(x)| = |A⁻¹(x)| + |B⁻¹(x)|` for `sortedConcatWord`. -/
theorem card_filter_sortedConcatWord_eq {k₁ k₂ n : ℕ} (A : Fin k₁ →o Fin n)
    (B : Fin k₂ →o Fin n) (x : Fin n) :
    (Finset.univ.filter fun idx : Fin (k₁ + k₂) ↦ sortedConcatWord A B idx = x).card =
      (Finset.univ.filter fun i : Fin k₁ ↦ A i = x).card +
        (Finset.univ.filter fun j : Fin k₂ ↦ B j = x).card := by
  have hcnt : ∀ {m : ℕ} (f : Fin m → Fin n),
      (Finset.univ.filter fun idx : Fin m ↦ f idx = x).card = (List.ofFn f).count x := fun f ↦ by
    rw [List.count_eq_countP, List.countP_ofFn]; simp only [beq_iff_eq, Finset.card_filter]
  rw [hcnt (sortedConcatWord A B), hcnt A, hcnt B, list_ofFn_sortedConcatWord,
    count_sortedConcat, Multiset.coe_count, Multiset.coe_count]
/-- Uniqueness of `sortedConcatWord` from its fiber cardinalities. -/
theorem eq_sortedConcatWord_of_card_filter_eq {k₁ k₂ n : ℕ} (A : Fin k₁ →o Fin n)
    (B : Fin k₂ →o Fin n) (W : Fin (k₁ + k₂) →o Fin n)
    (hfib : ∀ x : Fin n, (Finset.univ.filter fun idx ↦ W idx = x).card =
      (Finset.univ.filter fun i ↦ A i = x).card + (Finset.univ.filter fun j ↦ B j = x).card) :
    W = sortedConcatWord A B := by
  have hmult : (↑(List.ofFn W) : Multiset (Fin n)) = ↑(List.ofFn A) + ↑(List.ofFn B) := by
    ext x; simp only [Multiset.count_add, Multiset.coe_count, List.count_eq_countP,
      List.countP_ofFn, beq_iff_eq]
    simpa only [Finset.card_filter] using hfib x
  have hlist : List.ofFn W = List.ofFn (sortedConcatWord A B) := by
    rw [list_ofFn_sortedConcatWord, sortedConcat_def, ← hmult,
      Multiset.sort_ofFn_of_monotone W.monotone]
  exact DFunLike.ext _ _ fun idx ↦ by
    simpa using congrArg (fun L : List (Fin n) ↦ L[idx.val]?) hlist
/-- Klivans–Reiner characterization for positive-rank finite matroids. -/
theorem isThreshold_iff_isAllUniformAsummable_of_rank_pos {α : Type*} {M : Matroid α} [M.Finite]
    (hk : 0 < M.rank) : M.IsThreshold ↔ M.IsAllUniformAsummable :=
  Matroid.isThreshold_iff_isAllUniformAsummable hk
/-- Non-uniform `ℓ`-asummability: independent vs dependent `ℓ`-tuples never share multiset sum. -/
def IsNonUniformAsummable {α : Type*} (M : Matroid α) (ℓ : ℕ) : Prop :=
  M.Finite ∧ ∀ (I J : Fin ℓ → Finset α), (∀ r, M.Indep (I r : Set α)) →
    (∀ r, (J r : Set α) ⊆ M.E ∧ ¬ M.Indep (J r : Set α)) → ∑ r, (I r).val ≠ ∑ r, (J r).val
/-- Unfolded definition of `IsNonUniformAsummable`. -/
theorem isNonUniformAsummable_def {α : Type*} (M : Matroid α) (ℓ : ℕ) :
    IsNonUniformAsummable M ℓ = (M.Finite ∧ ∀ (I J : Fin ℓ → Finset α),
      (∀ r, M.Indep (I r : Set α)) → (∀ r, (J r : Set α) ⊆ M.E ∧ ¬ M.Indep (J r : Set α)) →
      ∑ r, (I r).val ≠ ∑ r, (J r).val) := by rfl
/-- Equivalence characterization of `IsNonUniformAsummable`. -/
@[simp] theorem isNonUniformAsummable_iff {α : Type*} {M : Matroid α} {ℓ : ℕ} :
    IsNonUniformAsummable M ℓ ↔ M.Finite ∧ ∀ (I J : Fin ℓ → Finset α),
      (∀ r, M.Indep (I r : Set α)) → (∀ r, (J r : Set α) ⊆ M.E ∧ ¬ M.Indep (J r : Set α)) →
      ∑ r, (I r).val ≠ ∑ r, (J r).val := by rfl
/-- `⟨246⟩` (`Matroid.lowerSchubertMatroid {1, 3, 5}` on `Fin 6`) is uniform asummable. -/
theorem isAllUniformAsummable_lowerSchubertMatroid_246 :
    (Matroid.lowerSchubertMatroid ({1, 3, 5} : Finset (Fin 6))).IsAllUniformAsummable :=
  isThreshold_lowerSchubertMatroid_246.isAllUniformAsummable
/-- `⟨246⟩` fails `2`-non-uniform asummability (`135 + 246 = 56 + 1234`). -/
theorem not_isNonUniformAsummable_two_lowerSchubertMatroid_246 :
    ¬ IsNonUniformAsummable (Matroid.lowerSchubertMatroid ({1, 3, 5} : Finset (Fin 6))) 2 := by
  rw [isNonUniformAsummable_iff]; rintro ⟨_, h⟩
  obtain ⟨hI1, hI2, hJ1, hJ2⟩ := indep_witnesses_246
  refine h ![{0, 2, 4}, {1, 3, 5}] ![{4, 5}, {0, 1, 2, 3}]
    (fun r ↦ by fin_cases r <;> [exact hI1; exact hI2])
    (fun r ↦ by fin_cases r <;>
      [exact ⟨by simp [Matroid.lowerSchubertMatroid_ground], hJ1⟩;
       exact ⟨by simp [Matroid.lowerSchubertMatroid_ground], hJ2⟩]) ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]; decide

/-- Positive witness for `IsNonUniformAsummable`: `Matroid.unif 2 3` is `ℓ`-non-uniform
asummable for every `ℓ` (every independent set has size `≤ 2` while every dependent set has
size `3`). -/
theorem isNonUniformAsummable_unif_two_three {ℓ : ℕ} (hℓ : 0 < ℓ) :
    IsNonUniformAsummable (Matroid.unif 2 3) ℓ := by
  refine (isNonUniformAsummable_iff).2 ⟨inferInstance, fun I J hI hJ heq ↦ ?_⟩
  have hI2 : ∀ r ∈ (Finset.univ : Finset (Fin ℓ)), (I r).card ≤ 2 := fun r _ ↦ by
    have h := Matroid.unif_indep_iff.1 (hI r)
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h
  have hsum_le : (∑ r : Fin ℓ, (I r).val).card ≤ 2 * ℓ := by
    simpa [Multiset.card_sum, Finset.card_val, mul_comm] using
      Finset.sum_le_card_nsmul Finset.univ (fun r ↦ (I r).card) 2 hI2
  have hsum_ge : 3 * ℓ ≤ (∑ r : Fin ℓ, (J r).val).card := by
    have hJ3 : ∀ r ∈ (Finset.univ : Finset (Fin ℓ)), 3 ≤ (J r).card := fun r _ ↦ by
      have hnot : ¬ (J r).card ≤ 2 := fun hle ↦ by
        apply (hJ r).2
        rw [Matroid.unif_indep_iff, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
        exact hle
      omega
    simpa [Multiset.card_sum, Finset.card_val, mul_comm] using
      Finset.card_nsmul_le_sum Finset.univ (fun r ↦ (J r).card) 3 hJ3
  have hcard_eq := congrArg Multiset.card heq
  omega
/-- `counterexample2468` (`⟨2468⟩`) is not `2`-uniform asummable. -/
theorem not_isUniformAsummable_two_counterexample2468 :
    ¬ counterexample2468.IsUniformAsummable 2 := by
  rw [Matroid.isUniformAsummable_iff_of_rankFinite]; intro h
  let D : Fin 2 → Finset (Fin 8) := ![{0, 1, 6, 7}, {2, 3, 4, 5}]
  refine h ![{1, 3, 5, 7}, {0, 2, 4, 6}] D
    (fun r ↦ by fin_cases r <;>
      [exact isBase_2468_counterexample2468; exact isBase_1357_counterexample2468])
    (fun r ↦ by fin_cases r <;> [exact ⟨by simp, by simp [D], not_isBase_1278_counterexample2468⟩;
      exact ⟨by simp, by simp [D], not_isBase_3456_counterexample2468⟩]) ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]; decide
/-- Pairwise union/intersection characterization of `2`-uniform asummability on `Finset α`. -/
theorem isUniformAsummable_two_iff_union_or_inter {α : Type*} [DecidableEq α]
    {M : Matroid α} [M.RankFinite] :
    M.IsUniformAsummable 2 ↔ ∀ B₁ B₂ D₁ D₂ : Finset α, M.IsBase (B₁ : Set α) →
      M.IsBase (B₂ : Set α) → (D₁ : Set α) ⊆ M.E → D₁.card = M.rank → ¬ M.IsBase (D₁ : Set α) →
      (D₂ : Set α) ⊆ M.E → D₂.card = M.rank → ¬ M.IsBase (D₂ : Set α) →
      (B₁ ∪ B₂ ≠ D₁ ∪ D₂ ∨ B₁ ∩ B₂ ≠ D₁ ∩ D₂) := by
  rw [Matroid.isUniformAsummable_iff_of_rankFinite]
  constructor
  · intro h B₁ B₂ D₁ D₂ hB₁ hB₂ hD₁E hD₁c hD₁n hD₂E hD₂c hD₂n
    by_contra hnot; push Not at hnot
    refine h ![B₁, B₂] ![D₁, D₂] (fun r ↦ by fin_cases r <;> assumption)
      (fun r ↦ by fin_cases r <;> exact ⟨by assumption, by assumption, by assumption⟩) ?_
    simpa [Fin.sum_univ_two] using (Finset.val_add_val_eq_iff B₁ B₂ D₁ D₂).mpr hnot
  · intro h B D hB hD heq
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Finset.val_add_val_eq_iff] at heq
    exact (h (B 0) (B 1) (D 0) (D 1) (hB 0) (hB 1)
      (hD 0).1 (hD 0).2.1 (hD 0).2.2 (hD 1).1 (hD 1).2.1 (hD 1).2.2).elim (· heq.1) (· heq.2)
/-- `DecidableEq`-free pairwise `Set` union/intersection characterization of `2`-uniform
asummability. -/
theorem isUniformAsummable_two_iff_set_union_or_inter {α : Type*}
    {M : Matroid α} [M.RankFinite] :
    M.IsUniformAsummable 2 ↔ ∀ B₁ B₂ D₁ D₂ : Finset α, M.IsBase (B₁ : Set α) →
      M.IsBase (B₂ : Set α) → (D₁ : Set α) ⊆ M.E → D₁.card = M.rank → ¬ M.IsBase (D₁ : Set α) →
      (D₂ : Set α) ⊆ M.E → D₂.card = M.rank → ¬ M.IsBase (D₂ : Set α) →
      ((B₁ : Set α) ∪ B₂ ≠ (D₁ : Set α) ∪ D₂ ∨ (B₁ : Set α) ∩ B₂ ≠ (D₁ : Set α) ∩ D₂) := by
  classical
  rw [isUniformAsummable_two_iff_union_or_inter]
  simp only [← Finset.coe_union, ← Finset.coe_inter, ne_eq, Finset.coe_inj]
private lemma count_finset_val {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    s.val.count x = if x ∈ s then 1 else 0 := by
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem s.nodup h
  · exact Multiset.count_eq_zero.mpr (by simpa using h)
/-- Coloop-contraction invariance of `ℓ`-uniform asummability for finite matroids. -/
theorem isUniformAsummable_iff_contract_coloop {α : Type*} {M : Matroid α} [M.Finite]
    {e : α} (he : M.IsColoop e) (ℓ : ℕ) :
    M.IsUniformAsummable ℓ ↔ (M ／ {e}).IsUniformAsummable ℓ := by
  classical
  have hrk_add : (M ／ {e}).rank + 1 = M.rank := he.isNonloop.contractElem_rank_add_one_eq
  have hsum_ins : ∀ (F : Fin ℓ → Finset α), (∀ r, e ∉ F r) →
      ∑ r, (insert e (F r)).val = ℓ • ({e} : Multiset α) + ∑ r, (F r).val := fun F hF ↦ by
    simp_rw [fun r ↦ Finset.insert_val_of_notMem (hF r), ← Multiset.singleton_add,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Matroid.isUniformAsummable_iff_of_rankFinite, Matroid.isUniformAsummable_iff_of_rankFinite]
  constructor
  · intro h B' D' hB' hD' heq
    have heB' : ∀ r, e ∉ B' r := fun r hm ↦
      ((Matroid.contract_ground M {e} ▸ (hB' r).subset_ground) hm).2 rfl
    have heD' : ∀ r, e ∉ D' r := fun r hm ↦ ((Matroid.contract_ground M {e} ▸ (hD' r).1) hm).2 rfl
    refine h (fun r ↦ insert e (B' r)) (fun r ↦ insert e (D' r))
      (fun r ↦ (contract_coloop_isBase_finset_iff he (heB' r)).mp (hB' r)) (fun r ↦ ?_)
      (by rw [hsum_ins B' heB', hsum_ins D' heD', heq])
    refine ⟨?_, by rw [Finset.card_insert_of_notMem (heD' r), (hD' r).2.1, hrk_add], fun hBr ↦
      (hD' r).2.2 ((contract_coloop_isBase_finset_iff he (heD' r)).mpr hBr)⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨he.mem_ground, (Matroid.contract_ground M {e} ▸ (hD' r).1).trans Set.sdiff_subset⟩
  · intro h B D hB hD heq
    have heB : ∀ r : Fin ℓ, e ∈ B r := fun r ↦
      Finset.mem_coe.mp ((Matroid.isColoop_iff_forall_mem_isBase.mp he) (hB r))
    have hcntD : ∑ r : Fin ℓ, (D r).val.count e = ∑ _r : Fin ℓ, 1 := by
      rw [← Multiset.count_sum', ← heq, Multiset.count_sum']
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [count_finset_val, ite_eq_left_iff.mpr fun hne ↦ (hne (heB r)).elim]
    have heD : ∀ r : Fin ℓ, e ∈ D r := fun r ↦ by
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), (D i).val.count e ≤ 1 := fun i _ ↦ by
        rw [count_finset_val]; split_ifs <;> omega
      have h1 := (Finset.sum_eq_sum_iff_of_le hle).mp hcntD r (Finset.mem_univ r)
      rw [count_finset_val] at h1; by_contra hne; simp [hne] at h1
    refine h (fun r ↦ (B r).erase e) (fun r ↦ (D r).erase e) (fun r ↦ ?_) (fun r ↦ ?_) ?_
    · rw [contract_coloop_isBase_finset_iff he (Finset.notMem_erase e (B r)),
        Finset.insert_erase (heB r)]; exact hB r
    · refine ⟨by rw [Matroid.contract_ground, Finset.coe_erase]; exact
        Set.sdiff_subset_sdiff_left (hD r).1, ?_, ?_⟩
      · have := Finset.card_erase_add_one (heD r); have := (hD r).2.1; omega
      · rw [contract_coloop_isBase_finset_iff he (Finset.notMem_erase e (D r)),
          Finset.insert_erase (heD r)]; exact (hD r).2.2
    · have hB_eq : ℓ • ({e} : Multiset α) + ∑ r, ((B r).erase e).val = ∑ r, (B r).val := by
        rw [← hsum_ins _ fun r ↦ Finset.notMem_erase e (B r)]
        simp_rw [Finset.insert_erase (heB _)]
      have hD_eq : ℓ • ({e} : Multiset α) + ∑ r, ((D r).erase e).val = ∑ r, (D r).val := by
        rw [← hsum_ins _ fun r ↦ Finset.notMem_erase e (D r)]
        simp_rw [Finset.insert_erase (heD _)]
      exact add_left_cancel (hB_eq.trans (heq.trans hD_eq.symm))
private lemma isUniformAsummable_iff_contract_finset_coloops {α : Type*}
    (S : Finset α) (ℓ : ℕ) : ∀ {M : Matroid α} [M.Finite], (S : Set α) ⊆ M.coloops →
      (M.IsUniformAsummable ℓ ↔ (M ／ (S : Set α)).IsUniformAsummable ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro M _ _; simp
  | @insert e S heS ih =>
    intro M _ hsub
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← Matroid.contract_contract]
    have hS_sub := (Finset.coe_subset.mpr (Finset.subset_insert e S)).trans hsub
    have he_MS : (M ／ (S : Set α)).IsColoop e :=
      Matroid.isColoop_iff_mem_coloops.mpr (Matroid.contract_coloops_eq M S ▸
        ⟨hsub (Finset.mem_coe.mpr (Finset.mem_insert_self e S)), heS⟩)
    rw [ih hS_sub, isUniformAsummable_iff_contract_coloop he_MS ℓ]
/-- Contracting all coloops of a finite matroid `M` preserves `M.IsUniformAsummable ℓ`. -/
theorem isUniformAsummable_iff_contract_coloops {α : Type*} {M : Matroid α} [M.Finite] (ℓ : ℕ) :
    M.IsUniformAsummable ℓ ↔ (M ／ M.coloops).IsUniformAsummable ℓ := by
  classical
  have hfin : M.coloops.Finite := M.ground_finite.subset M.coloops_subset_ground
  let S : Finset α := hfin.toFinset; have hS : (S : Set α) = M.coloops := hfin.coe_toFinset
  rw [← hS]; exact isUniformAsummable_iff_contract_finset_coloops S ℓ hS.le
/-- Every finite `2`-uniform asummable matroid is shifted. -/
theorem isShifted_of_isUniformAsummable_two {α : Type*} {M : Matroid α} [M.Finite]
    (h : M.IsUniformAsummable 2) : M.IsShifted := by
  classical
  rw [Matroid.isShifted_iff_basis_exchange]; intro B₁ B₂ hB₁ hB₂ b₁ hb₁ b₂ hb₂
  by_contra hnor; push Not at hnor; obtain ⟨hnD₁, hnD₂⟩ := hnor
  obtain ⟨B₁f, hB₁_coe, _, hb₁_mem, hb₂_er, hD₁_coe, hD₁_sub, hD₁_card⟩ :=
    exists_finset_exchange hB₁ hb₁.1 (hB₂.subset_ground hb₂.1) hb₂.2
  obtain ⟨B₂f, hB₂_coe, _, hb₂_mem, hb₁_er, hD₂_coe, hD₂_sub, hD₂_card⟩ :=
    exists_finset_exchange hB₂ hb₂.1 (hB₁.subset_ground hb₁.1) hb₁.2
  have heq : B₁f.val + B₂f.val =
      (insert b₂ (B₁f.erase b₁)).val + (insert b₁ (B₂f.erase b₂)).val := by
    have hv₁ : B₁f.val = {b₁} + (B₁f.erase b₁).val := by
      conv_lhs => rw [← Finset.insert_erase hb₁_mem]
      rw [Finset.insert_val_of_notMem (Finset.notMem_erase b₁ B₁f), Multiset.singleton_add]
    have hv₂ : B₂f.val = {b₂} + (B₂f.erase b₂).val := by
      conv_lhs => rw [← Finset.insert_erase hb₂_mem]
      rw [Finset.insert_val_of_notMem (Finset.notMem_erase b₂ B₂f), Multiset.singleton_add]
    rw [hv₁, hv₂, Finset.insert_val_of_notMem hb₂_er, Finset.insert_val_of_notMem hb₁_er,
      ← Multiset.singleton_add, ← Multiset.singleton_add]; ac_rfl
  rw [Matroid.isUniformAsummable_iff_of_rankFinite] at h
  refine h ![B₁f, B₂f] ![insert b₂ (B₁f.erase b₁), insert b₁ (B₂f.erase b₂)]
    (fun r ↦ by fin_cases r <;> [exact hB₁_coe ▸ hB₁; exact hB₂_coe ▸ hB₂])
    (fun r ↦ by fin_cases r <;>
      [exact ⟨hD₁_sub, hD₁_card, hD₁_coe ▸ hnD₁⟩; exact ⟨hD₂_sub, hD₂_card, hD₂_coe ▸ hnD₂⟩])
    (by simpa [Fin.sum_univ_two] using heq)
/-- Every finite `ℓ`-uniform asummable matroid for an even integer `ℓ` is shifted. -/
theorem isShifted_of_isUniformAsummable_even {α : Type*} {M : Matroid α} [M.Finite]
    {ℓ : ℕ} (heven : Even ℓ) (h : M.IsUniformAsummable ℓ) : M.IsShifted :=
  isShifted_of_isUniformAsummable_two (h.of_dvd (by decide) heven.two_dvd)
/-- Every finite uniform asummable matroid (across all `ℓ ≥ 1`) is shifted. -/
theorem isShifted_of_isAllUniformAsummable {α : Type*} {M : Matroid α} [M.Finite]
    (h : M.IsAllUniformAsummable) : M.IsShifted :=
  isShifted_of_isUniformAsummable_two ((Matroid.isAllUniformAsummable_iff.mp h).2 2 (by decide))
private lemma u12DisjointSum_isBase_finset_iff (B : Finset (Fin 4)) :
    Matroid.u12DisjointSum.IsBase (B : Set (Fin 4)) ↔
      (B ∩ {0, 1}).card = 1 ∧ (B ∩ {2, 3}).card = 1 := by
  rw [Matroid.u12DisjointSum_isBase_iff]
  have h1 : ((B : Set (Fin 4)) ∩ {0, 1}) = ↑(B ∩ ({0, 1} : Finset (Fin 4))) := by ext x; simp
  have h2 : ((B : Set (Fin 4)) ∩ {2, 3}) = ↑(B ∩ ({2, 3} : Finset (Fin 4))) := by ext x; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset]
/-- The non-shifted matroid `Matroid.u12DisjointSum` (`U_{1,2} ⊕ U_{1,2}`) is `ℓ`-uniform
asummable for every odd integer `ℓ`. -/
theorem isUniformAsummable_odd_u12DisjointSum {ℓ : ℕ} (hodd : Odd ℓ) :
    Matroid.u12DisjointSum.IsUniformAsummable ℓ := by
  have hB_cnt : ∀ B : Finset (Fin 4), (B ∩ {0, 1}).card = 1 ∧ (B ∩ {2, 3}).card = 1 →
      B.val.count 0 + B.val.count 1 = 1 := by decide
  have hD_even : ∀ D : Finset (Fin 4), D.card = 2 →
      ¬ ((D ∩ {0, 1}).card = 1 ∧ (D ∩ {2, 3}).card = 1) →
      Even (D.val.count 0 + D.val.count 1) := by decide
  rw [Matroid.isUniformAsummable_iff_of_rankFinite]; intro B D hB hD heq
  have hlhs : (∑ r : Fin ℓ, (B r).val).count 0 + (∑ r : Fin ℓ, (B r).val).count 1 = ℓ := by
    rw [Multiset.count_sum', Multiset.count_sum', ← Finset.sum_add_distrib]
    have h1 : ∀ r : Fin ℓ, (B r).val.count 0 + (B r).val.count 1 = 1 := fun r ↦
      hB_cnt (B r) ((u12DisjointSum_isBase_finset_iff (B r)).mp (hB r))
    simp [h1]
  have hrhs : Even ((∑ r : Fin ℓ, (D r).val).count 0 + (∑ r : Fin ℓ, (D r).val).count 1) := by
    rw [Multiset.count_sum', Multiset.count_sum', ← Finset.sum_add_distrib]
    exact Finset.even_sum _ fun r _ ↦ hD_even (D r)
      ((hD r).2.1.trans Matroid.u12DisjointSum_rank)
      (fun hc ↦ (hD r).2.2 ((u12DisjointSum_isBase_finset_iff (D r)).mpr hc))
  exact (Nat.not_even_iff_odd.mpr hodd) (hlhs ▸ heq ▸ hrhs)
/-- Concrete parity witness: `Matroid.u12DisjointSum` is `3`-uniform asummable, yet fails
`2`-uniform asummability and is not shifted. -/
theorem u12DisjointSum_odd_asummable_not_shifted_witness :
    Matroid.u12DisjointSum.IsUniformAsummable 3 ∧
      ¬ Matroid.u12DisjointSum.IsUniformAsummable 2 ∧ ¬ Matroid.u12DisjointSum.IsShifted :=
  ⟨isUniformAsummable_odd_u12DisjointSum (by decide),
   fun h2 ↦ Matroid.not_isShifted_u12DisjointSum (isShifted_of_isUniformAsummable_two h2),
   Matroid.not_isShifted_u12DisjointSum⟩
/-- Sorted concatenation of multisets is monotone under `Multiset.CompLe`. -/
theorem compLe_add_of_compLe {α : Type*} [LinearOrder α] {A A' B B' : Multiset α}
    (hA : A.CompLe A') (hB : B.CompLe B') : (A + B).CompLe (A' + B') := hA.add hB
/-- `sortedConcatWord` is monotone in both arguments under the componentwise partial order. -/
theorem sortedConcatWord_mono {k₁ k₂ n : ℕ} {A A' : Fin k₁ →o Fin n} {B B' : Fin k₂ →o Fin n}
    (hA : A ≤ A') (hB : B ≤ B') : sortedConcatWord A B ≤ sortedConcatWord A' B' := by
  have hcomp : ∀ {k : ℕ} {U V : Fin k →o Fin n}, U ≤ V →
      (↑(List.ofFn U) : Multiset (Fin n)).CompLe (↑(List.ofFn V)) := fun {k U V} hUV ↦ by
    refine (Multiset.compLe_iff_getElem_sort (k := k) (by simp) (by simp)).mpr fun i ↦ ?_
    simp only [Multiset.sort_ofFn_of_monotone U.monotone,
      Multiset.sort_ofFn_of_monotone V.monotone, List.getElem_ofFn]; exact hUV i
  intro idx; simpa [sortedConcatWord_apply, sortedConcat_def] using
    (Multiset.compLe_iff_getElem_sort (k := k₁ + k₂) (by simp) (by simp)).mp
      ((hcomp hA).add (hcomp hB)) idx
/-- Failure of the converse of sorted-concatenation monotonicity on `Fin 8`
(`1278 + 3456 ≤ 2468 + 2468`). -/
theorem compLe_add_non_converse_witness :
    let D₁ : Finset (Fin 8) := {0, 1, 6, 7}; let D₂ : Finset (Fin 8) := {2, 3, 4, 5}
    let T : Finset (Fin 8) := {1, 3, 5, 7}
    ¬ D₁.GaleLe T ∧ ¬ D₂.GaleLe T ∧ (D₁.val + D₂.val).CompLe (T.val + T.val) := by
  intro D₁ D₂ T; refine ⟨by decide, by decide, ?_⟩
  have heq : D₁.val + D₂.val = T.val + ({0, 2, 4, 6} : Finset (Fin 8)).val := by decide
  have h0246 : ({0, 2, 4, 6} : Finset (Fin 8)).val.CompLe T.val := by
    rw [Finset.val_compLe_iff_galeLe]; decide
  rw [heq]; exact (Multiset.CompLe.refl T.val).add h0246
private lemma ofFn_coe_eq_sum_singleton {α : Type*} {m : ℕ} (g : Fin m → α) :
    (↑(List.ofFn g) : Multiset α) = ∑ p : Fin m, ({g p} : Multiset α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, ← Multiset.singleton_add, ih, Fin.sum_univ_succ]
private lemma sum_singleton_eq_image_val {α : Type*} [DecidableEq α] {k : ℕ} (g : Fin k → α)
    (hg : Function.Injective g) :
    ∑ r : Fin k, ({g r} : Multiset α) = (Finset.univ.image g).val := by
  change (Multiset.map ((fun a ↦ ({a} : Multiset α)) ∘ g) Finset.univ.val).sum = _
  rw [Finset.image_val_of_injOn hg.injOn, ← Multiset.map_map, Multiset.sum_map_singleton]
/-- Strided splitting lemma: if `(∑ i, (D i).val).CompLe (ℓ • T.val)`, then there exist finite
sets `B j` with `(B j).GaleLe T` and `∑ j, (B j).val = ∑ i, (D i).val`. -/
theorem compLe_smul_split {α : Type*} [LinearOrder α] (ℓ : ℕ) (T : Finset α)
    (D : Fin ℓ → Finset α) (h : (∑ i : Fin ℓ, (D i).val).CompLe (ℓ • T.val)) :
    ∃ B : Fin ℓ → Finset α,
      (∀ j : Fin ℓ, (B j).GaleLe T) ∧ (∑ j : Fin ℓ, (B j).val) = ∑ i : Fin ℓ, (D i).val := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩
  set M : Multiset α := ∑ i : Fin ℓ, (D i).val; set k : ℕ := T.card
  have hM_card : M.card = ℓ * k := by rw [h.card_eq, Multiset.card_nsmul]; rfl
  set b : List α := M.sort (· ≤ ·)
  have hb_len : b.length = ℓ * k := by rw [Multiset.length_sort, hM_card]
  have hcount_le : ∀ x : α, b.count x ≤ ℓ := fun x ↦ by
    rw [← Multiset.coe_count, M.sort_eq (· ≤ ·)]
    change (∑ i : Fin ℓ, (D i).val).count x ≤ ℓ; rw [Multiset.count_sum']
    calc ∑ i : Fin ℓ, (D i).val.count x ≤ ∑ _i : Fin ℓ, 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [count_finset_val]; split_ifs <;> omega
      _ = ℓ := by simp
  have idx_lt : ∀ (j : Fin ℓ) (r : Fin k), ℓ * r.val + j.val < ℓ * k := fun j r ↦
    calc ℓ * r.val + j.val < ℓ * r.val + ℓ := by omega
      _ = ℓ * (r.val + 1) := by ring
      _ ≤ ℓ * k := Nat.mul_le_mul_left ℓ r.isLt
  let strideEquiv : Fin ℓ × Fin k ≃ Fin (ℓ * k) :=
    { toFun := fun ⟨j, r⟩ ↦ ⟨ℓ * r.val + j.val, idx_lt j r⟩
      invFun := fun p ↦ (⟨p.val % ℓ, Nat.mod_lt p.val hℓ⟩,
        ⟨p.val / ℓ, Nat.div_lt_of_lt_mul p.isLt⟩)
      left_inv := fun ⟨j, r⟩ ↦ Prod.ext (Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt]))
        (Fin.ext (by simp [Nat.mul_add_div hℓ, Nat.div_eq_of_lt j.isLt]))
      right_inv := fun p ↦ Fin.ext (Nat.div_add_mod p.val ℓ) }
  let u : Fin (ℓ * k) → α := fun p ↦ T.orderEmbOfFin rfl ⟨p.val / ℓ, Nat.div_lt_of_lt_mul p.isLt⟩
  have hu_mono : Monotone u := fun p q hpq ↦
    (T.orderEmbOfFin rfl).monotone (Fin.le_def.mpr (Nat.div_le_div_right (Fin.le_def.mp hpq)))
  have hu_stride : ∀ (j : Fin ℓ) (r : Fin k), u (strideEquiv (j, r)) = T.orderEmbOfFin rfl r :=
    fun j r ↦ congrArg (T.orderEmbOfFin rfl)
      (Fin.ext (by simp [strideEquiv, Nat.mul_add_div hℓ, Nat.div_eq_of_lt j.isLt]))
  have hsort_nsmul : (ℓ • T.val).sort (· ≤ ·) = List.ofFn u := by
    have hM_u : (↑(List.ofFn u) : Multiset α) = ℓ • T.val := by
      rw [ofFn_coe_eq_sum_singleton, ← Equiv.sum_comp strideEquiv (fun p ↦ ({u p} : Multiset α)),
        Fintype.sum_prod_type]; simp_rw [hu_stride]
      rw [sum_singleton_eq_image_val _ (T.orderEmbOfFin rfl).injective,
        Finset.image_orderEmbOfFin_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← hM_u, Multiset.sort_ofFn_of_monotone hu_mono]
  let f : Fin ℓ → Fin k → α := fun j r ↦ b[ℓ * r.val + j.val]'(by rw [hb_len]; exact idx_lt j r)
  have hf_le : ∀ (j : Fin ℓ) (r : Fin k), f j r ≤ T.orderEmbOfFin rfl r := fun j r ↦
    (h.getElem_sort_le ⟨ℓ * r.val + j.val, by rw [hM_card]; exact idx_lt j r⟩).trans_eq
      (by simpa only [hsort_nsmul, List.getElem_ofFn, strideEquiv, Equiv.coe_fn_mk] using
        hu_stride j r)
  have hb_ofFn : b = List.ofFn fun p : Fin (ℓ * k) ↦ b[p.val]'(by rw [hb_len]; exact p.isLt) :=
    List.ext_getElem (by simp [hb_len]) fun _ _ _ ↦ by simp
  have hb_mono : ∀ ⦃p q : ℕ⦄ (hq : q < b.length) (hpq : p ≤ q),
      b[p]'(lt_of_le_of_lt hpq hq) ≤ b[q]'hq := fun _ _ _ hpq ↦
    (M.pairwise_sort (· ≤ ·)).rel_get_of_le hpq
  have hf_strict : ∀ j : Fin ℓ, StrictMono (f j) := fun j r₁ r₂ hr ↦ by
    have hle_idx : ℓ * r₁.val + j.val + ℓ ≤ ℓ * r₂.val + j.val := by
      have := Nat.mul_le_mul_left ℓ (Fin.lt_def.mp hr); linarith
    refine lt_of_le_of_ne (hb_mono _ (by omega)) fun heq ↦ ?_
    let x := f j r₁
    have hs_lt : ∀ s : Fin (ℓ + 1), ℓ * r₁.val + j.val + s.val < ℓ * k := fun s ↦ by
      have := Nat.lt_succ_iff.mp s.isLt; exact lt_of_le_of_lt (by omega) (idx_lt j r₂)
    have hspan : ∀ s : Fin (ℓ + 1),
        b[ℓ * r₁.val + j.val + s.val]'(by rw [hb_len]; exact hs_lt s) = x := fun s ↦ by
      have := Nat.lt_succ_iff.mp s.isLt
      exact le_antisymm ((hb_mono _ (by omega)).trans_eq heq.symm) (hb_mono _ (by omega))
    have hcnt_ge : ℓ + 1 ≤ b.count x := by
      conv_rhs => rw [hb_ofFn]
      rw [List.count_eq_countP, List.countP_ofFn]; simp only [beq_iff_eq]
      have hcard_img : (Finset.univ.image fun s : Fin (ℓ + 1) ↦
          (⟨ℓ * r₁.val + j.val + s.val, hs_lt s⟩ : Fin (ℓ * k))).card = ℓ + 1 := by
        rw [Finset.card_image_of_injective _ fun a b hab ↦ Fin.ext
          (by have hv := congrArg Fin.val hab; dsimp only at hv; omega)]
        simp
      rw [← hcard_img]; refine Finset.card_le_card fun p hp ↦ ?_
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp; simpa using hspan s
    exact absurd hcnt_ge (not_le.mpr (Nat.lt_succ_of_le (hcount_le x)))
  refine ⟨fun j ↦ Finset.univ.image (f j), fun j ↦ ?_, ?_⟩
  · have hcard : (Finset.univ.image (f j)).card = k := by
      rw [Finset.card_image_of_injective _ (hf_strict j).injective, Finset.card_univ,
        Fintype.card_fin]
    rw [Finset.galeLe_iff_orderEmbOfFin hcard rfl]; intro r
    have hemb := (Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (hf_strict j)).symm
    rw [congrFun hemb r]; exact hf_le j r
  · calc ∑ j : Fin ℓ, (Finset.univ.image (f j)).val
        = ∑ j : Fin ℓ, ∑ r : Fin k, ({f j r} : Multiset α) := Finset.sum_congr rfl fun j _ ↦
            (sum_singleton_eq_image_val (f j) (hf_strict j).injective).symm
      _ = ∑ p : Fin (ℓ * k), ({b[p.val]'(by rw [hb_len]; exact p.isLt)} : Multiset α) := by
            rw [← Equiv.sum_comp strideEquiv
              (fun p ↦ ({b[p.val]'(by rw [hb_len]; exact p.isLt)} : Multiset α)),
              Fintype.sum_prod_type]; rfl
      _ = ↑b := (ofFn_coe_eq_sum_singleton _).symm.trans (congrArg Multiset.ofList hb_ofFn.symm)
      _ = M := M.sort_eq (· ≤ ·)
/-- Concrete strided-splitting witness on `Fin 8` for `D = ![{0, 1, 6, 7}, {2, 3, 4, 5}]`. -/
theorem compLe_smul_split_2468_witness :
    let T : Finset (Fin 8) := {1, 3, 5, 7}
    let D : Fin 2 → Finset (Fin 8) := ![{0, 1, 6, 7}, {2, 3, 4, 5}]
    ¬ (D 0).GaleLe T ∧ ¬ (D 1).GaleLe T ∧
      ∃ B : Fin 2 → Finset (Fin 8),
        (∀ j, (B j).GaleLe T) ∧ (∑ j, (B j).val) = ∑ i, (D i).val := by
  intro T D; have hwitness := compLe_add_non_converse_witness
  refine ⟨hwitness.1, hwitness.2.1, compLe_smul_split 2 T D ?_⟩
  rw [Fin.sum_univ_two, two_nsmul]; exact hwitness.2.2
/-- Componentwise-order characterization of `IsUniformAsummable` for `lowerSchubertMatroid`. -/
theorem lowerSchubertMatroid_isUniformAsummable_iff {n : ℕ} (T : Finset (Fin n)) (ℓ : ℕ) :
    (Matroid.lowerSchubertMatroid T).IsUniformAsummable ℓ ↔
      ∀ D : Fin ℓ → Finset (Fin n),
        (∀ r, (D r).card = T.card ∧ ¬ (D r).GaleLe T) →
          ¬ (∑ r, (D r).val).CompLe (ℓ • T.val) := by
  rw [Matroid.isUniformAsummable_iff_of_rankFinite]
  constructor
  · intro h D hD hcomp; obtain ⟨B, hB, heq⟩ := compLe_smul_split ℓ T D hcomp
    refine h B D (fun r ↦ (Matroid.lowerSchubertMatroid_isBase_coe_iff T (B r)).mpr (hB r))
      (fun r ↦ ⟨by simp [Matroid.lowerSchubertMatroid_ground],
        by rw [Matroid.lowerSchubertMatroid_rank, (hD r).1],
        fun hBr ↦ (hD r).2 ((Matroid.lowerSchubertMatroid_isBase_coe_iff T (D r)).mp hBr)⟩) heq
  · intro h B D hB hD heq
    have hBgale : ∀ r : Fin ℓ, (B r).GaleLe T := fun r ↦
      (Matroid.lowerSchubertMatroid_isBase_coe_iff T (B r)).mp (hB r)
    have hDgale : ∀ r : Fin ℓ, (D r).card = T.card ∧ ¬ (D r).GaleLe T := fun r ↦
      ⟨(hD r).2.1.trans (Matroid.lowerSchubertMatroid_rank T),
        fun hg ↦ (hD r).2.2 ((Matroid.lowerSchubertMatroid_isBase_coe_iff T (D r)).mpr hg)⟩
    exact h D hDgale (heq ▸ Finset.sum_val_compLe_nsmul hBgale)
/-- Non-thresholdness certificate for `lowerSchubertMatroid T` via `(∑ D_r).CompLe (ℓ • T)`. -/
theorem not_isThreshold_lowerSchubertMatroid_of_compLe {n ℓ : ℕ} (hℓ : 0 < ℓ)
    {T : Finset (Fin n)} (D : Fin ℓ → Finset (Fin n))
    (hD : ∀ r, (D r).card = T.card ∧ ¬ (D r).GaleLe T)
    (hcomp : (∑ r, (D r).val).CompLe (ℓ • T.val)) :
    ¬ (Matroid.lowerSchubertMatroid T).IsThreshold := fun hM ↦
  (lowerSchubertMatroid_isUniformAsummable_iff T ℓ).mp (hM.isUniformAsummable hℓ) D hD hcomp

end Papers.arxiv_2408_07810
