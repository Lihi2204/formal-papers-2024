module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.ComplexityAlg2Step
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Termination and Fairness Guarantees for Executable Algorithm 2

Building on the executable Algorithm 2 implementation and single-step invariant in
`Papers.arxiv_2409_01963.ComplexityAlg2Step`, this module proves the bridge from a completed
`Alg2Inv` state to `IsApproxEFX` and `IsApproxMMS`, together with both termination bounds:

* **Pseudo-polynomial termination** (`fuelPseudo V = n + ∑_i ∑_g V[i][g]`, with `p = q = 1`):
  yields a partial allocation that is exact `EFX` and `(2/3) * (1 - 1 / k_mms)`-`MMS`.
* **Polynomial termination** (`fuelPoly q V = n + n * (1 + q * (log₂(∑ V + 1) + 1))`, with
  `q ≥ 2`, `p = q - 1`): yields a partial allocation that is `(1 - 1 / q)`-`EFX` and
  `(2/3) * (1 - 1 / k_mms)`-`MMS`.

The companion module `Papers.arxiv_2409_01963.ComplexityMain` certifies polynomial-time
computability in `ComputableInPolyTime` and establishes Theorems `thm:pseudo-poly`, `thm:poly`,
and `thm:polyEF1`.

## Main results

* `Papers.arxiv_2409_01963.approxMMSandEFXIterRaw_pseudo_spec`: exact `EFX` +
  `(2/3) * (1 - 1 / k_mms)`-`MMS` after `fuelPseudo V` steps.
* `Papers.arxiv_2409_01963.approxMMSandEFXIterRaw_poly_spec`: `(1 - 1 / q)`-`EFX` +
  `(2/3) * (1 - 1 / k_mms)`-`MMS` after `fuelPoly q V` steps.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.Complexity Cslib.GameTheory.FairDivision.Indivisible

section Alg2Termination

-- ============================================================================
-- Bridge from `Alg2Inv` (with `allocCount = n`) to `IsApproxEFX` & `IsApproxMMS`
-- ============================================================================

private theorem minBinLoad_ptas_ge_mms {n m : ℕ} (hn : 0 < n) {k_mms : ℕ} (hk : 0 < k_mms)
    (V : RawInstance) (hV : IsValidInstance n m V) (i : Fin n) :
    (1 - 1 / (k_mms : ℝ)) * mmsValue (toAdditiveValuation V hV) hn i ≤
      ((precomputeMMS k_mms V).getD i.val ([], 0)).2 := by
  set W := toAdditiveValuation V hV
  have hiV : i.val < V.length := hV.1.symm ▸ i.isLt
  set row := V[i.val]'hiV
  have hrow_len : row.length = m := hV.2 _ (List.getElem_mem hiV)
  have hpre_eq : ((precomputeMMS k_mms V).getD i.val ([], 0)).2 =
      minBinLoad n row (ptasMMSPartition k_mms (n, row)) := by
    rw [precomputeMMS_getD k_mms V hiV, hV.1]
  rw [hpre_eq]
  let W' : AdditiveValuation n row.length ℝ :=
    { weight := fun a g => W.weight a ⟨g.val, hrow_len ▸ g.isLt⟩
      weight_nonneg := fun a g => W.weight_nonneg a ⟨g.val, hrow_len ▸ g.isLt⟩ }
  have hW'_row : ∀ g : Fin row.length, W'.weight i g = (row[g.val] : ℝ) := by
    intro g
    dsimp only [W', W]
    rw [toAdditiveValuation_weight]
    rw [List.getD_eq_getElem _ _ hiV]
    exact congrArg Nat.cast (List.getD_eq_getElem _ _ g.isLt)
  have hmms_eq : mmsValue W' hn i = mmsValue W hn i := by
    have h_le : ∀ (m₁ m₂ : ℕ) (heq : m₁ = m₂) (V₁ : AdditiveValuation n m₁ ℝ)
        (V₂ : AdditiveValuation n m₂ ℝ),
        (∀ a g, V₁.weight a g = V₂.weight a ⟨g.val, heq ▸ g.isLt⟩) →
        mmsValue V₁ hn i = mmsValue V₂ hn i := by
      intro m₁ m₂ heq; subst heq; intro V₁ V₂ hEq
      have hVeq : V₁ = V₂ := by
        cases V₁; cases V₂; congr; funext a g; exact hEq a g
      rw [hVeq]
    exact h_le row.length m hrow_len W' W fun _ _ => rfl
  rw [← hmms_eq]
  obtain ⟨hClen, hCbd, happrox⟩ := ptasMMSPartition_mms_guarantee hn hk row W' i hW'_row
  set hatC := ptasMMSPartition k_mms (n, row)
  by_cases hM_lt : row.length < n
  · have hmms0 : mmsValue W' hn i = 0 := by
      obtain ⟨P, hP⟩ := exists_isMMSPartition W' hn i
      obtain ⟨hPcomp, hPmms⟩ := (isMMSPartition_iff W' hn i P).1 hP
      have hex : ∃ r : Fin n, P.bundle r = ∅ := by
        by_contra hall
        push Not at hall
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
            P.bundle := fun a _ b _ hab => P.pairwiseDisjoint hab
        have hsum : ∑ r : Fin n, (P.bundle r).card = row.length := by
          rw [← Finset.card_biUnion hdisj]
          have huniv := BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hPcomp
          simpa [BundleAllocation.allocatedGoods] using congrArg Finset.card huniv
        have hge : n ≤ ∑ r : Fin n, (P.bundle r).card := by
          calc
            n = ∑ _r : Fin n, 1 := by simp
            _ ≤ ∑ r : Fin n, (P.bundle r).card :=
              Finset.sum_le_sum fun r _ => Finset.card_pos.2 (hall r)
        omega
      obtain ⟨r₀, hr₀⟩ := hex
      have h1 := hPmms r₀
      rw [hr₀, W'.bundleVal_empty] at h1
      exact le_antisymm h1 (mmsValue_nonneg W' hn i)
    rw [hmms0, mul_zero]; exact Nat.cast_nonneg _
  · obtain ⟨r, hrlt, hhatM_eq⟩ := minBinLoad_exists_bin hn (by omega : n ≤ row.length) hatC
    rw [hhatM_eq, ← bundleVal_ofAssignment_eq_binLoad row hatC hClen hCbd W' i hW'_row ⟨r, hrlt⟩]
    exact ((isApproxMMSPartition_iff W' hn (1 - 1 / (k_mms : ℝ)) i _).1 happrox).2 ⟨r, hrlt⟩

private theorem alg2Inv_done_fairness {p q n m k_mms : ℕ} (hn : 0 < n) (hk : 0 < k_mms)
    (hq : 0 < q) (V : RawInstance) (hV : IsValidInstance n m V)
    (st : List (Option ℕ) × List Bool)
    (hinv : Alg2Inv p q n m V (precomputeMMS k_mms V) st)
    (hdone : allocCountRaw st.2 = n) :
    IsApproxEFX (toAdditiveValuation V hV) ((p : ℝ) / (q : ℝ))
      (toBundleAllocation st.1 hinv.valid) ∧
    IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 * (1 - 1 / (k_mms : ℝ)))
      (toBundleAllocation st.1 hinv.valid) := by
  have hall_true : ∀ i < n, st.2.getD i false = true := by
    intro i hi
    have haux : ∀ (l : List Bool), (l.filter id).length = l.length → ∀ x ∈ l, x = true := by
      intro l; induction l with
      | nil => intro _ _ hx; cases hx
      | cons b l ih =>
        intro hlen x hx
        cases b with
        | false =>
          have hle := List.length_filter_le id l
          simp only [List.filter_cons, id, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
          omega
        | true =>
          simp only [List.filter_cons, id, ↓reduceIte, List.length_cons] at hlen
          rcases List.mem_cons.1 hx with rfl | hxl
          · rfl
          · exact ih (by omega) x hxl
    have hi_len : i < st.2.length := hinv.allocLen.symm ▸ hi
    rw [List.getD_eq_getElem _ _ hi_len]
    exact haux st.2 (by rw [hinv.allocLen]; exact hdone) _ (List.getElem_mem hi_len)
  constructor
  · rw [isApproxEFX_iff]
    intro a b g hgb
    have hgb_get : st.1.getD g.val none = some b.val :=
      (mem_toBundleAllocation st.1 hinv.valid b g).1 hgb
    have hraw := hinv.allocEFX a.val a.isLt (hall_true a.val a.isLt)
      b.val b.isLt (hall_true b.val b.isLt) g.val g.isLt hgb_get
    have hval_a := bundleVal_toBundleAllocation_eq_rawAllocVal V hV st.1 hinv.valid a a
    have hval_er : (toAdditiveValuation V hV).bundleVal a
        (((toBundleAllocation st.1 hinv.valid).bundle b) \ {g}) =
        (rawBundleVal (V.getD a.val [])
          (((List.range m).filter fun x => st.1.getD x none == some b.val).erase g.val) : ℝ) := by
      rw [← Finset.erase_eq, rawBundleVal_eq_sum_map]
      change ∑ x ∈ ((toBundleAllocation st.1 hinv.valid).bundle b).erase g,
        (toAdditiveValuation V hV).weight a x = _
      have hperm_sub :
          ((((List.range m).filter fun x => st.1.getD x none == some b.val).erase g.val).map
              (fun x => ((V.getD a.val []).getD x 0 : ℝ))).sum =
          ∑ x ∈ ((toBundleAllocation st.1 hinv.valid).bundle b).erase g,
            (toAdditiveValuation V hV).weight a x := by
        have hnodup : (((List.range m).filter fun x =>
            st.1.getD x none == some b.val).erase g.val).Nodup :=
          (List.nodup_range.filter _).erase g.val
        have hfin : ((((List.range m).filter fun x =>
            st.1.getD x none == some b.val).erase g.val).map
              (fun x => ((V.getD a.val []).getD x 0 : ℝ))).sum =
            ∑ x ∈ (((List.range m).filter fun x =>
              st.1.getD x none == some b.val).erase g.val).toFinset,
              ((V.getD a.val []).getD x 0 : ℝ) := by
          rw [List.sum_toFinset _ hnodup]
        rw [hfin]
        symm
        refine Finset.sum_nbij (fun x : Fin m => x.val) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_erase] at hx
          rw [List.mem_toFinset, List.mem_erase_of_ne (fun h => hx.1 (Fin.ext h)),
            List.mem_filter, List.mem_range, beq_iff_eq]
          exact ⟨x.isLt, (mem_toBundleAllocation st.1 hinv.valid b x).1 hx.2⟩
        · intro x _ y _ hxy; exact Fin.ext hxy
        · intro x hx
          rw [Finset.mem_coe, List.mem_toFinset] at hx
          have hx_in := List.mem_of_mem_erase hx
          have hxm : x < m := List.mem_range.1 (List.mem_filter.1 hx_in).1
          have hget : st.1.getD x none = some b.val := beq_iff_eq.1 (List.mem_filter.1 hx_in).2
          have hxne : x ≠ g.val := by
            intro h; subst h
            exact nodup_notMem_erase (List.nodup_range.filter _) g.val hx
          refine ⟨⟨x, hxm⟩, Finset.mem_erase.2 ⟨fun h => hxne (congrArg Fin.val h),
            (mem_toBundleAllocation st.1 hinv.valid b ⟨x, hxm⟩).2 hget⟩, rfl⟩
        · intro x _
          exact toAdditiveValuation_weight V hV a x
      rw [← hperm_sub, Nat.cast_list_sum, List.map_map]
      rfl
    rw [hval_a, hval_er]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hcast : ((p : ℝ) * (rawBundleVal (V.getD a.val [])
        (((List.range m).filter fun x => st.1.getD x none == some b.val).erase g.val) : ℝ)) ≤
        (q : ℝ) * (rawAllocVal (V.getD a.val []) st.1 a.val : ℝ) := by
      exact_mod_cast hraw
    rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
    linarith
  · rw [isApproxMMS_iff]
    intro i
    rw [bundleVal_toBundleAllocation_eq_rawAllocVal V hV st.1 hinv.valid i i]
    have h1 := hinv.allocMMS i.val i.isLt (hall_true i.val i.isLt)
    have h1r : (2 : ℝ) * (((precomputeMMS k_mms V).getD i.val ([], 0)).2 : ℝ) ≤
        3 * (rawAllocVal (V.getD i.val []) st.1 i.val : ℝ) := by exact_mod_cast h1
    have h2 := minBinLoad_ptas_ge_mms hn hk V hV i
    linarith

-- ============================================================================
-- Termination Proofs: Pseudo-Polynomial (`fuelPseudo`) and Polynomial (`fuelPoly`)
-- ============================================================================

private theorem rawAllocVal_le_row_sum (V : RawInstance) (pa : List (Option ℕ)) (i : ℕ) :
    rawAllocVal (V.getD i []) pa i ≤ (V.getD i []).sum :=
  rawAllocVal_le_sum (V.getD i []) pa i

private theorem sum_row_sums_eq (V : RawInstance) :
    (∑ i : Fin V.length, (V.getD i.val []).sum) = (V.map List.sum).sum := by
  induction V with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ]
    have h0 : (r :: rs).getD 0 [] = r := rfl
    rw [h0, ← ih]
    rfl

/-- **Correctness of `approxMMSandEFXIterRaw` under `fuelPseudo`** (for Theorem `thm:pseudo-poly`):
for `k_mms > 0` and `p = q = 1`, `approxMMSandEFXIterRaw k_mms 1 1 fuelPseudo V` returns a valid
partial allocation that is exact `EFX` and `(2/3) * (1 - 1 / k_mms)`-`MMS`. -/
theorem approxMMSandEFXIterRaw_pseudo_spec {n m k_mms : ℕ} (hn : 0 < n) (hk : 0 < k_mms)
    (V : RawInstance) (hV : IsValidInstance n m V) :
    let pa := approxMMSandEFXIterRaw k_mms 1 1 fuelPseudo V
    ∃ hpa : IsValidPartialAlloc n m pa,
      IsEFX (toAdditiveValuation V hV) (toBundleAllocation pa hpa) ∧
      IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 * (1 - 1 / (k_mms : ℝ)))
        (toBundleAllocation pa hpa) := by
  set pre := precomputeMMS k_mms V
  have hpre := (precomputeMMS_props hn hk V hV).2
  let Φ : List (Option ℕ) × List Bool → ℕ := fun st =>
    allocCountRaw st.2 + ∑ i : Fin n, rawAllocVal (V.getD i.val []) st.1 i.val
  have hiter : ∀ t : ℕ,
      let st := (approxMMSandEFXStepRaw 1 1 V pre)^[t] (initAlg2State V pre)
      Alg2Inv 1 1 n m V pre st ∧ (allocCountRaw st.2 = n ∨ t ≤ Φ st) := by
    intro t; induction t with
    | zero => exact ⟨initAlg2State_inv 1 1 V hV pre hn, Or.inr (Nat.zero_le _)⟩
    | succ t ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      set st := (approxMMSandEFXStepRaw 1 1 V pre)^[t] (initAlg2State V pre)
      obtain ⟨hinv, hprog⟩ := ih
      obtain ⟨hinv', hstep⟩ := approxMMSandEFXStepRaw_spec (le_refl 1) V hV pre hpre st hinv
      refine ⟨hinv', ?_⟩
      rcases hstep with ⟨hdone, heq⟩ | ⟨halloc_eq, aStar, haStar, hinc, hother⟩ | ⟨hcnt_inc, hmono⟩
      · exact Or.inl (heq.symm ▸ hdone)
      · rcases hprog with hdone | hle
        · exact Or.inl (halloc_eq.symm ▸ hdone)
        · right
          have hsum_inc : ∑ i : Fin n, rawAllocVal (V.getD i.val []) st.1 i.val <
              ∑ i : Fin n,
                rawAllocVal (V.getD i.val []) (approxMMSandEFXStepRaw 1 1 V pre st).1 i.val := by
            apply Finset.sum_lt_sum
            · intro i _
              by_cases h : i.val = aStar
              · subst h; omega
              · rw [hother i.val i.isLt h]
            · exact ⟨⟨aStar, haStar⟩, Finset.mem_univ _, by dsimp only; omega⟩
          dsimp only [Φ] at hle ⊢
          rw [halloc_eq]
          omega
      · rcases hprog with hdone | hle
        · exfalso
          have hle_n : allocCountRaw (approxMMSandEFXStepRaw 1 1 V pre st).2 ≤ n :=
            (List.length_filter_le ..).trans (le_of_eq hinv'.allocLen)
          omega
        · right
          have hsum_le : ∑ i : Fin n, rawAllocVal (V.getD i.val []) st.1 i.val ≤
              ∑ i : Fin n,
                rawAllocVal (V.getD i.val []) (approxMMSandEFXStepRaw 1 1 V pre st).1 i.val :=
            Finset.sum_le_sum fun i _ => hmono i.val i.isLt
          dsimp only [Φ] at hle ⊢
          omega
  obtain ⟨hinv_f, hprog_f⟩ := hiter (fuelPseudo V)
  set st := (approxMMSandEFXStepRaw 1 1 V pre)^[fuelPseudo V] (initAlg2State V pre)
  have hdone : allocCountRaw st.2 = n := by
    rcases hprog_f with h | hge
    · exact h
    · by_contra hne
      have hcnt_lt : allocCountRaw st.2 < n := by
        have hle : allocCountRaw st.2 ≤ n :=
          (List.length_filter_le id st.2).trans (le_of_eq hinv_f.allocLen)
        omega
      have hsum_le : ∑ i : Fin n, rawAllocVal (V.getD i.val []) st.1 i.val ≤
          (V.map List.sum).sum := by
        calc
          ∑ i : Fin n, rawAllocVal (V.getD i.val []) st.1 i.val
            ≤ ∑ i : Fin n, (V.getD i.val []).sum :=
              Finset.sum_le_sum fun i _ => rawAllocVal_le_row_sum V st.1 i.val
          _ = (V.map List.sum).sum := by
              have heq := sum_row_sums_eq V
              have hnV : V.length = n := hV.1
              subst hnV
              exact heq
      rw [fuelPseudo_eq, hV.1] at hge
      dsimp only [Φ] at hge
      omega
  obtain ⟨hefx, hmms⟩ := alg2Inv_done_fairness hn hk Nat.one_pos V hV st hinv_f hdone
  change ∃ hpa : IsValidPartialAlloc n m st.1,
    IsEFX (toAdditiveValuation V hV) (toBundleAllocation st.1 hpa) ∧
    IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 * (1 - 1 / (k_mms : ℝ)))
      (toBundleAllocation st.1 hpa)
  refine ⟨hinv_f.valid, ?_, hmms⟩
  rw [← isApproxEFX_one_iff]
  simpa using hefx

-- Geometric potential `geoHeight` for polynomial termination (`q ≥ 2`, `p = q - 1`).

private def geoStep (q v : ℕ) : ℕ :=
  if v = 0 then 1 else (q * v) / (q - 1) + 1

private def geoHeight (q M v : ℕ) : ℕ :=
  if v ≤ M ∧ 2 ≤ q then
    1 + geoHeight q M (geoStep q v)
  else 0
termination_by M + 1 - v
decreasing_by
  unfold geoStep
  split_ifs with hv0
  · omega
  · have hq1 : 0 < q - 1 := by omega
    have hmul : (q - 1) * v ≤ q * v := Nat.mul_le_mul_right v (by omega)
    have hdiv : v ≤ (q * v) / (q - 1) :=
      (Nat.le_div_iff_mul_le hq1).2 (by rw [Nat.mul_comm]; exact hmul)
    omega

private theorem geoHeight_of_le {q M v : ℕ} (hv : v ≤ M) (hq : 2 ≤ q) :
    geoHeight q M v = 1 + geoHeight q M (geoStep q v) := by
  conv_lhs => unfold geoHeight
  simp [hv, hq]

private theorem geoHeight_of_gt {q M v : ℕ} (hv : M < v) :
    geoHeight q M v = 0 := by
  conv_lhs => unfold geoHeight
  have hnot : ¬ (v ≤ M ∧ 2 ≤ q) := by omega
  simp [hnot]

private theorem geoHeight_anti {q M : ℕ} (hq : 2 ≤ q) :
    ∀ {v₁ v₂ : ℕ}, v₁ ≤ v₂ → geoHeight q M v₂ ≤ geoHeight q M v₁ := by
  intro v₁
  induction hlen : M + 1 - v₁ using Nat.strong_induction_on generalizing v₁ with
  | _ d ih =>
    intro v₂ hle
    by_cases hv2 : v₂ ≤ M
    · have hv1 : v₁ ≤ M := by omega
      rw [geoHeight_of_le hv2 hq, geoHeight_of_le hv1 hq]
      have hstep_le : geoStep q v₁ ≤ geoStep q v₂ := by
        unfold geoStep
        by_cases h1 : v₁ = 0
        · subst h1
          by_cases h2 : v₂ = 0
          · subst h2; simp
          · simp only [↓reduceIte, h2]; exact Nat.succ_le_succ (Nat.zero_le _)
        · have h2 : v₂ ≠ 0 := by omega
          simp only [h1, h2, ↓reduceIte]
          have := Nat.div_le_div_right (c := q - 1) (Nat.mul_le_mul_left q hle)
          omega
      have hgt1 : v₁ < geoStep q v₁ := by
        unfold geoStep
        split_ifs with h1
        · omega
        · have hq1 : 0 < q - 1 := by omega
          have hmul : (q - 1) * v₁ ≤ q * v₁ := Nat.mul_le_mul_right v₁ (by omega)
          have hdiv : v₁ ≤ (q * v₁) / (q - 1) :=
            (Nat.le_div_iff_mul_le hq1).2 (by rw [Nat.mul_comm]; exact hmul)
          omega
      have ih' := ih (M + 1 - geoStep q v₁) (by omega) rfl hstep_le
      omega
    · rw [geoHeight_of_gt (by omega)]
      exact Nat.zero_le _

private theorem geoHeight_lt_of_ratio {q M v v' : ℕ} (hq : 2 ≤ q) (hv' : v' ≤ M)
    (hratio : q * v < (q - 1) * v') :
    geoHeight q M v' < geoHeight q M v := by
  have hv_lt : v < v' := by
    by_contra hge
    have hle : v' ≤ v := by omega
    have h1 : (q - 1) * v' ≤ q * v := Nat.mul_le_mul (by omega) hle
    omega
  have hvM : v ≤ M := by omega
  have hstep_le : geoStep q v ≤ v' := by
    unfold geoStep
    split_ifs with hv0
    · omega
    · have hq1 : 0 < q - 1 := by omega
      have hdiv : (q * v) / (q - 1) < v' :=
        (Nat.div_lt_iff_lt_mul hq1).2 (by rw [Nat.mul_comm v' (q - 1)]; exact hratio)
      omega
  rw [geoHeight_of_le hvM hq]
  have hanti := geoHeight_anti (M := M) hq hstep_le
  omega

private theorem bernoulli_two_le_pow {q : ℕ} (hq : 2 ≤ q) :
    2 * (q - 1) ^ q ≤ q ^ q := by
  have hgen : ∀ k : ℕ, (q - 1 + k) * (q - 1) ^ k ≤ q ^ k * (q - 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hq_eq : q = (q - 1) + 1 := by omega
      calc
        (q - 1 + (k + 1)) * (q - 1) ^ (k + 1)
          = (q - 1 + k + 1) * ((q - 1) ^ k * (q - 1)) := by ring
        _ = (q - 1) * ((q - 1 + k) * (q - 1) ^ k) + (q - 1) ^ k * (q - 1) := by ring
        _ ≤ (q - 1) * (q ^ k * (q - 1)) + q ^ k * (q - 1) := by
            have hpow : (q - 1) ^ k ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
            have h1 := Nat.mul_le_mul_left (q - 1) ih
            have h2 := Nat.mul_le_mul_right (q - 1) hpow
            omega
        _ = ((q - 1) + 1) * q ^ k * (q - 1) := by ring
        _ = q ^ (k + 1) * (q - 1) := by rw [← hq_eq, pow_succ']
  have h1 := hgen q
  have h3 : 2 * (q - 1) ≤ q - 1 + q := by omega
  have h4 : 2 * (q - 1) * (q - 1) ^ q ≤ (q - 1 + q) * (q - 1) ^ q :=
    Nat.mul_le_mul_right _ h3
  have h5 : (2 * (q - 1) ^ q) * (q - 1) ≤ q ^ q * (q - 1) := by
    calc
      (2 * (q - 1) ^ q) * (q - 1) = 2 * (q - 1) * (q - 1) ^ q := by ring
      _ ≤ (q - 1 + q) * (q - 1) ^ q := h4
      _ ≤ q ^ q * (q - 1) := h1
  exact Nat.le_of_mul_le_mul_right h5 (by omega)

private theorem geoHeight_le_mul_log {q M : ℕ} (hq : 2 ≤ q) :
    geoHeight q M 0 ≤ 1 + q * (Nat.log 2 (M + 1) + 1) := by
  have hdouble : ∀ v : ℕ, 1 ≤ v → 2 * v ≤ (geoStep q)^[q] v := by
    intro v hv
    have hpow : ∀ k : ℕ, 1 ≤ (geoStep q)^[k] v ∧
        q ^ k * v ≤ (q - 1) ^ k * (geoStep q)^[k] v := by
      intro k; induction k with
      | zero => exact ⟨hv, by simp⟩
      | succ k ih =>
        obtain ⟨hpos, hle⟩ := ih
        rw [Function.iterate_succ_apply']
        set u := (geoStep q)^[k] v
        have hu0 : u ≠ 0 := by omega
        have hstep_eq : geoStep q u = (q * u) / (q - 1) + 1 := by simp [geoStep, hu0]
        rw [hstep_eq]
        have hq1 : 0 < q - 1 := by omega
        have hmul_step : q * u ≤ (q - 1) * ((q * u) / (q - 1) + 1) := by
          have hmod := Nat.div_add_mod (q * u) (q - 1)
          have hlt := Nat.mod_lt (q * u) hq1
          have : (q - 1) * ((q * u) / (q - 1) + 1) =
              (q - 1) * ((q * u) / (q - 1)) + (q - 1) := by ring
          omega
        refine ⟨Nat.succ_pos _, ?_⟩
        calc
          q ^ (k + 1) * v = q * (q ^ k * v) := by rw [pow_succ']; ring
          _ ≤ q * ((q - 1) ^ k * u) := Nat.mul_le_mul_left q hle
          _ = (q - 1) ^ k * (q * u) := by ring
          _ ≤ (q - 1) ^ k * ((q - 1) * ((q * u) / (q - 1) + 1)) :=
              Nat.mul_le_mul_left _ hmul_step
          _ = (q - 1) ^ (k + 1) * ((q * u) / (q - 1) + 1) := by rw [pow_succ']; ring
    have hq_pow := (hpow q).2
    have hbern := bernoulli_two_le_pow hq
    have h1 : (2 * v) * (q - 1) ^ q ≤ ((geoStep q)^[q] v) * (q - 1) ^ q := by
      calc
        (2 * v) * (q - 1) ^ q = (2 * (q - 1) ^ q) * v := by ring
        _ ≤ q ^ q * v := Nat.mul_le_mul_right v hbern
        _ ≤ (q - 1) ^ q * (geoStep q)^[q] v := hq_pow
        _ = ((geoStep q)^[q] v) * (q - 1) ^ q := by ring
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
  have hstep_add : ∀ (k v : ℕ), geoHeight q M v ≤ k + geoHeight q M ((geoStep q)^[k] v) := by
    intro k; induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply]
      by_cases hv : v ≤ M
      · rw [geoHeight_of_le hv hq]
        have := ih (geoStep q v)
        omega
      · rw [geoHeight_of_gt (by omega)]
        exact Nat.zero_le _
  have hd_bd : ∀ d v : ℕ, 1 ≤ v → M < v * 2 ^ d → geoHeight q M v ≤ q * d := by
    intro d; induction d with
    | zero =>
      intro v _ hlt
      simp only [pow_zero, mul_one] at hlt
      rw [geoHeight_of_gt hlt]
      simp
    | succ d ih =>
      intro v hv hlt
      have h1 := hstep_add q v
      have h2 := hdouble v hv
      have hlt' : M < ((geoStep q)^[q] v) * 2 ^ d := by
        calc
          M < v * 2 ^ (d + 1) := hlt
          _ = (2 * v) * 2 ^ d := by rw [pow_succ']; ring
          _ ≤ ((geoStep q)^[q] v) * 2 ^ d := Nat.mul_le_mul_right _ h2
      have h3 := ih ((geoStep q)^[q] v) (by omega) hlt'
      have : q * (d + 1) = q + q * d := by ring
      omega
  have h1_bd : geoHeight q M 1 ≤ q * (Nat.log 2 (M + 1) + 1) := by
    apply hd_bd (Nat.log 2 (M + 1) + 1) 1 le_rfl
    have hlog := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (M + 1)
    omega
  rw [geoHeight_of_le (Nat.zero_le M) hq]
  have hgs0 : geoStep q 0 = 1 := rfl
  rw [hgs0]
  omega

/-- **Correctness of `approxMMSandEFXIterRaw` under `fuelPoly`** (for Theorem `thm:poly`):
for `k_mms > 0` and `q ≥ 2`, `approxMMSandEFXIterRaw k_mms (q - 1) q (fuelPoly q) V` returns a
valid partial allocation that is `(1 - 1 / q)`-`EFX` and `(2/3) * (1 - 1 / k_mms)`-`MMS`. -/
theorem approxMMSandEFXIterRaw_poly_spec {n m k_mms q : ℕ} (hn : 0 < n) (hk : 0 < k_mms)
    (hq : 2 ≤ q) (V : RawInstance) (hV : IsValidInstance n m V) :
    let pa := approxMMSandEFXIterRaw k_mms (q - 1) q (fuelPoly q) V
    ∃ hpa : IsValidPartialAlloc n m pa,
      IsApproxEFX (toAdditiveValuation V hV) (1 - 1 / (q : ℝ)) (toBundleAllocation pa hpa) ∧
      IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 * (1 - 1 / (k_mms : ℝ)))
        (toBundleAllocation pa hpa) := by
  set pre := precomputeMMS k_mms V
  have hpre := (precomputeMMS_props hn hk V hV).2
  set M := (V.map List.sum).sum
  have hval_le_M : ∀ (pa : List (Option ℕ)) (i : Fin n),
      rawAllocVal (V.getD i.val []) pa i.val ≤ M := by
    intro pa i
    calc
      rawAllocVal (V.getD i.val []) pa i.val ≤ (V.getD i.val []).sum :=
        rawAllocVal_le_row_sum V pa i.val
      _ ≤ ∑ j : Fin n, (V.getD j.val []).sum :=
        Finset.single_le_sum (f := fun j : Fin n => (V.getD j.val []).sum)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = M := by
        have heq := sum_row_sums_eq V
        have hnV : V.length = n := hV.1
        subst hnV
        exact heq
  let Ψ : List (Option ℕ) × List Bool → ℕ := fun st =>
    (n - allocCountRaw st.2) +
      ∑ i : Fin n, geoHeight q M (rawAllocVal (V.getD i.val []) st.1 i.val)
  have hΨ_init : Ψ (initAlg2State V pre) ≤ fuelPoly q V := by
    have h1 : n - allocCountRaw (initAlg2State V pre).2 ≤ n := Nat.sub_le ..
    have h2 : ∑ i : Fin n,
        geoHeight q M (rawAllocVal (V.getD i.val []) (initAlg2State V pre).1 i.val) ≤
        n * (1 + q * (Nat.log 2 (M + 1) + 1)) := by
      calc
        ∑ i : Fin n, geoHeight q M (rawAllocVal (V.getD i.val []) (initAlg2State V pre).1 i.val)
          ≤ ∑ _i : Fin n, (1 + q * (Nat.log 2 (M + 1) + 1)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact (geoHeight_anti hq (Nat.zero_le _)).trans (geoHeight_le_mul_log hq)
        _ = n * (1 + q * (Nat.log 2 (M + 1) + 1)) := by simp
    rw [fuelPoly_eq, hV.1]
    dsimp only [Ψ]
    change (n - allocCountRaw (initAlg2State V pre).2) +
        ∑ i : Fin n, geoHeight q M (rawAllocVal (V.getD i.val []) (initAlg2State V pre).1 i.val) ≤
      n + n * (1 + q * (Nat.log 2 (M + 1) + 1))
    omega
  have hiter : ∀ t : ℕ,
      let st := (approxMMSandEFXStepRaw (q - 1) q V pre)^[t] (initAlg2State V pre)
      Alg2Inv (q - 1) q n m V pre st ∧
        (allocCountRaw st.2 = n ∨ Ψ st + t ≤ Ψ (initAlg2State V pre)) := by
    intro t; induction t with
    | zero => exact ⟨initAlg2State_inv (q - 1) q V hV pre hn, Or.inr (by simp)⟩
    | succ t ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      set st := (approxMMSandEFXStepRaw (q - 1) q V pre)^[t] (initAlg2State V pre)
      obtain ⟨hinv, hprog⟩ := ih
      obtain ⟨hinv', hstep⟩ :=
        approxMMSandEFXStepRaw_spec (Nat.sub_le q 1) V hV pre hpre st hinv
      refine ⟨hinv', ?_⟩
      rcases hstep with ⟨hdone, heq⟩ | ⟨halloc_eq, aStar, haStar, hinc, hother⟩ | ⟨hcnt_inc, hmono⟩
      · exact Or.inl (heq.symm ▸ hdone)
      · rcases hprog with hdone | hle
        · exact Or.inl (halloc_eq.symm ▸ hdone)
        · right
          have hsum_dec : ∑ i : Fin n,
              geoHeight q M
                (rawAllocVal (V.getD i.val []) (approxMMSandEFXStepRaw (q - 1) q V pre st).1 i.val)
              < ∑ i : Fin n, geoHeight q M (rawAllocVal (V.getD i.val []) st.1 i.val) := by
            apply Finset.sum_lt_sum
            · intro i _
              by_cases h : i.val = aStar
              · subst h
                exact le_of_lt (geoHeight_lt_of_ratio hq
                  (hval_le_M _ ⟨i.val, i.isLt⟩) hinc)
              · rw [hother i.val i.isLt h]
            · exact ⟨⟨aStar, haStar⟩, Finset.mem_univ _,
                geoHeight_lt_of_ratio hq (hval_le_M _ ⟨aStar, haStar⟩) hinc⟩
          dsimp only [Ψ] at hle ⊢
          rw [halloc_eq]
          omega
      · rcases hprog with hdone | hle
        · exfalso
          have hle_n : allocCountRaw (approxMMSandEFXStepRaw (q - 1) q V pre st).2 ≤ n :=
            (List.length_filter_le ..).trans (le_of_eq hinv'.allocLen)
          omega
        · right
          have hsum_le : ∑ i : Fin n,
              geoHeight q M
                (rawAllocVal (V.getD i.val []) (approxMMSandEFXStepRaw (q - 1) q V pre st).1 i.val)
              ≤ ∑ i : Fin n, geoHeight q M (rawAllocVal (V.getD i.val []) st.1 i.val) :=
            Finset.sum_le_sum fun i _ => geoHeight_anti hq (hmono i.val i.isLt)
          have hle_n : allocCountRaw (approxMMSandEFXStepRaw (q - 1) q V pre st).2 ≤ n :=
            (List.length_filter_le ..).trans (le_of_eq hinv'.allocLen)
          dsimp only [Ψ] at hle ⊢
          omega
  obtain ⟨hinv_f, hprog_f⟩ := hiter (fuelPoly q V)
  set st := (approxMMSandEFXStepRaw (q - 1) q V pre)^[fuelPoly q V] (initAlg2State V pre)
  have hdone : allocCountRaw st.2 = n := by
    rcases hprog_f with h | hle
    · exact h
    · by_contra hne
      have hcnt_lt : allocCountRaw st.2 < n := by
        have h1 : allocCountRaw st.2 ≤ n :=
          (List.length_filter_le ..).trans (le_of_eq hinv_f.allocLen)
        omega
      have hΨ_pos : 0 < Ψ st := by dsimp only [Ψ]; omega
      omega
  obtain ⟨hefx, hmms⟩ := alg2Inv_done_fairness hn hk (by omega : 0 < q) V hV st hinv_f hdone
  change ∃ hpa : IsValidPartialAlloc n m st.1,
    IsApproxEFX (toAdditiveValuation V hV) (1 - 1 / (q : ℝ)) (toBundleAllocation st.1 hpa) ∧
    IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 * (1 - 1 / (k_mms : ℝ)))
      (toBundleAllocation st.1 hpa)
  refine ⟨hinv_f.valid, ?_, hmms⟩
  have hfrac : (((q - 1 : ℕ) : ℝ) / (q : ℝ)) = 1 - 1 / (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    field_simp [hq_pos.ne']
  rwa [hfrac] at hefx

end Alg2Termination

end Papers.arxiv_2409_01963
