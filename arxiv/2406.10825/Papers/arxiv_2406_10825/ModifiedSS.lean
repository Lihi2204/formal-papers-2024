module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2406_10825.Engines

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Modified Affine Solomon–Stiffler Codes and Table 6 (`arXiv:2406.10825`, §4)

Formalizes Section 4 and Table 6 of Hao Chen (`main.tex`, lines
377–419): modified affine Solomon–Stiffler codes (`subgroupComplementCode`), Griesmer defect
bounds, the two-weight `(2m, m)` family and its 2-copy repetition, Table 6 (all 8 rows), and
concrete finite-field witnesses.

## Main declarations

* **Shared helper theorems**: `Papers.arxiv_2406_10825.card_subgroup_bot`,
  `Papers.arxiv_2406_10825.griesmerBound_three`,
  `Papers.arxiv_2406_10825.griesmerBound_four`,
  `Papers.arxiv_2406_10825.isOptimalCodeParams_of_griesmerDefect_eq_zero`,
  `Papers.arxiv_2406_10825.nonzeroWeightCount_eq_of_finset_pos`,
  `Papers.arxiv_2406_10825.weightDistribution_subgroupComplementCode_const_eq`.
* **Theorem 6 & defect bounds**: `Papers.arxiv_2406_10825.theorem_six_modified_ss`,
  `Papers.arxiv_2406_10825.theorem_six_defect_strictMono`,
  `Papers.arxiv_2406_10825.theorem_six_projective_solomon_stiffler`,
  `Papers.arxiv_2406_10825.theorem_six_defect_const`,
  `Papers.arxiv_2406_10825.theorem_six_defect_blocks_counterexample`,
  `Papers.arxiv_2406_10825.theorem_six_defect_blocks_repaired`.
* **Examples 9–10 & `(2m, m)`**: `Papers.arxiv_2406_10825.example_nine_q_five`,
  `Papers.arxiv_2406_10825.example_nine_q_seven`,
  `Papers.arxiv_2406_10825.example_nine_q_eight`,
  `Papers.arxiv_2406_10825.example_nine_q_eight_galoisField`,
  `Papers.arxiv_2406_10825.example_ten`,
  `Papers.arxiv_2406_10825.modifiedSS_two_m_m`,
  `Papers.arxiv_2406_10825.modifiedSS_two_m_m_two_copy_counterexample`,
  `Papers.arxiv_2406_10825.modifiedSS_two_m_m_two_copy_repaired`.
* **Table 6**:
  `Papers.arxiv_2406_10825.table_six_row1`–`Papers.arxiv_2406_10825.table_six_row8`,
  `Papers.arxiv_2406_10825.table_six_row6_disproof`,
  `Papers.arxiv_2406_10825.table_six_row6_repaired`,
  `Papers.arxiv_2406_10825.table_six_witnesses_zmod_three`,
  `Papers.arxiv_2406_10825.table_six_witnesses_galoisField_four`,
  `Papers.arxiv_2406_10825.table_six_witness_zmod_seven`,
  `Papers.arxiv_2406_10825.table_six_witness_galoisField_eight`.

## Formalization Notes (`main.tex:377–419`)

* **Theorem 6 (`381` -> `181`)**: omits `s_r ≤ q`; disproved at
  `q = 2, k = 5, u = (1, 1, 1, 1, 3)`.
* **Example 9 (`394`)**: misprints `_7` for `_8` and claims `e = 2` at `q = 8`.
* **Two-copy `(2m, m)` (`398`)**: disproved at `q = 2, e = 1, m = 2`; repaired under `2 * e < q`.
* **Example 10 (`403`)**: `(3, 2)` at `q = 5, e = 1` gives `n = 25 ≠ 50`; `e = 2` gives `50`.
* **Table 6 Row 6 (`415`)**: `(4, 1, 1, 1, 1)` at `q = 4` gives `81 ≠ 83`; `(4, 1, 1)` gives `83`.
-/

public section

open Finset Function TauCeti CodingTheory

namespace Papers.arxiv_2406_10825

section Helpers

/-- The trivial subgroup `⊥ : Subgroup Fˣ` has cardinality `1`. -/
theorem card_subgroup_bot {F : Type*} [Field F] : Nat.card (⊥ : Subgroup Fˣ) = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

private lemma card_subgroup_le_card_sub_one {F : Type*} [Field F] [Fintype F]
    (H : Subgroup Fˣ) : Nat.card H ≤ Fintype.card F - 1 := by
  classical
  have hdvd := Subgroup.card_subgroup_dvd_card H
  have hu : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hu] at hdvd; exact Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card) hdvd

private lemma qarySimplexLength_two (q : ℕ) : qarySimplexLength q 2 = 1 + q := by
  rw [qarySimplexLength_succ, qarySimplexLength_one, pow_one]
private lemma qarySimplexLength_three (q : ℕ) : qarySimplexLength q 3 = 1 + q + q ^ 2 := by
  rw [qarySimplexLength_succ, qarySimplexLength_two]
private lemma qarySimplexLength_four (q : ℕ) : qarySimplexLength q 4 = 1 + q + q ^ 2 + q ^ 3 := by
  rw [qarySimplexLength_succ, qarySimplexLength_three]
private lemma qarySimplexLength_five (q : ℕ) :
    qarySimplexLength q 5 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [qarySimplexLength_succ, qarySimplexLength_four]

/-- Expanded form of `griesmerBound q 3 d`. -/
theorem griesmerBound_three (q d : ℕ) :
    griesmerBound q 3 d = d + (d + q - 1) / q + (d + q ^ 2 - 1) / q ^ 2 := by
  rw [griesmerBound_def, sum_range_succ, sum_range_succ, sum_range_one]; simp [add_assoc]

/-- Expanded form of `griesmerBound q 4 d`. -/
theorem griesmerBound_four (q d : ℕ) : griesmerBound q 4 d =
    d + (d + q - 1) / q + (d + q ^ 2 - 1) / q ^ 2 + (d + q ^ 3 - 1) / q ^ 3 := by
  rw [griesmerBound_def, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  simp [add_assoc]

private lemma griesmerBound_five (q d : ℕ) : griesmerBound q 5 d = d + (d + q - 1) / q +
    (d + q ^ 2 - 1) / q ^ 2 + (d + q ^ 3 - 1) / q ^ 3 + (d + q ^ 4 - 1) / q ^ 4 := by
  rw [griesmerBound_def, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one]; simp [add_assoc]

/-- A `[n, k, d]` linear code over `F` with Griesmer defect `0` has optimal parameters. -/
theorem isOptimalCodeParams_of_griesmerDefect_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n k d : ℕ} (hk : 1 ≤ k) (h : HasLinearCodeParams F n k d)
    (hdef : griesmerDefect (Fintype.card F) k d n = 0) : IsOptimalCodeParams F n k d := by
  have hge := (griesmerBound_le_minLinearCodeLength (F := F) hk).trans
    (minLinearCodeLength_le_of_exists h)
  rw [griesmerDefect_def] at hdef
  have hn : n = griesmerBound (Fintype.card F) k d := by omega
  rw [hn] at h ⊢; exact isOptimalCodeParams_of_griesmer hk h

private lemma lines_complement_params {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (k h : ℕ) (hk : 1 ≤ k) (H : Subgroup Fˣ) (hh : h ≤ qarySimplexLength (Fintype.card F) k)
    (hcond2 : h * (Fintype.card F - 1) < Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let e := Nat.card H; let n := e * (qarySimplexLength (Fintype.card F) k - h)
    let d := e * (Fintype.card F ^ (k - 1) - h)
    ∃ S : Fin h → Submodule F (Fin k → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin h, Module.finrank F (S i) = 1) ∧ Fintype.card (SubgroupComplementCoord H S) = n ∧
      Module.finrank F (subgroupComplementCode H S) = k ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → d ≤ hammingNorm c) ∧
      (e = 1 → (subgroupComplementCode H S).IsProjective) ∧ HasLinearCodeParams F n k d := by
  obtain ⟨S, hdisj, hdim1⟩ := exists_pairwise_disjoint_lines (F := F) hh
  have hp := subgroupComplementCode_params hk H hdisj (fun i ↦ by rw [hdim1 i])
    (by simpa [hdim1] using hcond2)
  exact ⟨S, hdisj, hdim1, by simpa [hdim1] using hp.1, hp.2.1, by simpa [hdim1] using hp.2.2.1,
    hp.2.2.2.2.1, by simpa [hdim1] using hp.2.2.2.2.2⟩

private lemma lines_griesmer_package {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (q k h e n d : ℕ) (hq : Fintype.card F = q) (hk : 1 ≤ k) (H : Subgroup Fˣ)
    (hH : Nat.card H = e) (hh : h ≤ qarySimplexLength q k)
    (hcond2 : h * (q - 1) < q ^ k - q ^ (k - 1)) (hn : e * (qarySimplexLength q k - h) = n)
    (hd : e * (q ^ (k - 1) - h) = d) (hdef : griesmerDefect q k d n = 0) :
    ∃ S : Fin h → Submodule F (Fin k → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin h, Module.finrank F (S i) = 1) ∧ Fintype.card (SubgroupComplementCoord H S) = n ∧
      Module.finrank F (subgroupComplementCode H S) = k ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → d ≤ hammingNorm c) ∧
      (e = 1 → (subgroupComplementCode H S).IsProjective) ∧ griesmerDefect q k d n = 0 ∧
      IsOptimalCodeParams F n k d ∧ HasLinearCodeParams F n k d := by
  obtain ⟨S, hdisj, hdim1, hcard, hdim, hdist, hproj, hparams⟩ :=
    lines_complement_params (F := F) k h hk H (by rwa [hq]) (by rwa [hq])
  rw [hH, hq, hn] at hcard; rw [hH, hq, hn, hd] at hparams; rw [hH] at hproj
  exact ⟨S, hdisj, hdim1, hcard, hdim,
    fun c hc hc0 ↦ by have := hdist c hc hc0; rwa [hH, hq, hd] at this,
    hproj, hdef, isOptimalCodeParams_of_griesmerDefect_eq_zero hk hparams (by rwa [hq]), hparams⟩

private lemma lines_complement_realize_optimal_of_lt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (q k h n d : ℕ) (hq : Fintype.card F = q) (hk : 1 ≤ k)
    (hh : h ≤ qarySimplexLength q k)
    (hcond2 : h * (q - 1) < q ^ k - q ^ (k - 1)) (hn : qarySimplexLength q k - h = n)
    (hd : q ^ (k - 1) - h = d) (hlt : n < griesmerBound q k (d + 1)) :
    (∃ S : Fin h → Submodule F (Fin k → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin h, Module.finrank F (S i) = 1) ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = n ∧
      Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = k ∧
      (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → d ≤ hammingNorm c) ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective) ∧
    IsOptimalCodeParams F n k d := by
  obtain ⟨S, hdisj, hdim1, hcard, hdim, hdist, hproj, hlines⟩ :=
    lines_complement_params (F := F) k h hk ⊥ (by rwa [hq]) (by rwa [hq])
  rw [card_subgroup_bot, one_mul, hq] at hcard hdist hlines
  rw [hn] at hcard hlines
  rw [hd] at hdist hlines
  rw [one_mul] at hlines
  exact ⟨⟨S, hdisj, hdim1, hcard, hdim, hdist, hproj card_subgroup_bot⟩,
    isOptimalCodeParams_of_lt_griesmerBound hk hlines (by rwa [hq])⟩

private lemma exists_puncture_finset_of_lt {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {n k d r : ℕ} (hn : Fintype.card ι = n) (hrn : r ≤ n) (hrd : r < d) (C : LinearCode F ι)
    (hdim : Module.finrank F C = k) (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    ∃ I : Finset ι, I.card = n - r ∧ Module.finrank F (puncture C (I : Set ι)) = k ∧
      ∀ y ∈ puncture C (I : Set ι), y ≠ 0 → d - r ≤ hammingNorm y := by
  classical
  let σ := Fintype.equivFinOfCardEq hn
  let I : Finset ι := Finset.univ.filter fun x : ι ↦ r ≤ (σ x).1
  let s : Set ι := (I : Set ι)
  have hbij : ↥s ≃ Fin (n - r) :=
    { toFun := fun x ↦ ⟨(σ x.1).1 - r, by
        have hx := (Finset.mem_filter.mp x.2).2; have hxlt := (σ x.1).2; omega⟩
      invFun := fun j ↦ ⟨σ.symm ⟨r + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun x ↦ Subtype.ext (by
        have hx := (Finset.mem_filter.mp x.2).2
        have hσ : (⟨r + ((σ x.1).1 - r), by
            have hxlt := (σ x.1).2; omega⟩ : Fin n) = σ x.1 :=
          Fin.ext (Nat.add_sub_of_le hx)
        dsimp only; rw [hσ, Equiv.symm_apply_apply])
      right_inv := fun j ↦ Fin.ext (by simp) }
  have hcard_I : I.card = n - r := by
    rw [← Fintype.card_coe I]; exact (Fintype.card_congr hbij).trans (Fintype.card_fin _)
  have hcard_compl : Fintype.card ↥sᶜ = r := by
    have h1 : Fintype.card ↥s = I.card := Fintype.card_coe I
    have h2 := Fintype.card_compl_set s
    rw [hn, h1, hcard_I] at h2; omega
  have hdim_punc : Module.finrank F (puncture C s) = k := by
    rw [finrank_puncture_eq C s, hdim]
    intro x hx hx0; by_contra hxne
    have hwt_le : hammingNorm x ≤ r := by
      have hsub : Finset.univ.filter (fun i : ι ↦ x i ≠ 0) ⊆
          Finset.univ.filter (fun i : ι ↦ i ∈ sᶜ) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hi ⊢
        exact fun his ↦ hi (hx0 ⟨i, his⟩)
      calc hammingNorm x ≤ (Finset.univ.filter (fun i : ι ↦ i ∈ sᶜ)).card :=
            Finset.card_le_card hsub
        _ = Fintype.card ↥sᶜ := by simp [Fintype.card_subtype]
        _ = r := hcard_compl
    have := hdist x hx hxne; omega
  have hdist_punc : ∀ y : ↥s → F, y ∈ puncture C s → y ≠ 0 → d - r ≤ hammingNorm y :=
    fun y hy hy0 ↦ by
      rw [puncture_def] at hy
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
      have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by rw [← hxy, h0]; rfl)
      have hxd : d ≤ hammingNorm x := hdist x hx hx0
      have hsplit : hammingNorm x ≤ hammingNorm y + r := by
        let A := Finset.univ.filter fun i : ι ↦ x i ≠ 0
        let A_in := A.filter fun i : ι ↦ i ∈ s
        let A_out := A.filter fun i : ι ↦ i ∉ s
        have hA_eq : A.card = A_in.card + A_out.card := by
          simpa [A_in, A_out] using
            (Finset.card_filter_add_card_filter_not (p := (· ∈ s)) (s := A)).symm
        have h_in_le : A_in.card ≤ hammingNorm y := by
          have hsub : A_in ⊆
              (Finset.univ.filter fun j : ↥s ↦ y j ≠ 0).image Subtype.val := by
            intro i hi
            obtain ⟨hiA, his⟩ := Finset.mem_filter.mp hi
            have hxi : x i ≠ 0 := (Finset.mem_filter.mp hiA).2
            refine Finset.mem_image.mpr ⟨⟨i, his⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              rfl⟩
            simpa [← hxy, LinearMap.funLeft_apply] using hxi
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have h_out_le : A_out.card ≤ r := by
          calc A_out.card ≤ (Finset.univ.filter fun i : ι ↦ i ∈ sᶜ).card :=
                Finset.card_le_card fun i hi ↦ by
                  simp only [A_out, Finset.mem_filter, Finset.mem_univ, true_and,
                    Set.mem_compl_iff] at hi ⊢
                  exact hi.2
            _ = Fintype.card ↥sᶜ := by simp [Fintype.card_subtype]
            _ = r := hcard_compl
        change A.card ≤ _ + r
        omega
      omega
  exact ⟨I, hcard_I, hdim_punc, hdist_punc⟩

private lemma comparison_plane_plus_lines_fin_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : ℕ} (hr : r ≤ Fintype.card F ^ 2)
    (hpos : Fintype.card F + r < 2 * Fintype.card F ^ 2) :
    HasLinearCodeParams F (2 * qarySimplexLength (Fintype.card F) 3 -
      (qarySimplexLength (Fintype.card F) 2 + r))
      3 (2 * Fintype.card F ^ 2 - (Fintype.card F + r)) := by
  obtain ⟨S, hdisj, hdim0, hdimR⟩ := exists_pairwise_disjoint_plane_and_lines (F := F) hr
  have hdim_pos : ∀ j : Fin (r + 1), 1 ≤ Module.finrank F (S j) := fun j ↦ by
    induction j using Fin.cases with | zero => omega | succ i => rw [hdimR i]
  have hsum_len : ∑ j : Fin (r + 1), qarySimplexLength (Fintype.card F)
      (Module.finrank F (S j)) = qarySimplexLength (Fintype.card F) 2 + r := by
    rw [Fin.sum_univ_succ, hdim0]; simp [hdimR]
  have hsum_pow : ∑ j : Fin (r + 1), Fintype.card F ^ (Module.finrank F (S j) - 1) =
      Fintype.card F + r := by rw [Fin.sum_univ_succ, hdim0]; simp [hdimR]
  simpa [hsum_len, hsum_pow] using hasLinearCodeParams_projective_sub_disjoint (F := F) (k := 3)
    (by decide) 2 hdisj (fun _ ↦ 1) (fun _ ↦ by decide) hdim_pos (by simpa [hsum_pow] using hpos)

/-- Characterizes `nonzeroWeightCount C` via a finset `W` containing precisely the positive
nonzero weights of `C`. -/
theorem nonzeroWeightCount_eq_of_finset_pos {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (C : LinearCode F ι) (W : Finset ℕ) (hpos : ∀ w ∈ W, 0 < w)
    (hne : ∀ w ∈ W, (C : Set (ι → F)).weightDistribution w ≠ 0)
    (hzero : ∀ w, 0 < w → w ∉ W → (C : Set (ι → F)).weightDistribution w = 0) :
    nonzeroWeightCount C = W.card :=
  nonzeroWeightCount_eq_card_finset C W fun w ↦ ⟨fun ⟨hw, hwn⟩ ↦ by_contra fun hn ↦
    hwn (hzero w hw hn), fun hw ↦ ⟨hpos w hw, hne w hw⟩⟩

/-- Exact weight distribution of `subgroupComplementCode H S` for independent subspaces of equal
dimension `m`. -/
theorem weightDistribution_subgroupComplementCode_const_eq {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {k h m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (H : Subgroup Fˣ)
    {S : Fin h → Submodule F (Fin k → F)} (hiSup : iSupIndep S)
    (hdim : ∀ j : Fin h, Module.finrank F (S j) = m)
    (hcond2 : h * (Fintype.card F ^ m - 1) < Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let q := Fintype.card F; let e := Nat.card H
    let wt : ℕ → ℕ := fun c ↦ e * (q ^ (k - 1) - c * q ^ (m - 1))
    (0 < wt 0 → (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution (wt 0) = q ^ (k - h * m) - 1) ∧
    (∀ c, 1 ≤ c → c ≤ h → 0 < wt c →
      (subgroupComplementCode H S : Set (SubgroupComplementCoord H S → F)).weightDistribution
        (wt c) = q ^ (k - h * m) * (Nat.choose h c * (q ^ m - 1) ^ c)) ∧
    (∀ w, 0 < w → (∀ c ≤ h, w ≠ wt c) → (subgroupComplementCode H S :
      Set (SubgroupComplementCoord H S → F)).weightDistribution w = 0) ∧
    (∀ {c₁ c₂}, c₁ ≤ h → c₂ ≤ h → (wt c₁ = wt c₂ ↔ c₁ = c₂)) ∧
    h * q ^ (m - 1) < q ^ (k - 1) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; have hepos : 1 ≤ Nat.card H := Nat.card_pos
  have hcond2' : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1) := by simpa [hdim] using hcond2
  have hdim_pos : ∀ i : Fin h, 1 ≤ Module.finrank F (S i) := fun i ↦ by rw [hdim i]; exact hm
  have hpow_lt : h * Fintype.card F ^ (m - 1) < Fintype.card F ^ (k - 1) := by
    simpa [hdim] using ((sum_pow_sub_one_lt_of_cond2 hq hcond2').2.2 hdim_pos).1
  let wt : ℕ → ℕ := fun c ↦ Nat.card H * (Fintype.card F ^ (k - 1) - c * Fintype.card F ^ (m - 1))
  have hwt_inj : ∀ {c₁ c₂ : ℕ}, c₁ ≤ h → c₂ ≤ h → (wt c₁ = wt c₂ ↔ c₁ = c₂) := by
    intro c₁ c₂ hc₁ hc₂; refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
    dsimp only [wt] at heq; have h1 := Nat.eq_of_mul_eq_mul_left hepos heq
    have hle1 := (Nat.mul_le_mul_right (Fintype.card F ^ (m - 1)) hc₁).trans hpow_lt.le
    have hle2 := (Nat.mul_le_mul_right (Fintype.card F ^ (m - 1)) hc₂).trans hpow_lt.le
    have hmul : c₁ * Fintype.card F ^ (m - 1) = c₂ * Fintype.card F ^ (m - 1) := by
      zify [hle1, hle2] at h1; linarith
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hmul
  have hsum_dim : ∑ j : Fin h, Module.finrank F (S j) = h * m := by simp [hdim]
  have hmain : ∀ c ≤ h, 0 < wt c →
      (subgroupComplementCode H S : Set (SubgroupComplementCoord H S → F)).weightDistribution
          (wt c) + (if c = 0 then 1 else 0) =
        Fintype.card F ^ (k - h * m) * (Nat.choose h c * (Fintype.card F ^ m - 1) ^ c) := by
    intro c hc hwc; have hwd := weightDistribution_subgroupComplementCode_of_iSupIndep hk H hiSup
      hdim_pos hcond2' hwc
    have h0 : wt c = Nat.card H * Fintype.card F ^ (k - 1) ↔ c = 0 := by
      simpa [wt] using hwt_inj hc (Nat.zero_le h)
    have hif : (if wt c = Nat.card H * Fintype.card F ^ (k - 1) then (1 : ℕ) else 0) =
        if c = 0 then 1 else 0 := by rw [if_congr h0 rfl rfl]
    have hflt : ((Finset.univ : Finset (Finset (Fin h))).filter fun J ↦ Nat.card H *
          (Fintype.card F ^ (k - 1) - ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1)) =
          wt c) = Finset.powersetCard c (Finset.univ : Finset (Fin h)) := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ, hdim, Finset.sum_const, smul_eq_mul]
      exact hwt_inj (by simpa using Finset.card_le_univ J) hc
    have hterm : ∀ J ∈ Finset.powersetCard c (Finset.univ : Finset (Fin h)),
        (∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1)) = (Fintype.card F ^ m - 1) ^ c :=
      fun J hJ ↦ by rw [Finset.prod_congr rfl fun j _ ↦ by rw [hdim j], Finset.prod_const,
        (Finset.mem_powersetCard.mp hJ).2]
    dsimp only [wt] at hwd hif hflt ⊢; rw [← hif, hwd, hsum_dim, hflt, Finset.sum_congr rfl hterm,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
  refine ⟨fun hw0 ↦ ?_, fun c _ hch hwc ↦ ?_, fun w hw hne ↦ ?_, hwt_inj, hpow_lt⟩
  · have hres := hmain 0 (Nat.zero_le h) hw0
    simp only [↓reduceIte, Nat.choose_zero_right, pow_zero, mul_one] at hres
    dsimp only [wt] at hres ⊢; omega
  · have hres := hmain c hch hwc
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero] at hres; exact hres
  · have hwd := weightDistribution_subgroupComplementCode_of_iSupIndep hk H hiSup hdim_pos
      hcond2' hw
    have hne0 : w ≠ Nat.card H * Fintype.card F ^ (k - 1) := by
      simpa [wt] using hne 0 (Nat.zero_le h)
    have hflt : ((Finset.univ : Finset (Finset (Fin h))).filter fun J ↦ Nat.card H *
          (Fintype.card F ^ (k - 1) - ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1)) =
          w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro J _ heq
      exact hne J.card (by simpa using Finset.card_le_univ J) (by simpa [wt, hdim] using heq.symm)
    rw [hflt, Finset.sum_empty, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
      add_zero] at hwd; exact hwd

private noncomputable def rep2LinearMap (F ι : Type*) [Field F] :
    (ι → F) →ₗ[F] (Fin 2 × ι → F) where
  toFun c p := c p.2; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma hammingNorm_rep2LinearMap {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (c : ι → F) : hammingNorm (rep2LinearMap F ι c) = 2 * hammingNorm c := by
  rw [hammingNorm, hammingNorm]
  have hflt : (Finset.univ.filter fun p : Fin 2 × ι ↦ rep2LinearMap F ι c p ≠ 0) =
      (Finset.univ : Finset (Fin 2)) ×ˢ Finset.univ.filter fun i : ι ↦ c i ≠ 0 := by
    ext ⟨b, i⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]; simp [rep2LinearMap]
  rw [hflt, Finset.card_product, Finset.card_fin]

private noncomputable def twoCopyCode {F ι : Type*} [Field F] [Fintype ι] {n : ℕ}
    (hn : Fintype.card ι = n) (C : LinearCode F ι) : LinearCode F (Fin (2 * n)) :=
  reindex (C.map (rep2LinearMap F ι))
    ((finCongr (by simp [hn])).trans (Fintype.equivFin (Fin 2 × ι)).symm)

private lemma twoCopy_code_params_and_weights {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {n k d : ℕ} (hn : Fintype.card ι = n) (C : LinearCode F ι)
    (hdim : Module.finrank F C = k) (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    let C₂ := twoCopyCode hn C
    Module.finrank F C₂ = k ∧ (∀ y ∈ C₂, y ≠ 0 → 2 * d ≤ hammingNorm y) ∧
      (∀ u, (C₂ : Set (Fin (2 * n) → F)).weightDistribution (2 * u) =
        (C : Set (ι → F)).weightDistribution u) ∧
      (∀ w, ¬ (2 ∣ w) → (C₂ : Set (Fin (2 * n) → F)).weightDistribution w = 0) ∧
      nonzeroWeightCount C₂ = nonzeroWeightCount C := by
  classical
  have hinj : Function.Injective (rep2LinearMap F ι) :=
    fun _ _ h ↦ funext fun i ↦ congrFun h (0, i)
  let eCoord : Fin (2 * n) ≃ Fin 2 × ι :=
    (finCongr (by simp [hn])).trans (Fintype.equivFin (Fin 2 × ι)).symm
  let D := C.map (rep2LinearMap F ι); let C₂ := twoCopyCode hn C
  have hperm := isPermutationEquivalent_reindex D eCoord
  have hdimD : Module.finrank F D = k := by
    rw [(Submodule.equivMapOfInjective (rep2LinearMap F ι) hinj C).symm.finrank_eq, hdim]
  have hdistC₂ : ∀ y ∈ C₂, y ≠ 0 → 2 * d ≤ hammingNorm y := fun y hy hy0 ↦ by
    obtain ⟨x, hxD, hxy⟩ := mem_reindex.mp hy
    have hyeq : y = x ∘ eCoord := funext fun j ↦ (hxy j).symm
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hxD
    have hc0 : c ≠ 0 := fun h0 ↦ hy0 (by rw [hyeq, h0]; ext j; simp [rep2LinearMap])
    rw [hyeq, Equiv.hammingNorm_comp, hammingNorm_rep2LinearMap]
    exact Nat.mul_le_mul_left 2 (hdist c hc hc0)
  have hwd_even : ∀ u, (C₂ : Set (Fin (2 * n) → F)).weightDistribution (2 * u) =
      (C : Set (ι → F)).weightDistribution u := fun u ↦ by
    dsimp only [C₂, twoCopyCode]
    rw [hperm.weightDistribution_eq, Set.weightDistribution_def, Set.weightDistribution_def]
    refine (Nat.card_congr
      { toFun := fun ⟨c, hc, hcw⟩ ↦ ⟨rep2LinearMap F ι c, Submodule.mem_map_of_mem hc,
          by rw [hammingNorm_rep2LinearMap, hcw]⟩
        invFun := fun ⟨y, hy, hyw⟩ ↦ ⟨fun i ↦ y (0, i),
          by obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy; exact hc,
          by obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy
             rw [hammingNorm_rep2LinearMap] at hyw; exact (by omega : hammingNorm c = u)⟩
        left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl
        right_inv := fun ⟨y, hy, _⟩ ↦ Subtype.ext (by
          obtain ⟨c, _, rfl⟩ := Submodule.mem_map.mp hy; rfl) }).symm
  have hwd_odd : ∀ w, ¬ (2 ∣ w) → (C₂ : Set (Fin (2 * n) → F)).weightDistribution w = 0 :=
    fun w hodd ↦ by
      dsimp only [C₂, twoCopyCode]
      rw [hperm.weightDistribution_eq, Set.weightDistribution_def, Nat.card_eq_zero]
      left; exact ⟨fun ⟨y, hy, hyw⟩ ↦ by
        obtain ⟨c, _, rfl⟩ := Submodule.mem_map.mp hy
        rw [hammingNorm_rep2LinearMap] at hyw; exact hodd ⟨hammingNorm c, hyw.symm⟩⟩
  have hcnt : nonzeroWeightCount C₂ = nonzeroWeightCount C := by
    rw [nonzeroWeightCount_def, nonzeroWeightCount_def]; let f : ℕ → ℕ := (2 * ·)
    have himg : {w : ℕ | 0 < w ∧ (C₂ : Set (Fin (2 * n) → F)).weightDistribution w ≠ 0} =
        f '' {u : ℕ | 0 < u ∧ (C : Set (ι → F)).weightDistribution u ≠ 0} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, f]
      refine ⟨fun ⟨hwpos, hne⟩ ↦ ?_, fun ⟨u, ⟨hupos, hne⟩, huw⟩ ↦
        ⟨by omega, by rw [← huw, hwd_even u]; exact hne⟩⟩
      obtain ⟨u, rfl⟩ : 2 ∣ w := by_contra fun hodd ↦ hne (hwd_odd w hodd)
      exact ⟨u, ⟨by omega, by simpa [hwd_even u] using hne⟩, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ (fun a b h ↦ by dsimp [f] at h; omega)]
  exact ⟨(finrank_reindex D eCoord).trans hdimD, hdistC₂, hwd_even, hwd_odd, hcnt⟩
end Helpers

section TheoremSix

/-- **Modified affine Solomon–Stiffler codes**: given `1 ≤ k`, `H : Subgroup Fˣ` of order `e`,
pairwise disjoint subspaces `S : Fin h → Submodule F (Fin k → F)` of positive dimensions `u i`,
and Condition 2, `subgroupComplementCode H S` has length
`e * ([k]_q - ∑ [u i]_q) = (e * (q^k - 1 - ∑ (q^{u i} - 1))) / (q - 1)`, dimension `k`, distance
at least `e * (q^{k-1} - ∑ q^{u i - 1})`, `≤ 2 ^ h` weights, and is projective when `e = 1`. -/
theorem theorem_six_modified_ss {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h : ℕ} (hk : 1 ≤ k) (H : Subgroup Fˣ) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let q := Fintype.card F; let e := Nat.card H
    let n := e * (qarySimplexLength q k -
      ∑ i : Fin h, qarySimplexLength q (Module.finrank F (S i)))
    let d := e * (q ^ (k - 1) - ∑ i : Fin h, q ^ (Module.finrank F (S i) - 1))
    Fintype.card (SubgroupComplementCoord H S) = n ∧
      n = (e * (q ^ k - 1 - ∑ i : Fin h, (q ^ Module.finrank F (S i) - 1))) / (q - 1) ∧
      Module.finrank F (subgroupComplementCode H S) = k ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → d ≤ hammingNorm c) ∧
      nonzeroWeightCount (subgroupComplementCode H S) ≤ 2 ^ h ∧
      (e = 1 → (subgroupComplementCode H S).IsProjective) ∧ HasLinearCodeParams F n k d := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hp := subgroupComplementCode_params hk H hdisj hdim hcond2
  exact ⟨hp.1, (div_sub_one_eq_qarySimplexLength_sub (e := Nat.card H) hq
    ((sum_pow_sub_one_lt_of_cond2 hq hcond2).2.2 hdim).2.le).symm,
    hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

/-- Strictly increasing subspace dimensions yield Griesmer defect `0` for
`subgroupComplementCode H S`. -/
theorem theorem_six_defect_strictMono {F : Type*} [Field F] [Fintype F]
    {k h : ℕ} (hk : 1 ≤ k) (H : Subgroup Fˣ) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hstrict : StrictMono (fun i ↦ Module.finrank F (S i)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let q := Fintype.card F
    let d := Nat.card H * (q ^ (k - 1) - ∑ i : Fin h, q ^ (Module.finrank F (S i) - 1))
    griesmerDefect q (Module.finrank F (subgroupComplementCode H S)) d
      (Fintype.card (SubgroupComplementCoord H S)) = 0 := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨_, huk, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  have hp := subgroupComplementCode_params hk H hdisj hdim hcond2
  dsimp only; rw [hp.1, hp.2.1, Nat.mul_sub (Nat.card H) (qarySimplexLength (Fintype.card F) k)]
  exact griesmerDefect_ss_eq_zero_of_strictMono hq hk (card_subgroup_le_card_sub_one H) hstrict
    hdim (fun i ↦ (huk i).trans (Nat.sub_le k 1)) (himp hdim).1.le

/-- When `Nat.card H = 1` and `StrictMono (fun i ↦ Module.finrank F (S i))`,
`subgroupComplementCode H S` is a projective Griesmer optimal `q`-ary Solomon–Stiffler code. -/
theorem theorem_six_projective_solomon_stiffler {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h : ℕ} (hk : 1 ≤ k) (H : Subgroup Fˣ) (he1 : Nat.card H = 1)
    {S : Fin h → Submodule F (Fin k → F)} (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hstrict : StrictMono (fun i ↦ Module.finrank F (S i)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let q := Fintype.card F
    let n := qarySimplexLength q k - ∑ i : Fin h, qarySimplexLength q (Module.finrank F (S i))
    let d := q ^ (k - 1) - ∑ i : Fin h, q ^ (Module.finrank F (S i) - 1)
    (subgroupComplementCode H S).IsProjective ∧
      griesmerDefect q (Module.finrank F (subgroupComplementCode H S)) d
        (Fintype.card (SubgroupComplementCoord H S)) = 0 ∧ IsOptimalCodeParams F n k d := by
  have hp := subgroupComplementCode_params hk H hdisj hdim hcond2
  have hdef : griesmerDefect (Fintype.card F) k (Fintype.card F ^ (k - 1) - ∑ i : Fin h,
      Fintype.card F ^ (Module.finrank F (S i) - 1)) (qarySimplexLength (Fintype.card F) k -
        ∑ i : Fin h, qarySimplexLength (Fintype.card F) (Module.finrank F (S i))) = 0 := by
    simpa [hp.1, hp.2.1, he1] using theorem_six_defect_strictMono hk H hdisj hstrict hdim hcond2
  have hparams : HasLinearCodeParams F (qarySimplexLength (Fintype.card F) k - ∑ i : Fin h,
      qarySimplexLength (Fintype.card F) (Module.finrank F (S i))) k (Fintype.card F ^ (k - 1) -
        ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1)) := by
    simpa [he1] using hp.2.2.2.2.2
  refine ⟨hp.2.2.2.2.1 he1, by rw [hp.1, hp.2.1, he1, one_mul]; exact hdef,
    isOptimalCodeParams_of_griesmerDefect_eq_zero hk hparams hdef⟩

/-- Constant-dimension Griesmer defect bound for `subgroupComplementCode H S`: when all `h`
subspaces have dimension `u₀` with `1 ≤ h ≤ q`, the Griesmer defect is at most `h - 1`. -/
theorem theorem_six_defect_const {F : Type*} [Field F] [Fintype F]
    {k h u₀ : ℕ} (hk : 1 ≤ k) (H : Subgroup Fˣ) (hhpos : 1 ≤ h) (hhq : h ≤ Fintype.card F)
    (hu₀ : 1 ≤ u₀) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hconst : ∀ i : Fin h, Module.finrank F (S i) = u₀)
    (hcond2 : h * (Fintype.card F ^ u₀ - 1) < Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let q := Fintype.card F; let d := Nat.card H * (q ^ (k - 1) - h * q ^ (u₀ - 1))
    griesmerDefect q (Module.finrank F (subgroupComplementCode H S)) d
      (Fintype.card (SubgroupComplementCoord H S)) ≤ h - 1 := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i) := fun i ↦ by rw [hconst i]; exact hu₀
  have hcond2' : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1) := by simpa [hconst] using hcond2
  obtain ⟨_, huk, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2'
  have hu₀k : u₀ ≤ k := by
    have := (huk ⟨0, hhpos⟩).trans (Nat.sub_le k 1); rwa [hconst ⟨0, hhpos⟩] at this
  have hp := subgroupComplementCode_params hk H hdisj hdim hcond2'; dsimp only; rw [hp.1, hp.2.1]
  simpa [hconst, Nat.mul_sub] using griesmerDefect_ss_le_of_const (e := Nat.card H) hq hk
    (card_subgroup_le_card_sub_one H) hhpos hhq hu₀ hu₀k
    (by simpa [hconst] using (himp hdim).1.le)

/-- Counterexample to the unguarded block defect bound in `main.tex:381` (via `main.tex:181`):
at `q = 2, H = ⊤, k = 5, u = (1, 1, 1, 1, 3)` (blocks `v = (1, 3)`, `s = (4, 1)`),
`subgroupComplementCode H S` is a `[20, 5, 8]_2` code with defect `4 > 3 = ∑ (s r - 1)`. -/
theorem theorem_six_defect_blocks_counterexample :
    ∃ (S : Fin 5 → Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (∀ i : Fin 5, Module.finrank (ZMod 2) (S i) = (![1, 1, 1, 1, 3] : Fin 5 → ℕ) i) ∧
        (∑ i : Fin 5, (2 ^ (![1, 1, 1, 1, 3] : Fin 5 → ℕ) i - 1) < 2 ^ 5 - 2 ^ 4) ∧
        Nat.card (⊤ : Subgroup (ZMod 2)ˣ) = 1 ∧
        Fintype.card (SubgroupComplementCoord (⊤ : Subgroup (ZMod 2)ˣ) S) = 20 ∧
        Module.finrank (ZMod 2) (subgroupComplementCode (⊤ : Subgroup (ZMod 2)ˣ) S) = 5 ∧
        (∀ c ∈ subgroupComplementCode (⊤ : Subgroup (ZMod 2)ˣ) S, c ≠ 0 → 8 ≤ hammingNorm c) ∧
        HasLinearCodeParams (ZMod 2) 20 5 8 ∧ griesmerDefect 2 5 8 20 = 4 ∧
        (4 - 1) + (1 - 1) < griesmerDefect 2 5 8 20 := by
  classical
  let ws : Fin 4 → Fin 5 → ZMod 2 :=
    ![![1, 0, 0, 0, 0], ![1, 0, 1, 1, 0], ![1, 0, 1, 0, 1], ![1, 0, 0, 1, 1]]
  let bW4 : Fin 3 → Fin 5 → ZMod 2 := fun j ↦ Pi.single ⟨j.1 + 2, by omega⟩ (1 : ZMod 2)
  let W4 := Submodule.span (ZMod 2) (Set.range bW4)
  let S : Fin 5 → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
    Fin.snoc (fun k : Fin 4 ↦ Submodule.span (ZMod 2) {ws k}) W4
  have hw0 : ∀ k : Fin 4, ws k 0 = 1 := fun k ↦ by fin_cases k <;> rfl
  have hW4_zero : ∀ x ∈ W4, x 0 = 0 := fun x hx ↦ Submodule.span_induction
    (fun _ ⟨j, hj⟩ ↦ by
      have hne : (0 : Fin 5) ≠ ⟨j.1 + 2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      rw [← hj]; dsimp only [bW4]; exact Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2) hne 1)
    rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun c _ _ ha ↦ by simp [ha]) hx
  have hdisj_W4 : ∀ k : Fin 4, Disjoint (Submodule.span (ZMod 2) {ws k}) W4 := fun k ↦ by
    rw [Submodule.disjoint_def]; rintro x hxw hxW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxw
    have hc : c = 0 := by simpa [hw0 k] using hW4_zero _ hxW
    subst hc; simp
  have hdisj_lines : ∀ {a b : Fin 4}, a ≠ b →
      Disjoint (Submodule.span (ZMod 2) {ws a}) (Submodule.span (ZMod 2) {ws b}) := by
    intro a b hab; rw [Submodule.disjoint_def]; rintro x hxa hxb
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hxa
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hxb
    have h0 : c₂ = c₁ := by simpa [hw0 a, hw0 b] using congrFun hc₂ 0
    subst h0; rcases eq_or_ne c₂ 0 with rfl | hc0
    · simp
    · exfalso
      have hc1 : c₂ = 1 := by
        generalize c₂ = z at hc0; fin_cases z <;> [exact absurd rfl hc0; rfl]
      subst hc1; have hws : ws a = ws b := by simpa using hc₂.symm
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab | exact absurd (congrFun hws 2) (by decide)
        | exact absurd (congrFun hws 3) (by decide)
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := fun i j hij ↦ by
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast b => simp only [S, Fin.snoc_last, Fin.snoc_castSucc]; exact (hdisj_W4 b).symm
    | cast a => induction j using Fin.lastCases with
      | last => simp only [S, Fin.snoc_last, Fin.snoc_castSucc]; exact hdisj_W4 a
      | cast b =>
        simp only [S, Fin.snoc_castSucc]; exact hdisj_lines fun h ↦ hij (congrArg Fin.castSucc h)
  have hW4_dim : Module.finrank (ZMod 2) W4 = 3 := by
    have hli : LinearIndependent (ZMod 2) bW4 := by
      rw [Fintype.linearIndependent_iff]; intro g hg j
      have hj := congrFun hg ⟨j.1 + 2, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, bW4] at hj
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by
        simp [Fin.ext_iff, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)]) (by simp)] at hj
      simpa using hj
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdim : ∀ i : Fin 5, Module.finrank (ZMod 2) (S i) = (![1, 1, 1, 1, 3] : Fin 5 → ℕ) i :=
    fun i ↦ by induction i using Fin.lastCases with
    | last => rw [show S (Fin.last 4) = W4 from Fin.snoc_last _ _]; exact hW4_dim
    | cast k =>
      rw [show S k.castSucc = Submodule.span (ZMod 2) {ws k} from Fin.snoc_castSucc _ _ _]
      exact (finrank_span_singleton fun h ↦ one_ne_zero ((hw0 k).symm.trans (congrFun h 0))).trans
        (by fin_cases k <;> rfl)
  have he1 : Nat.card (⊤ : Subgroup (ZMod 2)ˣ) = 1 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
  have hp := subgroupComplementCode_params (by decide : 1 ≤ 5) (⊤ : Subgroup (ZMod 2)ˣ) hdisj
    (fun i ↦ by rw [hdim i]; fin_cases i <;> decide)
    (by simp [ZMod.card, Fin.sum_univ_five, hdim])
  have hsum_len : ∑ i : Fin 5, qarySimplexLength 2 (Module.finrank (ZMod 2) (S i)) = 11 := by
    simp [Fin.sum_univ_five, hdim, qarySimplexLength_three]
  have hsum_pow : ∑ i : Fin 5, 2 ^ (Module.finrank (ZMod 2) (S i) - 1) = 8 := by
    simp [Fin.sum_univ_five, hdim]
  dsimp only at hp; rw [ZMod.card, he1, one_mul, qarySimplexLength_five, hsum_len, hsum_pow] at hp
  have hparams : HasLinearCodeParams (ZMod 2) 20 5 8 := by
    simpa [show 1 + 2 + 2 ^ 2 + 2 ^ 3 + 2 ^ 4 - 11 = 20 by decide,
      show 2 ^ (5 - 1) - 8 = 8 by decide] using hp.2.2.2.2.2
  exact ⟨S, hdisj, hdim, by decide, he1, by omega, hp.2.1,
    fun c hc hc0 ↦ by have := hp.2.2.1 c hc hc0; omega, hparams,
    by rw [griesmerDefect_def, griesmerBound_five]; decide,
    by rw [griesmerDefect_def, griesmerBound_five]; decide⟩

/-- Repaired block-multiplicity Griesmer defect bound for `subgroupComplementCode H S` under
the missing multiplicity cap `s r ≤ q`. -/
theorem theorem_six_defect_blocks_repaired {F : Type*} [Field F] [Fintype F]
    {k t h : ℕ} (hk : 1 ≤ k) (H : Subgroup Fˣ)
    {S : Fin h → Submodule F (Fin k → F)} (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    {v s : Fin t → ℕ} (hv1 : ∀ r : Fin t, 1 ≤ v r)
    (hs1 : ∀ r : Fin t, 1 ≤ s r) (hsq : ∀ r : Fin t, s r ≤ Fintype.card F)
    (hgap : ∀ r : Fin t, ∀ hr : r.1 + 1 < t, v r + 2 ≤ v ⟨r.1 + 1, hr⟩)
    (hsum_pow : ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1) =
      ∑ r : Fin t, s r * Fintype.card F ^ (v r - 1))
    (hsum_len : ∑ i : Fin h, qarySimplexLength (Fintype.card F) (Module.finrank F (S i)) =
      ∑ r : Fin t, s r * qarySimplexLength (Fintype.card F) (v r))
    (hfilter_pow : ∀ j : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ Module.finrank F (S i) ≤ j),
          Fintype.card F ^ (Module.finrank F (S i) - 1) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j),
          s r * Fintype.card F ^ (v r - 1))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let q := Fintype.card F
    let d := Nat.card H * (q ^ (k - 1) - ∑ r : Fin t, s r * q ^ (v r - 1))
    griesmerDefect q (Module.finrank F (subgroupComplementCode H S)) d
      (Fintype.card (SubgroupComplementCoord H S)) ≤ ∑ r : Fin t, (s r - 1) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨_, huk, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  have hp := subgroupComplementCode_params hk H hdisj hdim hcond2; dsimp only
  rw [hp.1, hp.2.1, hsum_len, Nat.mul_sub (Nat.card H) (qarySimplexLength (Fintype.card F) k)]
  exact griesmerDefect_ss_le_of_blocks hq hk (card_subgroup_le_card_sub_one H) hv1 hs1 hsq hgap
    hsum_pow hsum_len hfilter_pow hdim (fun i ↦ (huk i).trans (Nat.sub_le k 1)) (himp hdim).1.le

end TheoremSix

section ExamplesNineAndTen

/-- Primality instance for `5`, enabling `Field (ZMod 5)`. -/
local instance instFactPrimeFiveExamples910 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Primality instance for `7`, enabling `Field (ZMod 7)`. -/
local instance instFactPrimeSevenExamples910 : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- **Example 9 (`q = 5`)**: `(4, 1, 1, 1, 1)` with `e = 1` constructs a projective Griesmer
`[152, 4, 121]_5` code, puncturing gives `[130, 4, 99]_5`, and the optimal distance for
`[130, 4]_5` is `103` (witnessed by puncturing 2 coordinates of `[132, 4, 105]_5`). -/
theorem example_nine_q_five :
    (∃ S : Fin 4 → Submodule (ZMod 5) (Fin 4 → ZMod 5),
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup (ZMod 5)ˣ) S) = 152 ∧
        Module.finrank (ZMod 5) (subgroupComplementCode (⊥ : Subgroup (ZMod 5)ˣ) S) = 4 ∧
        (∀ c ∈ subgroupComplementCode (⊥ : Subgroup (ZMod 5)ˣ) S, c ≠ 0 → 121 ≤ hammingNorm c) ∧
        (subgroupComplementCode (⊥ : Subgroup (ZMod 5)ˣ) S).IsProjective ∧
        griesmerDefect 5 4 121 152 = 0 ∧ IsOptimalCodeParams (ZMod 5) 152 4 121) ∧
      HasLinearCodeParams (ZMod 5) 130 4 99 ∧ IsOptimalCodeParams (ZMod 5) 130 4 103 := by
  have hs4 : qarySimplexLength 5 4 = 156 := by rw [qarySimplexLength_four]; decide
  have hdef152 : griesmerDefect 5 4 121 152 = 0 := by
    rw [griesmerDefect_def, griesmerBound_four]; decide
  obtain ⟨S, _, _, hcard, hdim, hdist, hproj, _, hopt, h152⟩ :=
    lines_griesmer_package (F := ZMod 5) 5 4 4 1 152 121 (ZMod.card 5) (by decide) ⊥
      card_subgroup_bot (by rw [hs4]; decide) (by decide) (by rw [hs4]) (by decide) hdef152
  obtain ⟨S4, hdisj4, hdim4, _, _⟩ := exists_pairwise_disjoint_planes_and_two_lines_fin_four
    (F := ZMod 5) (r := 4) (by rw [ZMod.card]; decide)
  let Splanes : Fin 4 → Submodule (ZMod 5) (Fin 4 → ZMod 5) := fun i ↦ S4 ⟨i.1, by omega⟩
  have hdisj_p : Pairwise (fun i j ↦ Disjoint (Splanes i) (Splanes j)) :=
    fun i j hij ↦ hdisj4 (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
  have hdim_p : ∀ i : Fin 4, Module.finrank (ZMod 5) (Splanes i) = 2 := fun i ↦ hdim4 i
  have hp132 := (subgroupComplementCode_params (by decide : 1 ≤ 4) (⊥ : Subgroup (ZMod 5)ˣ)
    hdisj_p (fun i ↦ by rw [hdim_p i]; decide) (by simp [hdim_p, ZMod.card])).2.2.2.2.2
  have h132' : HasLinearCodeParams (ZMod 5) 132 4 105 := by
    have hn : Nat.card (⊥ : Subgroup (ZMod 5)ˣ) * (qarySimplexLength (Fintype.card (ZMod 5)) 4 -
        ∑ i : Fin 4, qarySimplexLength (Fintype.card (ZMod 5))
          (Module.finrank (ZMod 5) (Splanes i))) = 132 := by
      rw [card_subgroup_bot, ZMod.card, hs4]; simp [hdim_p, qarySimplexLength_two]
    have hd : Nat.card (⊥ : Subgroup (ZMod 5)ˣ) * (Fintype.card (ZMod 5) ^ (4 - 1) -
        ∑ i : Fin 4, Fintype.card (ZMod 5) ^
          (Module.finrank (ZMod 5) (Splanes i) - 1)) = 105 := by
      rw [card_subgroup_bot, ZMod.card]; simp [hdim_p]
    rwa [← hn, ← hd]
  exact ⟨⟨S, hcard, hdim, hdist, hproj rfl, hdef152, hopt⟩,
    by simpa using hasLinearCodeParams_puncture_of_lt (r := 22) (by decide) (by decide) h152,
    isOptimalCodeParams_of_lt_griesmerBound (by decide)
      (by simpa using hasLinearCodeParams_puncture_of_lt (r := 2) (by decide) (by decide) h132')
      (by rw [ZMod.card, griesmerBound_four]; decide)⟩

private lemma almostOptimal_100_3_84_of_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 7) :
    (∃ S : Fin 3 → Submodule F (Fin 3 → F),
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 54 ∧
        Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 3 ∧
        (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → 46 ≤ hammingNorm c) ∧
        (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective ∧
        griesmerDefect 7 3 46 54 = 0 ∧ IsOptimalCodeParams F 54 3 46) ∧
      (∃ (H₂ : Subgroup Fˣ) (S : Fin 3 → Submodule F (Fin 3 → F)), Nat.card H₂ = 2 ∧
        Fintype.card (SubgroupComplementCoord H₂ S) = 108 ∧
        Module.finrank F (subgroupComplementCode H₂ S) = 3 ∧
        (∀ c ∈ subgroupComplementCode H₂ S, c ≠ 0 → 92 ≤ hammingNorm c) ∧
        griesmerDefect 7 3 92 108 = 0 ∧ IsOptimalCodeParams F 108 3 92) ∧
      HasLinearCodeParams F 100 3 84 ∧ IsAlmostOptimalCodeParams F 100 3 84 := by
  have hs3 : qarySimplexLength 7 3 = 57 := by rw [qarySimplexLength_three]; decide
  have hdef54 : griesmerDefect 7 3 46 54 = 0 := by
    rw [griesmerDefect_def, griesmerBound_three]; decide
  have hdef108 : griesmerDefect 7 3 92 108 = 0 := by
    rw [griesmerDefect_def, griesmerBound_three]; decide
  obtain ⟨S, _, _, hcard1, hdim1, hdist1, hproj1, _, hopt54, _⟩ :=
    lines_griesmer_package (F := F) 7 3 3 1 54 46 hq (by decide) ⊥ card_subgroup_bot
      (by rw [hs3]; decide) (by decide) (by rw [hs3]) (by decide) hdef54
  obtain ⟨H₂, hH₂⟩ := exists_subgroup_units_card_eq (F := F) (e := 2) (by rw [hq]; decide)
  obtain ⟨S₂, _, _, hcard2, hdim2, hdist2, _, _, hopt108, h108⟩ :=
    lines_griesmer_package (F := F) 7 3 3 2 108 92 hq (by decide) H₂ hH₂
      (by rw [hs3]; decide) (by decide) (by rw [hs3]) (by decide) hdef108
  have h100_84 : HasLinearCodeParams F 100 3 84 := by
    simpa using hasLinearCodeParams_puncture_of_lt (r := 8) (by decide) (by decide) h108
  have h100_85 : HasLinearCodeParams F 100 3 85 := by
    rw [← show 2 * qarySimplexLength (Fintype.card F) 3 -
        (qarySimplexLength (Fintype.card F) 2 + 6) = 100 by rw [hq, hs3, qarySimplexLength_two],
      ← show 2 * Fintype.card F ^ 2 - (Fintype.card F + 6) = 85 by rw [hq]; norm_num]
    exact comparison_plane_plus_lines_fin_three (by rw [hq]; decide) (by rw [hq]; decide)
  exact ⟨⟨S, hcard1, hdim1, hdist1, hproj1 rfl, hdef54, hopt54⟩,
    ⟨H₂, S₂, hH₂, hcard2, hdim2, hdist2, hdef108, hopt108⟩, h100_84, ⟨h100_84, h100_85,
      not_hasLinearCodeParams_of_lt_griesmerBound (by decide)
        (by rw [hq, griesmerBound_three]; decide)⟩⟩

/-- **Example 9 (`q = 7`)**: `(3, 1, 1, 1)` gives projective Griesmer `[54, 3, 46]_7` (`e = 1`),
Griesmer `[108, 3, 92]_7` (`e = 2`), and punctured almost-optimal `[100, 3, 84]_7`. -/
theorem example_nine_q_seven :
    (∃ S : Fin 3 → Submodule (ZMod 7) (Fin 3 → ZMod 7),
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup (ZMod 7)ˣ) S) = 54 ∧
        Module.finrank (ZMod 7) (subgroupComplementCode (⊥ : Subgroup (ZMod 7)ˣ) S) = 3 ∧
        (∀ c ∈ subgroupComplementCode (⊥ : Subgroup (ZMod 7)ˣ) S, c ≠ 0 → 46 ≤ hammingNorm c) ∧
        (subgroupComplementCode (⊥ : Subgroup (ZMod 7)ˣ) S).IsProjective ∧
        griesmerDefect 7 3 46 54 = 0 ∧ IsOptimalCodeParams (ZMod 7) 54 3 46) ∧
      (∃ (H₂ : Subgroup (ZMod 7)ˣ) (S : Fin 3 → Submodule (ZMod 7) (Fin 3 → ZMod 7)),
        Nat.card H₂ = 2 ∧ Fintype.card (SubgroupComplementCoord H₂ S) = 108 ∧
        Module.finrank (ZMod 7) (subgroupComplementCode H₂ S) = 3 ∧
        (∀ c ∈ subgroupComplementCode H₂ S, c ≠ 0 → 92 ≤ hammingNorm c) ∧
        griesmerDefect 7 3 92 108 = 0 ∧ IsOptimalCodeParams (ZMod 7) 108 3 92) ∧
      HasLinearCodeParams (ZMod 7) 100 3 84 ∧ IsAlmostOptimalCodeParams (ZMod 7) 100 3 84 :=
  almostOptimal_100_3_84_of_card (ZMod.card 7)

/-- **Example 9 (`q = 8`, repaired)**: for any field `F` of cardinality `8`, `(3, 1, 1, 1)` with
`e = 1` gives projective Griesmer `[70, 3, 61]_8`; no subgroup of `Fˣ` has order `2` (`¬ 2 ∣ 7`),
while the `2`-copy multiset realizes Griesmer `[140, 3, 122]_8`, and puncturing gives
almost-optimal `[130, 3, 112]_8`. -/
theorem example_nine_q_eight {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 8) :
    (∃ S : Fin 3 → Submodule F (Fin 3 → F),
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 70 ∧
        Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 3 ∧
        (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → 61 ≤ hammingNorm c) ∧
        (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective ∧
        griesmerDefect 8 3 61 70 = 0 ∧ IsOptimalCodeParams F 70 3 61) ∧
      (¬ (2 ∣ 8 - 1) ∧ ∀ H : Subgroup Fˣ, Nat.card H ≠ 2) ∧
      (HasLinearCodeParams F 140 3 122 ∧ griesmerDefect 8 3 122 140 = 0 ∧
        IsOptimalCodeParams F 140 3 122) ∧
      HasLinearCodeParams F 130 3 112 ∧ IsAlmostOptimalCodeParams F 130 3 112 := by
  classical
  have hs3 : qarySimplexLength 8 3 = 73 := by rw [qarySimplexLength_three]; decide
  have hdef70 : griesmerDefect 8 3 61 70 = 0 := by
    rw [griesmerDefect_def, griesmerBound_three]; decide
  obtain ⟨S, hdisj, hdimS, hcard1, hdim1, hdist1, hproj1, _, hopt70, _⟩ :=
    lines_griesmer_package (F := F) 8 3 3 1 70 61 hq (by decide) ⊥ card_subgroup_bot
      (by rw [hs3]; decide) (by decide) (by rw [hs3]) (by decide) hdef70
  have hno_sub : ¬ (2 ∣ 8 - 1) ∧ ∀ H : Subgroup Fˣ, Nat.card H ≠ 2 := ⟨by decide, fun H hH ↦ by
    have hdvd := Subgroup.card_subgroup_dvd_card H
    have hu : Nat.card Fˣ = Fintype.card F - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
    rw [hu, hH, hq] at hdvd; exact absurd hdvd (by decide)⟩
  have h140 : HasLinearCodeParams F 140 3 122 := by
    simpa [hdimS, hq, hs3] using hasLinearCodeParams_projective_sub_disjoint (F := F) (k := 3)
      (by decide) 2 hdisj (fun _ ↦ 2) (fun _ ↦ le_rfl) (fun i ↦ by rw [hdimS i])
      (by simp [hdimS, hq])
  have hdef140 : griesmerDefect 8 3 122 140 = 0 := by
    rw [griesmerDefect_def, griesmerBound_three]; decide
  have hopt140 := isOptimalCodeParams_of_griesmerDefect_eq_zero (by decide) h140
    (by rw [hq]; exact hdef140)
  have h130_112 : HasLinearCodeParams F 130 3 112 := by
    simpa using hasLinearCodeParams_puncture_of_lt (r := 10) (by decide) (by decide) h140
  have h130_113 : HasLinearCodeParams F 130 3 113 := by
    rw [← show 2 * qarySimplexLength (Fintype.card F) 3 -
        (qarySimplexLength (Fintype.card F) 2 + 7) = 130 by rw [hq, hs3, qarySimplexLength_two],
      ← show 2 * Fintype.card F ^ 2 - (Fintype.card F + 7) = 113 by rw [hq]; norm_num]
    exact comparison_plane_plus_lines_fin_three (by rw [hq]; decide) (by rw [hq]; decide)
  exact ⟨⟨S, hcard1, hdim1, hdist1, hproj1 rfl, hdef70, hopt70⟩,
    hno_sub, ⟨h140, hdef140, hopt140⟩, h130_112, ⟨h130_112, h130_113,
      not_hasLinearCodeParams_of_lt_griesmerBound (by decide)
        (by rw [hq, griesmerBound_three]; decide)⟩⟩

/-- Concrete `GaloisField 2 3` witness for `example_nine_q_eight`. -/
theorem example_nine_q_eight_galoisField :
    ∃ (_hfin : Fintype (GaloisField 2 3)) (_hdec : DecidableEq (GaloisField 2 3)),
      Fintype.card (GaloisField 2 3) = 8 ∧
      (∀ H : Subgroup (GaloisField 2 3)ˣ, Nat.card H ≠ 2) ∧
      HasLinearCodeParams (GaloisField 2 3) 70 3 61 ∧
      HasLinearCodeParams (GaloisField 2 3) 140 3 122 ∧
      IsAlmostOptimalCodeParams (GaloisField 2 3) 130 3 112 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by decide)]; decide
  have h := example_nine_q_eight hcard; exact ⟨inferInstance, inferInstance, hcard, h.2.1.2,
    h.1.choose_spec.2.2.2.2.2.hasLinearCodeParams, h.2.2.1.1, h.2.2.2.2⟩

/-- **Example 10**: over `ZMod 5`, `(4, 1, 1, 1, 1)` (`e = 1`) yields projective Griesmer
`[152, 4, 121]_5`; for `(3, 2)`, `e = 1` gives `[25, 3, 20]_5` (`25 ≠ 50`), whereas `e = 2` gives
Griesmer optimal `[50, 3, 40]_5`. -/
theorem example_ten :
    (HasLinearCodeParams (ZMod 5) 152 4 121 ∧ griesmerDefect 5 4 121 152 = 0 ∧
      IsOptimalCodeParams (ZMod 5) 152 4 121) ∧
    (∃ S : Fin 1 → Submodule (ZMod 5) (Fin 3 → ZMod 5), Module.finrank (ZMod 5) (S 0) = 2 ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup (ZMod 5)ˣ) S) = 25 ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup (ZMod 5)ˣ) S) ≠ 50 ∧
      (subgroupComplementCode (⊥ : Subgroup (ZMod 5)ˣ) S).IsProjective ∧
      griesmerDefect 5 3 20 25 = 0 ∧ IsOptimalCodeParams (ZMod 5) 25 3 20) ∧
    (∃ (H₂ : Subgroup (ZMod 5)ˣ) (S : Fin 1 → Submodule (ZMod 5) (Fin 3 → ZMod 5)),
      Nat.card H₂ = 2 ∧ Module.finrank (ZMod 5) (S 0) = 2 ∧
      Fintype.card (SubgroupComplementCoord H₂ S) = 50 ∧ griesmerDefect 5 3 40 50 = 0 ∧
      IsOptimalCodeParams (ZMod 5) 50 3 40) := by
  have hs3 : qarySimplexLength 5 3 = 31 := by rw [qarySimplexLength_three]; decide
  have hs2 : qarySimplexLength 5 2 = 6 := by rw [qarySimplexLength_two]
  obtain ⟨S, hiSup, hdim⟩ := exists_iSupIndep_subspaces (F := ZMod 5) (k := 3) (h := 1)
    (u := fun _ ↦ 2) (by decide)
  have hcond2 : ∑ i : Fin 1, (Fintype.card (ZMod 5) ^ Module.finrank (ZMod 5) (S i) - 1) <
      Fintype.card (ZMod 5) ^ 3 - Fintype.card (ZMod 5) ^ (3 - 1) := by simp [hdim, ZMod.card]
  have hpack : ∀ (H : Subgroup (ZMod 5)ˣ) {e n d : ℕ}, Nat.card H = e → e * 25 = n →
      e * 20 = d → griesmerDefect 5 3 d n = 0 →
      Fintype.card (SubgroupComplementCoord H S) = n ∧
        (e = 1 → (subgroupComplementCode H S).IsProjective) ∧
        griesmerDefect 5 3 d n = 0 ∧ IsOptimalCodeParams (ZMod 5) n 3 d := by
    intro H e n d hH hn hd hdef
    have hp := subgroupComplementCode_params (by decide : 1 ≤ 3) H hiSup.pairwiseDisjoint
      (fun i ↦ by rw [hdim i]; decide) hcond2; dsimp only at hp
    have hcard : Fintype.card (SubgroupComplementCoord H S) = n := by
      have h := hp.1; rw [hH, ZMod.card, hs3] at h; simp [hdim, hs2] at h; omega
    have hpar : HasLinearCodeParams (ZMod 5) n 3 d := by
      have h := hp.2.2.2.2.2; rw [hH, ZMod.card, hs3] at h
      rw [← show e * (31 - ∑ i : Fin 1, qarySimplexLength 5 (Module.finrank (ZMod 5) (S i))) = n
          by simp [hdim, hs2]; omega,
        ← show e * (5 ^ (3 - 1) - ∑ i : Fin 1, 5 ^ (Module.finrank (ZMod 5) (S i) - 1)) = d
          by simp [hdim]; omega]
      exact h
    exact ⟨hcard, fun he ↦ hp.2.2.2.2.1 (by omega), hdef,
      isOptimalCodeParams_of_griesmerDefect_eq_zero (by decide) hpar
        (by rw [ZMod.card]; exact hdef)⟩
  have hdef25 : griesmerDefect 5 3 20 25 = 0 := by
    rw [griesmerDefect_def, griesmerBound_three]; decide
  have hdef50 : griesmerDefect 5 3 40 50 = 0 := by
    rw [griesmerDefect_def, griesmerBound_three]; decide
  obtain ⟨hc1, hp1, _, ho1⟩ := hpack ⊥ card_subgroup_bot rfl rfl hdef25
  obtain ⟨H₂, hH₂⟩ := exists_subgroup_units_card_eq (F := ZMod 5) (e := 2)
    (by rw [ZMod.card]; decide)
  obtain ⟨hc2, _, _, ho2⟩ := hpack H₂ hH₂ rfl rfl hdef50
  exact ⟨⟨example_nine_q_five.1.choose_spec.2.2.2.2.2.hasLinearCodeParams,
      example_nine_q_five.1.choose_spec.2.2.2.2.1, example_nine_q_five.1.choose_spec.2.2.2.2.2⟩,
    ⟨S, hdim 0, hc1, by omega, hp1 rfl, hdef25, ho1⟩, ⟨H₂, S, hH₂, hdim 0, hc2, hdef50, ho2⟩⟩
end ExamplesNineAndTen

section TwoMM

/-- **Modified `(2m, m)` affine Solomon–Stiffler family**: for `1 ≤ m` and `H : Subgroup Fˣ`
of order `e`, constructs a Griesmer optimal two-weight
`[e * (q^(2m) - q^m) / (q - 1), 2m, e * (q^(2m-1) - q^(m-1))]_q` code with exact weight
distribution `A_{e(q^(2m-1) - q^(m-1))} = q^(2m) - q^m` and `A_{eq^(2m-1)} = q^m - 1`. -/
theorem modifiedSS_two_m_m {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (H : Subgroup Fˣ) :
    let q := Fintype.card F; let e := Nat.card H
    let n := (e * (q ^ (2 * m) - q ^ m)) / (q - 1); let d := e * (q ^ (2 * m - 1) - q ^ (m - 1))
    let w₂ := e * q ^ (2 * m - 1)
    ∃ S : Fin 1 → Submodule F (Fin (2 * m) → F), Module.finrank F (S 0) = m ∧
      Fintype.card (SubgroupComplementCoord H S) = n ∧
      n = e * (qarySimplexLength q (2 * m) - qarySimplexLength q m) ∧
      Module.finrank F (subgroupComplementCode H S) = 2 * m ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → d ≤ hammingNorm c) ∧
      griesmerDefect q (2 * m) d n = 0 ∧ IsOptimalCodeParams F n (2 * m) d ∧
      nonzeroWeightCount (subgroupComplementCode H S) = 2 ∧
      (subgroupComplementCode H S : Set (SubgroupComplementCoord H S → F)).weightDistribution d =
        q ^ (2 * m) - q ^ m ∧
      (subgroupComplementCode H S : Set (SubgroupComplementCoord H S → F)).weightDistribution w₂ =
        q ^ m - 1 ∧
      (∀ w, 0 < w → w ≠ d → w ≠ w₂ → (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution w = 0) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; have hepos : 1 ≤ Nat.card H := Nat.card_pos
  obtain ⟨S, hiSup, hdim⟩ := exists_iSupIndep_subspaces (F := F) (k := 2 * m) (h := 1)
    (u := fun _ ↦ m) (by simp; omega)
  have hm_lt : Fintype.card F ^ m - 1 <
      Fintype.card F ^ (2 * m) - Fintype.card F ^ (2 * m - 1) := by
    have h1m := Nat.one_le_pow m (Fintype.card F) (by omega)
    have hle1 := Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) (by omega : m ≤ 2 * m - 1)
    have hsub : Fintype.card F ^ (2 * m) - Fintype.card F ^ (2 * m - 1) =
        (Fintype.card F - 1) * Fintype.card F ^ (2 * m - 1) := by
      rw [show Fintype.card F ^ (2 * m) = Fintype.card F * Fintype.card F ^ (2 * m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)], Nat.sub_one_mul]
    have := Nat.le_mul_of_pos_left (Fintype.card F ^ (2 * m - 1))
      (show 1 ≤ Fintype.card F - 1 by omega); omega
  have hcond2 : ∑ i : Fin 1, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ (2 * m) - Fintype.card F ^ (2 * m - 1) := by simpa [hdim] using hm_lt
  have hpow_eq : Fintype.card F ^ (2 * m) - 1 - (Fintype.card F ^ m - 1) =
      Fintype.card F ^ (2 * m) - Fintype.card F ^ m := by
    have := Nat.one_le_pow m (Fintype.card F) (by omega)
    have := Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) (by omega : m ≤ 2 * m); omega
  have hlt_simp : qarySimplexLength (Fintype.card F) m <
      qarySimplexLength (Fintype.card F) (2 * m) :=
    by simpa [hdim] using ((sum_pow_sub_one_lt_of_cond2 hq hcond2).2.2
      (fun i ↦ by rw [hdim i]; exact hm)).2
  have hn_eq : (Nat.card H * (Fintype.card F ^ (2 * m) - Fintype.card F ^ m)) /
        (Fintype.card F - 1) = Nat.card H * (qarySimplexLength (Fintype.card F) (2 * m) -
        qarySimplexLength (Fintype.card F) m) := by
    rw [← hpow_eq]; exact div_sub_one_eq_qarySimplexLength_sub (e := Nat.card H) hq
      (u := fun _ : Fin 1 ↦ m) (by simpa using hlt_simp.le)
  have hp := subgroupComplementCode_params (by omega : 1 ≤ 2 * m) H hiSup.pairwiseDisjoint
    (fun i ↦ by rw [hdim i]; exact hm) hcond2; dsimp only at hp
  have hcard : Fintype.card (SubgroupComplementCoord H S) =
      (Nat.card H * (Fintype.card F ^ (2 * m) - Fintype.card F ^ m)) / (Fintype.card F - 1) := by
    rw [hp.1, Fin.sum_univ_one, hdim 0]; exact hn_eq.symm
  have hdist : ∀ c ∈ subgroupComplementCode H S, c ≠ 0 →
      Nat.card H * (Fintype.card F ^ (2 * m - 1) - Fintype.card F ^ (m - 1)) ≤ hammingNorm c := by
    simpa [hdim] using hp.2.2.1
  have hparams : HasLinearCodeParams F ((Nat.card H * (Fintype.card F ^ (2 * m) -
      Fintype.card F ^ m)) / (Fintype.card F - 1)) (2 * m)
      (Nat.card H * (Fintype.card F ^ (2 * m - 1) - Fintype.card F ^ (m - 1))) := by
    have h0 := hp.2.2.2.2.2; rw [Fin.sum_univ_one, Fin.sum_univ_one, hdim 0] at h0
    rwa [← hn_eq] at h0
  have hpow_lt1 := Nat.pow_lt_pow_right hq (by omega : m - 1 < 2 * m - 1)
  have hdef : griesmerDefect (Fintype.card F) (2 * m)
      (Nat.card H * (Fintype.card F ^ (2 * m - 1) - Fintype.card F ^ (m - 1)))
      ((Nat.card H * (Fintype.card F ^ (2 * m) - Fintype.card F ^ m)) /
        (Fintype.card F - 1)) = 0 := by
    rw [hn_eq, Nat.mul_sub (Nat.card H) (qarySimplexLength (Fintype.card F) (2 * m))]
    let u : Fin 1 → ℕ := fun i ↦ Module.finrank F (S i)
    have h0 := griesmerDefect_ss_eq_zero_of_strictMono (e := Nat.card H) hq (by omega : 1 ≤ 2 * m)
      (card_subgroup_le_card_sub_one H) (u := u) (fun a b hab ↦ absurd hab (by omega : ¬ a < b))
      (fun i ↦ by dsimp [u]; rw [hdim i]; exact hm) (fun i ↦ by dsimp [u]; rw [hdim i]; omega)
      (by rw [Fin.sum_univ_one]; dsimp [u]; rw [hdim 0]; exact hpow_lt1.le)
    rw [Fin.sum_univ_one, Fin.sum_univ_one] at h0; simpa [u, hdim 0] using h0
  have hopt := isOptimalCodeParams_of_griesmerDefect_eq_zero (by omega : 1 ≤ 2 * m) hparams hdef
  obtain ⟨hA0, hAc, hother_w, _, _⟩ := weightDistribution_subgroupComplementCode_const_eq
    (by omega : 1 ≤ 2 * m) hm H hiSup hdim (by simpa using hm_lt)
  have hw1_pos := Nat.mul_pos hepos (Nat.sub_pos_of_lt hpow_lt1)
  have hw2_pos : 0 < Nat.card H * Fintype.card F ^ (2 * m - 1) :=
    Nat.mul_pos hepos (Nat.pow_pos (by omega))
  have hA1 := hAc 1 le_rfl le_rfl (by simpa using hw1_pos)
  simp only [one_mul, Nat.choose_self, pow_one] at hA1
  have hmul_pow : Fintype.card F ^ m * (Fintype.card F ^ m - 1) =
      Fintype.card F ^ (2 * m) - Fintype.card F ^ m := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show m + m = 2 * m by omega]
  rw [show 2 * m - m = m by omega, hmul_pow] at hA1
  have hA2_eq := hA0 (by simpa using hw2_pos)
  simp only [zero_mul, Nat.sub_zero, show 2 * m - 1 * m = m by omega] at hA2_eq
  have hother : ∀ w, 0 < w → w ≠ Nat.card H * (Fintype.card F ^ (2 * m - 1) -
      Fintype.card F ^ (m - 1)) → w ≠ Nat.card H * Fintype.card F ^ (2 * m - 1) →
      (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution w = 0 := fun w hw hne1 hne2 ↦ by
    refine hother_w w hw fun c hc ↦ ?_
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> [simpa using hne2; simpa using hne1]
  have := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (show m < 2 * m by omega))
  have := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < Fintype.card F) (by omega : m ≠ 0))
  let w1 := Nat.card H * (Fintype.card F ^ (2 * m - 1) - Fintype.card F ^ (m - 1))
  let w2 := Nat.card H * Fintype.card F ^ (2 * m - 1)
  have hcnt : nonzeroWeightCount (subgroupComplementCode H S) = 2 := by
    trans ({w1, w2} : Finset ℕ).card
    · refine nonzeroWeightCount_eq_of_finset_pos _ {w1, w2} ?_ ?_ ?_
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hw1_pos
        · rw [Finset.mem_singleton.mp hw']; exact hw2_pos
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · dsimp [w1]; rw [hA1]; omega
        · rw [Finset.mem_singleton.mp hw']; dsimp [w2]; rw [hA2_eq]; omega
      · intro w hw hnot
        exact hother w hw (fun h ↦ hnot (by simp [w1, h])) (fun h ↦ hnot (by simp [w2, h]))
    · exact Finset.card_pair (ne_of_lt (Nat.mul_lt_mul_of_pos_left
        (Nat.sub_lt (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) hepos))
  exact ⟨S, hdim 0, hcard, hn_eq, hp.2.1, hdist, hdef, hopt, hcnt, hA1, hA2_eq, hother⟩

/-- Counterexample disproving unconditional Griesmer optimality for the 2-copy repetition in
`main.tex:398`: at `q = 2, e = 1, m = 2`, the 2-copy repetition of `(4, 2)` is a `[24, 4, 12]_2`
two-weight code (`A_12 = 12, A_16 = 3`) with Griesmer defect `1 ≠ 0`. -/
theorem modifiedSS_two_m_m_two_copy_counterexample :
    ∃ C : LinearCode (ZMod 2) (Fin 24), Module.finrank (ZMod 2) C = 4 ∧
      (∀ y ∈ C, y ≠ 0 → 12 ≤ hammingNorm y) ∧ HasLinearCodeParams (ZMod 2) 24 4 12 ∧
      nonzeroWeightCount C = 2 ∧ (C : Set (Fin 24 → ZMod 2)).weightDistribution 12 = 12 ∧
      (C : Set (Fin 24 → ZMod 2)).weightDistribution 16 = 3 ∧
      griesmerDefect 2 4 12 24 = 1 ∧ griesmerDefect 2 4 12 24 ≠ 0 := by
  have he1 : Nat.card (⊤ : Subgroup (ZMod 2)ˣ) = 1 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
  obtain ⟨S, _, hcard, _, hdim, hdist, _, _, hcnt, hA1, hA2, _⟩ :=
    modifiedSS_two_m_m (F := ZMod 2) (m := 2) (by decide) (⊤ : Subgroup (ZMod 2)ˣ)
  rw [he1, ZMod.card] at hcard hA1 hA2
  have hcard12 :
      Fintype.card (SubgroupComplementCoord (⊤ : Subgroup (ZMod 2)ˣ) S) = 12 := by omega
  have hdist6 : ∀ c ∈ subgroupComplementCode (⊤ : Subgroup (ZMod 2)ˣ) S,
      c ≠ 0 → 6 ≤ hammingNorm c := fun c hc hc0 ↦ by
    have := hdist c hc hc0; rw [he1, ZMod.card] at this; omega
  rw [show 1 * (2 ^ (2 * 2 - 1) - 2 ^ (2 - 1)) = 6 by decide,
    show 2 ^ (2 * 2) - 2 ^ 2 = 12 by decide] at hA1
  rw [show 1 * 2 ^ (2 * 2 - 1) = 8 by decide, show 2 ^ 2 - 1 = 3 by decide] at hA2
  obtain ⟨hdim2, hdist2, hwd_even, _, hcnt2⟩ :=
    twoCopy_code_params_and_weights hcard12 (subgroupComplementCode (⊤ : Subgroup (ZMod 2)ˣ) S)
      hdim hdist6
  exact ⟨_, hdim2, hdist2, hasLinearCodeParams_iff.mpr ⟨_, hdim2, hdist2⟩, by rw [hcnt2, hcnt],
    (hwd_even 6).trans hA1, (hwd_even 8).trans hA2,
    by rw [griesmerDefect_def, griesmerBound_four]; decide,
    by rw [griesmerDefect_def, griesmerBound_four]; decide⟩

/-- **Repaired two-copy repetition of `(2m, m)` (`main.tex:398`)**: when `2 * e < q`, the two-copy
repetition of `modifiedSS_two_m_m` is a Griesmer optimal two-weight
`[2e(q^(2m) - q^m)/(q - 1), 2m, 2e(q^(2m-1) - q^(m-1))]_q` code with exact weight distribution
`A_{2e(q^(2m-1) - q^(m-1))} = q^(2m) - q^m` and `A_{2eq^(2m-1)} = q^m - 1`. -/
theorem modifiedSS_two_m_m_two_copy_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (H : Subgroup Fˣ) (he2 : 2 * Nat.card H < Fintype.card F) :
    let q := Fintype.card F; let e := Nat.card H
    let n₂ := (2 * e * (q ^ (2 * m) - q ^ m)) / (q - 1)
    let d₂ := 2 * e * (q ^ (2 * m - 1) - q ^ (m - 1)); let w₂' := 2 * e * q ^ (2 * m - 1)
    ∃ C : LinearCode F (Fin n₂), Module.finrank F C = 2 * m ∧
      (∀ y ∈ C, y ≠ 0 → d₂ ≤ hammingNorm y) ∧ griesmerDefect q (2 * m) d₂ n₂ = 0 ∧
      IsOptimalCodeParams F n₂ (2 * m) d₂ ∧ nonzeroWeightCount C = 2 ∧
      (C : Set (Fin n₂ → F)).weightDistribution d₂ = q ^ (2 * m) - q ^ m ∧
      (C : Set (Fin n₂ → F)).weightDistribution w₂' = q ^ m - 1 ∧
      (∀ w, 0 < w → w ≠ d₂ → w ≠ w₂' → (C : Set (Fin n₂ → F)).weightDistribution w = 0) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨S, _, hcard, hn_eq, hdim, hdist, _, _, hcnt, hA1, hA2, hother⟩ :=
    modifiedSS_two_m_m (F := F) hm H
  have hq_mul : Fintype.card F ^ (2 * m) - Fintype.card F ^ m = (Fintype.card F - 1) *
      (qarySimplexLength (Fintype.card F) (2 * m) - qarySimplexLength (Fintype.card F) m) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) (by omega : m ≤ 2 * m)
    have := Nat.one_le_pow m (Fintype.card F) (by omega)
    have := sub_one_mul_qarySimplexLength_add_one (by omega : 1 ≤ Fintype.card F) m
    have := sub_one_mul_qarySimplexLength_add_one (by omega : 1 ≤ Fintype.card F) (2 * m)
    have := Nat.le_of_mul_le_mul_left (by omega : (Fintype.card F - 1) *
        qarySimplexLength (Fintype.card F) m ≤ (Fintype.card F - 1) *
        qarySimplexLength (Fintype.card F) (2 * m)) (by omega : 0 < Fintype.card F - 1)
    rw [Nat.mul_sub_left_distrib]; omega
  have h2n : (2 * Nat.card H * (Fintype.card F ^ (2 * m) - Fintype.card F ^ m)) /
        (Fintype.card F - 1) = 2 * ((Nat.card H * (Fintype.card F ^ (2 * m) -
        Fintype.card F ^ m)) / (Fintype.card F - 1)) := by
    conv_lhs =>
      rw [hq_mul, ← mul_assoc, mul_comm (2 * Nat.card H) (Fintype.card F - 1), mul_assoc,
        Nat.mul_div_right _ (by omega)]
    rw [hn_eq, mul_assoc]
  obtain ⟨hdim2, hdist2, hwd_even, hwd_odd, hcnt2⟩ :=
    twoCopy_code_params_and_weights hcard (subgroupComplementCode H S) hdim hdist
  have hdef : griesmerDefect (Fintype.card F) (2 * m) (2 * Nat.card H *
      (Fintype.card F ^ (2 * m - 1) - Fintype.card F ^ (m - 1))) (2 * ((Nat.card H *
      (Fintype.card F ^ (2 * m) - Fintype.card F ^ m)) / (Fintype.card F - 1))) = 0 := by
    rw [hn_eq, ← mul_assoc 2 (Nat.card H),
      Nat.mul_sub (2 * Nat.card H) (qarySimplexLength (Fintype.card F) (2 * m))]
    let u : Fin 1 → ℕ := fun _ ↦ m
    have h0 := griesmerDefect_ss_eq_zero_of_strictMono (e := 2 * Nat.card H) hq
      (by omega : 1 ≤ 2 * m) (by omega) (u := u) (fun a b hab ↦ absurd hab (by omega))
      (fun _ ↦ by dsimp [u]; exact hm) (fun _ ↦ by dsimp [u]; omega)
      (by rw [Fin.sum_univ_one]; dsimp [u]; exact Nat.pow_le_pow_right (by omega) (by omega))
    rw [Fin.sum_univ_one, Fin.sum_univ_one] at h0; exact h0
  let C_raw := twoCopyCode hcard (subgroupComplementCode H S)
  have hparams : HasLinearCodeParams F (2 * ((Nat.card H * (Fintype.card F ^ (2 * m) -
      Fintype.card F ^ m)) / (Fintype.card F - 1))) (2 * m) (2 * Nat.card H *
      (Fintype.card F ^ (2 * m - 1) - Fintype.card F ^ (m - 1))) :=
    hasLinearCodeParams_iff.mpr ⟨C_raw, hdim2,
      fun y hy hy0 ↦ by have := hdist2 y hy hy0; rw [← mul_assoc] at this; exact this⟩
  have hopt := isOptimalCodeParams_of_griesmerDefect_eq_zero (by omega : 1 ≤ 2 * m) hparams hdef
  let C₂ := reindex C_raw (finCongr h2n)
  have hperm := isPermutationEquivalent_reindex C_raw (finCongr h2n)
  refine ⟨C₂, by rw [finrank_reindex, hdim2], fun y hy hy0 ↦ ?_, by simpa [h2n] using hdef,
    by simpa [h2n] using hopt,
    by rw [nonzeroWeightCount_eq_of_isMonomialEquivalent hperm.isMonomialEquivalent, hcnt2, hcnt],
    by rw [hperm.weightDistribution_eq, mul_assoc, hwd_even, hA1],
    by rw [hperm.weightDistribution_eq, mul_assoc, hwd_even, hA2], fun w hw hne1 hne2 ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := mem_reindex.mp hy
    have hyeq : y = x ∘ finCongr h2n := funext fun j ↦ (hxy j).symm
    rw [hyeq, Equiv.hammingNorm_comp]
    have := hdist2 x hx (fun h0 ↦ hy0 (by rw [hyeq, h0]; rfl))
    rw [← mul_assoc] at this; exact this
  · rw [hperm.weightDistribution_eq]; by_cases heven : 2 ∣ w
    · obtain ⟨u, rfl⟩ := heven; rw [hwd_even u]
      exact hother u (by omega) (fun h ↦ hne1 (by rw [h]; ring)) (fun h ↦ hne2 (by rw [h]; ring))
    · exact hwd_odd w heven

end TwoMM

section TableSix

/-- Primality instance for `7`, enabling `Field (ZMod 7)`. -/
local instance instFactPrimeSevenTableSix : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private lemma subspaces_realize_fin_five {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 3) {h : ℕ} (n d : ℕ) (u : Fin h → ℕ)
    (hu_le : ∑ i : Fin h, u i ≤ 5) (hu_pos : ∀ i : Fin h, 1 ≤ u i)
    (hcond2 : ∑ i : Fin h, (3 ^ u i - 1) < 3 ^ 5 - 3 ^ 4)
    (hn : 121 - ∑ i : Fin h, qarySimplexLength 3 (u i) = n)
    (hd : 3 ^ 4 - ∑ i : Fin h, 3 ^ (u i - 1) = d) :
    (∃ S : Fin h → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin h, Module.finrank F (S i) = u i) ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = n ∧
      Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 5 ∧
      (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → d ≤ hammingNorm c) ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective) ∧
    HasLinearCodeParams F n 5 d := by
  obtain ⟨S, hiSup, hdim⟩ := exists_iSupIndep_subspaces (F := F) (k := 5) (h := h) (u := u) hu_le
  have hp := subgroupComplementCode_params (by decide : 1 ≤ 5) (⊥ : Subgroup Fˣ)
    hiSup.pairwiseDisjoint (fun i ↦ by rw [hdim i]; exact hu_pos i)
    (by simpa [hdim, hq] using hcond2)
  have hn' : Nat.card (⊥ : Subgroup Fˣ) * (qarySimplexLength (Fintype.card F) 5 -
      ∑ i : Fin h, qarySimplexLength (Fintype.card F) (Module.finrank F (S i))) = n := by
    rw [card_subgroup_bot, one_mul, hq, (by rw [qarySimplexLength_five]; decide :
      qarySimplexLength 3 5 = 121)]
    simpa [hdim] using hn
  have hd' : Nat.card (⊥ : Subgroup Fˣ) * (Fintype.card F ^ (5 - 1) -
      ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1)) = d := by
    rw [card_subgroup_bot, one_mul, hq]; simpa [hdim] using hd
  exact ⟨⟨S, hiSup.pairwiseDisjoint, hdim, hn' ▸ hp.1, hp.2.1,
      fun c hc hc0 ↦ hd' ▸ hp.2.2.1 c hc hc0, hp.2.2.2.2.1 card_subgroup_bot⟩,
    hn' ▸ hd' ▸ hp.2.2.2.2.2⟩

/-- **Table 6 Row 1**: `[37, 4, 24]_3` from `(4, 1, 1, 1)` (`e = 1`) is optimal. -/
theorem table_six_row1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 3) :
    (∃ S : Fin 3 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = 1) ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 37 ∧
      Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 4 ∧
      (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → 24 ≤ hammingNorm c) ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective) ∧
    IsOptimalCodeParams F 37 4 24 :=
  lines_complement_realize_optimal_of_lt 3 4 3 37 24 hq (by decide)
    (by rw [qarySimplexLength_four]; decide) (by decide) (by rw [qarySimplexLength_four]; decide)
    (by decide) (by rw [griesmerBound_four]; decide)

/-- **Table 6 Row 2**: `[116, 5, 76]_3` from `(5, 1, 1, 1, 1, 1)` (`e = 1`) is almost optimal. -/
theorem table_six_row2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 3) :
    (∃ S : Fin 5 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 5, Module.finrank F (S i) = 1) ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 116 ∧
      Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 5 ∧
      (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → 76 ≤ hammingNorm c) ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective) ∧
    IsAlmostOptimalCodeParams F 116 5 76 :=
  have h1 := subspaces_realize_fin_five hq 116 76 (fun _ : Fin 5 ↦ 1) (by decide)
    (fun _ ↦ le_rfl) (by decide) (by simp) (by simp)
  have h2 := (subspaces_realize_fin_five hq 116 77 ![1, 2] (by decide)
    (fun i ↦ by fin_cases i <;> decide) (by simp [Fin.sum_univ_two])
    (by simp [Fin.sum_univ_two, qarySimplexLength_two]) (by simp [Fin.sum_univ_two])).2
  ⟨h1.1, h1.2, h2, not_hasLinearCodeParams_of_lt_griesmerBound (by decide)
    (by rw [hq, griesmerBound_five]; decide)⟩

/-- **Table 6 Row 3**: `[117, 5, 77]_3` from `(5, 1, 1, 1, 1)` (`e = 1`) is almost optimal. -/
theorem table_six_row3 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 3) :
    (∃ S : Fin 4 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 4, Module.finrank F (S i) = 1) ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 117 ∧
      Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 5 ∧
      (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → 77 ≤ hammingNorm c) ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective) ∧
    IsAlmostOptimalCodeParams F 117 5 77 :=
  have h1 := subspaces_realize_fin_five hq 117 77 (fun _ : Fin 4 ↦ 1) (by decide)
    (fun _ ↦ le_rfl) (by decide) (by simp) (by simp)
  have h2 := (subspaces_realize_fin_five hq 117 78 (fun _ : Fin 1 ↦ 2) (by decide)
    (fun _ ↦ by decide) (by simp) (by simp [qarySimplexLength_two]) (by simp)).2
  ⟨h1.1, h1.2, h2, not_hasLinearCodeParams_of_lt_griesmerBound (by decide)
    (by rw [hq, griesmerBound_five]; decide)⟩

/-- **Table 6 Row 4**: `[118, 5, 78]_3` from `(5, 1, 1, 1)` (`e = 1`) is optimal. -/
theorem table_six_row4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 3) :
    (∃ S : Fin 3 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = 1) ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 118 ∧
      Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 5 ∧
      (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → 78 ≤ hammingNorm c) ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective) ∧
    IsOptimalCodeParams F 118 5 78 :=
  lines_complement_realize_optimal_of_lt 3 5 3 118 78 hq (by decide)
    (by rw [qarySimplexLength_five]; decide) (by decide) (by rw [qarySimplexLength_five]; decide)
    (by decide) (by rw [griesmerBound_five]; decide)

/-- **Table 6 Row 5**: `[81, 4, 60]_4` from `(4, 1, 1, 1, 1)` (`e = 1`) is optimal. -/
theorem table_six_row5 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 4) :
    (∃ S : Fin 4 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 4, Module.finrank F (S i) = 1) ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 81 ∧
      Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 4 ∧
      (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → 60 ≤ hammingNorm c) ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective) ∧
    IsOptimalCodeParams F 81 4 60 :=
  lines_complement_realize_optimal_of_lt 4 4 4 81 60 hq (by decide)
    (by rw [qarySimplexLength_four]; decide) (by decide) (by rw [qarySimplexLength_four]; decide)
    (by decide) (by rw [griesmerBound_four]; decide)

/-- **Table 6 Row 6 disproof**: over `𝔽_4`, `(4, 1, 1, 1, 1)` (`e = 1`) has length `81 ≠ 83`
(in fact no subgroup `H : Subgroup Fˣ` gives length `83` for `(4, 1, 1, 1, 1)`). -/
theorem table_six_row6_disproof {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F = 4) (S : Fin 4 → Submodule F (Fin 4 → F))
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin 4, Module.finrank F (S i) = 1) :
    Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 81 ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) ≠ 83 ∧
      ∀ H : Subgroup Fˣ, Fintype.card (SubgroupComplementCoord H S) ≠ 83 := by
  classical
  let _ := Fintype.ofFinite (Projectivization F (Fin 4 → F))
  have hS : (solomonStifflerMultiset 1 S).card = 81 := by
    have ha := card_solomonStifflerOne_add hdisj; rw [hq, qarySimplexLength_four] at ha
    simp only [hdim, qarySimplexLength_one, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one] at ha; omega
  have hall : ∀ H : Subgroup Fˣ, Fintype.card (SubgroupComplementCoord H S) = Nat.card H * 81 :=
    fun H ↦ by rw [card_subgroupComplementCoord_eq, hS]
  refine ⟨by rw [hall, card_subgroup_bot, one_mul], by rw [hall, card_subgroup_bot]; decide,
    fun H h83 ↦ by rw [hall] at h83; omega⟩

/-- **Table 6 Row 6 repaired**: `[83, 4, 62]_4` is optimal via `(4, 1, 1)` (`e = 1`). -/
theorem table_six_row6_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 4) :
    (∃ S : Fin 2 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = 1) ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 83 ∧
      Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 4 ∧
      (∀ c ∈ subgroupComplementCode (⊥ : Subgroup Fˣ) S, c ≠ 0 → 62 ≤ hammingNorm c) ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective) ∧
    IsOptimalCodeParams F 83 4 62 :=
  lines_complement_realize_optimal_of_lt 4 4 2 83 62 hq (by decide)
    (by rw [qarySimplexLength_four]; decide) (by decide) (by rw [qarySimplexLength_four]; decide)
    (by decide) (by rw [griesmerBound_four]; decide)

/-- **Table 6 Row 7**: `[100, 3, 84]_7` is almost optimal, realized by puncturing `8` coordinates of
the `(3, 1, 1, 1)` `e = 2` modified Solomon–Stiffler `[108, 3, 92]_7` code. -/
theorem table_six_row7 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 7) :
    (∃ (H₂ : Subgroup Fˣ) (S : Fin 3 → Submodule F (Fin 3 → F))
      (I : Finset (SubgroupComplementCoord H₂ S)),
      Nat.card H₂ = 2 ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = 1) ∧
      Fintype.card (SubgroupComplementCoord H₂ S) = 108 ∧
      Module.finrank F (subgroupComplementCode H₂ S) = 3 ∧
      (∀ c ∈ subgroupComplementCode H₂ S, c ≠ 0 → 92 ≤ hammingNorm c) ∧
      I.card = 100 ∧
      Module.finrank F (puncture (subgroupComplementCode H₂ S) (I : Set _)) = 3 ∧
      (∀ c : ↥(I : Set _) → F,
        c ∈ puncture (subgroupComplementCode H₂ S) (I : Set _) → c ≠ 0 → 84 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 100 3 84 := by
  have hs3 : qarySimplexLength 7 3 = 57 := by rw [qarySimplexLength_three]; decide
  have hdef108 : griesmerDefect 7 3 92 108 = 0 := by
    rw [griesmerDefect_def, griesmerBound_three]; decide
  obtain ⟨H₂, hH₂⟩ := exists_subgroup_units_card_eq (F := F) (e := 2) (by rw [hq]; decide)
  obtain ⟨S, hdisj, hdim1, hcard, hdim, hdist, -, -, -, -⟩ :=
    lines_griesmer_package (F := F) 7 3 3 2 108 92 hq (by decide) H₂ hH₂
      (by rw [hs3]; decide) (by decide) (by rw [hs3]) (by decide) hdef108
  obtain ⟨I, hIcard, hIdim, hIdist⟩ := exists_puncture_finset_of_lt hcard (by decide : 8 ≤ 108)
    (by decide : 8 < 92) (subgroupComplementCode H₂ S) hdim hdist
  exact ⟨⟨H₂, S, I, hH₂, hdisj, hdim1, hcard, hdim, hdist, hIcard, hIdim, hIdist⟩,
    (almostOptimal_100_3_84_of_card hq).2.2.2⟩

/-- **Table 6 Row 8**: `[130, 3, 112]_8` is almost optimal, realized by puncturing `10` coordinates
of the `2`-copy `(3, 1, 1, 1)` multiset `[140, 3, 122]_8` code. -/
theorem table_six_row8 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 8) :
    (∃ (_hfin : Fintype (Projectivization F (Fin 3 → F)))
      (S : Fin 3 → Submodule F (Fin 3 → F))
      (I : Finset (2 • solomonStifflerMultiset 1 S).Coord),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = 1) ∧
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 70 ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective ∧
      Fintype.card (2 • solomonStifflerMultiset 1 S).Coord = 140 ∧
      Module.finrank F (2 • solomonStifflerMultiset 1 S).toLinearCode = 3 ∧
      (∀ c ∈ (2 • solomonStifflerMultiset 1 S).toLinearCode, c ≠ 0 → 122 ≤ hammingNorm c) ∧
      I.card = 130 ∧
      Module.finrank F (puncture (2 • solomonStifflerMultiset 1 S).toLinearCode (I : Set _)) = 3 ∧
      (∀ c : ↥(I : Set _) → F,
        c ∈ puncture (2 • solomonStifflerMultiset 1 S).toLinearCode (I : Set _) →
        c ≠ 0 → 112 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 130 3 112 := by
  classical
  let _hfin : Fintype (Projectivization F (Fin 3 → F)) := Fintype.ofFinite _
  have hs3 : qarySimplexLength 8 3 = 73 := by rw [qarySimplexLength_three]; decide
  obtain ⟨S, hdisj, hdim1, hcard70, -, -, hproj70, -, -, -⟩ :=
    lines_griesmer_package (F := F) 8 3 3 1 70 61 hq (by decide) ⊥ card_subgroup_bot
      (by rw [hs3]; decide) (by decide) (by rw [hs3]) (by decide)
      (by rw [griesmerDefect_def, griesmerBound_three]; decide)
  let M := 2 • solomonStifflerMultiset 1 S
  have hM1 : (solomonStifflerMultiset 1 S).card = 70 := by
    have ha := card_solomonStifflerOne_add hdisj; rw [hq, hs3] at ha
    simp only [hdim1, qarySimplexLength_one, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one] at ha; omega
  have hM_coord : Fintype.card M.Coord = 140 := by
    rw [PointMultiset.card_coord]
    change (2 • solomonStifflerMultiset 1 S).card = 140
    rw [PointMultiset.card_def, PointMultiset.evalSubspace_nsmul, ← PointMultiset.card_def, hM1]
  have hM_wt : ∀ a : Fin 3 → F, a ≠ 0 → 122 ≤ hammingNorm (M.evalLinearMap a) := by
    intro a ha
    have hw := hammingNorm_nsmul_solomonStifflerOne_evalLinearMap_add 2 (by decide : 1 ≤ 3)
      hdisj (fun i ↦ by rw [hdim1 i]) ha
    simp only [hdim1, Nat.sub_self, pow_zero] at hw
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hq] at hw
    rw [show (8 : ℕ) ^ (3 - 1) = 64 by decide] at hw
    change hammingNorm (M.evalLinearMap a) + 2 * (orthAvoidSet S a).card = 128 at hw
    have hle : (orthAvoidSet S a).card ≤ 3 := by
      simpa using Finset.card_le_univ (orthAvoidSet S a)
    omega
  have hM_inj : Function.Injective M.evalLinearMap := (injective_iff_map_eq_zero _).mpr fun a ha ↦
    by_contra fun ha0 ↦ by
      have := hM_wt a ha0
      rw [ha, hammingNorm_zero] at this
      omega
  have hM_span : M.IsSpanning := (PointMultiset.isSpanning_iff_injective_evalLinearMap M).mpr hM_inj
  have hM_dim : Module.finrank F M.toLinearCode = 3 := M.finrank_toLinearCode hM_span
  have hM_dist : ∀ c ∈ M.toLinearCode, c ≠ 0 → 122 ≤ hammingNorm c := fun c hc hc0 ↦ by
    obtain ⟨a, rfl⟩ := (PointMultiset.mem_toLinearCode M).mp hc
    exact hM_wt a fun h0 ↦ hc0 (by rw [h0, map_zero])
  obtain ⟨I, hIcard, hIdim, hIdist⟩ := exists_puncture_finset_of_lt hM_coord (by decide : 10 ≤ 140)
    (by decide : 10 < 122) M.toLinearCode hM_dim hM_dist
  exact ⟨⟨_hfin, S, I, hdisj, hdim1, hcard70, hproj70 rfl, hM_coord, hM_dim, hM_dist, hIcard,
    hIdim, hIdist⟩, (example_nine_q_eight hq).2.2.2.2⟩

/-- Concrete witnesses for Table 6 Rows 1–4 over `ZMod 3`. -/
theorem table_six_witnesses_zmod_three :
    IsOptimalCodeParams (ZMod 3) 37 4 24 ∧ IsAlmostOptimalCodeParams (ZMod 3) 116 5 76 ∧
      IsAlmostOptimalCodeParams (ZMod 3) 117 5 77 ∧ IsOptimalCodeParams (ZMod 3) 118 5 78 :=
  ⟨(table_six_row1 (ZMod.card 3)).2, (table_six_row2 (ZMod.card 3)).2,
    (table_six_row3 (ZMod.card 3)).2, (table_six_row4 (ZMod.card 3)).2⟩

/-- Concrete witnesses for Table 6 Rows 5–6 over `GaloisField 2 2`. -/
theorem table_six_witnesses_galoisField_four :
    ∃ _dec : DecidableEq (GaloisField 2 2), IsOptimalCodeParams (GaloisField 2 2) 81 4 60 ∧
      IsOptimalCodeParams (GaloisField 2 2) 83 4 62 ∧
      (∀ S : Fin 4 → Submodule (GaloisField 2 2) (Fin 4 → GaloisField 2 2),
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
        (∀ i : Fin 4, Module.finrank (GaloisField 2 2) (S i) = 1) →
        Fintype.card (SubgroupComplementCoord (⊥ : Subgroup (GaloisField 2 2)ˣ) S) = 81 ∧
          Fintype.card (SubgroupComplementCoord (⊥ : Subgroup (GaloisField 2 2)ˣ) S) ≠ 83) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]; decide
  exact ⟨inferInstance, (table_six_row5 hcard).2, (table_six_row6_repaired hcard).2,
    fun S hdisj hdim ↦ ⟨(table_six_row6_disproof hcard S hdisj hdim).1,
      (table_six_row6_disproof hcard S hdisj hdim).2.1⟩⟩

/-- Concrete witness for Table 6 Row 7 over `ZMod 7`. -/
theorem table_six_witness_zmod_seven : IsAlmostOptimalCodeParams (ZMod 7) 100 3 84 :=
  (table_six_row7 (ZMod.card 7)).2

/-- Concrete witness for Table 6 Row 8 over `GaloisField 2 3`. -/
theorem table_six_witness_galoisField_eight :
    ∃ _dec : DecidableEq (GaloisField 2 3),
      IsAlmostOptimalCodeParams (GaloisField 2 3) 130 3 112 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by decide)]; decide
  exact ⟨inferInstance, (table_six_row8 hcard).2⟩

end TableSix

end Papers.arxiv_2406_10825
