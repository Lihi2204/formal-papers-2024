module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2406_10825.Engines

import Papers.arxiv_2406_10825.ModifiedSS

/-!
# Few-Weight Griesmer Codes from Modified Affine Solomon–Stiffler (`arXiv:2406.10825`, §5)

Formalizes Section 5 of Hao Chen (`main.tex`, lines 422–475):
few-weight Griesmer codes from equal-dimension independent subspace families (Theorem 7), exact
two-weight and three-weight Griesmer families (Corollaries 4–5), Example 11 over `𝔽_9`, and
concrete finite-field witnesses.

## Main declarations

* **Theorem 7 & Corollaries 4–5**:
  `Papers.arxiv_2406_10825.theorem_seven_counterexample`,
  `Papers.arxiv_2406_10825.theorem_seven_h_one_impossible`,
  `Papers.arxiv_2406_10825.theorem_seven_repaired`,
  `Papers.arxiv_2406_10825.corollary_four_counterexample`,
  `Papers.arxiv_2406_10825.corollary_four_repaired`,
  `Papers.arxiv_2406_10825.corollary_five_counterexample`,
  `Papers.arxiv_2406_10825.corollary_five_repaired`.
* **Example 11**: `Papers.arxiv_2406_10825.example_eleven`,
  `Papers.arxiv_2406_10825.example_eleven_galoisField`.

## Formalization Notes (`main.tex:422–475`)

* **Theorem 7 (`428`)**: `e(h - 1) < q` fails at `(3, 2, 2, 2)`, `h = 1` gives `n = 0`; needs
  `e * h < q, 2 ≤ h`.
* **Corollaries 4–5 & Example 11 (`436, 451, 458–459, 468`)**: Corollary 4 omits
  `2 * e < q, 1 ≤ m`; Corollary 5 uses `2 * e < q` (fails at `5, 2, 1`) and misprints
  `A_{w_2}, A_{w_3}` (inherited by Example 11); repaired to `3 * e < q`, `3(q^m - 1)^2`,
  `(q^m - 1)^3` (`512, 192, 24`).
-/

public section

open Finset Function TauCeti CodingTheory

namespace Papers.arxiv_2406_10825

section SectionFive

/-- Primality instance for `5`, enabling `Field (ZMod 5)`. -/
local instance instFactPrimeFiveFewWeightModifiedSS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma cond2_const_mul {q h m : ℕ} (hq : 2 ≤ q) (hh : 2 ≤ h) (hm : 1 ≤ m)
    (hhq : h < q) : h * (q ^ m - 1) < q ^ (h * m) - q ^ (h * m - 1) := by
  have hlt1 : h * (q ^ m - 1) < h * q ^ m :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.one_le_pow m q (by omega)) one_pos) (by omega)
  have hpow_le : q ^ m ≤ q ^ (h * m - 1) :=
    Nat.pow_le_pow_right (by omega) (by have : 2 * m ≤ h * m := Nat.mul_le_mul_right m hh; omega)
  have hq_sub : q ^ (h * m) - q ^ (h * m - 1) = (q - 1) * q ^ (h * m - 1) := by
    rw [show q ^ (h * m) = q * q ^ (h * m - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by nlinarith)], Nat.sub_one_mul]
  have hle2 : h * q ^ m ≤ (q - 1) * q ^ (h * m - 1) := Nat.mul_le_mul (by omega) hpow_le; omega

private lemma div_sub_mul_pow_const {q e h m : ℕ} (hq : 2 ≤ q) (hh : 2 ≤ h) (hm : 1 ≤ m)
    (hhq : h < q) : (e * (q ^ (h * m) - h * q ^ m + h - 1)) / (q - 1) =
      e * (qarySimplexLength q (h * m) - h * qarySimplexLength q m) := by
  have hcond := cond2_const_mul hq hh hm hhq
  have hs1 := sub_one_mul_qarySimplexLength_add_one (by omega : 1 ≤ q) m
  have hs2 := sub_one_mul_qarySimplexLength_add_one (by omega : 1 ≤ q) (h * m)
  have hle_simp : h * qarySimplexLength q m ≤ qarySimplexLength q (h * m) := by
    have hmul : (q - 1) * (h * qarySimplexLength q m) <
        (q - 1) * qarySimplexLength q (h * m) := by
      calc (q - 1) * (h * qarySimplexLength q m) =
            h * ((q - 1) * qarySimplexLength q m) := by ring
        _ = h * (q ^ m - 1) := by congr 1; omega
        _ < q ^ (h * m) - q ^ (h * m - 1) := hcond
        _ ≤ q ^ (h * m) - 1 := Nat.sub_le_sub_left (Nat.one_le_pow _ _ (by omega)) _
        _ = (q - 1) * qarySimplexLength q (h * m) := by omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
  have hpow_le : h * q ^ m ≤ q ^ (h * m) := calc
    h * q ^ m ≤ q * q ^ m := Nat.mul_le_mul_right _ (by omega)
    _ = q ^ (m + 1) := by rw [pow_succ']
    _ ≤ q ^ (h * m) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have heq : q ^ (h * m) - 1 - h * (q ^ m - 1) = q ^ (h * m) - h * q ^ m + h - 1 := by
    have h1m := Nat.one_le_pow m q (by omega); have h1hm := Nat.one_le_pow (h * m) q (by omega)
    have hsub_le : h * (q ^ m - 1) ≤ q ^ (h * m) - 1 :=
      hcond.le.trans (Nat.sub_le_sub_left (Nat.one_le_pow _ _ (by omega)) _)
    have h1add : 1 ≤ q ^ (h * m) - h * q ^ m + h := by omega
    zify [h1hm, h1m, hpow_le, hsub_le, h1add]; ring
  let u : Fin h → ℕ := fun _ ↦ m
  have hdiv := div_sub_one_eq_qarySimplexLength_sub (e := e) hq (u := u)
    (by simpa [u] using hle_simp)
  simp only [u, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hdiv; rwa [heq] at hdiv

private lemma pow_sub_mul_add_sub_one {q h m : ℕ} (hq : 2 ≤ q) (hh : 2 ≤ h) (hm : 1 ≤ m)
    (hhq : h < q) : q ^ (h * m) - h * q ^ m + h - 1 = q ^ (h * m) - h * q ^ m + (h - 1) := by
  have : h * q ^ m ≤ q ^ (h * m) := calc h * q ^ m ≤ q * q ^ m := Nat.mul_le_mul_right _ hhq.le
    _ = q ^ (m + 1) := by rw [pow_succ']
    _ ≤ q ^ (h * m) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  omega

private lemma theorem_seven_const_construction {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h m : ℕ} (hh : 2 ≤ h) (hm : 1 ≤ m) (H : Subgroup Fˣ) (hcond_mul : h < Fintype.card F) :
    let q := Fintype.card F; let e := Nat.card H; let k := h * m
    let n := (e * (q ^ (h * m) - h * q ^ m + h - 1)) / (q - 1)
    let d := e * (q ^ (h * m - 1) - h * q ^ (m - 1))
    ∃ S : Fin h → Submodule F (Fin k → F), iSupIndep S ∧
      (∀ i : Fin h, Module.finrank F (S i) = m) ∧ Fintype.card (SubgroupComplementCoord H S) = n ∧
      Module.finrank F (subgroupComplementCode H S) = k ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → d ≤ hammingNorm c) ∧
      HasLinearCodeParams F n k d := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨S, hiSup, hdim⟩ := exists_iSupIndep_subspaces (F := F) (k := h * m) (h := h)
    (u := fun _ ↦ m) (by simp)
  have hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ (h * m) - Fintype.card F ^ (h * m - 1) := by
    simpa [hdim] using cond2_const_mul hq hh hm hcond_mul
  have hp := subgroupComplementCode_params (by nlinarith : 1 ≤ h * m) H hiSup.pairwiseDisjoint
    (fun i ↦ by rw [hdim i]; exact hm) hcond2
  have hdiv := div_sub_mul_pow_const (e := Nat.card H) hq hh hm hcond_mul; dsimp only at hp ⊢
  exact ⟨S, hiSup, hdim, by simpa [hdim, hdiv] using hp.1, hp.2.1,
    by simpa [hdim] using hp.2.2.1, by simpa [hdim, hdiv] using hp.2.2.2.2.2⟩

private lemma theorem_seven_weight_dist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h m : ℕ} (hh : 2 ≤ h) (hm : 1 ≤ m) (H : Subgroup Fˣ) (hhq : h < Fintype.card F)
    {S : Fin h → Submodule F (Fin (h * m) → F)} (hiSup : iSupIndep S)
    (hdim : ∀ i : Fin h, Module.finrank F (S i) = m) :
    let q := Fintype.card F; let e := Nat.card H
    let wt : ℕ → ℕ := fun c ↦ e * (q ^ (h * m - 1) - c * q ^ (m - 1))
    (∀ c, 1 ≤ c → c ≤ h → (subgroupComplementCode H S :
      Set (SubgroupComplementCoord H S → F)).weightDistribution (wt c) =
      Nat.choose h c * (q ^ m - 1) ^ c) ∧
    (∀ w, 0 < w → (∀ c, 1 ≤ c → c ≤ h → w ≠ wt c) →
      (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution w = 0) ∧
    nonzeroWeightCount (subgroupComplementCode H S) = h := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; have hepos : 1 ≤ Nat.card H := Nat.card_pos
  obtain ⟨hA0_w, hAc_w, hw_0, hwt_inj, hpow_lt⟩ :=
    weightDistribution_subgroupComplementCode_const_eq (by nlinarith : 1 ≤ h * m) hm H hiSup hdim
      (cond2_const_mul hq hh hm hhq)
  let wt : ℕ → ℕ := fun c ↦
    Nat.card H * (Fintype.card F ^ (h * m - 1) - c * Fintype.card F ^ (m - 1))
  have hwt_pos : ∀ c ≤ h, 0 < wt c := fun c hc ↦
    Nat.mul_pos hepos (Nat.sub_pos_of_lt ((Nat.mul_le_mul_right _ hc).trans_lt hpow_lt))
  have hA0 : (subgroupComplementCode H S :
      Set (SubgroupComplementCoord H S → F)).weightDistribution (wt 0) = 0 := by
    simpa [wt, show h * m - h * m = 0 by omega] using hA0_w (hwt_pos 0 (Nat.zero_le h))
  have hAc : ∀ c, 1 ≤ c → c ≤ h → (subgroupComplementCode H S :
      Set (SubgroupComplementCoord H S → F)).weightDistribution (wt c) =
      Nat.choose h c * (Fintype.card F ^ m - 1) ^ c := fun c hc1 hch ↦ by
    simpa [show h * m - h * m = 0 by omega] using hAc_w c hc1 hch (hwt_pos c hch)
  have hother : ∀ w, 0 < w → (∀ c, 1 ≤ c → c ≤ h → w ≠ wt c) → (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution w = 0 := fun w hw hne ↦ by
    by_cases h0 : w = wt 0
    · rw [h0]; exact hA0
    · refine hw_0 w hw fun c hc ↦ ?_
      rcases Nat.eq_zero_or_pos c with rfl | hcpos <;> [exact h0; exact hne c hcpos hc]
  have hwt_inj' : Set.InjOn wt (Finset.Icc 1 h) := fun a ha b hb heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; exact (hwt_inj ha.2 hb.2).mp heq
  have hcnt : nonzeroWeightCount (subgroupComplementCode H S) = h := by
    rw [nonzeroWeightCount_eq_of_finset_pos _ ((Finset.Icc 1 h).image wt)
      (fun w hw ↦ let ⟨c, hc, hcw⟩ := Finset.mem_image.mp hw
                  hcw ▸ hwt_pos c (Finset.mem_Icc.mp hc).2)
      (fun w hw ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw; have hci := Finset.mem_Icc.mp hc
        rw [hAc c hci.1 hci.2]; exact Nat.ne_of_gt (Nat.mul_pos (Nat.choose_pos hci.2)
          (pow_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < Fintype.card F)
            (by omega : m ≠ 0))) c)))
      (fun w hw hnot ↦ hother w hw fun c hc1 hch heq ↦
        hnot (Finset.mem_image.mpr ⟨c, Finset.mem_Icc.mpr ⟨hc1, hch⟩, heq.symm⟩)),
      Finset.card_image_of_injOn hwt_inj', Nat.card_Icc]; omega
  exact ⟨hAc, hother, hcnt⟩

/-- Counterexample to the unguarded `e * (h - 1) < q` hypothesis in `main.tex:428`:
at `q = 3, h = 2, m = 2, e = 2`, both `2 * (2 - 1) < 3` and `2 ∣ 3 - 1` hold, yet `(4, 2, 2)`
produces a `[64, 4, 42]_3` code with Griesmer defect `1 ≠ 0`. -/
theorem theorem_seven_counterexample :
    ∃ (H : Subgroup (ZMod 3)ˣ) (S : Fin 2 → Submodule (ZMod 3) (Fin 4 → ZMod 3)),
      Nat.card H = 2 ∧ Nat.card H * (2 - 1) < 3 ∧ Nat.card H ∣ 3 - 1 ∧
      Fintype.card (SubgroupComplementCoord H S) = 64 ∧
      Module.finrank (ZMod 3) (subgroupComplementCode H S) = 4 ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → 42 ≤ hammingNorm c) ∧
      HasLinearCodeParams (ZMod 3) 64 4 42 ∧
      griesmerDefect 3 4 42 64 = 1 ∧ griesmerDefect 3 4 42 64 ≠ 0 := by
  obtain ⟨H, hH⟩ := exists_subgroup_units_card_eq (F := ZMod 3) (e := 2) (by rw [ZMod.card])
  obtain ⟨S, _, _, hcard, hdim, hdist, hparams⟩ :=
    theorem_seven_const_construction (F := ZMod 3) (h := 2) (m := 2)
      (by decide) (by decide) H (by rw [ZMod.card]; decide)
  have hn : (Nat.card H * (Fintype.card (ZMod 3) ^ (2 * 2) - 2 * Fintype.card (ZMod 3) ^ 2 +
      2 - 1)) / (Fintype.card (ZMod 3) - 1) = 64 := by rw [hH, ZMod.card]; decide
  have hd : Nat.card H * (Fintype.card (ZMod 3) ^ (2 * 2 - 1) -
      2 * Fintype.card (ZMod 3) ^ (2 - 1)) = 42 := by rw [hH, ZMod.card]; decide
  rw [hn] at hcard; rw [hn, hd] at hparams
  exact ⟨H, S, hH, by omega, by rw [hH], hcard, hdim,
    fun c hc hc0 ↦ by have := hdist c hc hc0; rwa [hd] at this, hparams,
    by rw [griesmerDefect_def, griesmerBound_four]; decide,
    by rw [griesmerDefect_def, griesmerBound_four]; decide⟩

/-- Impossibility of `h = 1` in `main.tex:428`: for `1 ≤ m`, `n = 0` admits no `[0, m, 0]_q`
linear code. -/
theorem theorem_seven_h_one_impossible {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) : ¬ HasLinearCodeParams F 0 m 0 := by
  intro hp; obtain ⟨C, hdim, _⟩ := hasLinearCodeParams_iff.mp hp
  have hle := Submodule.finrank_le C; rw [hdim, Module.finrank_fin_fun] at hle; omega

/-- **Repaired Theorem 7 (`main.tex:428`)**: for `2 ≤ h`, `1 ≤ m`, and `H : Subgroup Fˣ`
satisfying `Nat.card H * h < q`, `(h * m, m, ..., m)` yields a Griesmer optimal
`[e * (q^(hm) - h * q^m + h - 1) / (q - 1), hm, e * (q^(hm - 1) - h * q^(m - 1))]_q` code. -/
theorem theorem_seven_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h m : ℕ} (hh : 2 ≤ h) (hm : 1 ≤ m) (H : Subgroup Fˣ) (he : Nat.card H * h < Fintype.card F) :
    let q := Fintype.card F; let e := Nat.card H; let k := h * m
    let n := (e * (q ^ (h * m) - h * q ^ m + h - 1)) / (q - 1)
    let d := e * (q ^ (h * m - 1) - h * q ^ (m - 1))
    ∃ S : Fin h → Submodule F (Fin k → F), iSupIndep S ∧
      (∀ i : Fin h, Module.finrank F (S i) = m) ∧ Fintype.card (SubgroupComplementCoord H S) = n ∧
      Module.finrank F (subgroupComplementCode H S) = k ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → d ≤ hammingNorm c) ∧
      griesmerDefect q k d n = 0 ∧ IsOptimalCodeParams F n k d := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; have hepos : 1 ≤ Nat.card H := Nat.card_pos
  have hhq : h < Fintype.card F := lt_of_le_of_lt (Nat.le_mul_of_pos_left h hepos) he
  obtain ⟨S, hiSup, hdim, hcard, hdimC, hdist, hparams⟩ :=
    theorem_seven_const_construction (F := F) hh hm H hhq
  have hdiv := div_sub_mul_pow_const (e := Nat.card H) hq hh hm hhq
  have hk_pos : 1 ≤ h * m := by nlinarith
  have hsum_pow_lt : h * Fintype.card F ^ (m - 1) ≤ Fintype.card F ^ (h * m - 1) := by
    have hp1 := Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F) hm; rw [pow_one] at hp1
    calc h * Fintype.card F ^ (m - 1) ≤ Fintype.card F ^ m * Fintype.card F ^ (m - 1) :=
          Nat.mul_le_mul_right _ (hhq.le.trans hp1)
      _ = Fintype.card F ^ (m - 1 + m) := by rw [← pow_add, add_comm]
      _ ≤ Fintype.card F ^ (h * m - 1) := Nat.pow_le_pow_right (by omega)
          (by have : 2 * m ≤ h * m := Nat.mul_le_mul_right m hh; omega)
  have hdef : griesmerDefect (Fintype.card F) (h * m)
      (Nat.card H * (Fintype.card F ^ (h * m - 1) - h * Fintype.card F ^ (m - 1)))
      ((Nat.card H * (Fintype.card F ^ (h * m) - h * Fintype.card F ^ m + h - 1)) /
        (Fintype.card F - 1)) = 0 := by
    rw [hdiv]; let u : Fin h → ℕ := fun _ ↦ m
    have hadd := griesmerDefect_ss_add (e := Nat.card H) hq hk_pos (u := u) (fun _ ↦ hm)
      (fun _ ↦ Nat.le_mul_of_pos_left m (by omega)) (by simpa [u] using hsum_pow_lt)
    have hsum_zero : ∑ j ∈ Finset.Ico 1 (h * m), (Nat.card H * ∑ i ∈ Finset.univ.filter
        (fun i : Fin h ↦ u i ≤ j), Fintype.card F ^ (u i - 1)) / Fintype.card F ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Nat.div_eq_of_lt ?_; by_cases hjm : j < m
      · have hflt : (Finset.univ.filter fun i : Fin h ↦ u i ≤ j) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ ↦ by dsimp [u]; omega
        simp [hflt, Nat.pow_pos (by omega : 0 < Fintype.card F)]
      · have hflt : (Finset.univ.filter fun i : Fin h ↦ u i ≤ j) = Finset.univ :=
          Finset.filter_eq_self.mpr fun i _ ↦ by dsimp [u]; omega
        rw [hflt]; dsimp only [u]; rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        calc Nat.card H * (h * Fintype.card F ^ (m - 1)) = (Nat.card H * h) *
              Fintype.card F ^ (m - 1) := by ring
          _ ≤ (Fintype.card F - 1) * Fintype.card F ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
          _ < Fintype.card F * Fintype.card F ^ (m - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
          _ = Fintype.card F ^ (m - 1 + 1) := by rw [← pow_succ']
          _ ≤ Fintype.card F ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hsum_zero, add_zero] at hadd
    simp only [u, Finset.sum_const, Finset.card_fin, smul_eq_mul, ← Nat.mul_sub] at hadd
    rw [griesmerDefect_def, hadd, Nat.sub_self]
  exact ⟨S, hiSup, hdim, hcard, hdimC, hdist, hdef,
    isOptimalCodeParams_of_griesmerDefect_eq_zero hk_pos hparams hdef⟩

/-- Counterexample to the unguarded Corollary 4 in `main.tex:436`: at `q = 3, e = 2, m = 2`,
`(4, 2, 2)` yields `[64, 4, 42]_3` with Griesmer defect `1 ≠ 0`. -/
theorem corollary_four_counterexample :
    ∃ H : Subgroup (ZMod 3)ˣ, Nat.card H = 2 ∧ HasLinearCodeParams (ZMod 3) 64 4 42 ∧
      griesmerDefect 3 4 42 64 = 1 ∧ griesmerDefect 3 4 42 64 ≠ 0 :=
  let ⟨H, _, hH, _, _, _, _, _, hparams, hdef, hne⟩ := theorem_seven_counterexample
  ⟨H, hH, hparams, hdef, hne⟩

/-- **Repaired Corollary 4 (`main.tex:436`)**: for `1 ≤ m` and `H : Subgroup Fˣ` with
`2 * Nat.card H < q`, constructs a Griesmer optimal two-weight
`[e * (q^(2m) - 2*q^m + 1) / (q - 1), 2m, e * (q^(2m-1) - 2*q^(m-1))]_q` code with weight
distribution `A_{e(q^(2m-1) - q^(m-1))} = 2(q^m - 1)` and `A_d = (q^m - 1)^2`. -/
theorem corollary_four_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (H : Subgroup Fˣ) (he : 2 * Nat.card H < Fintype.card F) :
    let q := Fintype.card F; let e := Nat.card H
    let n := (e * (q ^ (2 * m) - 2 * q ^ m + 1)) / (q - 1)
    let d := e * (q ^ (2 * m - 1) - 2 * q ^ (m - 1))
    let w₁ := e * (q ^ (2 * m - 1) - q ^ (m - 1))
    ∃ S : Fin 2 → Submodule F (Fin (2 * m) → F), Fintype.card (SubgroupComplementCoord H S) = n ∧
      Module.finrank F (subgroupComplementCode H S) = 2 * m ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → d ≤ hammingNorm c) ∧
      griesmerDefect q (2 * m) d n = 0 ∧ IsOptimalCodeParams F n (2 * m) d ∧
      nonzeroWeightCount (subgroupComplementCode H S) = 2 ∧
      (subgroupComplementCode H S : Set (SubgroupComplementCoord H S → F)).weightDistribution w₁ =
        2 * (q ^ m - 1) ∧
      (subgroupComplementCode H S : Set (SubgroupComplementCoord H S → F)).weightDistribution d =
        (q ^ m - 1) ^ 2 ∧
      (∀ w, 0 < w → w ≠ w₁ → w ≠ d → (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution w = 0) := by
  have hhq : 2 < Fintype.card F := by have : 1 ≤ Nat.card H := Nat.card_pos; omega
  obtain ⟨S, hiSup, hdim, hcard, hdimC, hdist, hdef, hopt⟩ :=
    theorem_seven_repaired (F := F) (h := 2) (m := m) le_rfl hm H (by omega)
  obtain ⟨hAc, hother, hcnt⟩ := theorem_seven_weight_dist le_rfl hm H hhq hiSup hdim
  have h1 : (subgroupComplementCode H S :
      Set (SubgroupComplementCoord H S → F)).weightDistribution
      (Nat.card H * (Fintype.card F ^ (2 * m - 1) - Fintype.card F ^ (m - 1))) =
      2 * (Fintype.card F ^ m - 1) := by
    simpa [Nat.choose_one_right, pow_one] using hAc 1 le_rfl (by decide)
  have h2 : (subgroupComplementCode H S :
      Set (SubgroupComplementCoord H S → F)).weightDistribution
      (Nat.card H * (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1))) =
      (Fintype.card F ^ m - 1) ^ 2 := by simpa [Nat.choose_self] using hAc 2 (by decide) le_rfl
  have hother' : ∀ w, 0 < w → w ≠ Nat.card H * (Fintype.card F ^ (2 * m - 1) -
      Fintype.card F ^ (m - 1)) → w ≠ Nat.card H * (Fintype.card F ^ (2 * m - 1) -
      2 * Fintype.card F ^ (m - 1)) → (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution w = 0 :=
    fun w hw hne1 hne2 ↦ hother w hw fun c _ hc2 ↦ by
      rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl <;> [simpa using hne1; simpa using hne2]
  rw [pow_sub_mul_add_sub_one (by omega : 2 ≤ Fintype.card F) le_rfl hm hhq] at hcard hdef hopt
  exact ⟨S, hcard, hdimC, hdist, hdef, hopt, hcnt, h1, h2, hother'⟩

/-- Counterexample to the `2 * e < q` bound in Corollary 5 (`main.tex:451`): at `q = 5, e = 2,
m = 1`, `2 * e = 4 < 5` and `2 ∣ 5 - 1`, yet `(3, 1, 1, 1)` yields `[56, 3, 44]_5` with
Griesmer defect `1 ≠ 0`. -/
theorem corollary_five_counterexample :
    ∃ H : Subgroup (ZMod 5)ˣ, Nat.card H = 2 ∧ 2 * Nat.card H < 5 ∧ Nat.card H ∣ 5 - 1 ∧
      HasLinearCodeParams (ZMod 5) 56 3 44 ∧
      griesmerDefect 5 3 44 56 = 1 ∧ griesmerDefect 5 3 44 56 ≠ 0 := by
  obtain ⟨H, hH⟩ :=
    exists_subgroup_units_card_eq (F := ZMod 5) (e := 2) (by rw [ZMod.card]; decide)
  obtain ⟨S, _, _, _, _, _, hparams⟩ :=
    theorem_seven_const_construction (F := ZMod 5) (h := 3) (m := 1)
      (by decide) le_rfl H (by rw [ZMod.card]; decide)
  have hn : (Nat.card H * (Fintype.card (ZMod 5) ^ (3 * 1) -
      3 * Fintype.card (ZMod 5) ^ 1 + 3 - 1)) / (Fintype.card (ZMod 5) - 1) = 56 := by
    rw [hH, ZMod.card]; decide
  have hd : Nat.card H * (Fintype.card (ZMod 5) ^ (3 * 1 - 1) -
      3 * Fintype.card (ZMod 5) ^ (1 - 1)) = 44 := by rw [hH, ZMod.card]; decide
  rw [hn, hd] at hparams
  exact ⟨H, hH, by omega, by rw [hH]; decide, hparams,
    by rw [griesmerDefect_def, griesmerBound_three]; decide,
    by rw [griesmerDefect_def, griesmerBound_three]; decide⟩

/-- **Repaired Corollary 5 (`main.tex:451, 458–459`)**: for `1 ≤ m` and `H : Subgroup Fˣ` with
`3 * Nat.card H < q`, constructs a Griesmer optimal three-weight
`[e * (q^(3m) - 3*q^m + 2) / (q - 1), 3m, e * (q^(3m-1) - 3*q^(m-1))]_q` code with repaired
weight distribution `A_{w₁} = 3(q^m - 1)`, `A_{w₂} = 3(q^m - 1)^2`, and `A_{w₃} = (q^m - 1)^3`. -/
theorem corollary_five_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (H : Subgroup Fˣ) (he : 3 * Nat.card H < Fintype.card F) :
    let q := Fintype.card F; let e := Nat.card H
    let n := (e * (q ^ (3 * m) - 3 * q ^ m + 2)) / (q - 1)
    let d := e * (q ^ (3 * m - 1) - 3 * q ^ (m - 1))
    let w₁ := e * (q ^ (3 * m - 1) - q ^ (m - 1))
    let w₂ := e * (q ^ (3 * m - 1) - 2 * q ^ (m - 1))
    ∃ S : Fin 3 → Submodule F (Fin (3 * m) → F), Fintype.card (SubgroupComplementCoord H S) = n ∧
      Module.finrank F (subgroupComplementCode H S) = 3 * m ∧
      (∀ c ∈ subgroupComplementCode H S, c ≠ 0 → d ≤ hammingNorm c) ∧
      griesmerDefect q (3 * m) d n = 0 ∧ IsOptimalCodeParams F n (3 * m) d ∧
      nonzeroWeightCount (subgroupComplementCode H S) = 3 ∧
      (subgroupComplementCode H S : Set (SubgroupComplementCoord H S → F)).weightDistribution w₁ =
        3 * (q ^ m - 1) ∧
      (subgroupComplementCode H S : Set (SubgroupComplementCoord H S → F)).weightDistribution w₂ =
        3 * (q ^ m - 1) ^ 2 ∧
      (subgroupComplementCode H S : Set (SubgroupComplementCoord H S → F)).weightDistribution d =
        (q ^ m - 1) ^ 3 ∧
      (∀ w, 0 < w → w ≠ w₁ → w ≠ w₂ → w ≠ d → (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution w = 0) := by
  have hhq : 3 < Fintype.card F := by have : 1 ≤ Nat.card H := Nat.card_pos; omega
  obtain ⟨S, hiSup, hdim, hcard, hdimC, hdist, hdef, hopt⟩ :=
    theorem_seven_repaired (F := F) (h := 3) (m := m) (by decide) hm H (by omega)
  obtain ⟨hAc, hother, hcnt⟩ := theorem_seven_weight_dist (by decide) hm H hhq hiSup hdim
  have h1 : (subgroupComplementCode H S :
      Set (SubgroupComplementCoord H S → F)).weightDistribution
      (Nat.card H * (Fintype.card F ^ (3 * m - 1) - Fintype.card F ^ (m - 1))) =
      3 * (Fintype.card F ^ m - 1) := by
    simpa [Nat.choose_one_right, pow_one] using hAc 1 le_rfl (by decide)
  have h2 : (subgroupComplementCode H S :
      Set (SubgroupComplementCoord H S → F)).weightDistribution
      (Nat.card H * (Fintype.card F ^ (3 * m - 1) - 2 * Fintype.card F ^ (m - 1))) =
      3 * (Fintype.card F ^ m - 1) ^ 2 := by
    simpa [show Nat.choose 3 2 = 3 by decide] using hAc 2 (by decide) (by decide)
  have h3 : (subgroupComplementCode H S :
      Set (SubgroupComplementCoord H S → F)).weightDistribution
      (Nat.card H * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1))) =
      (Fintype.card F ^ m - 1) ^ 3 := by simpa [Nat.choose_self] using hAc 3 (by decide) le_rfl
  have hother' : ∀ w, 0 < w →
      w ≠ Nat.card H * (Fintype.card F ^ (3 * m - 1) - Fintype.card F ^ (m - 1)) →
      w ≠ Nat.card H * (Fintype.card F ^ (3 * m - 1) - 2 * Fintype.card F ^ (m - 1)) →
      w ≠ Nat.card H * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)) →
      (subgroupComplementCode H S :
        Set (SubgroupComplementCoord H S → F)).weightDistribution w = 0 :=
    fun w hw hne1 hne2 hne3 ↦ hother w hw fun c _ hc2 ↦ by
      rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl <;>
        [simpa using hne1; simpa using hne2; simpa using hne3]
  have hpow_eq := pow_sub_mul_add_sub_one (by omega : 2 ≤ Fintype.card F) (by decide) hm hhq
  rw [hpow_eq] at hcard hdef hopt
  exact ⟨S, hcard, hdimC, hdist, hdef, hopt, hcnt, h1, h2, h3, hother'⟩

/-- **Example 11 (repaired)**: for any field `F` of cardinality `9`, `(3, 1, 1, 1)` with `e = 1`
gives a projective Griesmer optimal three-weight `[88, 3, 78]_9` code with repaired counts
`A_78 = 512` (`≠ 464`), `A_79 = 192` (`≠ 240`), `A_80 = 24`. -/
theorem example_eleven {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 9) :
    ∃ S : Fin 3 → Submodule F (Fin 3 → F),
      Fintype.card (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S) = 88 ∧
      Module.finrank F (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 3 ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective ∧
      griesmerDefect 9 3 78 88 = 0 ∧ IsOptimalCodeParams F 88 3 78 ∧
      nonzeroWeightCount (subgroupComplementCode (⊥ : Subgroup Fˣ) S) = 3 ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S :
        Set (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S → F)).weightDistribution 78 = 512 ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S :
        Set (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S → F)).weightDistribution 78 ≠ 464 ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S :
        Set (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S → F)).weightDistribution 79 = 192 ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S :
        Set (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S → F)).weightDistribution 79 ≠ 240 ∧
      (subgroupComplementCode (⊥ : Subgroup Fˣ) S :
        Set (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S → F)).weightDistribution 80 = 24 ∧
      (∀ w, 0 < w → w ≠ 78 → w ≠ 79 → w ≠ 80 →
        (subgroupComplementCode (⊥ : Subgroup Fˣ) S :
          Set (SubgroupComplementCoord (⊥ : Subgroup Fˣ) S → F)).weightDistribution w = 0) := by
  have he1 : Nat.card (⊥ : Subgroup Fˣ) = 1 := card_subgroup_bot
  obtain ⟨S, hcard, hdimC, _, hdef, hopt, hcnt, hA80, hA79, hA78, hother⟩ :=
    corollary_five_repaired (F := F) (m := 1) le_rfl (⊥ : Subgroup Fˣ) (by rw [he1, hq]; decide)
  rw [he1, hq] at hcard hdef hopt hA80 hA79 hA78 hother
  have hn : 1 * (9 ^ (3 * 1) - 3 * 9 ^ 1 + 2) / (9 - 1) = 88 := by decide
  have hd : 1 * (9 ^ (3 * 1 - 1) - 3 * 9 ^ (1 - 1)) = 78 := by decide
  have hw1 : 1 * (9 ^ (3 * 1 - 1) - 9 ^ (1 - 1)) = 80 := by decide
  have hw2 : 1 * (9 ^ (3 * 1 - 1) - 2 * 9 ^ (1 - 1)) = 79 := by decide
  have hk3 : 3 * 1 = 3 := rfl
  have hc1 : 3 * (9 ^ 1 - 1) = 24 := by decide
  have hc2 : 3 * (9 ^ 1 - 1) ^ 2 = 192 := by decide
  have hc3 : (9 ^ 1 - 1) ^ 3 = 512 := by decide
  rw [hn] at hcard; rw [hn, hd, hk3] at hdef hopt
  rw [hw1, hc1] at hA80; rw [hw2, hc2] at hA79; rw [hd, hc3] at hA78; rw [hw1, hw2, hd] at hother
  have hproj : (subgroupComplementCode (⊥ : Subgroup Fˣ) S).IsProjective := by
    rw [isProjective_iff_of_isMonomialEquivalent
      (isMonomialEquivalent_subgroupComplementCode (⊥ : Subgroup Fˣ) S), he1, one_smul]
    exact isProjective_pointMultiset_toLinearCode fun P ↦ by simp [solomonStifflerMultiset_def]
  exact ⟨S, hcard, hdimC.trans hk3, hproj, hdef, hopt, hcnt, hA78, by omega, hA79, by omega, hA80,
    fun w hw h78 h79 h80 ↦ hother w hw h80 h79 h78⟩

/-- Concrete `GaloisField 3 2` witness for `example_eleven`. -/
theorem example_eleven_galoisField :
    ∃ _dec : DecidableEq (GaloisField 3 2), IsOptimalCodeParams (GaloisField 3 2) 88 3 78 ∧
      ∃ S : Fin 3 → Submodule (GaloisField 3 2) (Fin 3 → GaloisField 3 2),
        (subgroupComplementCode (⊥ : Subgroup (GaloisField 3 2)ˣ) S).IsProjective ∧
        nonzeroWeightCount (subgroupComplementCode (⊥ : Subgroup (GaloisField 3 2)ˣ) S) = 3 ∧
        (subgroupComplementCode (⊥ : Subgroup (GaloisField 3 2)ˣ) S : Set
          (SubgroupComplementCoord (⊥ : Subgroup (GaloisField 3 2)ˣ) S →
            GaloisField 3 2)).weightDistribution 78 = 512 ∧
        (subgroupComplementCode (⊥ : Subgroup (GaloisField 3 2)ˣ) S : Set
          (SubgroupComplementCoord (⊥ : Subgroup (GaloisField 3 2)ˣ) S →
            GaloisField 3 2)).weightDistribution 79 = 192 ∧
        (subgroupComplementCode (⊥ : Subgroup (GaloisField 3 2)ˣ) S : Set
          (SubgroupComplementCoord (⊥ : Subgroup (GaloisField 3 2)ˣ) S →
            GaloisField 3 2)).weightDistribution 80 = 24 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]; decide
  obtain ⟨S, _, _, hproj, _, hopt, hcnt, h78, _, h79, _, h80, _⟩ := example_eleven hcard
  exact ⟨inferInstance, hopt, S, hproj, hcnt, h78, h79, h80⟩

end SectionFive

end Papers.arxiv_2406_10825
