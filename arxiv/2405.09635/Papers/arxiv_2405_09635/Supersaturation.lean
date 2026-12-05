module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.MonotoneLevels
public import Papers.arxiv_2405_09635.GradedTreeExtension
public import Papers.arxiv_2405_09635.MarkedChains
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Blowup Supersaturation and Bukh's Tree-Poset Extremal Theorem

This module formalizes the binary-entropy tail-trimming reduction, Corollaries 2.11 and 2.12,
Theorem 1.2, and Conjecture 1.1 for finite tree posets from `arXiv:2405.09635v2` (*On the
number of $P$-free set systems for tree posets $P$* by József Balogh, Ramon I. Garcia, and
Michael C. Wigal), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.tailSubfamily`, `Papers.arxiv_2405_09635.centralSubfamily`:
  the extreme-cardinality tail subfamily $\mathcal{F}_\alpha$ and balanced central subfamily
  $\mathcal{F}' = \mathcal{F} \setminus \mathcal{F}_\alpha$.
* `Papers.arxiv_2405_09635.exists_treeBlowup_linear_of_card_gt`: Corollary 2.11, finding a copy of
  $P(x, n)$ once $|\mathcal{F}| >
  ((k - 1)(2k + 2m + 1) + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$.
* `Papers.arxiv_2405_09635.exists_treeBlowup_log_of_card_gt`: Corollary 2.12, finding a copy of
  $P(x, \lfloor \log n \rfloor)$ once
  $|\mathcal{F}| > (k - 1 + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$.
* `Papers.arxiv_2405_09635.card_consecutiveLayers_ge_sub_error`: lower bound on $k - 1$ middle
  consecutive layers in $2^{[n]}$.
* `Papers.arxiv_2405_09635.bukh_posetEx_treePoset`: Theorem 1.2,
  establishing $\mathrm{La}(n, P) = (k - 1)\binom{n}{\lfloor n / 2 \rfloor}(1 + O(1 / n))$ for
  every finite tree poset $P$ of height $k$.
* `Papers.arxiv_2405_09635.katonaTarjanConjectureFor_of_isTreePoset`: proof of Conjecture 1.1
  (`KatonaTarjanConjectureFor P`) for every finite tree poset.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * Section 1 (`\label{thm:bukh}`, lines 90–95): `bukh_posetEx_treePoset`,
    `katonaTarjanConjectureFor_of_isTreePoset`.
  * Subsection 2.1 tail trimming (lines 381–385): `tailSubfamily`, `centralSubfamily`.
  * `\label{cor:supersat1}` (lines 391–415): `exists_treeBlowup_linear_of_card_gt`.
  * `\label{cor:supersat2}` (lines 419–443): `exists_treeBlowup_log_of_card_gt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset Filter
open scoped Topology

/-! ### Tail trimming via Proposition 2.1 -/

/-- The tail subfamily $\mathcal{F}_\alpha$ consisting of sets in $\mathcal{F}$ whose
cardinality lies outside $[\alpha n, (1 - \alpha) n]$. -/
noncomputable def tailSubfamily (α : ℝ) {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  by
    classical
    exact ℱ.filter fun F ↦ (#F : ℝ) < α * (n : ℝ) ∨ (1 - α) * (n : ℝ) < (#F : ℝ)

@[simp, grind =]
lemma mem_tailSubfamily {α : ℝ} {n : ℕ} {ℱ : Finset (Finset (Fin n))} {F : Finset (Fin n)} :
    F ∈ tailSubfamily α ℱ ↔
      F ∈ ℱ ∧ ((#F : ℝ) < α * (n : ℝ) ∨ (1 - α) * (n : ℝ) < (#F : ℝ)) := by
  classical
  simp [tailSubfamily]

/-- The central subfamily $\mathcal{F}'$ consisting of sets in $\mathcal{F}$ whose cardinality
lies in $[\alpha n, (1 - \alpha) n]$. -/
noncomputable def centralSubfamily (α : ℝ) {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  by
    classical
    exact ℱ.filter fun F ↦ α * (n : ℝ) ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ (1 - α) * (n : ℝ)

@[simp, grind =]
lemma mem_centralSubfamily {α : ℝ} {n : ℕ} {ℱ : Finset (Finset (Fin n))} {F : Finset (Fin n)} :
    F ∈ centralSubfamily α ℱ ↔
      F ∈ ℱ ∧ α * (n : ℝ) ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ (1 - α) * (n : ℝ) := by
  classical
  simp [centralSubfamily]

/-- Complement partition identity $\mathcal{F}' = \mathcal{F} \setminus \mathcal{F}_\alpha$. -/
theorem centralSubfamily_eq_sdiff (α : ℝ) {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    centralSubfamily α ℱ = ℱ \ tailSubfamily α ℱ := by
  ext F
  rw [mem_centralSubfamily, Finset.mem_sdiff, mem_tailSubfamily]
  constructor
  · rintro ⟨hF, hlo, hhi⟩
    exact ⟨hF, fun ⟨_, hbad⟩ ↦ hbad.elim (fun h ↦ h.not_ge hlo) (fun h ↦ h.not_ge hhi)⟩
  · rintro ⟨hF, hnot⟩
    refine ⟨hF, ?_, ?_⟩ <;> by_contra! hlt
    · exact hnot ⟨hF, Or.inl hlt⟩
    · exact hnot ⟨hF, Or.inr hlt⟩

/-- Partition of cardinality: $|\mathcal{F}'| + |\mathcal{F}_\alpha| = |\mathcal{F}|$. -/
theorem card_centralSubfamily_add_tailSubfamily (α : ℝ) {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) :
    #(centralSubfamily α ℱ) + #(tailSubfamily α ℱ) = #ℱ := by
  have hsub : tailSubfamily α ℱ ⊆ ℱ := fun F hF ↦ (mem_tailSubfamily.mp hF).1
  rw [centralSubfamily_eq_sdiff, Finset.card_sdiff_of_subset hsub]
  exact Nat.sub_add_cancel (Finset.card_le_card hsub)

private lemma exists_binEntropyLog2_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), binEntropyLog2 α < δ := by
  have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), binEntropyLog2 x < δ :=
    (binEntropyLog2_continuous.tendsto 0).eventually
      (by rw [binEntropyLog2_zero]; exact Iio_mem_nhds hδ)
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨min (r / 2) (1 / 4), ⟨lt_min (half_pos hr0) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, hr ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr0) (by norm_num))]
  exact (min_le_left _ _).trans_lt (half_lt_self hr0)

private lemma card_tailSubfamily_le {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2))
    {n : ℕ} (hn : 1 ≤ n) (ℱ : Finset (Finset (Fin n))) :
    (#(tailSubfamily α ℱ) : ℝ) ≤ 2 * (2 : ℝ) ^ (binEntropyLog2 α * (n : ℝ)) := by
  classical
  let L : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun F ↦ (#F : ℝ) < α * (n : ℝ)
  let U : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun F ↦ (1 - α) * (n : ℝ) < (#F : ℝ)
  have hsub_union : tailSubfamily α ℱ ⊆ L ∪ U := fun F hF ↦ by
    rcases (mem_tailSubfamily.mp hF).2 with hlt | hgt
    · exact Finset.mem_union_left U (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hlt⟩)
    · exact Finset.mem_union_right L (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hgt⟩)
  have hU_le_L : #U ≤ #L := by
    have himg : U.image compl ⊆ L := fun G hG ↦ by
      obtain ⟨F, hFU, rfl⟩ := Finset.mem_image.mp hG
      have hgt : (1 - α) * (n : ℝ) < (#F : ℝ) := (Finset.mem_filter.mp hFU).2
      have hFn : #F ≤ n := by simpa using F.card_le_univ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hFn]
      linarith
    calc #U = #(U.image compl) := (Finset.card_image_of_injective U compl_injective).symm
      _ ≤ #L := Finset.card_le_card himg
  have hL_sub : L ⊆
      (Finset.range (⌊α * (n : ℝ)⌋₊ + 1)).biUnion fun i ↦ Finset.powersetCard i Finset.univ := by
    intro F hF
    have hlt : (#F : ℝ) < α * (n : ℝ) := (Finset.mem_filter.mp hF).2
    have hlt_floor : (#F : ℝ) < (⌊α * (n : ℝ)⌋₊ : ℝ) + 1 :=
      lt_trans hlt (Nat.lt_floor_add_one _)
    have hlt_nat : #F < ⌊α * (n : ℝ)⌋₊ + 1 := by exact_mod_cast hlt_floor
    exact Finset.mem_biUnion.mpr ⟨#F, Finset.mem_range.mpr hlt_nat,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, rfl⟩⟩
  have hL_card : (#L : ℝ) ≤ (2 : ℝ) ^ (binEntropyLog2 α * (n : ℝ)) := by
    have h1 : #L ≤ ∑ i ∈ Finset.range (⌊α * (n : ℝ)⌋₊ + 1), n.choose i := by
      refine (Finset.card_le_card hL_sub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp
    have h1R : (#L : ℝ) ≤ ∑ i ∈ Finset.range (⌊α * (n : ℝ)⌋₊ + 1), (n.choose i : ℝ) := by
      exact_mod_cast h1
    exact h1R.trans (sum_choose_le_two_rpow_binEntropy hα hn)
  have htot : (#(tailSubfamily α ℱ) : ℝ) ≤ 2 * (#L : ℝ) := by
    have hnat : #(tailSubfamily α ℱ) ≤ 2 * #L :=
      (Finset.card_le_card hsub_union).trans (Finset.card_union_le L U |>.trans (by omega))
    exact_mod_cast hnat
  linarith

private lemma tendsto_pow_mul_tailSubfamily_univ_div_choose_half
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hH : binEntropyLog2 α < 1) (d : ℕ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ d *
        (#(tailSubfamily α (Finset.univ : Finset (Finset (Fin n)))) : ℝ) /
        (n.choose (n / 2) : ℝ)) atTop (𝓝 0) := by
  let b : ℝ := -(Real.log 2 * (binEntropyLog2 α - 1))
  have hb_pos : 0 < b := by
    dsimp [b]
    have h1 : Real.log 2 * (binEntropyLog2 α - 1) < 0 :=
      mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith)
    linarith
  have hlim_real : Tendsto (fun x : ℝ ↦ 4 * (x ^ (d + 1) / Real.exp (b * x))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      ((isLittleO_pow_exp_pos_mul_atTop (d + 1) hb_pos).tendsto_div_nhds_zero)
  have hlim_nat : Tendsto (fun n : ℕ ↦
      4 * ((n : ℝ) ^ (d + 1) / Real.exp (b * (n : ℝ)))) atTop (𝓝 0) :=
    hlim_real.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_nat ?_ ?_
  · refine Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) d)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have htwo : (2 : ℝ) ^ (n : ℝ) ≤ 2 * (n : ℝ) * (n.choose (n / 2) : ℝ) := by
      have h1 : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by
        exact_mod_cast Finset.two_pow_le_succ_mul_choose_half n
      rw [Real.rpow_natCast]
      have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hn1 hch_pos.le)
    have hinv_ch : 1 / (n.choose (n / 2) : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ (n : ℝ) := by
      rw [div_le_div_iff₀ hch_pos (Real.rpow_pos_of_pos (by norm_num) _), one_mul]
      simpa [mul_assoc, mul_comm] using htwo
    have htail := card_tailSubfamily_le ⟨hα.1.le, hα.2.le⟩ hn
      (Finset.univ : Finset (Finset (Fin n)))
    have hrpow_div : (2 : ℝ) ^ (binEntropyLog2 α * (n : ℝ)) / (2 : ℝ) ^ (n : ℝ) =
        (Real.exp (b * (n : ℝ)))⁻¹ := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
      congr 1; dsimp [b]; ring
    calc (n : ℝ) ^ d *
          (#(tailSubfamily α (Finset.univ : Finset (Finset (Fin n)))) : ℝ) /
          (n.choose (n / 2) : ℝ)
        = (n : ℝ) ^ d * (#(tailSubfamily α (Finset.univ : Finset (Finset (Fin n)))) : ℝ) *
            (1 / (n.choose (n / 2) : ℝ)) := by rw [div_eq_mul_inv, one_div]
      _ ≤ (n : ℝ) ^ d * (2 * (2 : ℝ) ^ (binEntropyLog2 α * (n : ℝ))) *
            (2 * (n : ℝ) / (2 : ℝ) ^ (n : ℝ)) := by
            gcongr
      _ = 4 * ((n : ℝ) ^ (d + 1) *
            ((2 : ℝ) ^ (binEntropyLog2 α * (n : ℝ)) / (2 : ℝ) ^ (n : ℝ))) :=
            by rw [pow_succ]; ring
      _ = 4 * ((n : ℝ) ^ (d + 1) / Real.exp (b * (n : ℝ))) := by
            rw [hrpow_div, div_eq_mul_inv]

private lemma eventually_card_tailSubfamily_le
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hH : binEntropyLog2 α < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ ℱ : Finset (Finset (Fin n)),
      (#(tailSubfamily α ℱ) : ℝ) ≤ δ * (n.choose (n / 2) : ℝ) := by
  have hlim := tendsto_pow_mul_tailSubfamily_univ_div_choose_half hα hH 0
  have hev := hlim.eventually (gt_mem_nhds hδ)
  refine hev.mono fun n hn ℱ ↦ ?_
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hsub : tailSubfamily α ℱ ⊆ tailSubfamily α Finset.univ := fun F hF ↦
    mem_tailSubfamily.mpr ⟨Finset.mem_univ F, (mem_tailSubfamily.mp hF).2⟩
  have hle_univ : (#(tailSubfamily α ℱ) : ℝ) ≤
      (#(tailSubfamily α (Finset.univ : Finset (Finset (Fin n)))) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have h1 : (#(tailSubfamily α (Finset.univ : Finset (Finset (Fin n)))) : ℝ) /
      (n.choose (n / 2) : ℝ) < δ := by
    simpa using hn
  exact hle_univ.trans ((div_le_iff₀ hch_pos).mp h1.le)

private lemma eventually_nat_mul_card_tailSubfamily_le
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hH : binEntropyLog2 α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ ℱ : Finset (Finset (Fin n)),
      (n : ℝ) * (#(tailSubfamily α ℱ) : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
  have hlim := tendsto_pow_mul_tailSubfamily_univ_div_choose_half hα hH 1
  have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine hev.mono fun n hn ℱ ↦ ?_
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hsub : tailSubfamily α ℱ ⊆ tailSubfamily α Finset.univ := fun F hF ↦
    mem_tailSubfamily.mpr ⟨Finset.mem_univ F, (mem_tailSubfamily.mp hF).2⟩
  have hle_univ : (n : ℝ) * (#(tailSubfamily α ℱ) : ℝ) ≤
      (n : ℝ) * (#(tailSubfamily α (Finset.univ : Finset (Finset (Fin n)))) : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg n)
  have h1 : (n : ℝ) * (#(tailSubfamily α (Finset.univ : Finset (Finset (Fin n)))) : ℝ) /
      (n.choose (n / 2) : ℝ) < 1 := by
    simpa using hn
  exact hle_univ.trans (by simpa using (div_le_iff₀ hch_pos).mp h1.le)

/-! ### Boolean chain helpers and marked-chain supersaturation bridge -/

private lemma card_maxChain_eq_add_one_and_empty_mem {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n)))) :
    #M = n + 1 ∧ ∅ ∈ M := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), permMaxChain σ = M := by
    have hmem : M ∈ boolMaxChains n := mem_boolMaxChains.mpr hM
    rw [boolMaxChains_def, Finset.mem_image] at hmem
    obtain ⟨σ, _, hσ⟩ := hmem
    exact ⟨σ, hσ⟩
  subst hσ
  have hinj : Function.Injective (permPrefix σ) := fun i j hij ↦ Fin.ext (by
    have hcard := congrArg Finset.card hij
    simpa [card_permPrefix] using hcard)
  refine ⟨?_, ?_⟩
  · rw [permMaxChain_def, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · have hemp : permPrefix σ 0 = ∅ := Finset.card_eq_zero.mp (by simp)
    rw [permMaxChain_def, ← hemp]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)

private lemma not_isPosetFree_of_maxChain_card_ge {Q : Type*} [PartialOrder Q] [Finite Q]
    {n : ℕ} {ℱ : Finset (Finset (Fin n))} {M : Finset (Finset (Fin n))}
    (hM : IsChain (· ⊆ ·) (M : Set (Finset (Fin n)))) (hcard : Nat.card Q ≤ #(M ∩ ℱ)) :
    ¬ (ℱ : Set (Finset (Fin n))).IsPosetFree Q := by
  let Z := M ∩ ℱ
  have hZ : IsChain (· ⊆ ·) (Z : Set (Finset (Fin n))) :=
    hM.mono fun _ hX ↦ (Finset.mem_inter.mp hX).1
  obtain ⟨eZ, heZ⟩ := Equiv.exists_isLinearExtension_natCard Z
  have hQZ : Nat.card Q ≤ Nat.card Z := by
    change Nat.card Q ≤ Nat.card (Z : Set (Finset (Fin n)))
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact hcard
  let g₀ : Fin (Nat.card Q) → Z := fun i ↦ eZ ⟨i.1, lt_of_lt_of_le i.2 hQZ⟩
  have hg₀_inj : Function.Injective g₀ := fun i j hij ↦
    Fin.ext (congrArg (@Fin.val (Nat.card Z)) (eZ.injective hij))
  have hg₀_mono : Monotone g₀ := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hne : (g₀ i).1 ≠ (g₀ j).1 := fun heq ↦
        hlt.ne (hg₀_inj (Subtype.ext heq))
      rcases hZ (g₀ i).2 (g₀ j).2 hne with hle | hle
      · exact hle
      · have hle_idx : (⟨j.1, lt_of_lt_of_le j.2 hQZ⟩ : Fin (Nat.card Z)) ≤
            ⟨i.1, lt_of_lt_of_le i.2 hQZ⟩ := heZ.le_of_le hle
        exact absurd (show j ≤ i from hle_idx) hlt.not_ge
  let g : Fin (Nat.card Q) → ℱ := fun i ↦ ⟨(g₀ i).1, (Finset.mem_inter.mp (g₀ i).2).2⟩
  have hweak : Order.IsWeakSubposet (Fin (Nat.card Q)) (ℱ : Set (Finset (Fin n))) :=
    ⟨g, fun _ _ h ↦ hg₀_inj (Subtype.ext (congrArg (Subtype.val : ℱ → Finset (Fin n)) h)),
      fun _ _ h ↦ hg₀_mono h⟩
  rw [Set.isPosetFree_def, not_not]
  exact (isWeakSubposet_fin_natCard Q).trans hweak

private lemma not_isPosetFree_of_markedChains_param
    {Q : Type*} [PartialOrder Q] [Finite Q] (hQ : IsTreePoset Q) (hQgrad : IsGradedPoset Q)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε)
    {a n K : ℕ} (ha : 0 < a) (hn : 0 < n) (hkK : 2 * posetHeight Q ≤ K)
    {ℱ : Finset (Finset (Fin n))}
    (hK_max : ∀ M : Finset (Finset (Fin n)),
      IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) → #(M ∩ centralSubfamily α ℱ) ≤ K)
    (hℱ' : ((((posetHeight Q - 1) * a : ℕ) : ℝ) + ε) * (n.choose (n / 2) : ℝ) <
      (#(centralSubfamily α ℱ) : ℝ))
    (hcoef : ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
      ((K.choose (posetHeight Q) : ℝ) ^ 2) *
      (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) ≤ ε / (posetHeight Q : ℝ)) :
    ¬ (ℱ : Set (Finset (Fin n))).IsPosetFree Q := by
  have : Nonempty Q := hQ.nonempty
  have hk_pos : 0 < posetHeight Q := posetHeight_pos Q
  set ℱ' := centralSubfamily α ℱ
  obtain ⟨ℓ, C, hC⟩ := exists_graded_chain_cover hQ hQgrad
  have hℒ_lb := card_markedChainsIn_ge hk_pos ha hε hℱ'
  have hfact_nonneg : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
  have hℒ_card :
      ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
        ((K.choose (posetHeight Q) : ℝ) ^ 2) *
        (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) * (n.factorial : ℝ) ≤
        (#(markedChainsIn n (posetHeight Q) a ℱ') : ℝ) :=
    (mul_le_mul_of_nonneg_right hcoef hfact_nonneg).trans hℒ_lb
  have hℱ'_size : ∀ F ∈ ℱ', α * (n : ℝ) ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ (1 - α) * (n : ℝ) :=
    fun F hF ↦ (mem_centralSubfamily.mp hF).2
  obtain ⟨π, hπ_inj, hπ_mono, hπ_mem, _⟩ := exists_embedding_of_markedChains hα ha hn hQ hQgrad
    hC hℱ'_size hkK hK_max (Finset.Subset.rfl) hℒ_card
  have hℱ'_sub : (ℱ' : Set (Finset (Fin n))) ⊆ (ℱ : Set (Finset (Fin n))) :=
    fun F hF ↦ (mem_centralSubfamily.mp hF).1
  intro hfree
  exact (Set.isPosetFree_iff.mp (hfree.anti hℱ'_sub)) π hπ_inj hπ_mono |>
    fun ⟨x, hx⟩ ↦ hx (hπ_mem x)

/-! ### Corollaries 2.11 and 2.12 -/

/-- Linear-blowup supersaturation: let $P$ be a finite graded tree poset of height $k$ and size
$m$, $x \in P$, and $\varepsilon > 0$. For all sufficiently large $n$, every set system
$\mathcal{F} \subseteq 2^{[n]}$ with
$|\mathcal{F}| > ((k - 1)(2k + 2m + 1) + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$
contains a copy of $P(x, n)$ (`TreeBlowup P x n`). -/
theorem exists_treeBlowup_linear_of_card_gt {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hgrad : IsGradedPoset P) (x : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ℱ : Finset (Finset (Fin n)),
      ((((posetHeight P - 1) * (2 * posetHeight P + 2 * Nat.card P + 1) : ℕ) : ℝ) + ε) *
          (n.choose (n / 2) : ℝ) < (#ℱ : ℝ) →
        ¬ (ℱ : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x n) := by
  obtain ⟨α, hα, hH⟩ := exists_binEntropyLog2_lt (by norm_num : (0 : ℝ) < 1 / 2)
  have hH1 : binEntropyLog2 α < 1 := lt_trans hH (by norm_num)
  have htail := eventually_card_tailSubfamily_le hα hH1 (half_pos hε)
  set k := posetHeight P
  set m := Nat.card P
  set a := 2 * k + 2 * m + 1
  let c : ℝ := (a.factorial : ℝ) * α ^ (-(a : ℝ))
  let C₀ : ℝ := c * ((m + 1 : ℝ) ^ 2) * (k : ℝ)
  have hN_ev : ∀ᶠ n : ℕ in atTop,
      (2 * k ≤ n ∧ 1 ≤ n) ∧ C₀ * (2 / ε) < (n : ℝ) :=
    ((eventually_ge_atTop (2 * k)).and (eventually_ge_atTop 1)).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (C₀ * (2 / ε))))
  filter_upwards [htail, hN_ev] with n hn_tail ⟨⟨hk_le_n, hn1⟩, hn_big⟩ ℱ hℱ
  set Q := TreeBlowup P x n
  have hQ : IsTreePoset Q := isTreePoset_treeBlowup hP x hn1
  have hQgrad : IsGradedPoset Q := isGradedPoset_treeBlowup hP hgrad x hn1
  have hQ_ht : posetHeight Q = k := posetHeight_treeBlowup hP x hn1
  have hQ_card : Nat.card Q ≤ m * n ^ m := natCard_treeBlowup_le hP x hn1
  have hℱ'_gt : ((((k - 1) * a : ℕ) : ℝ) + ε / 2) * (n.choose (n / 2) : ℝ) <
      (#(centralSubfamily α ℱ) : ℝ) := by
    have hsum : (#(centralSubfamily α ℱ) : ℝ) + (#(tailSubfamily α ℱ) : ℝ) = (#ℱ : ℝ) := by
      exact_mod_cast card_centralSubfamily_add_tailSubfamily α ℱ
    have ht := hn_tail ℱ
    linarith
  have hK_max : ∀ M : Finset (Finset (Fin n)),
      IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) → #(M ∩ centralSubfamily α ℱ) ≤ n := by
    intro M hM
    obtain ⟨hMcard, hemp⟩ := card_maxChain_eq_add_one_and_empty_mem hM
    have hemp_not : ∅ ∉ centralSubfamily α ℱ := fun hmem ↦ by
      have hlo := (mem_centralSubfamily.mp hmem).2.1
      have hαn : 0 < α * (n : ℝ) := mul_pos hα.1 (Nat.cast_pos.mpr hn1)
      simp only [Finset.card_empty, Nat.cast_zero] at hlo
      linarith
    have hsub : M ∩ centralSubfamily α ℱ ⊆ M.erase ∅ := fun F hF ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hemp_not (heq ▸ (Finset.mem_inter.mp hF).2),
        (Finset.mem_inter.mp hF).1⟩
    calc #(M ∩ centralSubfamily α ℱ) ≤ #(M.erase ∅) := Finset.card_le_card hsub
      _ = #M - 1 := Finset.card_erase_of_mem hemp
      _ = n := by omega
  have hk_pos : 0 < k := @posetHeight_pos P _ _ hP.nonempty
  have hcoef : ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
      ((n.choose (posetHeight Q) : ℝ) ^ 2) *
      (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) ≤ (ε / 2) / (posetHeight Q : ℝ) := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnk : ((n.choose k : ℝ) ^ 2) ≤ (n : ℝ) ^ (2 * k) := by
      have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
      calc ((n.choose k : ℝ) ^ 2) ≤ ((n : ℝ) ^ k) ^ 2 := by gcongr
        _ = (n : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
    have hQch : (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) ≤
        (m + 1 : ℝ) ^ 2 * (n : ℝ) ^ (2 * m) := by
      have h1 : (Nat.card Q + 1).choose 2 ≤ (Nat.card Q + 1) ^ 2 := by
        simpa using Nat.choose_le_pow (Nat.card Q + 1) 2
      have h2 : (Nat.card Q + 1 : ℝ) ≤ (m + 1 : ℝ) * (n : ℝ) ^ m := by
        have h3 : (Nat.card Q + 1 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ m + 1 := by
          exact_mod_cast Nat.succ_le_succ hQ_card
        have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ m :=
          one_le_pow₀ (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))
        nlinarith
      calc (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) ≤ (Nat.card Q + 1 : ℝ) ^ 2 := by exact_mod_cast h1
        _ ≤ ((m + 1 : ℝ) * (n : ℝ) ^ m) ^ 2 := by gcongr
        _ = (m + 1 : ℝ) ^ 2 * (n : ℝ) ^ (2 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 2]
    have ha_eq : (n : ℝ) ^ a = (n : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * m) * (n : ℝ) := by
      dsimp [a]; rw [pow_add, pow_add, pow_one]
    have hlhs_le : ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
        ((n.choose k : ℝ) ^ 2) * (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) ≤
        (c * (m + 1 : ℝ) ^ 2) / (n : ℝ) := by
      have hdiv_nn : 0 ≤ c / (n : ℝ) ^ a :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hα.1.le _)) (by positivity)
      calc ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
            ((n.choose k : ℝ) ^ 2) * (((Nat.card Q + 1).choose 2 : ℕ) : ℝ)
          ≤ (c / (n : ℝ) ^ a) * (n : ℝ) ^ (2 * k) * ((m + 1 : ℝ) ^ 2 * (n : ℝ) ^ (2 * m)) := by
              gcongr
        _ = (c * (m + 1 : ℝ) ^ 2) / (n : ℝ) := by
              rw [ha_eq]; field_simp [hnR.ne']
    have hinv_le : (c * (m + 1 : ℝ) ^ 2) / (n : ℝ) ≤ (ε / 2) / (k : ℝ) := by
      rw [div_le_div_iff₀ hnR (Nat.cast_pos.mpr hk_pos)]
      have : C₀ < (n : ℝ) * (ε / 2) := by
        have h2e : (0 : ℝ) < ε / 2 := half_pos hε
        rw [show C₀ * (2 / ε) = C₀ / (ε / 2) by ring] at hn_big
        exact (div_lt_iff₀ h2e).mp hn_big
      dsimp [C₀] at this
      linarith
    rw [hQ_ht]
    exact hlhs_le.trans hinv_le
  exact not_isPosetFree_of_markedChains_param hQ hQgrad hα (half_pos hε)
    (by dsimp [a]; omega) hn1 (hQ_ht ▸ hk_le_n) hK_max (hQ_ht ▸ hℱ'_gt) hcoef

/-- Logarithmic-blowup supersaturation: let $P$ be a finite graded tree poset of height $k$,
$x \in P$, and $\varepsilon > 0$. For all sufficiently large $n$, every set system
$\mathcal{F} \subseteq 2^{[n]}$ with
$|\mathcal{F}| > (k - 1 + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$
contains a copy of $P(x, \lfloor \log n \rfloor)$ (`TreeBlowup P x ⌊Real.log n⌋₊`). -/
theorem exists_treeBlowup_log_of_card_gt {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hgrad : IsGradedPoset P) (x : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ℱ : Finset (Finset (Fin n)),
      (((posetHeight P - 1 : ℕ) : ℝ) + ε) * (n.choose (n / 2) : ℝ) < (#ℱ : ℝ) →
        ¬ (ℱ : Set (Finset (Fin n))).IsPosetFree (TreeBlowup P x ⌊Real.log (n : ℝ)⌋₊) := by
  obtain ⟨α, hα, hH⟩ := exists_binEntropyLog2_lt (by norm_num : (0 : ℝ) < 1 / 2)
  have hH1 : binEntropyLog2 α < 1 := lt_trans hH (by norm_num)
  have htail := eventually_card_tailSubfamily_le hα hH1 (half_pos hε)
  set k := posetHeight P
  set m := Nat.card P
  have : Nonempty P := hP.nonempty
  have hm_pos : 1 ≤ m := Nat.card_pos
  have hk_le_m : k ≤ m := posetHeight_le_natCard P
  have hk_pos : 1 ≤ k := posetHeight_pos P
  let deg : ℕ := m * (2 * k + 2)
  let c : ℝ := α ^ (-1 : ℝ)
  let M₀ : ℝ := c * 4 * ((m : ℝ) ^ (2 * k + 2)) * (k : ℝ)
  have hlim_log : Tendsto (fun n : ℕ ↦ M₀ * (Real.log (n : ℝ) ^ deg / (n : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 deg one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (tendsto_const_nhds (x := M₀)).mul h0
  have hlog_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ ⌊Real.log (n : ℝ)⌋₊ :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ))).mono fun n hn ↦ Nat.le_floor hn
  have hsmall : ∀ᶠ n : ℕ in atTop, M₀ * (Real.log (n : ℝ) ^ deg / (n : ℝ)) ≤ ε / 2 :=
    (hlim_log.eventually (gt_mem_nhds (half_pos hε))).mono fun n hn ↦ hn.le
  filter_upwards [htail, hlog_ge2, hsmall, eventually_ge_atTop 1] with
    n hn_tail ht_ge2 hcoef_small hn1 ℱ hℱ
  set t := ⌊Real.log (n : ℝ)⌋₊
  have ht_pos : 0 < t := by omega
  set Q := TreeBlowup P x t
  have hQ : IsTreePoset Q := isTreePoset_treeBlowup hP x ht_pos
  have hQgrad : IsGradedPoset Q := isGradedPoset_treeBlowup hP hgrad x ht_pos
  have hQ_ht : posetHeight Q = k := posetHeight_treeBlowup hP x ht_pos
  have hQ_card : Nat.card Q ≤ m * t ^ m := natCard_treeBlowup_le hP x ht_pos
  set K := m * t ^ m
  have hK_ge : 2 * k ≤ K := by
    have htp : 2 ≤ t ^ m :=
      calc 2 ≤ t := ht_ge2
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ m := Nat.pow_le_pow_right ht_pos hm_pos
    calc 2 * k ≤ 2 * m := Nat.mul_le_mul_left 2 hk_le_m
      _ = m * 2 := mul_comm 2 m
      _ ≤ m * t ^ m := Nat.mul_le_mul_left m htp
  have hℱ'_gt : ((((k - 1) * 1 : ℕ) : ℝ) + ε / 2) * (n.choose (n / 2) : ℝ) <
      (#(centralSubfamily α ℱ) : ℝ) := by
    have hsum : (#(centralSubfamily α ℱ) : ℝ) + (#(tailSubfamily α ℱ) : ℝ) = (#ℱ : ℝ) := by
      exact_mod_cast card_centralSubfamily_add_tailSubfamily α ℱ
    have ht := hn_tail ℱ
    simp only [mul_one] at hℱ ⊢
    linarith
  by_cases hchain : ∃ M : Finset (Finset (Fin n)),
      IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) ∧ K < #(M ∩ centralSubfamily α ℱ)
  · obtain ⟨M, hM, hMgt⟩ := hchain
    have hsub : (centralSubfamily α ℱ : Set (Finset (Fin n))) ⊆ (ℱ : Set (Finset (Fin n))) :=
      fun F hF ↦ (mem_centralSubfamily.mp hF).1
    intro hfree
    exact not_isPosetFree_of_maxChain_card_ge hM.1 (le_trans hQ_card hMgt.le) (hfree.anti hsub)
  · push Not at hchain
    have hcoef : (((1 : ℕ).factorial : ℝ) * α ^ (-(1 : ℕ) : ℝ) / (n : ℝ) ^ 1) *
        ((K.choose (posetHeight Q) : ℝ) ^ 2) *
        (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) ≤ (ε / 2) / (posetHeight Q : ℝ) := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hK1 : 1 ≤ K := by omega
      have hKc : ((K.choose k : ℝ) ^ 2) ≤ (K : ℝ) ^ (2 * k) := by
        have h1 : (K.choose k : ℝ) ≤ (K : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow K k
        calc ((K.choose k : ℝ) ^ 2) ≤ ((K : ℝ) ^ k) ^ 2 := by gcongr
          _ = (K : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
      have hQch : (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
        have h1 : (Nat.card Q + 1).choose 2 ≤ (Nat.card Q + 1) ^ 2 := by
          simpa using Nat.choose_le_pow (Nat.card Q + 1) 2
        have h2 : Nat.card Q + 1 ≤ 2 * K := by omega
        calc (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) ^ 2 := by
              exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 2)
          _ = 4 * (K : ℝ) ^ 2 := by push_cast; ring
      have ht_le_log : (t : ℝ) ≤ Real.log (n : ℝ) :=
        Nat.floor_le (Real.log_nonneg (by exact_mod_cast hn1))
      have hK_pow : (K : ℝ) ^ (2 * k + 2) ≤ (m : ℝ) ^ (2 * k + 2) * Real.log (n : ℝ) ^ deg := by
        have hK_eq : (K : ℝ) = (m : ℝ) * (t : ℝ) ^ m := by push_cast [K]; rfl
        have htp_nn : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
        rw [hK_eq, mul_pow, ← pow_mul, show m * (2 * k + 2) = deg from rfl]
        gcongr
      have hc_nn : 0 ≤ c := Real.rpow_nonneg hα.1.le _
      have hlhs : (((1 : ℕ).factorial : ℝ) * α ^ (-(1 : ℕ) : ℝ) / (n : ℝ) ^ 1) *
          ((K.choose k : ℝ) ^ 2) * (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) * (k : ℝ) ≤
          M₀ * (Real.log (n : ℝ) ^ deg / (n : ℝ)) := by
        have hpow_add : (K : ℝ) ^ (2 * k) * (K : ℝ) ^ 2 = (K : ℝ) ^ (2 * k + 2) := by
          rw [pow_add]
        calc (((1 : ℕ).factorial : ℝ) * α ^ (-(1 : ℕ) : ℝ) / (n : ℝ) ^ 1) *
              ((K.choose k : ℝ) ^ 2) * (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) * (k : ℝ)
            ≤ (c / (n : ℝ)) * (K : ℝ) ^ (2 * k) * (4 * (K : ℝ) ^ 2) * (k : ℝ) := by
                simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
                gcongr
          _ = (c * 4 * (k : ℝ)) * ((K : ℝ) ^ (2 * k + 2) / (n : ℝ)) := by
                rw [← hpow_add]; ring
          _ ≤ (c * 4 * (k : ℝ)) *
                (((m : ℝ) ^ (2 * k + 2) * Real.log (n : ℝ) ^ deg) / (n : ℝ)) := by gcongr
          _ = M₀ * (Real.log (n : ℝ) ^ deg / (n : ℝ)) := by dsimp [M₀]; ring
      rw [hQ_ht, le_div_iff₀ (Nat.cast_pos.mpr hk_pos)]
      exact hlhs.trans hcoef_small
    exact not_isPosetFree_of_markedChains_param hQ hQgrad hα (half_pos hε)
      Nat.one_pos hn1 (hQ_ht ▸ hK_ge) hchain (hQ_ht ▸ hℱ'_gt) (by simpa using hcoef)

/-! ### Theorem 1.2 and Conjecture 1.1 for tree posets -/

/-- Lower bound on the union of $k - 1$ central consecutive layers of $2^{[n]}$ relative to
$(k - 1)\binom{n}{\lfloor n / 2 \rfloor}$ for $1 \le k$ and $4k \le n$. -/
theorem card_consecutiveLayers_ge_sub_error (n k : ℕ) (hk : 1 ≤ k) (hn : 4 * k ≤ n) :
    (((k - 1 : ℕ) : ℝ) - 4 * ((k : ℝ) ^ 3) / (n : ℝ)) * (n.choose (n / 2) : ℝ) ≤
      (#(consecutiveLayers n (n / 2) (k - 1)) : ℝ) := by
  have hchoose_step : ∀ (i : ℕ), i < k →
      (1 - 4 * (k : ℝ) / (n : ℝ)) ^ i * (n.choose (n / 2) : ℝ) ≤
        (n.choose (n / 2 + i) : ℝ) := by
    intro i hi
    induction i with
    | zero => simp
    | succ j ih =>
      have hj : j < k := Nat.lt_of_succ_lt hi
      have hsucc : (n.choose (n / 2 + j + 1) : ℝ) * ((n / 2 + j + 1 : ℕ) : ℝ) =
          (n.choose (n / 2 + j) : ℝ) * ((n - (n / 2 + j) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq n (n / 2 + j)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := by omega
        exact Nat.cast_pos.mpr this
      have hden_pos : (0 : ℝ) < ((n / 2 + j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hle_n : n / 2 + j ≤ n := by omega
      have hrat : 1 - 4 * (k : ℝ) / (n : ℝ) ≤
          ((n - (n / 2 + j) : ℕ) : ℝ) / ((n / 2 + j + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hden_pos]
        have hsub : ((n - (n / 2 + j) : ℕ) : ℝ) = (n : ℝ) - ((n / 2 : ℕ) : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub hle_n]; push_cast; ring
        have hhalf1 : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.mul_div_le n 2
        have hhalf2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
          have := Nat.div_add_mod n 2
          have hm : n % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt n (by norm_num))
          exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
        have hnum_ge : (n : ℝ) ≤ 2 * ((n / 2 + j + 1 : ℕ) : ℝ) := by
          have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := hhalf2
          push_cast; linarith
        have hhalf_le : 1 / 2 ≤ ((n / 2 + j + 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hn_pos]; linarith
        have h2k_le : 2 * (k : ℝ) ≤ 4 * (k : ℝ) * (((n / 2 + j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        have hjR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
        have h1 : (1 - 4 * (k : ℝ) / (n : ℝ)) * ((n / 2 + j + 1 : ℕ) : ℝ) =
            ((n / 2 : ℕ) : ℝ) + (j : ℝ) + 1 -
              4 * (k : ℝ) * (((n / 2 + j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          push_cast; ring
        rw [h1, hsub]
        linarith
      have hfactor_nn : 0 ≤ 1 - 4 * (k : ℝ) / (n : ℝ) := by
        have hk4 : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [sub_nonneg, div_le_one hn_pos]; exact hk4
      have hpow_step : (1 - 4 * (k : ℝ) / (n : ℝ)) ^ (j + 1) * (n.choose (n / 2) : ℝ) =
          (1 - 4 * (k : ℝ) / (n : ℝ)) *
            ((1 - 4 * (k : ℝ) / (n : ℝ)) ^ j * (n.choose (n / 2) : ℝ)) := by
        rw [pow_succ']; ring
      rw [hpow_step]
      have hle_mul := mul_le_mul hrat (ih hj)
        (mul_nonneg (pow_nonneg hfactor_nn j) (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
      refine hle_mul.trans_eq ?_
      rw [add_assoc (n / 2) j 1]
      have hdiv : ((n - (n / 2 + j) : ℕ) : ℝ) / ((n / 2 + j + 1 : ℕ) : ℝ) *
          (n.choose (n / 2 + j) : ℝ) = (n.choose (n / 2 + j + 1) : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_iff hden_pos.ne', mul_comm, hsucc]
      exact hdiv
  have hbernoulli : ∀ (i : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 → 1 - (i : ℝ) * x ≤ (1 - x) ^ i := by
    intro i x hx0 hx1
    induction i with
    | zero => simp
    | succ j ih =>
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hstep : (1 - (j : ℝ) * x) * (1 - x) ≤ (1 - x) ^ (j + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih h1x
      have hid : 1 - ((j + 1 : ℕ) : ℝ) * x = (1 - (j : ℝ) * x) * (1 - x) - (j : ℝ) * x ^ 2 := by
        push_cast; ring
      have hjx2 : 0 ≤ (j : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg j) (sq_nonneg x)
      linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx0 : 0 ≤ 4 * (k : ℝ) / (n : ℝ) := div_nonneg (by positivity) hn_pos.le
  have hx1 : 4 * (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have hterm : ∀ i ∈ Finset.range (k - 1),
      (1 - 4 * (k : ℝ) ^ 2 / (n : ℝ)) * (n.choose (n / 2) : ℝ) ≤ (n.choose (n / 2 + i) : ℝ) := by
    intro i hi
    have hik : i < k - 1 := Finset.mem_range.mp hi
    have hi_le : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : i ≤ k)
    have hbern := hbernoulli i hx0 hx1
    have hmul_le : 1 - 4 * (k : ℝ) ^ 2 / (n : ℝ) ≤ 1 - (i : ℝ) * (4 * (k : ℝ) / (n : ℝ)) := by
      have : (i : ℝ) * (4 * (k : ℝ) / (n : ℝ)) ≤ 4 * (k : ℝ) ^ 2 / (n : ℝ) := by
        rw [show 4 * (k : ℝ) ^ 2 / (n : ℝ) = (k : ℝ) * (4 * (k : ℝ) / (n : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hi_le hx0
      linarith
    have hch_nn : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right (hmul_le.trans hbern) hch_nn).trans
      (hchoose_step i (by omega))
  calc (((k - 1 : ℕ) : ℝ) - 4 * ((k : ℝ) ^ 3) / (n : ℝ)) * (n.choose (n / 2) : ℝ)
      = ((k - 1 : ℕ) : ℝ) * ((1 - 4 * (k : ℝ) ^ 2 / (n : ℝ)) * (n.choose (n / 2) : ℝ)) -
          (4 * (k : ℝ) ^ 3 / (n : ℝ) - ((k - 1 : ℕ) : ℝ) * (4 * (k : ℝ) ^ 2 / (n : ℝ))) *
            (n.choose (n / 2) : ℝ) := by ring
    _ ≤ ((k - 1 : ℕ) : ℝ) * ((1 - 4 * (k : ℝ) ^ 2 / (n : ℝ)) * (n.choose (n / 2) : ℝ)) := by
          have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          have hrem : 0 ≤ 4 * (k : ℝ) ^ 3 / (n : ℝ) -
              ((k - 1 : ℕ) : ℝ) * (4 * (k : ℝ) ^ 2 / (n : ℝ)) := by
            rw [show 4 * (k : ℝ) ^ 3 / (n : ℝ) = (k : ℝ) * (4 * (k : ℝ) ^ 2 / (n : ℝ)) by ring]
            have hfrac_nn : 0 ≤ 4 * (k : ℝ) ^ 2 / (n : ℝ) := div_nonneg (by positivity) hn_pos.le
            nlinarith
          have : 0 ≤ (4 * (k : ℝ) ^ 3 / (n : ℝ) -
              ((k - 1 : ℕ) : ℝ) * (4 * (k : ℝ) ^ 2 / (n : ℝ))) * (n.choose (n / 2) : ℝ) :=
            mul_nonneg hrem (Nat.cast_nonneg _)
          linarith
    _ = ∑ _i ∈ Finset.range (k - 1), (1 - 4 * (k : ℝ) ^ 2 / (n : ℝ)) * (n.choose (n / 2) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range (k - 1), (n.choose (n / 2 + i) : ℝ) := Finset.sum_le_sum hterm
    _ = (#(consecutiveLayers n (n / 2) (k - 1)) : ℝ) := by
          rw [card_consecutiveLayers]; push_cast; rfl

/-- Extremal number of a finite tree poset $P$ of height $k$: there exists $C \ge 0$ such that
for all $n > 0$, $|\mathrm{La}(n, P) - (k - 1)\binom{n}{\lfloor n / 2 \rfloor}|$ is at most
$(C / n)\binom{n}{\lfloor n / 2 \rfloor}$. -/
theorem bukh_posetEx_treePoset {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      |(Finset.posetEx n P : ℝ) -
          ((posetHeight P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ)| ≤
        (C / (n : ℝ)) * (n.choose (n / 2) : ℝ) := by
  have : Nonempty P := hP.nonempty
  set k := posetHeight P
  have hk_pos : 1 ≤ k := posetHeight_pos P
  obtain ⟨Q, _, _, hQ, hQgrad, hQ_ht, ⟨embPQ⟩, _⟩ := exists_graded_tree_extension hP
  have : Nonempty Q := hQ.nonempty
  obtain ⟨α, hα, hH⟩ := exists_binEntropyLog2_lt (by norm_num : (0 : ℝ) < 1 / 2)
  have hα_pos : 0 < α := hα.1
  have hH1 : binEntropyLog2 α < 1 := lt_trans hH (by norm_num)
  have htail := eventually_nat_mul_card_tailSubfamily_le hα hH1
  rw [Filter.eventually_atTop] at htail
  obtain ⟨N₀, hN₀⟩ := htail
  set K := max (2 * k) (Nat.card Q)
  have hQ_poset_free : ∀ n : ℕ, Finset.posetEx n P ≤ Finset.posetEx n Q := fun n ↦
    Finset.posetEx_mono_poset n ⟨embPQ, embPQ.injective, embPQ.monotone⟩
  let C₁ : ℝ := (k : ℝ) * (α ^ (-1 : ℝ)) * ((K.choose k : ℝ) ^ 2) *
      (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ (k : ℝ) * (α ^ (-1 : ℝ)) * ((K.choose k : ℝ) ^ 2) *
        (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) := by positivity
    linarith
  have hupper_tail : ∀ n : ℕ, max N₀ 1 ≤ n →
      (Finset.posetEx n Q : ℝ) ≤ (((k - 1 : ℕ) : ℝ) + C₁ / (n : ℝ)) * (n.choose (n / 2) : ℝ) := by
    intro n hn
    obtain ⟨ℱ, hℱfree, hℱcard⟩ := Finset.exists_isPosetFree_card_eq_posetEx n Q
    rw [← hℱcard]
    have hℱ'_le : (#(centralSubfamily α ℱ) : ℝ) ≤
        (((k - 1 : ℕ) : ℝ) + (C₁ - 1) / (n : ℝ)) * (n.choose (n / 2) : ℝ) := by
      by_contra! hgt
      have hK_max : ∀ M : Finset (Finset (Fin n)),
          IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) → #(M ∩ centralSubfamily α ℱ) ≤ K := by
        intro M hM
        by_contra! hMgt
        have hsub : (centralSubfamily α ℱ : Set (Finset (Fin n))) ⊆ (ℱ : Set (Finset (Fin n))) :=
          fun F hF ↦ (mem_centralSubfamily.mp hF).1
        have hle_Q : Nat.card Q ≤ #(M ∩ centralSubfamily α ℱ) :=
          le_trans (le_max_right (2 * k) (Nat.card Q)) hMgt.le
        exact not_isPosetFree_of_maxChain_card_ge hM.1 hle_Q (hℱfree.anti hsub)
      have hn1 : 0 < n := by omega
      have hε₁_pos : 0 < (C₁ - 1) / (n : ℝ) := by
        have hkQ_le : k ≤ K := by
          calc k = posetHeight Q := hQ_ht.symm
            _ ≤ Nat.card Q := posetHeight_le_natCard Q
            _ ≤ K := le_max_right _ _
        have hKc : 0 < K.choose k := Nat.choose_pos hkQ_le
        have hQch : 0 < (Nat.card Q + 1).choose 2 := by
          have : 1 ≤ Nat.card Q := @Nat.card_pos Q hQ.nonempty _
          exact Nat.choose_pos (by omega)
        have hαinv : 0 < α ^ (-1 : ℝ) := Real.rpow_pos_of_pos hα.1 _
        have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hnum : 0 < (k : ℝ) * (α ^ (-1 : ℝ)) * ((K.choose k : ℝ) ^ 2) *
            (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) := by positivity
        dsimp [C₁]; exact div_pos (by linarith) hnR
      have hcoef : (((1 : ℕ).factorial : ℝ) * α ^ (-(1 : ℕ) : ℝ) / (n : ℝ) ^ 1) *
          ((K.choose (posetHeight Q) : ℝ) ^ 2) *
          (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) ≤ ((C₁ - 1) / (n : ℝ)) / (posetHeight Q : ℝ) := by
        rw [hQ_ht]
        have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
        simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
        dsimp [C₁]
        rw [show (k : ℝ) * α ^ (-1 : ℝ) * (K.choose k : ℝ) ^ 2 *
            (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) + 1 - 1 =
            (k : ℝ) * α ^ (-1 : ℝ) * (K.choose k : ℝ) ^ 2 *
            (((Nat.card Q + 1).choose 2 : ℕ) : ℝ) by ring]
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
        dsimp only [k] at hk_ne ⊢
        exact le_of_eq (by field_simp [hk_ne, hn_ne])
      have hℱ'_hyp : ((((posetHeight Q - 1) * 1 : ℕ) : ℝ) + (C₁ - 1) / (n : ℝ)) *
          (n.choose (n / 2) : ℝ) < (#(centralSubfamily α ℱ) : ℝ) := by
        simpa [hQ_ht] using hgt
      exact not_isPosetFree_of_markedChains_param hQ hQgrad hα hε₁_pos Nat.one_pos hn1
        (hQ_ht ▸ le_max_left (2 * k) (Nat.card Q)) hK_max hℱ'_hyp (by simpa using hcoef) hℱfree
    have htail_le : (#(tailSubfamily α ℱ) : ℝ) ≤ (1 / (n : ℝ)) * (n.choose (n / 2) : ℝ) := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 := hN₀ n (le_trans (le_max_left N₀ 1) hn) ℱ
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hnR]
      linarith
    have hsum : (#ℱ : ℝ) = (#(centralSubfamily α ℱ) : ℝ) + (#(tailSubfamily α ℱ) : ℝ) := by
      exact_mod_cast (card_centralSubfamily_add_tailSubfamily α ℱ).symm
    rw [hsum]
    linarith [show (((k - 1 : ℕ) : ℝ) + (C₁ - 1) / (n : ℝ)) * (n.choose (n / 2) : ℝ) +
        (1 / (n : ℝ)) * (n.choose (n / 2) : ℝ) =
        (((k - 1 : ℕ) : ℝ) + C₁ / (n : ℝ)) * (n.choose (n / 2) : ℝ) by ring]
  let N := max (max N₀ 1) (4 * k)
  let C : ℝ := max (max C₁ (4 * (k : ℝ) ^ 3)) (((N : ℝ) + 1 + (k : ℝ)) * (N : ℝ))
  have hC_nn : 0 ≤ C := le_trans hC₁_pos.le (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_nn, fun n hn ↦ ?_⟩
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hch_nn : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  by_cases hn_big : N ≤ n
  · have hup1 : (Finset.posetEx n P : ℝ) ≤
        (((k - 1 : ℕ) : ℝ) + C₁ / (n : ℝ)) * (n.choose (n / 2) : ℝ) :=
      (Nat.cast_le.mpr (hQ_poset_free n)).trans (hupper_tail n (le_trans (le_max_left _ _) hn_big))
    have hup : (Finset.posetEx n P : ℝ) - ((k - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) ≤
        (C / (n : ℝ)) * (n.choose (n / 2) : ℝ) := by
      have hC1 : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
      have : (C₁ / (n : ℝ)) * (n.choose (n / 2) : ℝ) ≤ (C / (n : ℝ)) * (n.choose (n / 2) : ℝ) :=
        by gcongr
      linarith
    have hlow_layers : (#(consecutiveLayers n (n / 2) (k - 1)) : ℝ) ≤ (Finset.posetEx n P : ℝ) := by
      exact_mod_cast Finset.card_le_posetEx
        (isPosetFree_consecutiveLayers_of_le_posetLayerIndex
          (posetHeight_sub_one_le_posetLayerIndex P) n (n / 2))
    have hlow_calc :=
      card_consecutiveLayers_ge_sub_error n k hk_pos (le_trans (le_max_right _ _) hn_big)
    have hlow : -((C / (n : ℝ)) * (n.choose (n / 2) : ℝ)) ≤
        (Finset.posetEx n P : ℝ) - ((k - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) := by
      have hk3 : 4 * (k : ℝ) ^ 3 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      have hdiv : (4 * (k : ℝ) ^ 3 / (n : ℝ)) * (n.choose (n / 2) : ℝ) ≤
          (C / (n : ℝ)) * (n.choose (n / 2) : ℝ) := by gcongr
      linarith
    exact ⟨hlow, hup⟩
  · have hn_lt : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n ≤ N)
    have hposet_le : (Finset.posetEx n P : ℝ) ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by
      obtain ⟨ℱ, _, hℱcard⟩ := Finset.exists_isPosetFree_card_eq_posetEx n P
      have hsub : #ℱ ≤ 2 ^ n := by
        simpa [Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ ℱ
      have h1 : (Finset.posetEx n P : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hℱcard ▸ hsub
      have h2 : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by
        exact_mod_cast Finset.two_pow_le_succ_mul_choose_half n
      exact h1.trans h2
    have hC_ge : ((N : ℝ) + 1 + (k : ℝ)) * (N : ℝ) ≤ C := le_max_right _ _
    have hbound : ((n : ℝ) + 1 + (k : ℝ)) * (n : ℝ) ≤ C := by
      have h1 : (n : ℝ) + 1 + (k : ℝ) ≤ (N : ℝ) + 1 + (k : ℝ) := by linarith
      exact (mul_le_mul h1 hn_lt hnR.le (by positivity)).trans hC_ge
    have hratio : (n : ℝ) + 1 + (k : ℝ) ≤ C / (n : ℝ) := (le_div_iff₀ hnR).mpr hbound
    have hk_le_rat : ((k - 1 : ℕ) : ℝ) ≤ C / (n : ℝ) := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    have hup_rat : (n : ℝ) + 1 ≤ C / (n : ℝ) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    constructor
    · have h0 : (0 : ℝ) ≤ (Finset.posetEx n P : ℝ) := Nat.cast_nonneg _
      have h1 : ((k - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) ≤
          (C / (n : ℝ)) * (n.choose (n / 2) : ℝ) := mul_le_mul_of_nonneg_right hk_le_rat hch_nn
      linarith
    · have h0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) hch_nn
      have h1 : ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) ≤
          (C / (n : ℝ)) * (n.choose (n / 2) : ℝ) := mul_le_mul_of_nonneg_right hup_rat hch_nn
      linarith

/-- The Katona–Tarjan extremal poset density property (`KatonaTarjanConjectureFor P`) holds for
every finite tree poset $P$. -/
theorem katonaTarjanConjectureFor_of_isTreePoset {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) :
    KatonaTarjanConjectureFor P := by
  rw [katonaTarjanConjectureFor_iff, Finset.hasPosetAsymptoticDensity_iff,
    posetLayerIndex_eq_posetHeight_sub_one_of_isTreePoset hP]
  obtain ⟨C, _, hC⟩ := bukh_posetEx_treePoset hP
  let L : ℝ := ((posetHeight P - 1 : ℕ) : ℝ)
  have hlim_err : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ L - C / (n : ℝ)) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.sub hlim_err
  have hhi : Tendsto (fun n : ℕ ↦ L + C / (n : ℝ)) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.add hlim_err
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  · have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have h1 := (abs_le.mp (hC n hn)).1
    have h2 := div_le_div_of_nonneg_right h1 hch_pos.le
    rw [sub_div, neg_div, mul_div_cancel_right₀ _ hch_pos.ne',
      mul_div_cancel_right₀ _ hch_pos.ne'] at h2
    linarith
  · have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have h1 := (abs_le.mp (hC n hn)).2
    have h2 := div_le_div_of_nonneg_right h1 hch_pos.le
    rw [sub_div, mul_div_cancel_right₀ _ hch_pos.ne', mul_div_cancel_right₀ _ hch_pos.ne'] at h2
    linarith

/-- Multiplicative $(1 + o(1))$ asymptotic formula for the extremal number of a finite tree
poset $P$ of height $k$: there exists $o(n) \to 0$ such that for all $n$,
$\mathrm{La}(n, P) = (k - 1)\binom{n}{\lfloor n / 2 \rfloor}(1 + o(n))$. -/
theorem katonaTarjanConjectureFor_isTreePoset_mul_one_add {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ n : ℕ, (Finset.posetEx n P : ℝ) =
        ((posetHeight P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (1 + o n) := by
  have he_eq := posetLayerIndex_eq_posetHeight_sub_one_of_isTreePoset hP
  by_cases he0 : posetLayerIndex P = 0
  · have hk1 : posetHeight P = 1 := by
      have : Nonempty P := hP.nonempty
      have hpos := posetHeight_pos P
      omega
    have hsub : Subsingleton P := by
      rw [subsingleton_iff]
      intro a b
      by_contra hne
      obtain ⟨w, _⟩ := hP.existsUnique_path a b
      cases w with
      | nil => exact hne rfl
      | @cons _ c _ hadj _ =>
        have hch : IsChain (· ≤ ·) ({a, c} : Set P) := fun x hx y hy hxy ↦ by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact (SimpleGraph.hasse_adj.mp hadj).elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)
          · exact (SimpleGraph.hasse_adj.mp hadj).elim (fun h ↦ Or.inr h.le) (fun h ↦ Or.inl h.le)
          · exact absurd rfl hxy
        have hne_ac : a ≠ c := (SimpleGraph.hasse P).ne_of_adj hadj
        have hcard : ({a, c} : Set P).ncard = 2 := Set.ncard_pair hne_ac
        have hle := ncard_le_posetHeight_of_isChain hch
        omega
    let u : Unique P := uniqueOfSubsingleton hP.nonempty.some
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun n ↦ ?_⟩
    rw [@Finset.posetEx_unique n P _ u, hk1]
    simp
  · have he1 : 1 ≤ posetLayerIndex P := Nat.pos_of_ne_zero he0
    simpa [he_eq] using
      (katonaTarjanConjectureFor_iff_exists_mul_one_add P he1).mp
        (katonaTarjanConjectureFor_of_isTreePoset hP)

private noncomputable def finsetToEventuallyMonotoneZ (N : ℕ) (F : Finset (Fin (2 * N))) :
    Order.EventuallyMonotoneZ :=
  Order.EventuallyMonotoneZ.mk
    (fun z : ℤ ↦
      if -(N : ℤ) ≤ z ∧ z < (N : ℤ) then
        if h : (z + (N : ℤ)).toNat < 2 * N then
          if ⟨(z + (N : ℤ)).toNat, h⟩ ∈ F then 1 else 0
        else 0
      else if 0 ≤ z then 1 else 0)
    (by
      rw [Order.isEventuallyMonotoneZ_iff_finite_ne]
      refine (Finset.finite_toSet (Finset.Ico (-(N : ℤ)) (N : ℤ))).subset fun z hz ↦ ?_
      rw [Set.mem_ofPred_eq] at hz
      rw [Finset.mem_coe, Finset.mem_Ico]
      by_contra hnot
      exact hz (by simp [hnot]))

private theorem finsetToEventuallyMonotoneZ_strictMono (N : ℕ) :
    StrictMono (finsetToEventuallyMonotoneZ N) := by
  intro F G hFG
  rw [Order.EventuallyMonotoneZ.lt_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [finsetToEventuallyMonotoneZ, Order.EventuallyMonotoneZ.mk_apply]
    split_ifs with hz hlt hF hG
    · exact le_rfl
    · exact False.elim (hG (hFG.subset hF))
    · decide
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  · obtain ⟨j, hjG, hjF⟩ := Finset.not_subset.mp hFG.not_subset
    refine ⟨(j.1 : ℤ) - (N : ℤ), ?_⟩
    have hj_bounds : -(N : ℤ) ≤ (j.1 : ℤ) - (N : ℤ) ∧ (j.1 : ℤ) - (N : ℤ) < (N : ℤ) := by
      have := j.2; omega
    have hj_lt : ((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat < 2 * N := by omega
    have hj_idx :
        (⟨((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat, hj_lt⟩ : Fin (2 * N)) = j :=
      Fin.ext (by simp)
    have hmemF :
        (⟨((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat, hj_lt⟩ : Fin (2 * N)) ∉ F := by
      simpa [hj_idx] using hjF
    have hmemG :
        (⟨((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat, hj_lt⟩ : Fin (2 * N)) ∈ G := by
      simpa [hj_idx] using hjG
    simp only [finsetToEventuallyMonotoneZ, Order.EventuallyMonotoneZ.mk_apply,
      hj_bounds, and_self, ↓reduceIte, hj_lt, ↓reduceDIte, hmemF, hmemG]
    decide

private theorem finsetToEventuallyMonotoneZ_rank (N : ℕ) (F : Finset (Fin (2 * N))) :
    (finsetToEventuallyMonotoneZ N F).rank = (F.card : ℤ) - (N : ℤ) := by
  let s : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
  have hs : ∀ z : ℤ, z ∉ s →
      finsetToEventuallyMonotoneZ N F z = Order.EventuallyMonotoneZ.baseStep z := fun z hz ↦ by
    have hz' : ¬(-(N : ℤ) ≤ z ∧ z < (N : ℤ)) := fun h ↦ hz (Finset.mem_Ico.mpr h)
    simp only [finsetToEventuallyMonotoneZ, Order.EventuallyMonotoneZ.mk_apply,
      Order.EventuallyMonotoneZ.baseStep_apply, hz', ↓reduceIte]
  rw [Order.EventuallyMonotoneZ.rank_def,
    Order.EventuallyMonotoneZ.relSum_eq_sum (g := Order.EventuallyMonotoneZ.baseStep) hs]
  let e : Fin (2 * N) ≃ s :=
    { toFun := fun j ↦ ⟨(j.1 : ℤ) - (N : ℤ), Finset.mem_Ico.mpr (by have := j.2; omega)⟩
      invFun := fun z ↦ ⟨(z.1 + (N : ℤ)).toNat, by
        have := Finset.mem_Ico.mp z.2; omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun z ↦ Subtype.ext (by
        have := Finset.mem_Ico.mp z.2; dsimp; rw [Int.toNat_of_nonneg (by omega)]; ring) }
  have hsumF : (∑ z ∈ s, (finsetToEventuallyMonotoneZ N F z : ℤ)) = (F.card : ℤ) := by
    rw [← Finset.sum_coe_sort s,
      ← Equiv.sum_comp e (fun z : s ↦ (finsetToEventuallyMonotoneZ N F z.1 : ℤ))]
    have hterm : ∀ j : Fin (2 * N),
        (finsetToEventuallyMonotoneZ N F (e j).1 : ℤ) = if j ∈ F then 1 else 0 := fun j ↦ by
      have hj_bounds : -(N : ℤ) ≤ (e j).1 ∧ (e j).1 < (N : ℤ) :=
        Finset.mem_Ico.mp (e j).2
      have hj_lt : ((e j).1 + (N : ℤ)).toNat < 2 * N := by omega
      have hj_idx :
          (⟨((e j).1 + (N : ℤ)).toNat, hj_lt⟩ : Fin (2 * N)) = j :=
        Fin.ext (by dsimp [e]; omega)
      simp only [finsetToEventuallyMonotoneZ, Order.EventuallyMonotoneZ.mk_apply,
        hj_bounds, and_self, ↓reduceIte, hj_lt, ↓reduceDIte, hj_idx]
      by_cases hjF : j ∈ F <;> simp [hjF]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumB : (∑ z ∈ s, (Order.EventuallyMonotoneZ.baseStep z : ℤ)) = (N : ℤ) := by
    have hs_eq : s = Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) := by
      ext z; simp only [s, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) :=
      Finset.Ico_disjoint_Ico_consecutive (-(N : ℤ)) 0 (N : ℤ)
    rw [hs_eq, Finset.sum_union hdisj]
    have hneg : ∑ z ∈ Finset.Ico (-(N : ℤ)) 0,
        (Order.EventuallyMonotoneZ.baseStep z : ℤ) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [Finset.mem_Ico] at hz
        simp only [Order.EventuallyMonotoneZ.baseStep_apply]
        split_ifs with h
        · omega
        · rfl
    have hpos : ∑ z ∈ Finset.Ico 0 (N : ℤ),
        (Order.EventuallyMonotoneZ.baseStep z : ℤ) = (N : ℤ) := by
      have hc : ∑ z ∈ Finset.Ico 0 (N : ℤ),
          (Order.EventuallyMonotoneZ.baseStep z : ℤ) =
          ∑ _z ∈ Finset.Ico 0 (N : ℤ), (1 : ℤ) :=
        Finset.sum_congr rfl fun z hz ↦ by
          rw [Finset.mem_Ico] at hz
          simp only [Order.EventuallyMonotoneZ.baseStep_apply]
          split_ifs with h
          · rfl
          · exact False.elim (h hz.1)
      rw [hc, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul, mul_one]
    linarith
  rw [Finset.sum_sub_distrib, hsumF, hsumB]

private theorem monotoneLevelEx_eq_posetHeight_sub_one_of_isTreePoset {P : Type*}
    [PartialOrder P] [Finite P] (hP : IsTreePoset P) :
    Order.monotoneLevelEx P = posetHeight P - 1 := by
  have : Nonempty P := hP.nonempty
  set k := posetHeight P
  have hk_pos : 1 ≤ k := posetHeight_pos P
  obtain ⟨M, hM, hMcard⟩ := exists_isMaxChain_ncard_eq_posetHeight P
  have hlow : k - 1 ≤ Order.monotoneLevelEx P := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk_pos).symm⟩
    obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension_natCard M
    have hcard' : Nat.card M = m + 1 := by
      rw [Nat.card_coe_set_eq]
      exact hMcard.trans hm
    have he_mono : Monotone (fun i : Fin (m + 1) ↦ (e (Fin.cast hcard'.symm i)).1) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · let a := e (Fin.cast hcard'.symm i)
        let b := e (Fin.cast hcard'.symm j)
        have hab_ne : a.1 ≠ b.1 := fun hval ↦
          hlt.ne (Fin.cast_injective hcard'.symm (e.injective (Subtype.ext hval)))
        rcases hM.isChain a.2 b.2 hab_ne with hle | hle
        · exact hle
        · exact absurd (show j ≤ i from he.le_of_le hle) hlt.not_ge
    have hweak : Order.IsWeakSubposet (Fin (m + 1)) P :=
      ⟨fun i ↦ (e (Fin.cast hcard'.symm i)).1,
        fun _ _ hij ↦ Fin.cast_injective hcard'.symm (e.injective (Subtype.ext hij)), he_mono⟩
    have hmon := Order.monotoneLevelEx_mono_poset hweak
    rw [Order.monotoneLevelEx_fin_succ] at hmon
    omega
  refine le_antisymm ?_ hlow
  by_contra! hgt
  have hmon_ge : k ≤ Order.monotoneLevelEx P := by omega
  obtain ⟨𝒞, hL, hfree, hcard⟩ := Order.exists_monotoneLevel_isPosetFree_card_eq P
  obtain ⟨sub𝒞, hsub𝒞, hsub𝒞_card⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hmon_ge)
  have hsub𝒞_free : (⋃ L ∈ sub𝒞, L).IsPosetFree P :=
    hfree.anti (Set.biUnion_subset_biUnion_left hsub𝒞)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := bukh_posetEx_treePoset hP
  classical
  let rkOf : {L : Set Order.EventuallyMonotoneZ // L ∈ sub𝒞} → ℤ :=
    fun L ↦ (Order.isMonotoneLevel_iff_exists_rank.mp (hL L.1 (hsub𝒞 L.2))).choose
  have hrk_spec : ∀ L : {L // L ∈ sub𝒞}, L.1 = Order.monotoneLevelOfRank (rkOf L) :=
    fun L ↦ (Order.isMonotoneLevel_iff_exists_rank.mp (hL L.1 (hsub𝒞 L.2))).choose_spec
  let R : Finset ℤ := sub𝒞.attach.image rkOf
  have hrk_inj : Function.Injective rkOf := fun L₁ L₂ heq ↦
    Subtype.ext ((hrk_spec L₁).trans (heq ▸ (hrk_spec L₂).symm))
  have hR_card : #R = k := by
    rw [Finset.card_image_of_injective _ hrk_inj, Finset.card_attach, hsub𝒞_card]
  have hsub_ne : sub𝒞.Nonempty := Finset.card_pos.mp (by omega)
  let rMin : ℤ := sub𝒞.attach.inf' (Finset.attach_nonempty_iff.mpr hsub_ne) rkOf
  let rMax : ℤ := sub𝒞.attach.sup' (Finset.attach_nonempty_iff.mpr hsub_ne) rkOf
  have hr_bounds : ∀ r ∈ R, rMin ≤ r ∧ r ≤ rMax := fun r hr ↦ by
    obtain ⟨L, hLmem, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨Finset.inf'_le rkOf hLmem, Finset.le_sup' rkOf hLmem⟩
  let B : ℕ := max rMin.natAbs rMax.natAbs
  have hr_abs : ∀ r ∈ R, r.natAbs ≤ B := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := hr_bounds r hr
    omega
  let N : ℕ := max (Nat.ceil (2 * C₀) + 1) (4 * k * (B + 1) ^ 2 + B + 1)
  let n : ℕ := 2 * N
  have hn_pos : 0 < n := by omega
  let ℱ : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun F ↦ (F.card : ℤ) - (N : ℤ) ∈ R
  have hℱ_free : (ℱ : Set (Finset (Fin n))).IsPosetFree P := by
    rw [Set.isPosetFree_iff]
    intro f hf_inj hf_mono
    by_contra! hmem
    have hf'_inj : Function.Injective (finsetToEventuallyMonotoneZ N ∘ f) := fun x y hxy ↦ by
      by_contra hne
      have hneF : f x ≠ f y := hf_inj.ne hne
      have hsub1_or_hsub2 : (¬ f x ⊆ f y) ∨ (¬ f y ⊆ f x) := by
        by_contra! hnot
        exact hneF (Finset.Subset.antisymm hnot.1 hnot.2)
      rcases hsub1_or_hsub2 with hsub | hsub
      · obtain ⟨j, hjx, hjy⟩ := Finset.not_subset.mp hsub
        have hval := congrArg (fun g : Order.EventuallyMonotoneZ ↦ g ((j.1 : ℤ) - (N : ℤ))) hxy
        have hj_bounds : -(N : ℤ) ≤ (j.1 : ℤ) - (N : ℤ) ∧ (j.1 : ℤ) - (N : ℤ) < (N : ℤ) := by
          have := j.2; omega
        have hj_lt : ((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat < 2 * N := by omega
        have hj_idx :
            (⟨((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat, hj_lt⟩ : Fin n) = j :=
          Fin.ext (by simp)
        have hmem_x :
            (⟨((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat, hj_lt⟩ : Fin n) ∈ f x := by
          simpa [hj_idx] using hjx
        have hmem_y :
            (⟨((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat, hj_lt⟩ : Fin n) ∉ f y := by
          simpa [hj_idx] using hjy
        simp only [Function.comp_apply, finsetToEventuallyMonotoneZ,
          Order.EventuallyMonotoneZ.mk_apply, hj_bounds, and_self, ↓reduceIte, hj_lt, ↓reduceDIte,
          hmem_x, hmem_y] at hval
        exact absurd hval (by decide)
      · obtain ⟨j, hjy, hjx⟩ := Finset.not_subset.mp hsub
        have hval := congrArg (fun g : Order.EventuallyMonotoneZ ↦ g ((j.1 : ℤ) - (N : ℤ))) hxy
        have hj_bounds : -(N : ℤ) ≤ (j.1 : ℤ) - (N : ℤ) ∧ (j.1 : ℤ) - (N : ℤ) < (N : ℤ) := by
          have := j.2; omega
        have hj_lt : ((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat < 2 * N := by omega
        have hj_idx :
            (⟨((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat, hj_lt⟩ : Fin n) = j :=
          Fin.ext (by simp)
        have hmem_x :
            (⟨((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat, hj_lt⟩ : Fin n) ∉ f x := by
          simpa [hj_idx] using hjx
        have hmem_y :
            (⟨((j.1 : ℤ) - (N : ℤ) + (N : ℤ)).toNat, hj_lt⟩ : Fin n) ∈ f y := by
          simpa [hj_idx] using hjy
        simp only [Function.comp_apply, finsetToEventuallyMonotoneZ,
          Order.EventuallyMonotoneZ.mk_apply, hj_bounds, and_self, ↓reduceIte, hj_lt, ↓reduceDIte,
          hmem_x, hmem_y] at hval
        exact absurd hval (by decide)
    have hf'_mono : Monotone (finsetToEventuallyMonotoneZ N ∘ f) :=
      (finsetToEventuallyMonotoneZ_strictMono N).monotone.comp hf_mono
    obtain ⟨x, hx⟩ := Set.isPosetFree_iff.mp hsub𝒞_free
      (finsetToEventuallyMonotoneZ N ∘ f) hf'_inj hf'_mono
    apply hx
    have hxℱ := Finset.mem_filter.mp (hmem x)
    obtain ⟨L, hLmem, hrk⟩ := Finset.mem_image.mp hxℱ.2
    refine Set.mem_iUnion₂.mpr ⟨L.1, L.2, ?_⟩
    rw [hrk_spec L, Order.mem_monotoneLevelOfRank]
    dsimp [Function.comp]
    rw [finsetToEventuallyMonotoneZ_rank N (f x)]
    exact hrk.symm
  have hℱ_le_ex : (#ℱ : ℝ) ≤ (Finset.posetEx n P : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_posetEx hℱ_free)
  have hℱ_eq : ℱ = R.biUnion fun r : ℤ ↦
      Finset.powersetCard (r + (N : ℤ)).toNat (Finset.univ : Finset (Fin n)) := by
    ext F
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hF
      refine ⟨(F.card : ℤ) - (N : ℤ), hF, ?_⟩
      omega
    · rintro ⟨r, hrR, hcardF⟩
      have hrb := hr_abs r hrR
      have hnn : 0 ≤ r + (N : ℤ) := by omega
      have hr_eq : ((F.card : ℕ) : ℤ) - (N : ℤ) = r := by
        rw [hcardF, Int.toNat_of_nonneg hnn]
        ring
      rwa [hr_eq]
  have hℱ_disj : (R : Set ℤ).PairwiseDisjoint
      (fun r : ℤ ↦ Finset.powersetCard (r + (N : ℤ)).toNat (Finset.univ : Finset (Fin n))) := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro F hF₁ hF₂
    rw [Finset.mem_powersetCard] at hF₁ hF₂
    have h1 := hr_abs r₁ hr₁
    have h2 := hr_abs r₂ hr₂
    apply hne
    omega
  have hℱ_card : #ℱ = ∑ r ∈ R, n.choose (r + (N : ℤ)).toNat := by
    rw [hℱ_eq, Finset.card_biUnion hℱ_disj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hn_half : n / 2 = N := by omega
  have hterm_ge : ∀ r ∈ R,
      (1 - 1 / (2 * (k : ℝ))) * (n.choose (n / 2) : ℝ) ≤ (n.choose (r + (N : ℤ)).toNat : ℝ) := by
    intro r hrR
    have hrb := hr_abs r hrR
    set m : ℕ := (r + (N : ℤ)).toNat
    have hm_le_n : m ≤ n := by omega
    have hdiff_le : (N : ℤ) - (m : ℤ) ≤ B ∧ (m : ℤ) - (N : ℤ) ≤ B := by omega
    have hm_ge : N - B ≤ m := by omega
    have hm_le : m ≤ N + B := by omega
    have hstep_up : ∀ b : ℕ, N - B ≤ b → b < N + B →
        (1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1)) * (n.choose b : ℝ) ≤
          (n.choose (b + 1) : ℝ) := fun b hb1 hb2 ↦ by
      have hsucc : (n.choose b : ℝ) * ((n - b : ℕ) : ℝ) =
          (n.choose (b + 1) : ℝ) * ((b + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.choose_succ_right_eq n b).symm
      have hden_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos b)
      have hNB_pos : (0 : ℝ) < (N : ℝ) + (B : ℝ) + 1 := by positivity
      have hrat1 : (1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1)) * ((b + 1 : ℕ) : ℝ) ≤
          ((n - b : ℕ) : ℝ) := by
        have h1 : 1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1) =
            ((N : ℝ) - (B : ℝ)) / ((N : ℝ) + (B : ℝ) + 1) := by
          field_simp [hNB_pos.ne']; ring
        rw [h1, div_mul_eq_mul_div, div_le_iff₀ hNB_pos]
        have hb_up : ((b + 1 : ℕ) : ℝ) ≤ (N : ℝ) + (B : ℝ) + 1 := by
          exact_mod_cast (by omega : b + 1 ≤ N + B + 1)
        have hNB_nn : 0 ≤ (N : ℝ) - (B : ℝ) :=
          sub_nonneg.mpr (by exact_mod_cast (by omega : B ≤ N))
        have hmul1 : ((N : ℝ) - (B : ℝ)) * ((b + 1 : ℕ) : ℝ) ≤
            ((N : ℝ) - (B : ℝ)) * ((N : ℝ) + (B : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hb_up hNB_nn
        have hnb_ge : (N : ℝ) - (B : ℝ) ≤ ((n - b : ℕ) : ℝ) := by
          have : (N : ℝ) ≤ (B : ℝ) + ((n - b : ℕ) : ℝ) := by
            exact_mod_cast (by omega : N ≤ B + (n - b))
          linarith
        have hmul2 : ((N : ℝ) - (B : ℝ)) * ((N : ℝ) + (B : ℝ) + 1) ≤
            ((n - b : ℕ) : ℝ) * ((N : ℝ) + (B : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hnb_ge hNB_pos.le
        exact hmul1.trans hmul2
      have hmul := mul_le_mul_of_nonneg_right hrat1 (Nat.cast_nonneg (n.choose b))
      have hrew : (1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1)) * ((b + 1 : ℕ) : ℝ) *
          (n.choose b : ℝ) =
          (1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1)) * (n.choose b : ℝ) *
            ((b + 1 : ℕ) : ℝ) := by ring
      rw [hrew, mul_comm ((n - b : ℕ) : ℝ) (n.choose b : ℝ), hsucc] at hmul
      exact le_of_mul_le_mul_right hmul hden_pos
    have hstep_dn : ∀ b : ℕ, N - B ≤ b → b < N + B →
        (1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1)) * (n.choose (b + 1) : ℝ) ≤
          (n.choose b : ℝ) := fun b hb1 hb2 ↦ by
      have hsucc : (n.choose b : ℝ) * ((n - b : ℕ) : ℝ) =
          (n.choose (b + 1) : ℝ) * ((b + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.choose_succ_right_eq n b).symm
      have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNB_pos : (0 : ℝ) < (N : ℝ) + (B : ℝ) + 1 := by positivity
      have hrat1 : (1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1)) * ((n - b : ℕ) : ℝ) ≤
          ((b + 1 : ℕ) : ℝ) := by
        have h1 : 1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1) =
            ((N : ℝ) - (B : ℝ)) / ((N : ℝ) + (B : ℝ) + 1) := by
          field_simp [hNB_pos.ne']; ring
        rw [h1, div_mul_eq_mul_div, div_le_iff₀ hNB_pos]
        have hnb_up : ((n - b : ℕ) : ℝ) ≤ (N : ℝ) + (B : ℝ) + 1 := by
          exact_mod_cast (by omega : n - b ≤ N + B + 1)
        have hNB_nn : 0 ≤ (N : ℝ) - (B : ℝ) :=
          sub_nonneg.mpr (by exact_mod_cast (by omega : B ≤ N))
        have hmul1 : ((N : ℝ) - (B : ℝ)) * ((n - b : ℕ) : ℝ) ≤
            ((N : ℝ) - (B : ℝ)) * ((N : ℝ) + (B : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hnb_up hNB_nn
        have hb_ge : (N : ℝ) - (B : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by
          have : (N : ℝ) ≤ (B : ℝ) + ((b + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : N ≤ B + (b + 1))
          linarith
        have hmul2 : ((N : ℝ) - (B : ℝ)) * ((N : ℝ) + (B : ℝ) + 1) ≤
            ((b + 1 : ℕ) : ℝ) * ((N : ℝ) + (B : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hb_ge hNB_pos.le
        exact hmul1.trans hmul2
      have hmul := mul_le_mul_of_nonneg_right hrat1 (Nat.cast_nonneg (n.choose (b + 1)))
      have hrew : (1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1)) * ((n - b : ℕ) : ℝ) *
          (n.choose (b + 1) : ℝ) =
          (1 - (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1)) * (n.choose (b + 1) : ℝ) *
            ((n - b : ℕ) : ℝ) := by ring
      rw [hrew, mul_comm ((b + 1 : ℕ) : ℝ) (n.choose (b + 1) : ℝ), ← hsucc] at hmul
      exact le_of_mul_le_mul_right hmul hnb_pos
    let δ : ℝ := (2 * (B : ℝ) + 1) / ((N : ℝ) + (B : ℝ) + 1)
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 2 * B + 1 ≤ N + B + 1)
    have hpow_dn : ∀ d : ℕ, d ≤ B →
        (1 - δ) ^ d * (n.choose N : ℝ) ≤ (n.choose (N - d) : ℝ) := fun d hd ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have hd_lt : d < B := Nat.lt_of_succ_le hd
        have hsub_eq : N - d = (N - (d + 1)) + 1 := by omega
        have hstep := hstep_dn (N - (d + 1)) (by omega) (by omega)
        rw [← hsub_eq] at hstep
        calc (1 - δ) ^ (d + 1) * (n.choose N : ℝ)
            = (1 - δ) * ((1 - δ) ^ d * (n.choose N : ℝ)) := by rw [pow_succ']; ring
          _ ≤ (1 - δ) * (n.choose (N - d) : ℝ) :=
              mul_le_mul_of_nonneg_left (ih hd_lt.le) (sub_nonneg.mpr hδ1)
          _ ≤ (n.choose (N - (d + 1)) : ℝ) := hstep
    have hpow_up : ∀ d : ℕ, d ≤ B →
        (1 - δ) ^ d * (n.choose N : ℝ) ≤ (n.choose (N + d) : ℝ) := fun d hd ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have hd_lt : d < B := Nat.lt_of_succ_le hd
        have hadd_eq : N + (d + 1) = (N + d) + 1 := by omega
        have hstep := hstep_up (N + d) (by omega) (by omega)
        rw [← hadd_eq] at hstep
        calc (1 - δ) ^ (d + 1) * (n.choose N : ℝ)
            = (1 - δ) * ((1 - δ) ^ d * (n.choose N : ℝ)) := by rw [pow_succ']; ring
          _ ≤ (1 - δ) * (n.choose (N + d) : ℝ) :=
              mul_le_mul_of_nonneg_left (ih hd_lt.le) (sub_nonneg.mpr hδ1)
          _ ≤ (n.choose (N + (d + 1)) : ℝ) := hstep
    have hbernoulli : ∀ d : ℕ, 1 - (d : ℝ) * δ ≤ (1 - δ) ^ d := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : (1 - (d : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ (d + 1) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ1)
        have hid : 1 - ((d + 1 : ℕ) : ℝ) * δ = (1 - (d : ℝ) * δ) * (1 - δ) - (d : ℝ) * δ ^ 2 := by
          push_cast; ring
        have hdδ2 : 0 ≤ (d : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg d) (sq_nonneg δ)
        linarith
    have hBδ : (B : ℝ) * δ ≤ 1 / (2 * (k : ℝ)) := by
      have hNB_pos : (0 : ℝ) < (N : ℝ) + (B : ℝ) + 1 := by positivity
      have hk_posR : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      dsimp [δ]
      rw [mul_div_assoc', div_le_div_iff₀ hNB_pos hk_posR, one_mul]
      have hN_ge : 4 * k * (B + 1) ^ 2 ≤ N := by
        dsimp [N]
        exact le_trans (by omega) (le_max_right _ _)
      have hN_geR : 4 * (k : ℝ) * ((B : ℝ) + 1) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN_ge
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k,
        show (0 : ℝ) ≤ (B : ℝ) from Nat.cast_nonneg B]
    have hpow_ge : ∀ d : ℕ, d ≤ B → 1 - 1 / (2 * (k : ℝ)) ≤ (1 - δ) ^ d := fun d hd ↦ by
      have hd_le : (d : ℝ) * δ ≤ (B : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hδ0
      linarith [hbernoulli d]
    rw [hn_half]
    rcases le_total m N with hmN | hNm
    · have hm_eq : m = N - (N - m) := by omega
      rw [hm_eq]
      exact (mul_le_mul_of_nonneg_right (hpow_ge (N - m) (by omega))
        (Nat.cast_nonneg _)).trans (hpow_dn (N - m) (by omega))
    · have hm_eq : m = N + (m - N) := by omega
      rw [hm_eq]
      exact (mul_le_mul_of_nonneg_right (hpow_ge (m - N) (by omega))
        (Nat.cast_nonneg _)).trans (hpow_up (m - N) (by omega))
  have hℱ_low : ((k : ℝ) - 1 / 2) * (n.choose (n / 2) : ℝ) ≤ (#ℱ : ℝ) := by
    rw [hℱ_card, Nat.cast_sum]
    calc ((k : ℝ) - 1 / 2) * (n.choose (n / 2) : ℝ)
        = (k : ℝ) * ((1 - 1 / (2 * (k : ℝ))) * (n.choose (n / 2) : ℝ)) := by
            have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
            field_simp [hk_ne]
      _ = ∑ _r ∈ R, (1 - 1 / (2 * (k : ℝ))) * (n.choose (n / 2) : ℝ) := by
            rw [Finset.sum_const, hR_card, nsmul_eq_mul]
      _ ≤ ∑ r ∈ R, (n.choose (r + (N : ℤ)).toNat : ℝ) := Finset.sum_le_sum hterm_ge
  have hex_up := (abs_le.mp (hC₀ n hn_pos)).2
  have hCn_lt : C₀ / (n : ℝ) < 1 / 2 := by
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [div_lt_iff₀ hn_posR]
    have hN_ge : Nat.ceil (2 * C₀) + 1 ≤ N := le_trans (by omega) (le_max_left _ _)
    have h2C : 2 * C₀ ≤ (Nat.ceil (2 * C₀) : ℝ) := Nat.le_ceil _
    have hnR : (2 * (N : ℝ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : 2 * N = n)
    have hN_ceil : (Nat.ceil (2 * C₀) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_ge
    linarith
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
  rw [hk_cast] at hex_up
  have hstrict : (Finset.posetEx n P : ℝ) < ((k : ℝ) - 1 / 2) * (n.choose (n / 2) : ℝ) := by
    have h1 : ((k : ℝ) - 1 + C₀ / (n : ℝ)) * (n.choose (n / 2) : ℝ) <
        ((k : ℝ) - 1 + 1 / 2) * (n.choose (n / 2) : ℝ) := by gcongr
    linarith
  linarith

/-- Every finite tree poset $P$ satisfies `Finset.SatisfiesBukhConjecture P`. -/
theorem satisfiesBukhConjecture_of_isTreePoset {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) :
    Finset.SatisfiesBukhConjecture P := by
  rw [Finset.satisfiesBukhConjecture_iff, monotoneLevelEx_eq_posetHeight_sub_one_of_isTreePoset hP]
  obtain ⟨C, hC_nn, hC⟩ := bukh_posetEx_treePoset hP
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hch_nn : 0 ≤ (n.choose (n / 2) : ℝ) := Nat.cast_nonneg _
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := hC n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hch_nn hnR.le)]
  calc |(Finset.posetEx n P : ℝ) - ((posetHeight P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ)|
      ≤ (C / (n : ℝ)) * (n.choose (n / 2) : ℝ) := h1
    _ = C * ((n.choose (n / 2) : ℝ) / (n : ℝ)) := by ring

end Papers.arxiv_2405_09635
