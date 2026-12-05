module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01733.RapidFarah
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# $\ell_1$-Saturation of $X_{\mathrm{rFh}}$ and the Block-Average Subspace $[(x_n)]$

This module completes Section 4.E (`\subsection{The rapid Farah family}`)
of *The zoo of combinatorial Banach spaces* (`arXiv:2404.01733`) under standard Lean axioms:

1. **Technical Claim and $\ell_1$-saturation**: the two-case block extraction
   claim `exists_rapidFarah_l1_step`, `isSaturatedBy_lp_one_rapidFarah`, and
   `not_containsCopy_zeroAtInfty_rapidFarah`.
2. **The block-average subspace $[(x_n)] \subseteq X_{\mathrm{rFh}}$**: $\ell_1$-saturation,
   failure of the Schur property, normalized $1$-unconditional boundedly complete basis
   `rapidAvgBasis` / `rapidAvgBasisNat`, exact norm formula, $2$-equivalence with the harmonic
   supremum extended norm `rapidSimpleENorm`, and the finiteness/tail characterization.

## Main declarations

- `Papers.arxiv_2404_01733.exists_rapidFarah_l1_step`,
  `Papers.arxiv_2404_01733.isSaturatedBy_lp_one_rapidFarah`,
  `Papers.arxiv_2404_01733.not_containsCopy_zeroAtInfty_rapidFarah`
- `Papers.arxiv_2404_01733.rapidAvgSubspace`, `Papers.arxiv_2404_01733.rapidAvgBasis`,
  `Papers.arxiv_2404_01733.rapidAvgBasisNat`, `Papers.arxiv_2404_01733.rapidSimpleENorm`,
  `Papers.arxiv_2404_01733.isSaturatedBy_lp_one_rapidAvgSubspace`,
  `Papers.arxiv_2404_01733.not_hasSchurProperty_rapidAvgSubspace`,
  `Papers.arxiv_2404_01733.norm_rapidAvgVec_one_add_two_add_three`,
  `Papers.arxiv_2404_01733.rapidSimpleENorm_one_two_three`,
  `Papers.arxiv_2404_01733.rapidSimpleENorm_div_two_le`,
  `Papers.arxiv_2404_01733.rapidAvgENorm_le_rapidSimpleENorm`

## Source correspondence

- `ZOO-fin.tex`, lines 602–675 (`arXiv:2404.01733`).

## Formalization Notes

In the closing Remark (`ZOO-fin.tex`, line 672), the induced norm on $X = [(x_n)] \subseteq
X_{\mathrm{rFh}}$ along $x_n = \chi_{I_n} / |I_n|$ is written with equality as
$\|a\| = \sup\{\sum_{k=1}^\infty |a(n_k)| / k : (n_k) \text{ strictly increasing}\}$. Because
$|F \cap I_n|$ is an integer bounded by $\lfloor 2^{n-1} / k \rfloor$, the exact coefficient at
step $k$ is $\lfloor 2^{n_k - 1} / k \rfloor / 2^{n_k - 1}$: for $a = e_1 + e_2 + e_3$,
$\|x_1 + x_2 + x_3\|_{\mathrm{rFh}} = 1 + 1/2 + 1/4 = 7/4$
(`norm_rapidAvgVec_one_add_two_add_three`), whereas the harmonic supremum gives
$1 + 1/2 + 1/3 = 11/6$ (`rapidSimpleENorm_one_two_three`). Since $2^{n_k - 1} \ge k$ holds for
every strictly increasing sequence $(n_k)$ in $\mathbb{N}_+$ and every $k \ge 1$, the two norms are
$2$-equivalent on all of $\mathbb{R}^{\mathbb{N}_+}$ (`rapidSimpleENorm_div_two_le` and
`rapidAvgENorm_le_rapidSimpleENorm`), so all topological and Banach-space conclusions of the Remark
hold verbatim.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

private theorem exists_rapidFarah_l1_step_case1
    {x : ℕ → CombSpace rapidFarahFamily} {D : ℕ → Finset ℕ+} (hx : IsRapidBlockSeq x D)
    {L : ℕ → Finset ℕ+} (hLD : ∀ m, L m ⊆ D m)
    (hLsum : ∀ m, (∑ i : Fin (L m).card,
      rapidBlockSeminorm ((L m).orderEmbOfFin rfl i) (i.1 + 1) (x m)) = 1)
    (hcase1 : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ i : Fin (L m).card,
      rapidBlockSeminorm ((L m).orderEmbOfFin rfl i) 1 (x m) ≤ ε)
    (s : ℕ) :
    ∃ m : ℕ, (∀ b ∈ D m, s < (b : ℕ)) ∧
      ∀ (z : CombSpace rapidFarahFamily),
        (∀ u : ℕ+, z u ≠ 0 → (dyadicBlockOf u : ℕ) ≤ s) →
        ∀ β : ℝ, ‖z‖ + |β| / 2 ≤ ‖z + β • x m‖ := by
  rcases isRapidBlockSeq_iff.mp hx with ⟨_, _, hsupp, _⟩
  let r : ℕ := 3 * s + 3
  have hr_pos : 0 < r := by omega
  obtain ⟨M, hM⟩ := hcase1 (1 / (4 * (r : ℝ))) (by positivity)
  let m : ℕ := max M (s + 4)
  have hm_M : M ≤ m := le_max_left _ _
  have hDm_gt : ∀ b ∈ D m, s + 4 ≤ (b : ℕ) := fun b hb ↦ by
    have := isRapidBlockSeq_block_ge hx m b hb; have : s + 4 ≤ m := le_max_right _ _; omega
  refine ⟨m, fun b hb ↦ by have := hDm_gt b hb; omega, fun z hz β ↦ ?_⟩
  let b := (L m).orderEmbOfFin rfl
  have hL_gt : ∀ c ∈ L m, s < (c : ℕ) := fun c hc ↦ by have := hDm_gt c (hLD m hc); omega
  have hv_supp : ∀ u : ℕ+, x m u ≠ 0 → s < (dyadicBlockOf u : ℕ) := fun u hu ↦ by
    have := hDm_gt _ (hsupp m u hu); omega
  have hconcat := norm_add_smul_ge_sum_rapidBlockSeminorm hz hL_gt hv_supp β
  suffices hhalf : (1 / 2 : ℝ) ≤
      ∑ t : Fin (L m).card, rapidBlockSeminorm (b t) (s + t.1 + 1) (x m) by
    linarith [mul_le_mul_of_nonneg_left hhalf (abs_nonneg β)]
  let low := (Finset.univ : Finset (Fin (L m).card)).filter fun t ↦ t.1 + 1 ≤ r
  let high := (Finset.univ : Finset (Fin (L m).card)).filter fun t ↦ ¬ (t.1 + 1 ≤ r)
  have hlow_card : low.card ≤ r := by
    rw [← Finset.card_image_of_injective low Fin.val_injective]
    refine (Finset.card_le_card fun k hk ↦ ?_).trans (Finset.card_range r).le
    rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht).2; omega)
  have hlow_sum : (∑ t ∈ low, rapidBlockSeminorm (b t) (t.1 + 1) (x m)) ≤ 1 / 4 := by
    calc ∑ t ∈ low, rapidBlockSeminorm (b t) (t.1 + 1) (x m)
        ≤ ∑ _t ∈ low, (1 / (4 * (r : ℝ))) := Finset.sum_le_sum fun t _ ↦
          (rapidBlockSeminorm_anti_left (b t) (Nat.succ_pos 0) (Nat.succ_pos t.1) (x m)).trans
            (hM m hm_M t)
      _ = (low.card : ℝ) * (1 / (4 * (r : ℝ))) := by simp
      _ ≤ (r : ℝ) * (1 / (4 * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlow_card) (by positivity)
      _ = 1 / 4 := by have : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr_pos).ne'; field_simp
  have hsplit_one : (∑ t ∈ low, rapidBlockSeminorm (b t) (t.1 + 1) (x m)) +
      (∑ t ∈ high, rapidBlockSeminorm (b t) (t.1 + 1) (x m)) = 1 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).trans (hLsum m)
  have hhigh_ge : (3 / 4 : ℝ) ≤ ∑ t ∈ high, rapidBlockSeminorm (b t) (t.1 + 1) (x m) := by linarith
  have hbt_ge : ∀ k (hk : k < (L m).card), s + 4 + k ≤ (b ⟨k, hk⟩ : ℕ) := by
    intro k
    induction k with
    | zero => intro hk; simpa using hDm_gt (b ⟨0, hk⟩) (hLD m (Finset.orderEmbOfFin_mem _ rfl _))
    | succ k ih =>
      intro hk
      have hk' : k < (L m).card := Nat.lt_of_succ_lt hk
      have hlt : (b ⟨k, hk'⟩ : ℕ) < (b ⟨k + 1, hk⟩ : ℕ) :=
        b.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have := ih hk'; omega
  have hstar_high : ∀ t ∈ high, (3 / 4 : ℝ) * rapidBlockSeminorm (b t) (t.1 + 1) (x m) ≤
      rapidBlockSeminorm (b t) (s + t.1 + 1) (x m) := fun t ht ↦ by
    have hrt : r < t.1 + 1 := not_le.mp (Finset.mem_filter.mp ht).2
    have hge := hbt_ge t.1 t.2
    have hb_eq : (b ⟨t.1, t.2⟩ : ℕ) = (b t : ℕ) := rfl
    rw [hb_eq] at hge
    have hpow : (s + t.1 + 1 + 1) ^ 2 ≤ 2 ^ ((b t : ℕ) - 1) := by
      have hsq := sq_le_two_pow_succ (s + t.1 + 2)
      have hpm : 2 ^ (s + t.1 + 3) ≤ 2 ^ ((b t : ℕ) - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (by ring_nf : (s + t.1 + 1 + 1) ^ 2 = (s + t.1 + 2) ^ 2).trans_le (hsq.trans hpm)
    have hstar := rapidBlockSeminorm_ge (b t) (Nat.succ_pos t.1) (by omega) hpow (x m)
    have hfrac : (3 / 4 : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) / (((s + t.1 + 1 : ℕ) : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hr_def : (r : ℝ) = 3 * (s : ℝ) + 3 := by simp [r]
      have hrt_real : (r : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hrt.le
      push_cast at hrt_real ⊢; linarith
    exact (mul_le_mul_of_nonneg_right hfrac (rapidBlockSeminorm_nonneg _ _ _)).trans hstar
  calc (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * (3 / 4 : ℝ) := by norm_num
    _ ≤ (3 / 4 : ℝ) * ∑ t ∈ high, rapidBlockSeminorm (b t) (t.1 + 1) (x m) :=
        mul_le_mul_of_nonneg_left hhigh_ge (by positivity)
    _ = ∑ t ∈ high, (3 / 4 : ℝ) * rapidBlockSeminorm (b t) (t.1 + 1) (x m) := Finset.mul_sum ..
    _ ≤ ∑ t ∈ high, rapidBlockSeminorm (b t) (s + t.1 + 1) (x m) := Finset.sum_le_sum hstar_high
    _ ≤ ∑ t : Fin (L m).card, rapidBlockSeminorm (b t) (s + t.1 + 1) (x m) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ rapidBlockSeminorm_nonneg _ _ _

private theorem harmonic_shift_two_unbounded (B : ℝ) :
    ∃ J : ℕ, 1 ≤ J ∧ B ≤ ∑ t ∈ Finset.range J, 1 / ((t : ℝ) + 2) := by
  have hcond : ∀ R : ℕ, (R : ℝ) / 2 ≤ ∑ t ∈ Finset.range (2 ^ (R + 1) - 2), 1 / ((t : ℝ) + 2) := by
    intro R
    induction R with
    | zero => simp
    | succ R ih =>
      have hpos : 0 < 2 ^ R := by positivity
      have hsplit_len : 2 ^ (R + 2) - 2 = (2 ^ (R + 1) - 2) + 2 ^ (R + 1) := by
        have hp1 : 2 ^ (R + 1) = 2 * 2 ^ R := by ring
        have hp2 : 2 ^ (R + 2) = 2 ^ (R + 1) + 2 ^ (R + 1) := by ring
        omega
      rw [hsplit_len, Finset.sum_range_add]
      have hnew : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ (R + 1)),
          1 / (((2 ^ (R + 1) - 2 + j : ℕ) : ℝ) + 2) := by
        calc (1 / 2 : ℝ)
            = ((2 ^ (R + 1) : ℕ) : ℝ) * (1 / ((2 ^ (R + 2) : ℕ) : ℝ)) := by
                push_cast; rw [pow_succ (2 : ℝ) (R + 1)]; field_simp
          _ = ∑ _j ∈ Finset.range (2 ^ (R + 1)), (1 / ((2 ^ (R + 2) : ℕ) : ℝ)) := by simp
          _ ≤ ∑ j ∈ Finset.range (2 ^ (R + 1)),
                1 / (((2 ^ (R + 1) - 2 + j : ℕ) : ℝ) + 2) := Finset.sum_le_sum fun j hj ↦ by
              have hj_lt : j < 2 ^ (R + 1) := Finset.mem_range.mp hj
              have hp1 : 2 ^ (R + 1) = 2 * 2 ^ R := by ring
              have hp2 : 2 ^ (R + 2) = 2 ^ (R + 1) + 2 ^ (R + 1) := by ring
              exact one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast (by omega : (2 ^ (R + 1) - 2 + j) + 2 ≤ 2 ^ (R + 2)))
      have hcast : ((R + 1 : ℕ) : ℝ) / 2 = (R : ℝ) / 2 + 1 / 2 := by push_cast; ring
      rw [hcast]; linarith
  let R : ℕ := ⌈2 * max B 0⌉₊ + 2
  refine ⟨2 ^ (R + 1) - 2, ?_, ?_⟩
  · have h8 : 8 ≤ 2 ^ (R + 1) := by
      simpa using (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 3 ≤ 2 ^ (R + 1))
    omega
  · refine (le_max_left B 0).trans (le_trans ?_ (hcond R))
    have hceil : 2 * max B 0 ≤ (⌈2 * max B 0⌉₊ : ℝ) := Nat.le_ceil _
    have hR : (R : ℝ) = (⌈2 * max B 0⌉₊ : ℝ) + 2 := by simp [R]
    linarith

private theorem exists_rapidFarah_l1_step_finset
    {x : ℕ → CombSpace rapidFarahFamily} {D : ℕ → Finset ℕ+} (hx : IsRapidBlockSeq x D) (s : ℕ) :
    ∃ (E : Finset ℕ) (c : ℝ), E.Nonempty ∧ 0 < c ∧ c ≤ 1 ∧
      let y := c • ∑ m ∈ E, x m
      ‖y‖ = 1 ∧ (∃ B : Finset ℕ+, (∀ b ∈ B, s < (b : ℕ)) ∧
        ∀ u : ℕ+, y u ≠ 0 → dyadicBlockOf u ∈ B) ∧
      ∀ (z : CombSpace rapidFarahFamily),
        (∀ u : ℕ+, z u ≠ 0 → (dyadicBlockOf u : ℕ) ≤ s) →
        ∀ β : ℝ, ‖z‖ + |β| / 2 ≤ ‖z + β • y‖ := by
  rcases isRapidBlockSeq_iff.mp hx with ⟨hDne, hDlt, hsupp, hnorm⟩
  choose L hLD _ hLsum using fun m ↦
    exists_finset_norm_eq_sum_rapidBlockSeminorm (hsupp m) (hnorm m)
  by_cases hcase1 : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ i : Fin (L m).card,
      rapidBlockSeminorm ((L m).orderEmbOfFin rfl i) 1 (x m) ≤ ε
  · obtain ⟨m, hDm_gt, hstep⟩ := exists_rapidFarah_l1_step_case1 hx hLD hLsum hcase1 s
    refine ⟨{m}, 1, Finset.singleton_nonempty m, zero_lt_one, le_rfl, ?_⟩
    simp only [Finset.sum_singleton, one_smul]
    exact ⟨hnorm m, ⟨D m, hDm_gt, hsupp m⟩, hstep⟩
  · push Not at hcase1
    rcases hcase1 with ⟨δ, hδ, hfreq⟩
    have hex_block (M₀ : ℕ) (B : ℝ) (_ : 0 < B) :
        ∃ E : Finset ℕ, E.Nonempty ∧ (∀ m ∈ E, M₀ ≤ m) ∧ B ≤ ‖∑ m ∈ E, x m‖ := by
      obtain ⟨J, hJ1, hJB⟩ := harmonic_shift_two_unbounded (B / δ)
      obtain ⟨m₀, hm₀, hi₀⟩ := hfreq (max M₀ 3)
      obtain ⟨stepM, hstep0, hstep_succ⟩ := exists_seq_of_step m₀
        (R := fun _ a b ↦ max M₀ 3 ≤ b ∧ a < b ∧
          ∃ i : Fin (L b).card, δ ≤ rapidBlockSeminorm ((L b).orderEmbOfFin rfl i) 1 (x b))
        fun _ a ↦ by
          obtain ⟨b, hb, i, hi⟩ := hfreq (max (max M₀ 3) (a + 1))
          exact ⟨b, (le_max_left _ _).trans hb, (le_max_right _ _).trans hb, ⟨i, hi.le⟩⟩
      have hstep_mono : StrictMono stepM :=
        strictMono_nat_of_lt_succ fun t ↦ (hstep_succ t).2.1
      have hstep_ge : ∀ t, max M₀ 3 ≤ stepM t := fun t ↦ by
        cases t with
        | zero => exact hstep0 ▸ hm₀
        | succ t => exact (hstep_succ t).1
      have hstep_ex : ∀ t, ∃ i : Fin (L (stepM t)).card,
          δ ≤ rapidBlockSeminorm ((L (stepM t)).orderEmbOfFin rfl i) 1 (x (stepM t)) := fun t ↦ by
        cases t with
        | zero => rcases hi₀ with ⟨i₀, hi₀⟩; exact hstep0 ▸ ⟨i₀, hi₀.le⟩
        | succ t => exact (hstep_succ t).2.2
      choose idx hidx using hstep_ex
      let E : Finset ℕ := (Finset.range J).image stepM
      refine ⟨E, ⟨stepM 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hJ1)⟩,
        fun m hm ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hm with ⟨t, -, rfl⟩
        exact (le_max_left M₀ 3).trans (hstep_ge t)
      · let nb : ℕ → ℕ+ := fun t ↦ (L (stepM t)).orderEmbOfFin rfl (idx t)
        have hnb_mem : ∀ t, nb t ∈ D (stepM t) := fun t ↦
          hLD (stepM t) (Finset.orderEmbOfFin_mem _ rfl _)
        have hnb_mono : StrictMono nb := fun a b hab ↦
          hDlt (hstep_mono hab) (nb a) (hnb_mem a) (nb b) (hnb_mem b)
        have hnb_ge : ∀ t, t + 4 ≤ (nb t : ℕ) := by
          intro t
          induction t with
          | zero =>
            have h1 := isRapidBlockSeq_block_ge hx (stepM 0) (nb 0) (hnb_mem 0)
            have h2 : 3 ≤ stepM 0 := (le_max_right M₀ 3).trans (hstep_ge 0)
            omega
          | succ t ih =>
            have hlt : (nb t : ℕ) < (nb (t + 1) : ℕ) := hnb_mono (Nat.lt_succ_self t)
            omega
        let v := ∑ m ∈ E, x m
        have hle_v := sum_range_rapidBlockSeminorm_le_norm v hnb_mono J
        have hterm_ge : ∀ t ∈ Finset.range J,
            δ * (1 / ((t : ℝ) + 2)) ≤ rapidBlockSeminorm (nb t) (t + 1) v := fun t ht ↦ by
          have hv_congr : rapidBlockSeminorm (nb t) (t + 1) v =
              rapidBlockSeminorm (nb t) (t + 1) (x (stepM t)) := by
            refine rapidBlockSeminorm_congr fun u hu ↦ ?_
            simp only [v, CombSpace.sum_apply]
            rw [Finset.sum_eq_single (stepM t)]
            · intro m' _ hne
              by_contra hxu
              have hub := (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hu) ▸ hsupp m' u hxu
              rcases lt_trichotomy m' (stepM t) with hlt | h_eq | hgt
              · exact (hDlt hlt _ hub _ (hnb_mem t)).ne rfl
              · exact hne h_eq
              · exact (hDlt hgt _ (hnb_mem t) _ hub).ne rfl
            · intro hnot
              exact absurd (Finset.mem_image_of_mem _ ht) hnot
          rw [hv_congr]
          have hpow : (t + 1 + 1) ^ 2 ≤ 2 ^ ((nb t : ℕ) - 1) := by
            have hsq := sq_le_two_pow_succ (t + 2)
            have hpm : 2 ^ (t + 3) ≤ 2 ^ ((nb t : ℕ) - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by have := hnb_ge t; omega)
            exact (by ring_nf : (t + 1 + 1) ^ 2 = (t + 2) ^ 2).trans_le (hsq.trans hpm)
          have hstar := rapidBlockSeminorm_ge (nb t) le_rfl (Nat.le_add_left 1 t) hpow
            (x (stepM t))
          calc δ * (1 / ((t : ℝ) + 2))
              = ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + 1)) * δ := by push_cast; ring
            _ ≤ ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + 1)) *
                  rapidBlockSeminorm (nb t) 1 (x (stepM t)) :=
                mul_le_mul_of_nonneg_left (hidx t) (by positivity)
            _ ≤ rapidBlockSeminorm (nb t) (t + 1) (x (stepM t)) := by simpa using hstar
        calc B = δ * (B / δ) := (mul_div_cancel₀ B hδ.ne').symm
          _ ≤ δ * ∑ t ∈ Finset.range J, 1 / ((t : ℝ) + 2) :=
              mul_le_mul_of_nonneg_left hJB hδ.le
          _ = ∑ t ∈ Finset.range J, δ * (1 / ((t : ℝ) + 2)) := Finset.mul_sum ..
          _ ≤ ∑ t ∈ Finset.range J, rapidBlockSeminorm (nb t) (t + 1) v :=
              Finset.sum_le_sum hterm_ge
          _ ≤ ‖v‖ := hle_v
    obtain ⟨E₀, hE₀_ne, _, hE₀_norm⟩ := hex_block 0 1 zero_lt_one
    obtain ⟨packE, hpack0, hpack_succ⟩ := exists_seq_of_step E₀
      (R := fun k A B ↦ B.Nonempty ∧ ((k : ℝ) + 2 ≤ ‖∑ m ∈ B, x m‖) ∧
        ∀ a ∈ A, ∀ b ∈ B, a < b)
      fun k A ↦ by
        obtain ⟨B, hBne, hBge, hBnorm⟩ := hex_block (A.sup id + 1) ((k : ℝ) + 2) (by positivity)
        refine ⟨B, hBne, hBnorm, fun a ha b hb ↦ ?_⟩
        have ha_le : a ≤ A.sup id := Finset.le_sup (f := id) ha
        have hb_ge : A.sup id + 1 ≤ b := hBge b hb
        omega
    have hpack_ne : ∀ k, (packE k).Nonempty := fun k ↦ by
      cases k with
      | zero => exact hpack0 ▸ hE₀_ne
      | succ k => exact (hpack_succ k).1
    have hpack_norm : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖∑ m ∈ packE k, x m‖ := fun k ↦ by
      cases k with
      | zero => simpa [hpack0] using hE₀_norm
      | succ k => push_cast; linarith [(hpack_succ k).2.1]
    have hpack_lt : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ < k₂ → ∀ a ∈ packE k₁, ∀ b ∈ packE k₂, a < b := by
      intro k₁ k₂ hlt
      induction k₂ with
      | zero => omega
      | succ k₂ ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
        · exact (hpack_succ k₁).2.2
        · intro a ha b hb
          obtain ⟨c, hc⟩ := hpack_ne k₂
          exact (ih hlt' a ha c hc).trans ((hpack_succ k₂).2.2 c hc b hb)
    let cseq : ℕ → ℝ := fun k ↦ ‖∑ m ∈ packE k, x m‖⁻¹
    let xtilde : ℕ → CombSpace rapidFarahFamily := fun k ↦ cseq k • ∑ m ∈ packE k, x m
    let Dtilde : ℕ → Finset ℕ+ := fun k ↦ (packE k).biUnion D
    have hcseq_pos : ∀ k, 0 < cseq k := fun k ↦
      inv_pos.mpr (lt_of_lt_of_le (by positivity) (hpack_norm k))
    have hcseq_le : ∀ k, cseq k ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
      rw [one_div]; exact inv_anti₀ (by positivity) (hpack_norm k)
    have hxtilde : IsRapidBlockSeq xtilde Dtilde := by
      refine isRapidBlockSeq_iff.mpr ⟨fun k ↦ ?_, fun k₁ k₂ hlt a ha b hb ↦ ?_,
        fun k u hu ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨m, hm⟩ := hpack_ne k; obtain ⟨b, hb⟩ := hDne m
        exact ⟨b, Finset.mem_biUnion.mpr ⟨m, hm, hb⟩⟩
      · rcases Finset.mem_biUnion.mp ha with ⟨m₁, hm₁, ha₁⟩
        rcases Finset.mem_biUnion.mp hb with ⟨m₂, hm₂, hb₂⟩
        exact hDlt (hpack_lt hlt m₁ hm₁ m₂ hm₂) a ha₁ b hb₂
      · simp only [xtilde, CombSpace.smul_apply, CombSpace.sum_apply] at hu
        obtain ⟨m, hm, hxm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
        exact Finset.mem_biUnion.mpr ⟨m, hm, hsupp m u hxm⟩
      · simp only [xtilde, norm_smul, Real.norm_eq_abs, abs_of_pos (hcseq_pos k)]
        exact inv_mul_cancel₀ (lt_of_lt_of_le (by positivity) (hpack_norm k)).ne'
    choose Ltilde hLDtilde _ hLsum_tilde using fun k ↦
      exists_finset_norm_eq_sum_rapidBlockSeminorm
        ((isRapidBlockSeq_iff.mp hxtilde).2.2.1 k) ((isRapidBlockSeq_iff.mp hxtilde).2.2.2 k)
    have hcase1_tilde : ∀ ε > 0, ∃ M : ℕ, ∀ k ≥ M, ∀ i : Fin (Ltilde k).card,
        rapidBlockSeminorm ((Ltilde k).orderEmbOfFin rfl i) 1 (xtilde k) ≤ ε := fun ε hε ↦ by
      refine ⟨⌈1 / ε⌉₊, fun k hk i ↦ ?_⟩
      let nb := (Ltilde k).orderEmbOfFin rfl i
      rcases Finset.mem_biUnion.mp (hLDtilde k (Finset.orderEmbOfFin_mem _ rfl _)) with
        ⟨m, hmE, hnb_Dm⟩
      have hcongr : rapidBlockSeminorm nb 1 (xtilde k) =
          rapidBlockSeminorm nb 1 (cseq k • x m) := by
        refine rapidBlockSeminorm_congr fun u hu ↦ ?_
        simp only [xtilde, CombSpace.smul_apply, CombSpace.sum_apply]; congr 1
        rw [Finset.sum_eq_single m]
        · intro m' _ hne
          by_contra hxu
          have hub := (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hu) ▸ hsupp m' u hxu
          rcases lt_trichotomy m' m with hlt | h_eq | hgt
          · exact (hDlt hlt _ hub _ hnb_Dm).ne rfl
          · exact hne h_eq
          · exact (hDlt hgt _ hnb_Dm _ hub).ne rfl
        · intro hnot; exact absurd hmE hnot
      rw [hcongr, rapidBlockSeminorm_smul, abs_of_pos (hcseq_pos k)]
      have hle_1 := (rapidBlockSeminorm_le_norm nb 1 (x m)).trans_eq (hnorm m)
      have h1_eps : 1 / ((k : ℝ) + 1) ≤ ε := by
        have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have hk_r : (⌈1 / ε⌉₊ : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ < k + 1)
        exact (div_le_iff₀ (by positivity)).mpr
          ((div_le_iff₀ hε).mp (hceil.trans hk_r.le) |>.trans_eq (mul_comm _ _))
      calc cseq k * rapidBlockSeminorm nb 1 (x m)
          ≤ (1 / ((k : ℝ) + 1)) * 1 :=
            mul_le_mul (hcseq_le k) hle_1 (rapidBlockSeminorm_nonneg _ _ _) (by positivity)
        _ ≤ ε := by linarith
    obtain ⟨k, hDk_gt, hstep_k⟩ :=
      exists_rapidFarah_l1_step_case1 hxtilde hLDtilde hLsum_tilde hcase1_tilde s
    exact ⟨packE k, cseq k, hpack_ne k, hcseq_pos k,
      (hcseq_le k).trans (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by positivity)),
      (isRapidBlockSeq_iff.mp hxtilde).2.2.2 k,
      ⟨Dtilde k, hDk_gt, (isRapidBlockSeq_iff.mp hxtilde).2.2.1 k⟩, hstep_k⟩

/-- **Technical Claim** (`ZOO-fin.tex:611–619`): for any normalized block sequence $(x_m)$ with
finite consecutive dyadic block supports $D_m$ and any $s \in \mathbb{N}$, there exists
$y \in \mathrm{span}\{x_m\} \subseteq [(x_m)]$ finitely supported outside $\bigcup_{n=1}^s I_n$
with $\|y\|_{\mathrm{rFh}} = 1$ such that $\|z + \beta y\|_{\mathrm{rFh}} \ge \|z\|_{\mathrm{rFh}}
+ |\beta| / 2$ for every $z$ supported on $\bigcup_{n=1}^s I_n$ and every $\beta \in \mathbb{R}$. -/
theorem exists_rapidFarah_l1_step {x : ℕ → CombSpace rapidFarahFamily} {D : ℕ → Finset ℕ+}
    (hx : IsRapidBlockSeq x D) (s : ℕ) :
    ∃ y ∈ Submodule.span ℝ (Set.range x),
      {u : ℕ+ | y u ≠ 0}.Finite ∧
      (∀ u : ℕ+, y u ≠ 0 → s < (dyadicBlockOf u : ℕ)) ∧
      ‖y‖ = 1 ∧
      ∀ (z : CombSpace rapidFarahFamily),
        (∀ u : ℕ+, z u ≠ 0 → (dyadicBlockOf u : ℕ) ≤ s) →
        ∀ β : ℝ, ‖z‖ + |β| / 2 ≤ ‖z + β • y‖ := by
  obtain ⟨E, c, _, _, _, hy_norm, ⟨B, hBs, hyB⟩, hstep⟩ := exists_rapidFarah_l1_step_finset hx s
  refine ⟨c • ∑ m ∈ E, x m, Submodule.smul_mem _ c (Submodule.sum_mem _ fun m _ ↦
    Submodule.subset_span ⟨m, rfl⟩), ?_, fun u hu ↦ hBs _ (hyB u hu), hy_norm, hstep⟩
  exact (B.biUnion dyadicBlockFinset).finite_toSet.subset fun u hu ↦ Finset.mem_coe.mpr
    (Finset.mem_biUnion.mpr ⟨_, hyB u hu, mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mpr rfl⟩)

private theorem geometric_tail_sum_le (k : ℕ) {E : Finset ℕ} :
    (∑ m ∈ E, (1 / 2 : ℝ) ^ (m + k + 6)) ≤ (1 / 2 : ℝ) ^ (k + 5) := by
  let N := E.sup id + 1
  have htelesc : ∀ n : ℕ, (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + k + 6)) =
      (1 / 2 : ℝ) ^ (k + 5) - (1 / 2 : ℝ) ^ (n + k + 5) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hp : (1 / 2 : ℝ) ^ (n + k + 5) = 2 * (1 / 2 : ℝ) ^ (n + 1 + k + 5) := by ring
      have hp2 : (1 / 2 : ℝ) ^ (n + k + 6) = (1 / 2 : ℝ) ^ (n + 1 + k + 5) := by ring
      linarith
  calc ∑ m ∈ E, (1 / 2 : ℝ) ^ (m + k + 6)
      ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + k + 6) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)))
          fun _ _ _ ↦ by positivity
    _ = (1 / 2 : ℝ) ^ (k + 5) - (1 / 2 : ℝ) ^ (N + k + 5) := htelesc N
    _ ≤ (1 / 2 : ℝ) ^ (k + 5) := sub_le_self _ (by positivity)

/-- **Theorem `\label{elel}`** (`ZOO-fin.tex:602–604`): the combinatorial Banach space
$X_{\mathrm{rFh}}$ is $\ell_1$-saturated. -/
theorem isSaturatedBy_lp_one_rapidFarah :
    NormedSpace.IsSaturatedBy ℝ ℓ^1(ℕ, ℝ) (CombSpace rapidFarahFamily) := by
  rw [NormedSpace.isSaturatedBy_iff]
  intro M hM_cl hM_inf
  have hex_vanish (s : ℕ) : ∃ z : M, ‖(z : CombSpace rapidFarahFamily)‖ = 1 ∧
      ∀ u ∈ initBlockCoords s, (z : CombSpace rapidFarahFamily) u = 0 := by
    let R : M →ₗ[ℝ] (initBlockCoords s → ℝ) :=
      { toFun := fun z u ↦ (z : CombSpace rapidFarahFamily) u.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hnot_inj : ¬ Function.Injective R := fun hinj ↦ hM_inf (Module.Finite.of_injective R hinj)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
    push Not at hnot_inj
    obtain ⟨z₀, hz₀_ker, hz₀_ne⟩ := hnot_inj
    have hz₀_pos : 0 < ‖(z₀ : CombSpace rapidFarahFamily)‖ :=
      norm_pos_iff.mpr fun h0 ↦ hz₀_ne (Subtype.ext h0)
    refine ⟨‖(z₀ : CombSpace rapidFarahFamily)‖⁻¹ • z₀, ?_, fun u hu ↦ ?_⟩
    · change ‖‖(z₀ : CombSpace rapidFarahFamily)‖⁻¹ • (z₀ : CombSpace rapidFarahFamily)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz₀_pos),
        inv_mul_cancel₀ hz₀_pos.ne']
    · have hu0 : (z₀ : CombSpace rapidFarahFamily) u = 0 := congrFun hz₀_ker ⟨u, hu⟩
      simp [hu0]
  have hex_gliding (m s : ℕ) :
      ∃ q : ℕ × CombSpace rapidFarahFamily × M × Finset ℕ+,
        s < q.1 ∧ q.2.2.2.Nonempty ∧ (∀ b ∈ q.2.2.2, s < (b : ℕ) ∧ (b : ℕ) ≤ q.1) ∧
        (∀ u : ℕ+, q.2.1 u ≠ 0 → dyadicBlockOf u ∈ q.2.2.2) ∧ ‖q.2.1‖ = 1 ∧
        ‖q.2.1 - (q.2.2.1 : CombSpace rapidFarahFamily)‖ ≤ (1 / 2 : ℝ) ^ (m + 6) := by
    obtain ⟨zm, hzm_norm, hzm_van⟩ := hex_vanish s
    let η : ℝ := (1 / 2 : ℝ) ^ (m + 7)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_projCLM_initBlockCoords (zm : CombSpace rapidFarahFamily)) η (by positivity)
    let s' := max N₀ (s + 1)
    let pm := CombSpace.projCLM rapidFarahFamily (initBlockCoords s' : Set ℕ+)
      (zm : CombSpace rapidFarahFamily)
    have hdist : ‖pm - (zm : CombSpace rapidFarahFamily)‖ < η := by
      simpa [pm, dist_eq_norm] using hN₀ s' (le_max_left _ _)
    have hη_le : η ≤ 1 / 128 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 7 ≤ m + 7)).trans_eq
        (by norm_num)
    have hpm_pos : 0 < ‖pm‖ := by
      have htri := norm_le_insert pm (zm : CombSpace rapidFarahFamily)
      linarith
    let xm := ‖pm‖⁻¹ • pm
    have hxm_norm : ‖xm‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpm_pos),
        inv_mul_cancel₀ hpm_pos.ne']
    have hxm_zm : ‖xm - (zm : CombSpace rapidFarahFamily)‖ ≤ (1 / 2 : ℝ) ^ (m + 6) := by
      have hxm_pm : xm - pm = (1 - ‖pm‖) • xm := by
        simp only [xm, sub_smul, one_smul]; rw [smul_smul, mul_inv_cancel₀ hpm_pos.ne', one_smul]
      have hnorm_xm_pm : ‖xm - pm‖ ≤ η := by
        rw [hxm_pm, norm_smul, hxm_norm, mul_one, Real.norm_eq_abs, ← hzm_norm]
        exact (abs_norm_sub_norm_le _ _).trans (by rw [norm_sub_rev]; exact hdist.le)
      calc ‖xm - (zm : CombSpace rapidFarahFamily)‖
          ≤ ‖xm - pm‖ + ‖pm - (zm : CombSpace rapidFarahFamily)‖ :=
            norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ η + η := add_le_add hnorm_xm_pm hdist.le
        _ = (1 / 2 : ℝ) ^ (m + 6) := by simp only [η]; ring
    classical
    let suppFin : Finset ℕ+ := (initBlockCoords s').filter fun u ↦ xm u ≠ 0
    have hxm_supp : ∀ u : ℕ+, xm u ≠ 0 → u ∈ suppFin := fun u hne ↦ by
      refine Finset.mem_filter.mpr ⟨?_, hne⟩
      by_contra hun
      have hnot : u ∉ (initBlockCoords s' : Set ℕ+) := Finset.mem_coe.not.mpr hun
      apply hne
      rw [CombSpace.smul_apply, CombSpace.coe_projCLM, coordProj_apply_of_notMem hnot, mul_zero]
    let Dm := suppFin.image dyadicBlockOf
    have hDm_ne : Dm.Nonempty := by
      have hxm_ne : xm ≠ 0 := fun h0 ↦ by simp [h0] at hxm_norm
      have hex_u : ∃ u : ℕ+, xm u ≠ 0 := by
        by_contra hall; push Not at hall; exact hxm_ne (CombSpace.ext (funext hall))
      obtain ⟨u, hu⟩ := hex_u
      exact ⟨dyadicBlockOf u, Finset.mem_image_of_mem _ (hxm_supp u hu)⟩
    refine ⟨(s', xm, zm, Dm), lt_of_lt_of_le (Nat.lt_succ_self s) (le_max_right _ _),
      hDm_ne, fun b hb ↦ ?_, fun u hu ↦ Finset.mem_image_of_mem _ (hxm_supp u hu),
      hxm_norm, hxm_zm⟩
    rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
    refine ⟨?_, mem_initBlockCoords_iff.mp (Finset.mem_filter.mp hu).1⟩
    by_contra hle
    have hu_in : u ∈ initBlockCoords s := mem_initBlockCoords_iff.mpr (not_lt.mp hle)
    apply (Finset.mem_filter.mp hu).2
    rw [CombSpace.smul_apply, CombSpace.coe_projCLM]
    by_cases hmem : u ∈ (initBlockCoords s' : Set ℕ+)
    · rw [coordProj_apply_of_mem hmem, hzm_van u hu_in, mul_zero]
    · rw [coordProj_apply_of_notMem hmem, mul_zero]
  obtain ⟨q₀, hq₀⟩ := hex_gliding 0 0
  obtain ⟨glid, hglid0, hglid_succ⟩ := exists_seq_of_step q₀
    (R := fun m p q ↦ p.1 < q.1 ∧ q.2.2.2.Nonempty ∧
      (∀ b ∈ q.2.2.2, p.1 < (b : ℕ) ∧ (b : ℕ) ≤ q.1) ∧
      (∀ u : ℕ+, q.2.1 u ≠ 0 → dyadicBlockOf u ∈ q.2.2.2) ∧ ‖q.2.1‖ = 1 ∧
      ‖q.2.1 - (q.2.2.1 : CombSpace rapidFarahFamily)‖ ≤ (1 / 2 : ℝ) ^ (m + 1 + 6))
    fun m p ↦ hex_gliding (m + 1) p.1
  let sSeq : ℕ → ℕ := fun m ↦ (glid m).1
  let xSeq : ℕ → CombSpace rapidFarahFamily := fun m ↦ (glid m).2.1
  let zSeq : ℕ → M := fun m ↦ (glid m).2.2.1
  let DSeq : ℕ → Finset ℕ+ := fun m ↦ (glid m).2.2.2
  have hs_mono : StrictMono sSeq := strictMono_nat_of_lt_succ fun m ↦ (hglid_succ m).1
  have hD_upper : ∀ m, ∀ b ∈ DSeq m, (b : ℕ) ≤ sSeq m := fun m b hb ↦ by
    cases m with
    | zero => exact ((hglid0 ▸ hq₀).2.2.1 b hb).2
    | succ m => exact ((hglid_succ m).2.2.1 b hb).2
  have hxSeq_supp : ∀ m u, xSeq m u ≠ 0 → dyadicBlockOf u ∈ DSeq m := fun m ↦ by
    cases m with
    | zero => exact (hglid0 ▸ hq₀).2.2.2.1
    | succ m => exact (hglid_succ m).2.2.2.1
  have hxSeq_norm : ∀ m, ‖xSeq m‖ = 1 := fun m ↦ by
    cases m with
    | zero => exact (hglid0 ▸ hq₀).2.2.2.2.1
    | succ m => exact (hglid_succ m).2.2.2.2.1
  have hxSeq_dist : ∀ m, ‖xSeq m - (zSeq m : CombSpace rapidFarahFamily)‖ ≤
      (1 / 2 : ℝ) ^ (m + 6) := fun m ↦ by
    cases m with
    | zero => exact (hglid0 ▸ hq₀).2.2.2.2.2
    | succ m => exact (hglid_succ m).2.2.2.2.2
  have hxSeq_block : IsRapidBlockSeq xSeq DSeq := by
    refine isRapidBlockSeq_iff.mpr ⟨fun m ↦ ?_, fun m₁ m₂ hlt a ha b hb ↦ ?_,
      hxSeq_supp, hxSeq_norm⟩
    · cases m with
      | zero => exact (hglid0 ▸ hq₀).2.1
      | succ m => exact (hglid_succ m).2.1
    · change (a : ℕ) < (b : ℕ)
      cases m₂ with
      | zero => omega
      | succ m₂ =>
        have ha_le := hD_upper m₁ a ha
        have hb_gt := ((hglid_succ m₂).2.2.1 b hb).1
        have hs_le : sSeq m₁ ≤ sSeq m₂ := hs_mono.monotone (Nat.lt_succ_iff.mp hlt)
        dsimp only [sSeq] at ha_le hs_le
        omega
  have hex_yw (k t : ℕ) :
      ∃ p : ℕ × CombSpace rapidFarahFamily × M,
        t ≤ p.1 ∧
        (∀ u : ℕ+, p.2.1 u ≠ 0 → t < (dyadicBlockOf u : ℕ) ∧ (dyadicBlockOf u : ℕ) ≤ p.1) ∧
        ‖p.2.1‖ = 1 ∧ ‖p.2.1 - (p.2.2 : CombSpace rapidFarahFamily)‖ ≤ 1 / 4 ∧
        ∀ (z : CombSpace rapidFarahFamily),
          (∀ u : ℕ+, z u ≠ 0 → (dyadicBlockOf u : ℕ) ≤ t) →
          ∀ β : ℝ, ‖z‖ + |β| / 2 ≤ ‖z + β • p.2.1‖ := by
    have hx_shift : IsRapidBlockSeq (fun m ↦ xSeq (m + k)) (fun m ↦ DSeq (m + k)) := by
      rcases isRapidBlockSeq_iff.mp hxSeq_block with ⟨h1, h2, h3, h4⟩
      exact isRapidBlockSeq_iff.mpr ⟨fun _ ↦ h1 _, fun _ _ hlt ↦ h2 (by omega),
        fun _ ↦ h3 _, fun _ ↦ h4 _⟩
    obtain ⟨E, c, _, hc_pos, hc_le, hy_norm, ⟨B, hBt, hyB⟩, hstep⟩ :=
      exists_rapidFarah_l1_step_finset hx_shift t
    let yk := c • ∑ m ∈ E, xSeq (m + k)
    let wk : M := c • ∑ m ∈ E, zSeq (m + k)
    let t' := max t (B.sup fun b : ℕ+ ↦ (b : ℕ))
    have hyw_dist : ‖yk - (wk : CombSpace rapidFarahFamily)‖ ≤ 1 / 4 := by
      have hwk_coe : (wk : CombSpace rapidFarahFamily) =
          c • ∑ m ∈ E, (zSeq (m + k) : CombSpace rapidFarahFamily) := by simp [wk]
      have hdiff : yk - (wk : CombSpace rapidFarahFamily) =
          c • ∑ m ∈ E, (xSeq (m + k) - (zSeq (m + k) : CombSpace rapidFarahFamily)) := by
        rw [hwk_coe, ← smul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      calc c * ‖∑ m ∈ E, (xSeq (m + k) - (zSeq (m + k) : CombSpace rapidFarahFamily))‖
          ≤ 1 * ∑ m ∈ E, ‖xSeq (m + k) - (zSeq (m + k) : CombSpace rapidFarahFamily)‖ :=
            mul_le_mul hc_le (norm_sum_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ∑ m ∈ E, (1 / 2 : ℝ) ^ (m + k + 6) := by
            rw [one_mul]; exact Finset.sum_le_sum fun m _ ↦ hxSeq_dist (m + k)
        _ ≤ (1 / 2 : ℝ) ^ (k + 5) := geometric_tail_sum_le k
        _ ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ ≤ 1 / 4 := by norm_num
    refine ⟨(t', yk, wk), le_max_left _ _, fun u hu ↦ ?_, hy_norm, hyw_dist, hstep⟩
    have huB := hyB u hu
    exact ⟨hBt _ huB, (Finset.le_sup (f := fun b : ℕ+ ↦ (b : ℕ)) huB).trans (le_max_right _ _)⟩
  obtain ⟨p₀, hp₀⟩ := hex_yw 0 0
  obtain ⟨yw, hyw0, hyw_succ⟩ := exists_seq_of_step p₀
    (R := fun k prev p ↦ prev.1 ≤ p.1 ∧
      (∀ u : ℕ+, p.2.1 u ≠ 0 → prev.1 < (dyadicBlockOf u : ℕ) ∧ (dyadicBlockOf u : ℕ) ≤ p.1) ∧
      ‖p.2.1‖ = 1 ∧ ‖p.2.1 - (p.2.2 : CombSpace rapidFarahFamily)‖ ≤ 1 / 4 ∧
      ∀ (z : CombSpace rapidFarahFamily),
        (∀ u : ℕ+, z u ≠ 0 → (dyadicBlockOf u : ℕ) ≤ prev.1) →
        ∀ β : ℝ, ‖z‖ + |β| / 2 ≤ ‖z + β • p.2.1‖)
    fun k prev ↦ hex_yw (k + 1) prev.1
  let tSeq : ℕ → ℕ := fun k ↦ (yw k).1
  let ySeq : ℕ → CombSpace rapidFarahFamily := fun k ↦ (yw k).2.1
  let wSeq : ℕ → M := fun k ↦ (yw k).2.2
  have ht_mono : Monotone tSeq := monotone_nat_of_le_succ fun k ↦ (hyw_succ k).1
  have hy_upper : ∀ k u, ySeq k u ≠ 0 → (dyadicBlockOf u : ℕ) ≤ tSeq k := fun k u hu ↦ by
    cases k with
    | zero => exact ((hyw0 ▸ hp₀).2.1 u hu).2
    | succ k => exact ((hyw_succ k).2.1 u hu).2
  have hy_norm : ∀ k, ‖ySeq k‖ = 1 := fun k ↦ by
    cases k with
    | zero => exact (hyw0 ▸ hp₀).2.2.1
    | succ k => exact (hyw_succ k).2.2.1
  have hyw_dist : ∀ k, ‖ySeq k - (wSeq k : CombSpace rapidFarahFamily)‖ ≤ 1 / 4 := fun k ↦ by
    cases k with
    | zero => exact (hyw0 ▸ hp₀).2.2.2.1
    | succ k => exact (hyw_succ k).2.2.2.1
  have hy_step : ∀ k (z : CombSpace rapidFarahFamily),
      (∀ u : ℕ+, z u ≠ 0 → (dyadicBlockOf u : ℕ) ≤ (if k = 0 then 0 else tSeq (k - 1))) →
      ∀ β : ℝ, ‖z‖ + |β| / 2 ≤ ‖z + β • ySeq k‖ := fun k ↦ by
    cases k with
    | zero => exact (hyw0 ▸ hp₀).2.2.2.2
    | succ k => exact (hyw_succ k).2.2.2.2
  have hy_sum_ge (β : ℕ → ℝ) : ∀ K : ℕ,
      ((1 / 2 : ℝ) * ∑ k ∈ Finset.range K, |β k| ≤ ‖∑ k ∈ Finset.range K, β k • ySeq k‖) ∧
      (∀ u : ℕ+, (∑ k ∈ Finset.range K, β k • ySeq k) u ≠ 0 →
        (dyadicBlockOf u : ℕ) ≤ (if K = 0 then 0 else tSeq (K - 1))) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rcases ih with ⟨hK_norm, hK_supp⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine ⟨by linarith [hy_step K (∑ k ∈ Finset.range K, β k • ySeq k) hK_supp (β K)],
        fun u hu ↦ ?_⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, CombSpace.add_apply,
        CombSpace.smul_apply] at hu ⊢
      by_cases h1 : (∑ k ∈ Finset.range K, β k • ySeq k) u = 0
      · rw [h1, zero_add] at hu; exact hy_upper K u (right_ne_zero_of_mul hu)
      · have hle := hK_supp u h1
        rcases Nat.eq_zero_or_pos K with rfl | hKpos
        · have hpos_u := (dyadicBlockOf u).pos; simp only [↓reduceIte] at hle; omega
        · simp only [hKpos.ne', ↓reduceIte] at hle; exact hle.trans (ht_mono (by omega))
  have hw_norm_le : ∀ k : ℕ, ‖(wSeq k : CombSpace rapidFarahFamily)‖ ≤ 5 / 4 := fun k ↦ by
    have htri := norm_le_insert' (wSeq k : CombSpace rapidFarahFamily) (ySeq k)
    rw [norm_sub_rev] at htri
    linarith [hy_norm k, hyw_dist k]
  have hw_sum_ge (K : ℕ) (β : ℕ → ℝ) :
      (1 / 4 : ℝ) * ∑ k ∈ Finset.range K, |β k| ≤
        ‖∑ k ∈ Finset.range K, β k • (wSeq k : CombSpace rapidFarahFamily)‖ := by
    have herr : ‖∑ k ∈ Finset.range K,
        β k • (ySeq k - (wSeq k : CombSpace rapidFarahFamily))‖ ≤
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range K, |β k| := by
      calc ‖∑ k ∈ Finset.range K, β k • (ySeq k - (wSeq k : CombSpace rapidFarahFamily))‖
          ≤ ∑ k ∈ Finset.range K, ‖β k • (ySeq k - (wSeq k : CombSpace rapidFarahFamily))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K, |β k| * (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hyw_dist k) (abs_nonneg _)
        _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.range K, |β k| := by rw [Finset.mul_sum]; ring_nf
    have hdiff_eq : (∑ k ∈ Finset.range K, β k • ySeq k) -
        (∑ k ∈ Finset.range K, β k • (wSeq k : CombSpace rapidFarahFamily)) =
        ∑ k ∈ Finset.range K, β k • (ySeq k - (wSeq k : CombSpace rapidFarahFamily)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
    have htri := norm_sub_le_norm_sub_add_norm_sub (∑ k ∈ Finset.range K, β k • ySeq k)
      (∑ k ∈ Finset.range K, β k • (wSeq k : CombSpace rapidFarahFamily)) 0
    simp only [sub_zero] at htri
    rw [hdiff_eq] at htri
    linarith [(hy_sum_ge β K).1]
  have hsum_lp (a : ℓ^1(ℕ, ℝ)) :
      Summable fun k : ℕ ↦ (a k) • (wSeq k : CombSpace rapidFarahFamily) := by
    have ha_sum : Summable fun k : ℕ ↦ |a k| := by
      simpa [Real.rpow_one, Real.norm_eq_abs] using (memℓp_gen_iff zero_lt_one).mp a.2
    refine Summable.of_norm_bounded (ha_sum.mul_left (5 / 4)) fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm (5 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hw_norm_le k) (abs_nonneg _)
  have hT₀_bound (a : ℓ^1(ℕ, ℝ)) :
      ‖∑' k : ℕ, (a k) • (wSeq k : CombSpace rapidFarahFamily)‖ ≤ (5 / 4) * ‖a‖ := by
    have ha_sum : Summable fun k : ℕ ↦ |a k| := by
      simpa [Real.rpow_one, Real.norm_eq_abs] using (memℓp_gen_iff zero_lt_one).mp a.2
    have hnorm_a : ‖a‖ = ∑' k : ℕ, |a k| := by
      simpa [Real.rpow_one, Real.norm_eq_abs] using lp.norm_eq_tsum_rpow zero_lt_one a
    have htend_l : Tendsto
        (fun K : ℕ ↦ ‖∑ k ∈ Finset.range K, (a k) • (wSeq k : CombSpace rapidFarahFamily)‖)
        atTop (𝓝 ‖∑' k : ℕ, (a k) • (wSeq k : CombSpace rapidFarahFamily)‖) :=
      (hsum_lp a).hasSum.tendsto_sum_nat.norm
    have htend_r : Tendsto (fun K : ℕ ↦ (5 / 4 : ℝ) * ∑ k ∈ Finset.range K, |a k|)
        atTop (𝓝 ((5 / 4 : ℝ) * ‖a‖)) := by
      rw [hnorm_a]; exact tendsto_const_nhds.mul ha_sum.hasSum.tendsto_sum_nat
    refine le_of_tendsto_of_tendsto htend_l htend_r (Filter.Eventually.of_forall fun K ↦ ?_)
    calc ‖∑ k ∈ Finset.range K, (a k) • (wSeq k : CombSpace rapidFarahFamily)‖
        ≤ ∑ k ∈ Finset.range K, ‖(a k) • (wSeq k : CombSpace rapidFarahFamily)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, |a k| * (5 / 4 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hw_norm_le k) (abs_nonneg _)
      _ = (5 / 4 : ℝ) * ∑ k ∈ Finset.range K, |a k| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hT₀_mem (a : ℓ^1(ℕ, ℝ)) :
      (∑' k : ℕ, (a k) • (wSeq k : CombSpace rapidFarahFamily)) ∈ M :=
    hM_cl.mem_of_tendsto (hsum_lp a).hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun K ↦
        Submodule.sum_mem M fun k _ ↦ Submodule.smul_mem M _ (wSeq k).2)
  let T : ℓ^1(ℕ, ℝ) →L[ℝ] M := LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨∑' k : ℕ, (a k) • (wSeq k : CombSpace rapidFarahFamily), hT₀_mem a⟩
      map_add' := fun a b ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hsum_lp a).tsum_add (hsum_lp b)
      map_smul' := fun c a ↦ Subtype.ext <| by
        simp only [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply]
        exact (hsum_lp a).tsum_const_smul c }
    (5 / 4)
    fun a ↦ hT₀_bound a
  refine (NormedSpace.containsCopy_iff ℝ ℓ^1(ℕ, ℝ) M).mpr ⟨T, 1 / 4, by positivity, fun a ↦ ?_⟩
  have ha_sum : Summable fun k : ℕ ↦ |a k| := by
    simpa [Real.rpow_one, Real.norm_eq_abs] using (memℓp_gen_iff zero_lt_one).mp a.2
  have hnorm_a : ‖a‖ = ∑' k : ℕ, |a k| := by
    simpa [Real.rpow_one, Real.norm_eq_abs] using lp.norm_eq_tsum_rpow zero_lt_one a
  have htend_lhs : Tendsto (fun K : ℕ ↦ (1 / 4 : ℝ) * ∑ k ∈ Finset.range K, |a k|)
      atTop (𝓝 ((1 / 4 : ℝ) * ‖a‖)) := by
    rw [hnorm_a]; exact tendsto_const_nhds.mul ha_sum.hasSum.tendsto_sum_nat
  have htend_rhs : Tendsto
      (fun K : ℕ ↦ ‖∑ k ∈ Finset.range K, (a k) • (wSeq k : CombSpace rapidFarahFamily)‖)
      atTop (𝓝 ‖T a‖) :=
    (hsum_lp a).hasSum.tendsto_sum_nat.norm
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Filter.Eventually.of_forall fun K ↦ hw_sum_ge K a)

/-- $X_{\mathrm{rFh}}$ contains no isomorphic copy of $c_0$ (`ZOO-fin.tex:674`). -/
theorem not_containsCopy_zeroAtInfty_rapidFarah :
    ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace rapidFarahFamily) :=
  isSaturatedBy_lp_one_rapidFarah.not_containsCopy_of_lp_one_zeroAtInfty

/-! ### 5. Block-average span $[(x_n)] \subseteq X_{\mathrm{rFh}}$ -/

/-- Closed linear span $[(x_n)] \subseteq X_{\mathrm{rFh}}$ of the normalized dyadic block
averages $x_n = \chi_{I_n} / |I_n|$ (`ZOO-fin.tex:671`). -/
def rapidAvgSubspace : Submodule ℝ (CombSpace rapidFarahFamily) :=
  (Submodule.span ℝ (Set.range rapidAvgVec)).topologicalClosure

theorem rapidAvgSubspace_def :
    rapidAvgSubspace = (Submodule.span ℝ (Set.range rapidAvgVec)).topologicalClosure := by rfl

theorem isClosed_rapidAvgSubspace :
    IsClosed (rapidAvgSubspace : Set (CombSpace rapidFarahFamily)) :=
  Submodule.isClosed_topologicalClosure _

instance instCompleteSpaceRapidAvgSubspace : CompleteSpace rapidAvgSubspace :=
  isClosed_rapidAvgSubspace.completeSpace_coe

theorem rapidAvgVec_mem_rapidAvgSubspace (n : ℕ+) : rapidAvgVec n ∈ rapidAvgSubspace :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Normalized block average $x_n$ viewed as an element of $[(x_n)]$. -/
def rapidAvgSubspaceVec (n : ℕ+) : rapidAvgSubspace :=
  ⟨rapidAvgVec n, rapidAvgVec_mem_rapidAvgSubspace n⟩

@[simp]
theorem coe_rapidAvgSubspaceVec (n : ℕ+) :
    (rapidAvgSubspaceVec n : CombSpace rapidFarahFamily) = rapidAvgVec n := by rfl

theorem norm_rapidAvgSubspaceVec (n : ℕ+) : ‖rapidAvgSubspaceVec n‖ = 1 :=
  norm_rapidAvgVec n

/-- $[(x_n)] \subseteq X_{\mathrm{rFh}}$ is $\ell_1$-saturated (`ZOO-fin.tex:671`). -/
theorem isSaturatedBy_lp_one_rapidAvgSubspace :
    NormedSpace.IsSaturatedBy ℝ ℓ^1(ℕ, ℝ) rapidAvgSubspace :=
  isSaturatedBy_lp_one_rapidFarah.submodule isClosed_rapidAvgSubspace

/-- $[(x_n)]$ contains no isomorphic copy of $c_0$ (`ZOO-fin.tex:674`). -/
theorem not_containsCopy_zeroAtInfty_rapidAvgSubspace :
    ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) rapidAvgSubspace :=
  isSaturatedBy_lp_one_rapidAvgSubspace.not_containsCopy_of_lp_one_zeroAtInfty

/-- $(x_n)$ is weakly null inside $[(x_n)]$. -/
theorem tendsto_toWeakSpace_rapidAvgSubspaceVec :
    Tendsto (fun k : ℕ ↦ toWeakSpace ℝ rapidAvgSubspace (rapidAvgSubspaceVec k.succPNat))
      atTop (𝓝 0) :=
  tendsto_weak_of_harmonic_signed_bound fun m hm σ hσ K ↦ by
    rw [← Submodule.norm_coe]
    have hcoe : ((∑ j ∈ Finset.range K, σ j • rapidAvgSubspaceVec (m j).succPNat :
        rapidAvgSubspace) : CombSpace rapidFarahFamily) =
        ∑ j ∈ Finset.range K, σ j • rapidAvgVec (m j).succPNat := by simp
    rw [hcoe]
    exact norm_sum_signed_rapidAvgVec_le (m := fun j ↦ (m j).succPNat)
      (fun _ _ hab ↦ Nat.add_lt_add_right (hm hab) 1) hσ K

/-- $[(x_n)]$ fails the Schur property (`ZOO-fin.tex:671`). -/
theorem not_hasSchurProperty_rapidAvgSubspace :
    ¬ NormedSpace.HasSchurProperty ℝ rapidAvgSubspace := fun hschur ↦ by
  have htend := ((NormedSpace.hasSchurProperty_iff_tendsto_zero.mp hschur)
    tendsto_toWeakSpace_rapidAvgSubspaceVec).norm
  simp only [norm_rapidAvgSubspaceVec, norm_zero] at htend
  exact zero_ne_one (tendsto_nhds_unique htend tendsto_const_nhds)

/-- Coordinate functional $x_n^* : [(x_n)] \toL[\mathbb{R}] \mathbb{R}$ summing coordinates over
$I_n$. -/
def rapidAvgCoord (n : ℕ+) : StrongDual ℝ rapidAvgSubspace :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∑ k ∈ dyadicBlockFinset n, (v : CombSpace rapidFarahFamily) k
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
    1
    fun v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      calc |∑ k ∈ dyadicBlockFinset n, (v : CombSpace rapidFarahFamily) k|
          ≤ ∑ k ∈ dyadicBlockFinset n, |(v : CombSpace rapidFarahFamily) k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ rapidBlockSeminorm n 1 (v : CombSpace rapidFarahFamily) :=
            sum_le_rapidBlockSeminorm (mem_rapidBlockAdmissible_iff.mpr ⟨Subset.rfl, by simp⟩) _
        _ ≤ ‖v‖ := rapidBlockSeminorm_le_norm n 1 _

@[simp]
theorem rapidAvgCoord_apply (n : ℕ+) (v : rapidAvgSubspace) :
    rapidAvgCoord n v = ∑ k ∈ dyadicBlockFinset n, (v : CombSpace rapidFarahFamily) k := by rfl

theorem rapidAvgCoord_rapidAvgSubspaceVec_same (n : ℕ+) :
    rapidAvgCoord n (rapidAvgSubspaceVec n) = 1 := by
  rw [rapidAvgCoord_apply, coe_rapidAvgSubspaceVec]
  have hval : ∀ k ∈ dyadicBlockFinset n, rapidAvgVec n k = (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹ := fun k hk ↦
    rapidAvgVec_apply_of_mem (by simpa using hk)
  rw [Finset.sum_congr rfl hval, Finset.sum_const, card_dyadicBlockFinset, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]

theorem rapidAvgCoord_rapidAvgSubspaceVec_of_ne {m n : ℕ+} (hmn : m ≠ n) :
    rapidAvgCoord m (rapidAvgSubspaceVec n) = 0 := by
  rw [rapidAvgCoord_apply, coe_rapidAvgSubspaceVec]
  refine Finset.sum_eq_zero fun k hk ↦ rapidAvgVec_apply_of_notMem fun hkn ↦ hmn <|
    (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hk).symm.trans
      (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkn)

private theorem rapidAvgSubspace_apply_eq (v : rapidAvgSubspace) (n : ℕ+) {k : ℕ+}
    (hk : k ∈ dyadicBlock n) :
    (v : CombSpace rapidFarahFamily) k = rapidAvgCoord n v * (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹ := by
  let L : StrongDual ℝ (CombSpace rapidFarahFamily) :=
    CombSpace.coordCLM rapidFarahFamily k -
      (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹ • ∑ j ∈ dyadicBlockFinset n, CombSpace.coordCLM rapidFarahFamily j
  have hcl : IsClosed (L ⁻¹' ({0} : Set ℝ)) := isClosed_singleton.preimage L.continuous
  have hmem : (v : CombSpace rapidFarahFamily) ∈ L ⁻¹' ({0} : Set ℝ) := by
    have hv_cl : (v : CombSpace rapidFarahFamily) ∈
        closure (Submodule.span ℝ (Set.range rapidAvgVec) : Set (CombSpace rapidFarahFamily)) := by
      rw [← Submodule.topologicalClosure_coe]; exact v.2
    refine closure_minimal ?_ hcl hv_cl
    intro w hw
    change w ∈ LinearMap.ker L.toLinearMap
    refine Submodule.span_le.mpr ?_ hw
    rintro _ ⟨m, rfl⟩
    change L (rapidAvgVec m) = 0
    simp only [L, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, CombSpace.coordCLM_apply,
      smul_eq_mul]
    by_cases hmn : m = n
    · subst hmn
      rw [rapidAvgVec_apply_of_mem hk]
      have hsum : ∑ j ∈ dyadicBlockFinset m, rapidAvgVec m j = 1 :=
        rapidAvgCoord_rapidAvgSubspaceVec_same m
      rw [hsum, mul_one, sub_self]
    · have hknot : k ∉ dyadicBlock m := fun hkm ↦ hmn <|
        (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkm).symm.trans
          (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hk)
      have hsum : ∑ j ∈ dyadicBlockFinset n, rapidAvgVec m j = 0 :=
        rapidAvgCoord_rapidAvgSubspaceVec_of_ne (Ne.symm hmn)
      rw [rapidAvgVec_apply_of_notMem hknot, hsum, mul_zero, sub_self]
  have h0 : L (v : CombSpace rapidFarahFamily) = 0 := hmem
  simp only [L, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, CombSpace.coordCLM_apply,
    smul_eq_mul] at h0
  rw [rapidAvgCoord_apply]; linarith

private theorem projCLM_biUnion_dyadicBlockFinset_eq_sum (S : Finset ℕ+) (v : rapidAvgSubspace) :
    CombSpace.projCLM rapidFarahFamily ((S.biUnion dyadicBlockFinset : Finset ℕ+) : Set ℕ+)
      (v : CombSpace rapidFarahFamily) =
      ∑ n ∈ S, rapidAvgCoord n v • rapidAvgVec n := by
  ext k
  let m := dyadicBlockOf k
  have hkm : k ∈ dyadicBlock m := mem_dyadicBlock_dyadicBlockOf k
  have hk_mem_iff : k ∈ S.biUnion dyadicBlockFinset ↔ m ∈ S := by
    simp only [Finset.mem_biUnion, mem_dyadicBlockFinset_iff_dyadicBlockOf_eq]
    refine ⟨fun ⟨b, hbS, hkb⟩ ↦ ?_, fun hmS ↦ ⟨m, hmS, rfl⟩⟩
    dsimp only [m]; rwa [hkb]
  rw [CombSpace.coe_projCLM, CombSpace.sum_apply]
  by_cases hmS : m ∈ S
  · rw [coordProj_apply_of_mem (Finset.mem_coe.mpr (hk_mem_iff.mpr hmS)),
      rapidAvgSubspace_apply_eq v m hkm, Finset.sum_eq_single m]
    · rw [CombSpace.smul_apply, rapidAvgVec_apply_of_mem hkm]
    · intro n _ hnm
      rw [CombSpace.smul_apply, rapidAvgVec_apply_of_notMem fun hkn ↦ hnm
        ((mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkn).symm.trans rfl), mul_zero]
    · intro hnot; exact absurd hmS hnot
  · rw [coordProj_apply_of_notMem (Finset.mem_coe.not.mpr (hk_mem_iff.not.mpr hmS))]
    refine (Finset.sum_eq_zero fun n hnS ↦ ?_).symm
    have hmn : m ≠ n := fun h ↦ hmS (h ▸ hnS)
    rw [CombSpace.smul_apply, rapidAvgVec_apply_of_notMem fun hkn ↦ hmn
      (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkn), mul_zero]

/-- The normalized dyadic block averages $(x_n)_{n \in \mathbb{N}_+}$ form a $1$-unconditional
Schauder basis of $[(x_n)] \subseteq X_{\mathrm{rFh}}$ (`ZOO-fin.tex:671`). -/
def rapidAvgBasis : UnconditionalSchauderBasis ℕ+ ℝ rapidAvgSubspace where
  basis := rapidAvgSubspaceVec
  coord := rapidAvgCoord
  ortho i j := by
    classical
    by_cases hij : i = j
    · subst hij; rw [rapidAvgCoord_rapidAvgSubspaceVec_same]; simp
    · rw [rapidAvgCoord_rapidAvgSubspaceVec_of_ne hij]; simp [hij]
  expansion v := by
    rw [HasSum, SummationFilter.unconditional_filter]
    have htend_set : Tendsto (fun S : Finset ℕ+ ↦ S.biUnion dyadicBlockFinset) atTop atTop :=
      Filter.tendsto_atTop.mpr fun E₀ ↦ Filter.eventually_atTop.mpr ⟨E₀.image dyadicBlockOf,
        fun S hS u hu ↦ Finset.mem_biUnion.mpr ⟨dyadicBlockOf u,
          hS (Finset.mem_image_of_mem _ hu),
          mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mpr rfl⟩⟩
    have htend_amb := (CombSpace.tendsto_projCLM_finset rapidFarahFamily
      (v : CombSpace rapidFarahFamily)).comp htend_set
    rw [Metric.tendsto_atTop] at htend_amb ⊢
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := htend_amb ε hε
    refine ⟨S₀, fun S hS ↦ ?_⟩
    have hcoe : ((∑ n ∈ S, rapidAvgCoord n v • rapidAvgSubspaceVec n : rapidAvgSubspace) :
        CombSpace rapidFarahFamily) =
        CombSpace.projCLM rapidFarahFamily ((S.biUnion dyadicBlockFinset : Finset ℕ+) : Set ℕ+)
          (v : CombSpace rapidFarahFamily) := by
      rw [projCLM_biUnion_dyadicBlockFinset_eq_sum]; simp
    rw [Subtype.dist_eq, hcoe]; exact hS₀ S hS

@[simp]
theorem rapidAvgBasis_apply (n : ℕ+) : rapidAvgBasis n = rapidAvgSubspaceVec n := by rfl

@[simp]
theorem rapidAvgBasis_coord (n : ℕ+) : rapidAvgBasis.coord n = rapidAvgCoord n := by rfl

theorem isNormalized_rapidAvgBasis : rapidAvgBasis.IsNormalized := by
  rw [GeneralSchauderBasis.isNormalized_iff]; intro n; simp

theorem nnnormProjBound_rapidAvgBasis_le_one : (rapidAvgBasis.nnNormProjBound : ℝ) ≤ 1 := by
  have hS (S : Finset ℕ+) : ‖rapidAvgBasis.proj S‖₊ ≤ (1 : ℝ≥0) := by
    change ‖rapidAvgBasis.proj S‖ ≤ (1 : ℝ)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← Submodule.norm_coe, ← Submodule.norm_coe]
    have hcoe : (rapidAvgBasis.proj S v : CombSpace rapidFarahFamily) =
        CombSpace.projCLM rapidFarahFamily ((S.biUnion dyadicBlockFinset : Finset ℕ+) : Set ℕ+)
          (v : CombSpace rapidFarahFamily) := by
      rw [GeneralSchauderBasis.proj_apply, projCLM_biUnion_dyadicBlockFinset_eq_sum]; simp
    rw [hcoe]
    exact CombSpace.norm_projCLM_apply_le _ _ _
  change ((⨆ S : Finset ℕ+, ‖rapidAvgBasis.proj S‖₊ : ℝ≥0) : ℝ) ≤ 1
  exact_mod_cast ciSup_le hS

/-- `ℕ`-indexed presentation $k \mapsto x_{k+1}$ of `rapidAvgBasis`, used to state bounded
completeness on `SchauderBasis` (`ZOO-fin.tex:674`). -/
def rapidAvgBasisNat : UnconditionalSchauderBasis ℕ ℝ rapidAvgSubspace where
  basis k := rapidAvgSubspaceVec k.succPNat
  coord k := rapidAvgCoord k.succPNat
  ortho i j := by
    classical
    by_cases hij : i = j
    · subst hij; rw [rapidAvgCoord_rapidAvgSubspaceVec_same]; simp
    · have hne : i.succPNat ≠ j.succPNat := fun h ↦
        hij (Nat.succ.inj (congrArg (fun z : ℕ+ ↦ (z : ℕ)) h))
      rw [rapidAvgCoord_rapidAvgSubspaceVec_of_ne hne]; simp [hij]
  expansion v := by
    rw [HasSum, SummationFilter.unconditional_filter]
    have htend_img : Tendsto (fun S : Finset ℕ ↦ S.image Nat.succPNat) atTop atTop :=
      Filter.tendsto_atTop.mpr fun T ↦ Filter.eventually_atTop.mpr
        ⟨T.image fun n : ℕ+ ↦ (n : ℕ) - 1, fun S hS n hn ↦ Finset.mem_image.mpr
          ⟨(n : ℕ) - 1, hS (Finset.mem_image_of_mem _ hn),
            PNat.eq (Nat.sub_add_cancel n.pos)⟩⟩
    have hexp := rapidAvgBasis.expansion v
    rw [HasSum, SummationFilter.unconditional_filter] at hexp
    refine (hexp.comp htend_img).congr fun S ↦ ?_
    dsimp only [Function.comp_apply]
    exact Finset.sum_image fun a _ b _ hab ↦
      Nat.succ.inj (congrArg (fun z : ℕ+ ↦ (z : ℕ)) hab)

/-- The unconditional basis $(x_n)$ of $[(x_n)] \subseteq X_{\mathrm{rFh}}$ is boundedly complete
(`ZOO-fin.tex:674`). -/
theorem isBoundedlyComplete_rapidAvgBasisNat :
    rapidAvgBasisNat.toSchauderBasis.IsBoundedlyComplete := by
  by_contra hnbc
  obtain ⟨N, _, ⟨e⟩⟩ :=
    UnconditionalSchauderBasis.exists_closed_equiv_zeroAtInfty_of_not_isBoundedlyComplete
      rapidAvgBasisNat hnbc
  exact not_containsCopy_zeroAtInfty_rapidAvgSubspace
    (NormedSpace.ContainsCopy.of_continuousLinearEquiv e.symm).of_submodule

/-- Exact extended norm on $\mathbb{R}^{\mathbb{N}_+}$ induced along $x_n = \chi_{I_n} / |I_n|$. -/
def rapidAvgENorm (a : ℕ+ → ℝ) : ℝ≥0∞ :=
  ⨆ (nseq : ℕ → ℕ+) (_ : StrictMono nseq),
    ∑' k : ℕ, ENNReal.ofReal
      (|a (nseq k)| * (((2 ^ ((nseq k : ℕ) - 1) / (k + 1) : ℕ) : ℝ) /
        (2 ^ ((nseq k : ℕ) - 1) : ℝ)))

theorem rapidAvgENorm_def (a : ℕ+ → ℝ) :
    rapidAvgENorm a = ⨆ (nseq : ℕ → ℕ+) (_ : StrictMono nseq),
      ∑' k : ℕ, ENNReal.ofReal
        (|a (nseq k)| * (((2 ^ ((nseq k : ℕ) - 1) / (k + 1) : ℕ) : ℝ) /
          (2 ^ ((nseq k : ℕ) - 1) : ℝ))) := by rfl

/-- Harmonic supremum extended norm (`ZOO-fin.tex:672`):
$\|a\| = \sup\{\sum_{k=1}^\infty |a(n_k)| / k : (n_k) \in \mathbb{N}_+^{\mathbb{N}_+}
\text{ strictly increasing}\}$. -/
def rapidSimpleENorm (a : ℕ+ → ℝ) : ℝ≥0∞ :=
  ⨆ (nseq : ℕ → ℕ+) (_ : StrictMono nseq),
    ∑' k : ℕ, ENNReal.ofReal (|a (nseq k)| / ((k : ℝ) + 1))

theorem rapidSimpleENorm_def (a : ℕ+ → ℝ) :
    rapidSimpleENorm a = ⨆ (nseq : ℕ → ℕ+) (_ : StrictMono nseq),
      ∑' k : ℕ, ENNReal.ofReal (|a (nseq k)| / ((k : ℝ) + 1)) := by rfl

/-- Exact norm formula on $[(x_n)] \subseteq X_{\mathrm{rFh}}$ in terms of coordinates
`rapidAvgBasis.coord`. -/
theorem ofReal_norm_rapidAvgSubspace_eq (v : rapidAvgSubspace) :
    ENNReal.ofReal ‖v‖ = rapidAvgENorm (fun n ↦ rapidAvgBasis.coord n v) := by
  change ENNReal.ofReal ‖(v : CombSpace rapidFarahFamily)‖ = _
  rw [CombSpace.ofReal_norm, combENorm_rapidFarahFamily_eq, rapidAvgENorm_def]
  refine iSup_congr fun nseq ↦ iSup_congr fun _ ↦ tsum_congr fun k ↦ ?_
  congr 1
  have hcongr : rapidBlockSeminorm (nseq k) (k + 1) (v : CombSpace rapidFarahFamily) =
      rapidBlockSeminorm (nseq k) (k + 1) (rapidAvgCoord (nseq k) v • rapidAvgVec (nseq k)) := by
    refine rapidBlockSeminorm_congr fun u hu ↦ ?_
    have hum : u ∈ dyadicBlock (nseq k) := by simpa using hu
    rw [rapidAvgSubspace_apply_eq v (nseq k) hum, Pi.smul_apply, smul_eq_mul,
      rapidAvgVec_apply_of_mem hum]
  rw [hcongr, rapidBlockSeminorm_smul, rapidBlockSeminorm_rapidAvgVec_same, rapidAvgBasis_coord]

/-- Exact norm formula for finite linear combinations $\sum_{n \in S} a(n) x_n$. -/
theorem ofReal_norm_sum_rapidAvgVec_eq (S : Finset ℕ+) (a : ℕ+ → ℝ) :
    ENNReal.ofReal ‖∑ n ∈ S, a n • rapidAvgVec n‖ =
      rapidAvgENorm (coordProj (S : Set ℕ+) a) := by
  let v : rapidAvgSubspace := ∑ n ∈ S, a n • rapidAvgSubspaceVec n
  have hv_coe : (v : CombSpace rapidFarahFamily) = ∑ n ∈ S, a n • rapidAvgVec n := by simp [v]
  rw [← hv_coe]
  refine (ofReal_norm_rapidAvgSubspace_eq v).trans ?_
  congr 1; ext n
  rw [rapidAvgBasis_coord, map_sum]
  by_cases hn : n ∈ S
  · rw [coordProj_apply_of_mem hn, Finset.sum_eq_single n]
    · rw [map_smul, rapidAvgCoord_rapidAvgSubspaceVec_same, smul_eq_mul, mul_one]
    · intro m _ hmn
      rw [map_smul, rapidAvgCoord_rapidAvgSubspaceVec_of_ne (Ne.symm hmn), smul_eq_mul, mul_zero]
    · intro hnot; exact absurd hn hnot
  · rw [coordProj_apply_of_notMem (Finset.mem_coe.not.mpr hn)]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hnm : n ≠ m := fun h ↦ hn (h ▸ hm)
    rw [map_smul, rapidAvgCoord_rapidAvgSubspaceVec_of_ne hnm, smul_eq_mul, mul_zero]

private theorem self_le_two_pow_pred : ∀ m : ℕ, m ≤ 2 ^ (m - 1)
  | 0 | 1 => by decide
  | m + 2 => by
    have ih := self_le_two_pow_pred (m + 1)
    simp only [Nat.add_sub_cancel] at ih
    change m + 2 ≤ 2 ^ (m + 1)
    rw [pow_succ]
    omega

/-- Upper $2$-equivalence bound: `rapidAvgENorm a ≤ rapidSimpleENorm a` for all
$a \in \mathbb{R}^{\mathbb{N}_+}$. -/
theorem rapidAvgENorm_le_rapidSimpleENorm (a : ℕ+ → ℝ) :
    rapidAvgENorm a ≤ rapidSimpleENorm a := by
  rw [rapidAvgENorm_def, rapidSimpleENorm_def]
  refine iSup₂_mono fun nseq _ ↦ tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
  have hdiv : ((2 ^ ((nseq k : ℕ) - 1) / (k + 1) : ℕ) : ℝ) /
      (2 ^ ((nseq k : ℕ) - 1) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_comm _ _).trans_le (Nat.mul_div_le _ _)
  exact (mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)).trans_eq (div_eq_mul_one_div _ _).symm

/-- Lower $2$-equivalence bound: `rapidSimpleENorm a ≤ 2 * rapidAvgENorm a` for all
$a \in \mathbb{R}^{\mathbb{N}_+}$. -/
theorem rapidSimpleENorm_le_two_mul_rapidAvgENorm (a : ℕ+ → ℝ) :
    rapidSimpleENorm a ≤ 2 * rapidAvgENorm a := by
  rw [rapidSimpleENorm_def, rapidAvgENorm_def, ENNReal.mul_iSup]
  refine iSup₂_le fun nseq hnseq ↦ ?_
  refine le_trans (b := 2 * ∑' k : ℕ, ENNReal.ofReal
    (|a (nseq k)| * (((2 ^ ((nseq k : ℕ) - 1) / (k + 1) : ℕ) : ℝ) /
      (2 ^ ((nseq k : ℕ) - 1) : ℝ)))) ?_ (le_iSup_of_le nseq ?_)
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    let M := 2 ^ ((nseq k : ℕ) - 1)
    let l := k + 1
    have hlM : l ≤ M := (strictMono_pnat_ge hnseq k).trans
      ((self_le_two_pow_pred (nseq k : ℕ)).trans_eq rfl)
    have hq1 : 1 ≤ M / l := Nat.div_pos hlM (Nat.succ_pos k)
    have hM_le : M ≤ 2 * l * (M / l) := by
      have hdiv := Nat.div_add_mod M l
      have hmod : M % l < l := Nat.mod_lt M (Nat.succ_pos k)
      have hql : l ≤ l * (M / l) := Nat.le_mul_of_pos_right l hq1
      rw [Nat.two_mul, Nat.right_distrib]
      omega
    have hhalf : 1 / ((k : ℝ) + 1) ≤ 2 * (((M / l : ℕ) : ℝ) / (M : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hcast : (M : ℝ) ≤ 2 * ((k : ℝ) + 1) * ((M / l : ℕ) : ℝ) := by exact_mod_cast hM_le
      linarith
    calc |a (nseq k)| / ((k : ℝ) + 1)
        = |a (nseq k)| * (1 / ((k : ℝ) + 1)) := div_eq_mul_one_div _ _
      _ ≤ |a (nseq k)| * (2 * (((M / l : ℕ) : ℝ) / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
      _ = 2 * (|a (nseq k)| * (((2 ^ ((nseq k : ℕ) - 1) / (k + 1) : ℕ) : ℝ) /
          (2 ^ ((nseq k : ℕ) - 1) : ℝ))) := by dsimp only [M, l]; push_cast; ring
  · rw [ENNReal.mul_iSup]
    exact le_iSup (fun h : StrictMono nseq ↦ 2 * ∑' k : ℕ, ENNReal.ofReal
      (|a (nseq k)| * (((2 ^ ((nseq k : ℕ) - 1) / (k + 1) : ℕ) : ℝ) /
        (2 ^ ((nseq k : ℕ) - 1) : ℝ)))) hnseq

theorem rapidSimpleENorm_div_two_le (a : ℕ+ → ℝ) :
    rapidSimpleENorm a / 2 ≤ rapidAvgENorm a :=
  ENNReal.div_le_of_le_mul' (rapidSimpleENorm_le_two_mul_rapidAvgENorm a)

/-- Genuine counterexample to exact equality in `ZOO-fin.tex:672`:
$\|x_1 + x_2 + x_3\|_{\mathrm{rFh}} = 1 + 1/2 + 1/4 = 7/4$. -/
theorem norm_rapidAvgVec_one_add_two_add_three :
    ‖rapidAvgVec 1 + rapidAvgVec 2 + rapidAvgVec 3‖ = 7 / 4 := by
  let w := rapidAvgVec 1 + rapidAvgVec 2 + rapidAvgVec 3
  have hw_sem (m : ℕ+) (l : ℕ) :
      rapidBlockSeminorm m l w =
        if (m : ℕ) ≤ 3 then ((2 ^ ((m : ℕ) - 1) / l : ℕ) : ℝ) / (2 ^ ((m : ℕ) - 1) : ℝ)
        else 0 := by
    split_ifs with hm3
    · rw [← rapidBlockSeminorm_rapidAvgVec_same m l]
      refine rapidBlockSeminorm_congr fun u hu ↦ ?_
      have hum : dyadicBlockOf u = m := mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hu
      have hum_mem : u ∈ dyadicBlock m := mem_dyadicBlock_iff_dyadicBlockOf_eq.mpr hum
      have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by
        have hm1 : 1 ≤ (m : ℕ) := m.pos
        rcases (by omega : (m : ℕ) = 1 ∨ (m : ℕ) = 2 ∨ (m : ℕ) = 3) with h | h | h
        · exact Or.inl (PNat.eq h)
        · exact Or.inr (Or.inl (PNat.eq h))
        · exact Or.inr (Or.inr (PNat.eq h))
      have hne {p q : ℕ+} (hpq : p ≠ q) (hup : u ∈ dyadicBlock p) : u ∉ dyadicBlock q :=
        fun huq ↦ hpq ((mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hup).symm.trans
          (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp huq))
      rcases hm_cases with rfl | rfl | rfl
      · simp [w, hum_mem, hne (by decide : (1 : ℕ+) ≠ 2) hum_mem,
          hne (by decide : (1 : ℕ+) ≠ 3) hum_mem]
      · simp [w, hum_mem, hne (by decide : (2 : ℕ+) ≠ 1) hum_mem,
          hne (by decide : (2 : ℕ+) ≠ 3) hum_mem]
      · simp [w, hum_mem, hne (by decide : (3 : ℕ+) ≠ 1) hum_mem,
          hne (by decide : (3 : ℕ+) ≠ 2) hum_mem]
    · refine rapidBlockSeminorm_eq_zero_of_eq_zero fun u hu ↦ ?_
      have hum : dyadicBlockOf u = m := mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hu
      have hnot {q : ℕ+} (hq : (q : ℕ) ≤ 3) : u ∉ dyadicBlock q := fun huq ↦ hm3 <| by
        rw [← hum, mem_dyadicBlock_iff_dyadicBlockOf_eq.mp huq]; exact hq
      simp [w, rapidAvgVec_apply_of_notMem (hnot (by decide : ((1 : ℕ+) : ℕ) ≤ 3)),
        rapidAvgVec_apply_of_notMem (hnot (by decide : ((2 : ℕ+) : ℕ) ≤ 3)),
        rapidAvgVec_apply_of_notMem (hnot (by decide : ((3 : ℕ+) : ℕ) ≤ 3))]
  refine le_antisymm ?_ ?_
  · rw [norm_rapidFarah_eq_iSup w]
    refine ciSup_le fun nseq ↦ ?_
    by_cases hn : StrictMono nseq
    · have : Nonempty (StrictMono nseq) := ⟨hn⟩
      refine ciSup_le fun _ ↦ ?_
      have htsum : (∑' k : ℕ, rapidBlockSeminorm (nseq k) (k + 1) w) =
          ∑ k ∈ Finset.range 3, rapidBlockSeminorm (nseq k) (k + 1) w :=
        tsum_eq_sum fun k hk ↦ by
          have hk3 : 3 ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hk)
          have hge := strictMono_pnat_ge hn k
          have hnot3 : ¬ ((nseq k : ℕ) ≤ 3) := by omega
          simp [hw_sem, hnot3]
      rw [htsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : rapidBlockSeminorm (nseq 0) 1 w ≤ 1 := by
        rw [hw_sem]; split_ifs with h
        · rw [Nat.div_one, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
        · norm_num
      have h1 : rapidBlockSeminorm (nseq 1) 2 w ≤ 1 / 2 := by
        have hge := strictMono_pnat_ge hn 1
        rw [hw_sem]; split_ifs with h
        · rcases (by omega : (nseq 1 : ℕ) = 2 ∨ (nseq 1 : ℕ) = 3) with heq | heq <;>
            { rw [heq]; norm_num }
        · norm_num
      have h2 : rapidBlockSeminorm (nseq 2) 3 w ≤ 1 / 4 := by
        have hge := strictMono_pnat_ge hn 2
        rw [hw_sem]; split_ifs with h
        · have heq : (nseq 2 : ℕ) = 3 := by omega
          rw [heq]; norm_num
        · norm_num
      linarith
    · have : IsEmpty (StrictMono nseq) := ⟨hn⟩
      rw [Real.iSup_of_isEmpty]; norm_num
  · let nseq₀ : ℕ → ℕ+ := Nat.succPNat
    have hn₀ : StrictMono nseq₀ := fun _ _ hab ↦ Nat.add_lt_add_right hab 1
    have hle := sum_range_rapidBlockSeminorm_le_norm w hn₀ 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hw_sem, hw_sem, hw_sem] at hle
    norm_num [nseq₀] at hle
    exact hle

/-- In contrast to `norm_rapidAvgVec_one_add_two_add_three` ($= 7/4$), the harmonic supremum
`rapidSimpleENorm` on $e_1 + e_2 + e_3$ equals $1 + 1/2 + 1/3 = 11/6$. -/
theorem rapidSimpleENorm_one_two_three :
    rapidSimpleENorm (coordProj ({1, 2, 3} : Set ℕ+) (fun _ ↦ (1 : ℝ))) =
      ENNReal.ofReal (11 / 6) := by
  let a := coordProj ({1, 2, 3} : Set ℕ+) (fun _ ↦ (1 : ℝ))
  have ha_zero {n : ℕ+} (hn : 3 < (n : ℕ)) : a n = 0 :=
    coordProj_apply_of_notMem fun hmem ↦ by
      rcases hmem with rfl | rfl | rfl <;> norm_num at hn
  have ha_le (n : ℕ+) : |a n| ≤ 1 := by
    by_cases hn : n ∈ ({1, 2, 3} : Set ℕ+) <;> simp [a, hn]
  rw [rapidSimpleENorm_def]
  refine le_antisymm (iSup₂_le fun nseq hnseq ↦ ?_) ?_
  · have htsum : (∑' k : ℕ, ENNReal.ofReal (|a (nseq k)| / ((k : ℝ) + 1))) =
        ∑ k ∈ Finset.range 3, ENNReal.ofReal (|a (nseq k)| / ((k : ℝ) + 1)) :=
      tsum_eq_sum fun k hk ↦ by
        have hk3 : 3 ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hk)
        have hge := strictMono_pnat_ge hnseq k
        rw [ha_zero (by omega)]; simp
    rw [htsum]
    calc ∑ k ∈ Finset.range 3, ENNReal.ofReal (|a (nseq k)| / ((k : ℝ) + 1))
        ≤ ∑ k ∈ Finset.range 3, ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_right (ha_le _) (by positivity))
      _ = ENNReal.ofReal (∑ k ∈ Finset.range 3, 1 / ((k : ℝ) + 1)) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ = ENNReal.ofReal (11 / 6) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  · let nseq₀ : ℕ → ℕ+ := Nat.succPNat
    have hn₀ : StrictMono nseq₀ := fun _ _ hab ↦ Nat.add_lt_add_right hab 1
    refine le_iSup₂_of_le nseq₀ hn₀ ?_
    have ha0 : a (nseq₀ 0) = 1 := coordProj_apply_of_mem (Or.inl rfl)
    have ha1 : a (nseq₀ 1) = 1 := coordProj_apply_of_mem (Or.inr (Or.inl rfl))
    have ha2 : a (nseq₀ 2) = 1 := coordProj_apply_of_mem (Or.inr (Or.inr rfl))
    calc ENNReal.ofReal (11 / 6)
        = ∑ k ∈ Finset.range 3, ENNReal.ofReal (|a (nseq₀ k)| / ((k : ℝ) + 1)) := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
              ha0, ha1, ha2, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            norm_num
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (|a (nseq₀ k)| / ((k : ℝ) + 1)) :=
          sum_le_tsum (Finset.range 3)

private theorem rapidSimpleENorm_mono {a b : ℕ+ → ℝ} (h : ∀ n, |a n| ≤ |b n|) :
    rapidSimpleENorm a ≤ rapidSimpleENorm b := by
  rw [rapidSimpleENorm_def, rapidSimpleENorm_def]
  exact iSup₂_mono fun nseq _ ↦ tsum_le_tsum fun k ↦
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h (nseq k)) (by positivity))

private theorem rapidSimpleENorm_add_le (a b : ℕ+ → ℝ) :
    rapidSimpleENorm (a + b) ≤ rapidSimpleENorm a + rapidSimpleENorm b := by
  rw [rapidSimpleENorm_def]
  refine iSup₂_le fun nseq hnseq ↦ ?_
  calc ∑' k : ℕ, ENNReal.ofReal (|(a + b) (nseq k)| / ((k : ℝ) + 1))
      ≤ ∑' k : ℕ, (ENNReal.ofReal (|a (nseq k)| / ((k : ℝ) + 1)) +
          ENNReal.ofReal (|b (nseq k)| / ((k : ℝ) + 1))) := tsum_le_tsum fun k ↦ by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (abs_add_le (a (nseq k)) (b (nseq k))) (by positivity))
    _ = (∑' k : ℕ, ENNReal.ofReal (|a (nseq k)| / ((k : ℝ) + 1))) +
          ∑' k : ℕ, ENNReal.ofReal (|b (nseq k)| / ((k : ℝ) + 1)) := tsum_add
    _ ≤ rapidSimpleENorm a + rapidSimpleENorm b := by
        rw [rapidSimpleENorm_def, rapidSimpleENorm_def]
        exact add_le_add
          (le_iSup₂ (f := fun (s : ℕ → ℕ+) _ ↦
            ∑' k : ℕ, ENNReal.ofReal (|a (s k)| / ((k : ℝ) + 1))) nseq hnseq)
          (le_iSup₂ (f := fun (s : ℕ → ℕ+) _ ↦
            ∑' k : ℕ, ENNReal.ofReal (|b (s k)| / ((k : ℝ) + 1))) nseq hnseq)

/-- Finiteness criterion (`ZOO-fin.tex:673–674`): a sequence $a \in \mathbb{R}^{\mathbb{N}_+}$
is the coordinate sequence of a vector in $X = [(x_n)]$ iff `rapidSimpleENorm a < ⊤`. -/
theorem exists_rapidAvgSubspace_coord_eq_iff_rapidSimpleENorm_lt_top (a : ℕ+ → ℝ) :
    (∃ v : rapidAvgSubspace, ∀ n : ℕ+, rapidAvgBasis.coord n v = a n) ↔
      rapidSimpleENorm a < ⊤ := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ha_lt ↦ ?_⟩
  · have heq : a = fun n ↦ rapidAvgBasis.coord n v := funext fun n ↦ (hv n).symm
    rw [heq]
    exact (rapidSimpleENorm_le_two_mul_rapidAvgENorm _).trans_lt
      (ENNReal.mul_lt_top (by simp)
        ((ofReal_norm_rapidAvgSubspace_eq v).symm.trans_lt ENNReal.ofReal_lt_top))
  · let C : ℝ := (rapidSimpleENorm a).toReal
    have hbdd : BddAbove (Set.range fun N : ℕ ↦
        ‖∑ k ∈ Finset.range N, a k.succPNat • rapidAvgBasisNat.toSchauderBasis k‖) := by
      refine ⟨C, Set.forall_mem_range.mpr fun N ↦ ?_⟩
      let sN : rapidAvgSubspace :=
        ∑ k ∈ Finset.range N, a k.succPNat • rapidAvgBasisNat.toSchauderBasis k
      have hcoord_le (n : ℕ+) : |rapidAvgBasis.coord n sN| ≤ |a n| := by
        rw [rapidAvgBasis_coord, map_sum]
        by_cases hn : (n : ℕ) - 1 < N
        · rw [Finset.sum_eq_single ((n : ℕ) - 1)]
          · have hsucc : ((n : ℕ) - 1).succPNat = n :=
              PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)
            rw [UnconditionalSchauderBasis.coe_toSchauderBasis]
            change |rapidAvgCoord n (a ((n : ℕ) - 1).succPNat •
              rapidAvgSubspaceVec ((n : ℕ) - 1).succPNat)| ≤ |a n|
            rw [hsucc, map_smul, rapidAvgCoord_rapidAvgSubspaceVec_same, smul_eq_mul, mul_one]
          · intro k _ hkn
            have hne : n ≠ k.succPNat := fun h ↦ hkn <| by
              have hc := congrArg (fun z : ℕ+ ↦ (z : ℕ)) h; dsimp at hc; have := n.pos; omega
            rw [UnconditionalSchauderBasis.coe_toSchauderBasis]
            change rapidAvgCoord n (a k.succPNat • rapidAvgSubspaceVec k.succPNat) = 0
            rw [map_smul, rapidAvgCoord_rapidAvgSubspaceVec_of_ne hne, smul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
        · rw [Finset.sum_eq_zero fun k hk ↦ by
            have hkN := Finset.mem_range.mp hk
            have hne : n ≠ k.succPNat := fun h ↦ hn <| by
              have hc := congrArg (fun z : ℕ+ ↦ (z : ℕ)) h; dsimp at hc; have := n.pos; omega
            rw [UnconditionalSchauderBasis.coe_toSchauderBasis]
            change rapidAvgCoord n (a k.succPNat • rapidAvgSubspaceVec k.succPNat) = 0
            rw [map_smul, rapidAvgCoord_rapidAvgSubspaceVec_of_ne hne, smul_zero], abs_zero]
          exact abs_nonneg _
      have hle_enorm : ENNReal.ofReal ‖sN‖ ≤ ENNReal.ofReal C :=
        (ofReal_norm_rapidAvgSubspace_eq sN).trans_le <|
          (rapidAvgENorm_le_rapidSimpleENorm _).trans <|
            (rapidSimpleENorm_mono hcoord_le).trans_eq
              (ENNReal.ofReal_toReal ha_lt.ne).symm
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enorm
    obtain ⟨v, hv⟩ := (rapidAvgBasisNat.toSchauderBasis.isBoundedlyComplete_iff.mp
      isBoundedlyComplete_rapidAvgBasisNat) (fun k : ℕ ↦ a k.succPNat) hbdd
    refine ⟨v, fun n ↦ ?_⟩
    have hsucc : ((n : ℕ) - 1).succPNat = n :=
      PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)
    have hvn := hv ((n : ℕ) - 1)
    rw [UnconditionalSchauderBasis.toSchauderBasis_coord] at hvn
    change rapidAvgCoord ((n : ℕ) - 1).succPNat v = a ((n : ℕ) - 1).succPNat at hvn
    rwa [hsucc] at hvn

/-- Exhaustiveness / tail characterization (`ZOO-fin.tex:673–674`): `rapidSimpleENorm a < ⊤` iff
$\|P_{[m, \infty)}(a)\| \to 0$ as $m \to \infty$, because $[(x_n)]$ has a boundedly complete
basis. -/
theorem rapidSimpleENorm_lt_top_iff_tendsto_tail (a : ℕ+ → ℝ) :
    rapidSimpleENorm a < ⊤ ↔
      Tendsto (fun m : ℕ ↦ rapidSimpleENorm (coordProj {n : ℕ+ | m ≤ (n : ℕ)} a))
        atTop (𝓝 0) := by
  let Sm : ℕ → Finset ℕ+ := fun m ↦ (Finset.range (m - 1)).image Nat.succPNat
  have hSm_mem (m : ℕ) (n : ℕ+) : n ∈ Sm m ↔ (n : ℕ) < m := by
    simp only [Sm, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨k, hk, hkn⟩ ↦ ?_, fun hlt ↦ ⟨(n : ℕ) - 1, ?_,
      PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)⟩⟩
    · have hc := congrArg (fun z : ℕ+ ↦ (z : ℕ)) hkn; dsimp at hc; omega
    · have := n.pos; omega
  refine ⟨fun ha_lt ↦ ?_, fun htend ↦ ?_⟩
  · obtain ⟨v, hv⟩ :=
      (exists_rapidAvgSubspace_coord_eq_iff_rapidSimpleENorm_lt_top a).mpr ha_lt
    have htail_le (m : ℕ) :
        rapidSimpleENorm (coordProj {n : ℕ+ | m ≤ (n : ℕ)} a) ≤
          2 * ENNReal.ofReal ‖v - rapidAvgBasis.proj (Sm m) v‖ := by
      have hcoord : coordProj {n : ℕ+ | m ≤ (n : ℕ)} a =
          fun n ↦ rapidAvgBasis.coord n (v - rapidAvgBasis.proj (Sm m) v) := by
        ext n
        rw [map_sub, hv n, GeneralSchauderBasis.proj_apply, map_sum]
        by_cases hmn : m ≤ (n : ℕ)
        · have hn_not : n ∉ Sm m := (hSm_mem m n).not.mpr (not_lt.mpr hmn)
          rw [coordProj_apply_of_mem hmn, rapidAvgBasis_coord, Finset.sum_eq_zero fun u hu ↦ by
            have hnu : n ≠ u := fun h ↦ hn_not (h ▸ hu)
            rw [rapidAvgBasis_apply, map_smul, rapidAvgCoord_rapidAvgSubspaceVec_of_ne hnu,
              smul_eq_mul, mul_zero], sub_zero]
        · have hn_in : n ∈ Sm m := (hSm_mem m n).mpr (not_le.mp hmn)
          rw [coordProj_apply_of_notMem hmn, Finset.sum_eq_single n]
          · rw [hv n, rapidAvgBasis_coord, rapidAvgBasis_apply, map_smul,
              rapidAvgCoord_rapidAvgSubspaceVec_same, smul_eq_mul, mul_one, sub_self]
          · intro u _ hun
            rw [rapidAvgBasis_coord, rapidAvgBasis_apply, map_smul,
              rapidAvgCoord_rapidAvgSubspaceVec_of_ne (Ne.symm hun), smul_eq_mul, mul_zero]
          · intro hnot; exact absurd hn_in hnot
      rw [hcoord, ofReal_norm_rapidAvgSubspace_eq]
      exact rapidSimpleENorm_le_two_mul_rapidAvgENorm _
    have htend_Sm : Tendsto Sm atTop atTop :=
      Filter.tendsto_atTop.mpr fun T ↦ Filter.eventually_atTop.mpr
        ⟨T.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1, fun m hm n hn ↦ (hSm_mem m n).mpr <| by
          have := Finset.le_sup (f := fun u : ℕ+ ↦ (u : ℕ)) hn; omega⟩
    have hexp := rapidAvgBasis.expansion v
    rw [HasSum, SummationFilter.unconditional_filter] at hexp
    have htend_norm : Tendsto (fun m : ℕ ↦ ‖v - rapidAvgBasis.proj (Sm m) v‖) atTop (𝓝 0) := by
      have hexp_proj : Tendsto (fun m : ℕ ↦ rapidAvgBasis.proj (Sm m) v) atTop (𝓝 v) :=
        (hexp.comp htend_Sm).congr fun m ↦ (GeneralSchauderBasis.proj_apply _ _ _).symm
      simpa using ((tendsto_const_nhds (x := v)).sub hexp_proj).norm
    have htend_ub : Tendsto (fun m : ℕ ↦ (2 : ℝ≥0∞) *
        ENNReal.ofReal ‖v - rapidAvgBasis.proj (Sm m) v‖) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal htend_norm) (Or.inr (by simp))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_ub
      (fun _ ↦ zero_le) htail_le
  · obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
      (htend.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)))
    have hsplit : a = coordProj {n : ℕ+ | (n : ℕ) < m} a +
        coordProj {n : ℕ+ | m ≤ (n : ℕ)} a := by
      ext n
      by_cases h : (n : ℕ) < m
      · rw [Pi.add_apply, coordProj_apply_of_mem h,
          coordProj_apply_of_notMem (show ¬ (m ≤ (n : ℕ)) from not_le.mpr h), add_zero]
      · rw [Pi.add_apply, coordProj_apply_of_notMem h,
          coordProj_apply_of_mem (show m ≤ (n : ℕ) from not_lt.mp h), zero_add]
    have hhead_lt : rapidSimpleENorm (coordProj {n : ℕ+ | (n : ℕ) < m} a) < ⊤ := by
      let B : ℝ := ∑ n ∈ Sm m, |a n|
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hub : rapidSimpleENorm (coordProj {n : ℕ+ | (n : ℕ) < m} a) ≤
          (m : ℝ≥0∞) * ENNReal.ofReal B := by
        rw [rapidSimpleENorm_def]
        refine iSup₂_le fun nseq hnseq ↦ ?_
        have htsum : (∑' k : ℕ, ENNReal.ofReal
            (|coordProj {n : ℕ+ | (n : ℕ) < m} a (nseq k)| / ((k : ℝ) + 1))) =
            ∑ k ∈ Finset.range m, ENNReal.ofReal
              (|coordProj {n : ℕ+ | (n : ℕ) < m} a (nseq k)| / ((k : ℝ) + 1)) :=
          tsum_eq_sum fun k hk ↦ by
            have hkm : m ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hk)
            have hge := strictMono_pnat_ge hnseq k
            have hnot : ¬ ((nseq k : ℕ) < m) := by omega
            rw [coordProj_apply_of_notMem hnot]; simp
        rw [htsum]
        calc ∑ k ∈ Finset.range m, ENNReal.ofReal
              (|coordProj {n : ℕ+ | (n : ℕ) < m} a (nseq k)| / ((k : ℝ) + 1))
            ≤ ∑ _k ∈ Finset.range m, ENNReal.ofReal B := Finset.sum_le_sum fun k _ ↦
              ENNReal.ofReal_le_ofReal <| (div_le_self (abs_nonneg _)
                (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans <| by
                by_cases hlt : (nseq k : ℕ) < m
                · rw [coordProj_apply_of_mem hlt]
                  exact Finset.single_le_sum (f := fun n ↦ |a n|) (fun _ _ ↦ abs_nonneg _)
                    ((hSm_mem m _).mpr hlt)
                · rw [coordProj_apply_of_notMem hlt, abs_zero]; exact hB_nn
          _ = (m : ℝ≥0∞) * ENNReal.ofReal B := by simp
      exact hub.trans_lt
        (ENNReal.mul_lt_top (ENNReal.natCast_ne_top m).lt_top ENNReal.ofReal_lt_top)
    rw [hsplit]
    exact (rapidSimpleENorm_add_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hhead_lt, (hm m le_rfl).trans (by simp)⟩)

end Papers.arxiv_2404_01733
