module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Santiago Morales,
   "Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups",
   arXiv:2411.13767, https://arxiv.org/abs/2411.13767. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13767.AperyProcess
public import Papers.arxiv_2411_13767.Sumsets

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional and Unconditional Failure Bounds for the Apéry Generation Process

Formalization of the sumset-to-Apéry failure probability bounds (Proposition 3.4 and Corollary 3.5
of Section 3) of Bogart and Morales, *Improved Upper Bounds on Key Invariants of Erdős-Rényi
Numerical Semigroups* (`arXiv:2411.13767`), under standard Lean axioms.

## Main declarations

- `aperyBadSubsets_div_choose_le`, `aperyBadSubsets_div_choose_le_logb_div_pow`: combinatorial
  double-counting reduction from `s`-element subsets of `{1, …, q - 1}` failing the Apéry-set
  bound `k * (q - 1)` (or `6 * q * log₂ q`) to `(2 * k)`-element subsets of `ZMod q` whose
  `k`-distinct-element subset sums fail to cover `ZMod q`.
- `augmentedErMeasure_map_fst`, `augmentedErMeasure_real_preimage_fst`: marginal identity
  `(augmentedErMeasure p s).map Prod.fst = unconstrainedErGeneratorMeasure p`.
- `measureReal_compl_eventD2Ceil_isLittleO`, `measureReal_compl_eventD2_isLittleO`,
  `tendsto_measureReal_eventD2Ceil_one`, `tendsto_measureReal_eventD2_one`: unconditional `o(p ^ 4)`
  failure decay and asymptotic probability `1` for `eventD2Ceil p` and `eventD2 p`.
- `aperyWindowFailureBound_isLittleO`,
  `eventually_measureReal_cond_compl_eventD3Floor_le`,
  `measureReal_cond_compl_eventD3Floor_isLittleO`,
  `eventually_measureReal_cond_eventD2Ceil_compl_eventD3_le`,
  `measureReal_cond_eventD2Ceil_compl_eventD3_isLittleO`,
  `measureReal_cond_compl_eventD3_isLittleO`: conditional upper bounds and `o(p ^ 4)` decay of
  `Pr[¬ D₃ | D₁ ∧ D₂]` for both the floor-rounded (`eventD3Floor`) and ceiling-rounded (`eventD3`)
  coupled subgenerator processes.
- `measureReal_compl_eventD3Floor_isLittleO`, `measureReal_compl_eventD3_isLittleO`,
  `measureReal_compl_eventAperyBounded_isLittleO`,
  `measureReal_compl_isNumericalSemigroup_inter_eventAperyBounded_isLittleO`,
  `unconstrainedErSemigroupMeasure_real_frobeniusNat_gt_isLittleO`: unconditional `o(p ^ 4)`
  failure bounds for `eventD3Floor`, `eventD3`, `eventAperyBounded`, and the Frobenius threshold
  `36 * aperyScale p * Real.logb 2 (6 * aperyScale p)` under `unconstrainedErSemigroupMeasure p`.

## Source correspondence

Source paper: `paper.tex` (`arXiv:2411.13767`).
- Section 3, Proposition 3.4 (`prop:notD3`, lines 383–394):
  `eventually_measureReal_cond_compl_eventD3Floor_le`,
  `measureReal_cond_compl_eventD3Floor_isLittleO`,
  `eventually_measureReal_cond_eventD2Ceil_compl_eventD3_le`,
  `measureReal_cond_eventD2Ceil_compl_eventD3_isLittleO`,
  `measureReal_cond_compl_eventD3_isLittleO`.
- Section 3, Corollary 3.5 (`cor:notD3`, lines 396–405):
  `measureReal_compl_eventD3Floor_isLittleO`, `measureReal_compl_eventD3_isLittleO`,
  `measureReal_compl_eventAperyBounded_isLittleO`.
- Section 3, Equation (4) (`eq:u-function`, lines 311–314) combined with Corollary 3.5:
  `unconstrainedErSemigroupMeasure_real_frobeniusNat_gt_isLittleO`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13767

/-! ### 1. Combinatorial Subset-Sampling Double Counting and `ZMod q` Apéry Density -/

/-- Real-valued probability under `uniformOn` on a finite family `S : Finset (Finset ℕ)` equals the
counting ratio of `S.filter P` over `S.card`. -/
private lemma measureReal_uniformOn_finset_filter (S : Finset (Finset ℕ))
    (P : Finset ℕ → Prop) [DecidablePred P] :
    (ProbabilityTheory.uniformOn (S : Set (Finset ℕ))).real {B : Finset ℕ | P B} =
      ((S.filter P).card : ℝ) / (S.card : ℝ) := by
  have hinter : (S : Set (Finset ℕ)) ∩ {B : Finset ℕ | P B} = ↑(S.filter P) := by
    ext B
    simp
  have hsub : S ∩ S.filter P = S.filter P := Finset.inter_eq_right.mpr (Finset.filter_subset P S)
  rw [measureReal_def, ← ProbabilityTheory.uniformOn_inter_self S.finite_toSet, hinter,
    ProbabilityTheory.uniformOn_apply_finset, hsub, ENNReal.toReal_div]
  simp

/-- Number of `b`-element subsets of `U` containing a fixed `a`-element subset `A ⊆ U` equals
`(U.card - a).choose (b - a)`. -/
private lemma card_filter_powersetCard_superset {U A : Finset ℕ} {a b : ℕ}
    (hAU : A ⊆ U) (hAcard : A.card = a) (hab : a ≤ b) :
    ((U.powersetCard b).filter (A ⊆ ·)).card = (U.card - a).choose (b - a) := by
  have hbij : ((U.powersetCard b).filter (A ⊆ ·)).card =
      ((U \ A).powersetCard (b - a)).card := by
    refine Finset.card_bij (fun B _ ↦ B \ A) (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_)
      (fun C hC ↦ ⟨A ∪ C, ?_, ?_⟩)
    · obtain ⟨hBU, hAB⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBU_sub, hBcard⟩ := Finset.mem_powersetCard.mp hBU
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff hBU_sub (Finset.Subset.refl A),
        (Finset.card_sdiff_of_subset hAB).trans (by omega)⟩
    · have hAB₁ := (Finset.mem_filter.mp hB₁).2
      have hAB₂ := (Finset.mem_filter.mp hB₂).2
      calc B₁ = A ∪ (B₁ \ A) := (Finset.union_sdiff_of_subset hAB₁).symm
        _ = A ∪ (B₂ \ A) := by rw [hEq]
        _ = B₂ := Finset.union_sdiff_of_subset hAB₂
    · obtain ⟨hCU, hCcard⟩ := Finset.mem_powersetCard.mp hC
      have hdisj : Disjoint A C :=
        Finset.disjoint_left.mpr fun x hxA hxC ↦ (Finset.mem_sdiff.mp (hCU hxC)).2 hxA
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset hAU (hCU.trans Finset.sdiff_subset), ?_⟩,
        Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hAcard, hCcard]
      omega
    · obtain ⟨hCU, -⟩ := Finset.mem_powersetCard.mp hC
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx, hxnotA⟩ ↦ hx.resolve_left hxnotA,
        fun hxC ↦ ⟨Or.inr hxC, (Finset.mem_sdiff.mp (hCU hxC)).2⟩⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hAU, hAcard]

/-- Bipartite incidence double counting between two families of finite sets. -/
private lemma sum_card_filter_subset_eq (F G : Finset (Finset ℕ)) :
    ∑ T ∈ G, (F.filter (· ⊆ T)).card = ∑ B ∈ F, (G.filter (B ⊆ ·)).card := by
  classical
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- Averaging the `uniformOn (T.powersetCard s)` probability of `{B | P B}` over all `g`-element
subsets `T` of `U` (`s ≤ g ≤ U.card`) recovers the uniform density over `U.powersetCard s`. -/
private lemma sum_powersetCard_uniformOn_filter {U : Finset ℕ} {s g : ℕ}
    (hsg : s ≤ g) (hgU : g ≤ U.card) (P : Finset ℕ → Prop) [DecidablePred P] :
    ∑ T ∈ U.powersetCard g,
        (ProbabilityTheory.uniformOn (T.powersetCard s : Set (Finset ℕ))).real
          {B : Finset ℕ | P B} =
      (U.card.choose g : ℝ) *
        ((((U.powersetCard s).filter P).card : ℝ) / (U.card.choose s : ℝ)) := by
  let Bad := (U.powersetCard s).filter P
  have hterm : ∀ T ∈ U.powersetCard g,
      (ProbabilityTheory.uniformOn (T.powersetCard s : Set (Finset ℕ))).real
        {B : Finset ℕ | P B} =
      ((Bad.filter (· ⊆ T)).card : ℝ) / (g.choose s : ℝ) := by
    intro T hT
    obtain ⟨hTU, hTcard⟩ := Finset.mem_powersetCard.mp hT
    rw [measureReal_uniformOn_finset_filter, Finset.card_powersetCard, hTcard]
    have hflt : (T.powersetCard s).filter P = Bad.filter (· ⊆ T) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Bad]
      exact ⟨fun ⟨⟨hBT, hBs⟩, hPB⟩ ↦ ⟨⟨⟨hBT.trans hTU, hBs⟩, hPB⟩, hBT⟩,
        fun ⟨⟨⟨_, hBs⟩, hPB⟩, hBT⟩ ↦ ⟨⟨hBT, hBs⟩, hPB⟩⟩
    rw [hflt]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum,
    sum_card_filter_subset_eq Bad (U.powersetCard g)]
  have hsup : ∀ B ∈ Bad, ((U.powersetCard g).filter (B ⊆ ·)).card =
      (U.card - s).choose (g - s) := by
    intro B hB
    obtain ⟨hBU, hBs⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1
    exact card_filter_powersetCard_superset hBU hBs hsg
  rw [Finset.sum_congr rfl hsup, Finset.sum_const, smul_eq_mul, Nat.cast_mul]
  have hgs_pos : (0 : ℝ) < (g.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsg)
  have hUs_pos : (0 : ℝ) < (U.card.choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hsg.trans hgU))
  have hchoose : (U.card.choose g : ℝ) * (g.choose s : ℝ) =
      (U.card.choose s : ℝ) * ((U.card - s).choose (g - s) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := U.card) (k := g) (s := s) hsg
  rw [div_eq_iff hgs_pos.ne']
  calc (Bad.card : ℝ) * ((U.card - s).choose (g - s) : ℝ)
      = (Bad.card : ℝ) *
          (((U.card.choose s : ℝ) * ((U.card - s).choose (g - s) : ℝ)) /
            (U.card.choose s : ℝ)) := by
          rw [mul_div_cancel_left₀ _ hUs_pos.ne']
    _ = (Bad.card : ℝ) * (((U.card.choose g : ℝ) * (g.choose s : ℝ)) /
          (U.card.choose s : ℝ)) := by rw [hchoose]
    _ = (U.card.choose g : ℝ) * ((Bad.card : ℝ) / (U.card.choose s : ℝ)) *
          (g.choose s : ℝ) := by ring

/-- Downward subset-sampling density bound: if every `r`-subset of a bad `s`-subset is bad in size
`r` (`r ≤ s ≤ U.card`), then the fraction of bad `s`-subsets of `U` does not exceed the fraction of
bad `r`-subsets of `U`. -/
private lemma filter_powersetCard_div_choose_le_of_hereditary {U : Finset ℕ} {r s : ℕ}
    (hrs : r ≤ s) (hsU : s ≤ U.card)
    (P_s P_r : Finset ℕ → Prop) [DecidablePred P_s] [DecidablePred P_r]
    (hher : ∀ B ∈ U.powersetCard s, P_s B → ∀ B₀ ∈ B.powersetCard r, P_r B₀) :
    (((U.powersetCard s).filter P_s).card : ℝ) / (U.card.choose s : ℝ) ≤
      (((U.powersetCard r).filter P_r).card : ℝ) / (U.card.choose r : ℝ) := by
  let Bad_s := (U.powersetCard s).filter P_s
  let Bad_r := (U.powersetCard r).filter P_r
  have hsub_each : ∀ B ∈ Bad_s, s.choose r ≤ (Bad_r.filter (· ⊆ B)).card := by
    intro B hB
    obtain ⟨hBU_mem, hPsB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hBU_mem
    have hsub : B.powersetCard r ⊆ Bad_r.filter (· ⊆ B) := by
      intro B₀ hB₀
      obtain ⟨hB₀B, hB₀card⟩ := Finset.mem_powersetCard.mp hB₀
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hB₀B.trans hBU, hB₀card⟩,
          hher B hBU_mem hPsB B₀ hB₀⟩, hB₀B⟩
    simpa only [Finset.card_powersetCard, hBcard] using Finset.card_le_card hsub
  have hcount : Bad_s.card * s.choose r ≤ Bad_r.card * (U.card - r).choose (s - r) := by
    calc Bad_s.card * s.choose r
        = ∑ _B ∈ Bad_s, s.choose r := by simp
      _ ≤ ∑ B ∈ Bad_s, (Bad_r.filter (· ⊆ B)).card := Finset.sum_le_sum hsub_each
      _ = ∑ B₀ ∈ Bad_r, (Bad_s.filter (B₀ ⊆ ·)).card := sum_card_filter_subset_eq Bad_r Bad_s
      _ ≤ ∑ B₀ ∈ Bad_r, ((U.powersetCard s).filter (B₀ ⊆ ·)).card := by
          refine Finset.sum_le_sum fun B₀ _ ↦ Finset.card_le_card ?_
          exact Finset.filter_subset_filter _ (Finset.filter_subset P_s _)
      _ = ∑ B₀ ∈ Bad_r, (U.card - r).choose (s - r) := by
          refine Finset.sum_congr rfl fun B₀ hB₀ ↦ ?_
          obtain ⟨hB₀U, hB₀card⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB₀).1
          exact card_filter_powersetCard_superset hB₀U hB₀card hrs
      _ = Bad_r.card * (U.card - r).choose (s - r) := by simp
  have hcount_real : (Bad_s.card : ℝ) * (s.choose r : ℝ) ≤
      (Bad_r.card : ℝ) * ((U.card - r).choose (s - r) : ℝ) := by exact_mod_cast hcount
  have hUs_pos : (0 : ℝ) < (U.card.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsU)
  have hUr_pos : (0 : ℝ) < (U.card.choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hrs.trans hsU))
  have hsr_pos : (0 : ℝ) < (s.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrs)
  have hchoose : (U.card.choose s : ℝ) * (s.choose r : ℝ) =
      (U.card.choose r : ℝ) * ((U.card - r).choose (s - r) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := U.card) (k := s) (s := r) hrs
  rw [div_le_div_iff₀ hUs_pos hUr_pos, ← mul_le_mul_iff_left₀ hsr_pos]
  nlinarith [hcount_real, hchoose]

/-- Natural-number cast `ℕ → ZMod q` is injective on `Finset.Icc 1 (q - 1)` when `1 ≤ q`. -/
private lemma natCast_injOn_Icc_pred {q : ℕ} [NeZero q] :
    Set.InjOn (Nat.cast : ℕ → ZMod q) (Finset.Icc 1 (q - 1) : Set ℕ) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  intro x hx y hy hxy
  have hx_lt : x < q := by
    have := (Finset.mem_Icc.mp hx).2
    omega
  have hy_lt : y < q := by
    have := (Finset.mem_Icc.mp hy).2
    omega
  have hval := congrArg ZMod.val hxy
  rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hval

/-- If a subset `B₀ ⊆ B ⊆ Finset.Icc 1 (q - 1)` has `distinctSubsetSums k (B₀.image Nat.cast) =
Finset.univ` in `ZMod q` (with `q` prime and `1 ≤ k`), then `max Ap(⟨B ∪ {q}⟩, q) ≤ k * (q - 1)`. -/
private lemma sSup_aperySet_le_of_distinctSubsetSums_eq_univ {q k : ℕ} [Fact (Nat.Prime q)]
    (hk : 1 ≤ k) {B B₀ : Finset ℕ} (hBU : B ⊆ Finset.Icc 1 (q - 1)) (hB₀B : B₀ ⊆ B)
    (hsurj : distinctSubsetSums k (B₀.image (Nat.cast : ℕ → ZMod q)) = Finset.univ) :
    sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q) ≤ k * (q - 1) := by
  have hq : q.Prime := Fact.out
  have hB₀U : B₀ ⊆ Finset.Icc 1 (q - 1) := hB₀B.trans hBU
  have hinj_B₀ : Set.InjOn (Nat.cast : ℕ → ZMod q) (B₀ : Set ℕ) :=
    natCast_injOn_Icc_pred.mono hB₀U
  have hlift : ∀ z : ZMod q, ∃ K ⊆ B₀, K.card = k ∧ (∑ x ∈ K, (x : ZMod q)) = z := by
    intro z
    have hz : z ∈ distinctSubsetSums k (B₀.image (Nat.cast : ℕ → ZMod q)) := by
      rw [hsurj]
      exact Finset.mem_univ z
    obtain ⟨K', hK'_sub, hK'_card, hK'_sum⟩ := mem_distinctSubsetSums_iff.mp hz
    let K : Finset ℕ := B₀.filter (fun x ↦ (x : ZMod q) ∈ K')
    have hKB₀ : K ⊆ B₀ := Finset.filter_subset _ B₀
    have himg : K.image (Nat.cast : ℕ → ZMod q) = K' := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, K]
      constructor
      · rintro ⟨x, ⟨-, hxK'⟩, rfl⟩
        exact hxK'
      · intro hyK'
        obtain ⟨x, hxB₀, rfl⟩ := Finset.mem_image.mp (hK'_sub hyK')
        exact ⟨x, ⟨hxB₀, hyK'⟩, rfl⟩
    have hinj_K : Set.InjOn (Nat.cast : ℕ → ZMod q) (K : Set ℕ) := hinj_B₀.mono hKB₀
    have hK_card : K.card = k := by
      rw [← Finset.card_image_of_injOn hinj_K, himg, hK'_card]
    have hK_sum : (∑ x ∈ K, (x : ZMod q)) = z := by
      have hsum_img : ∑ y ∈ K.image (Nat.cast : ℕ → ZMod q), y = ∑ x ∈ K, (x : ZMod q) :=
        Finset.sum_image hinj_K
      rw [← hsum_img, himg, hK'_sum]
    exact ⟨K, hKB₀, hK_card, hK_sum⟩
  obtain ⟨hS₀, hap₀⟩ := sSup_aperySet_le_mul_pred_of_sum_surj hq
    (fun x hx ↦ Finset.mem_Icc.mp (hB₀U hx)) hk hlift
  have hmono : AddSubmonoid.closure (insert q (B₀ : Set ℕ)) ≤
      AddSubmonoid.closure (insert q (B : Set ℕ)) :=
    AddSubmonoid.closure_mono (Set.insert_subset_insert hB₀B)
  exact (sSup_aperySet_anti hmono hS₀
    (AddSubmonoid.subset_closure (Set.mem_insert q _)) hq.pos).trans hap₀

/-- Combinatorial reduction from `s`-element subsets of `{1, …, q - 1}` failing the Apéry-set bound
`k * (q - 1)` to `(2 * k)`-element subsets of `ZMod q` failing distinct `k`-subset-sum coverage. -/
theorem aperyBadSubsets_div_choose_le {q k s : ℕ} [Fact (Nat.Prime q)]
    (hk : 1 ≤ k) (h2ks : 2 * k ≤ s) (hsq : s ≤ q - 1) (h2kq : 2 * k < q) :
    (ProbabilityTheory.uniformOn
        ((Finset.Icc 1 (q - 1)).powersetCard s : Set (Finset ℕ))).real
        {B : Finset ℕ |
          k * (q - 1) < sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q)} ≤
      ((q : ℝ) / ((q - 2 * k : ℕ) : ℝ)) * ((4 * (k : ℝ) * (q : ℝ) ^ 2) / (4 : ℝ) ^ k) := by
  classical
  have hq : q.Prime := Fact.out
  let U : Finset ℕ := Finset.Icc 1 (q - 1)
  have hU_card : U.card = q - 1 := by
    rw [Nat.card_Icc]
    have := hq.two_le
    omega
  have hsU : s ≤ U.card := by rwa [hU_card]
  let P_s : Finset ℕ → Prop := fun B ↦
    k * (q - 1) < sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q)
  let P_2k : Finset ℕ → Prop := fun B₀ ↦
    distinctSubsetSums k (B₀.image (Nat.cast : ℕ → ZMod q)) ≠ Finset.univ
  rw [measureReal_uniformOn_finset_filter (U.powersetCard s) P_s, Finset.card_powersetCard,
    hU_card]
  have hstep1 : (((U.powersetCard s).filter P_s).card : ℝ) / ((q - 1).choose s : ℝ) ≤
      (((U.powersetCard (2 * k)).filter P_2k).card : ℝ) / ((q - 1).choose (2 * k) : ℝ) := by
    simpa only [hU_card] using
      filter_powersetCard_div_choose_le_of_hereditary h2ks hsU P_s P_2k
        fun B hBU hPs B₀ hB₀ hEq ↦
          not_le_of_gt hPs
            (sSup_aperySet_le_of_distinctSubsetSums_eq_univ hk
              (Finset.mem_powersetCard.mp hBU).1 (Finset.mem_powersetCard.mp hB₀).1 hEq)
  let Bad_ZMod := ((Finset.univ : Finset (ZMod q)).powersetCard (2 * k)).filter
    (fun A ↦ distinctSubsetSums k A ≠ Finset.univ)
  have hinj_card : ((U.powersetCard (2 * k)).filter P_2k).card ≤ Bad_ZMod.card := by
    refine Finset.card_le_card_of_injOn (fun B₀ ↦ B₀.image (Nat.cast : ℕ → ZMod q))
      (fun B₀ hB₀ ↦ ?_) (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_)
    · obtain ⟨hB₀U, hP⟩ := Finset.mem_filter.mp hB₀
      obtain ⟨hB₀_sub, hB₀_card⟩ := Finset.mem_powersetCard.mp hB₀U
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hP⟩
      rw [Finset.card_image_of_injOn (natCast_injOn_Icc_pred.mono hB₀_sub), hB₀_card]
    · dsimp only at hEq
      have hB₁_sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB₁).1).1
      have hB₂_sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB₂).1).1
      ext x
      constructor
      · intro hx₁
        have hx_img : (x : ZMod q) ∈ B₂.image (Nat.cast : ℕ → ZMod q) := by
          rw [← hEq]
          exact Finset.mem_image_of_mem _ hx₁
        obtain ⟨y, hy₂, hyx⟩ := Finset.mem_image.mp hx_img
        exact natCast_injOn_Icc_pred (hB₂_sub hy₂) (hB₁_sub hx₁) hyx ▸ hy₂
      · intro hx₂
        have hx_img : (x : ZMod q) ∈ B₁.image (Nat.cast : ℕ → ZMod q) := by
          rw [hEq]
          exact Finset.mem_image_of_mem _ hx₂
        obtain ⟨y, hy₁, hyx⟩ := Finset.mem_image.mp hx_img
        exact natCast_injOn_Icc_pred (hB₁_sub hy₁) (hB₂_sub hx₂) hyx ▸ hy₁
  have hchoose_ratio : (q.choose (2 * k) : ℝ) / ((q - 1).choose (2 * k) : ℝ) =
      (q : ℝ) / ((q - 2 * k : ℕ) : ℝ) := by
    have h1 := Nat.choose_mul_succ_eq (q - 1) (2 * k)
    have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_lt.le
    rw [hq1] at h1
    have hden1 : (0 : ℝ) < ((q - 1).choose (2 * k) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hden2 : (0 : ℝ) < ((q - 2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_eq_div_iff hden1.ne' hden2.ne']
    have h1_real : ((q - 1).choose (2 * k) : ℝ) * (q : ℝ) =
        (q.choose (2 * k) : ℝ) * ((q - 2 * k : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hsumset : (Bad_ZMod.card : ℝ) / (q.choose (2 * k) : ℝ) ≤
      (4 * (k : ℝ) * (q : ℝ) ^ 2) / (4 : ℝ) ^ k := by
    rw [← measureReal_uniformOn_powersetCard q (2 * k)
      (fun A ↦ distinctSubsetSums k A ≠ Finset.univ)]
    exact measureReal_distinctSubsetSums_ne_univ_le hk h2kq.le
  have hqchoose_pos : (0 : ℝ) < (q.choose (2 * k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos h2kq.le)
  have hq1choose_pos : (0 : ℝ) < ((q - 1).choose (2 * k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine hstep1.trans ?_
  calc (((U.powersetCard (2 * k)).filter P_2k).card : ℝ) / ((q - 1).choose (2 * k) : ℝ)
      ≤ (Bad_ZMod.card : ℝ) / ((q - 1).choose (2 * k) : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hinj_card) hq1choose_pos.le
    _ = ((q.choose (2 * k) : ℝ) / ((q - 1).choose (2 * k) : ℝ)) *
          ((Bad_ZMod.card : ℝ) / (q.choose (2 * k) : ℝ)) := by
          field_simp [hqchoose_pos.ne', hq1choose_pos.ne']
    _ = ((q : ℝ) / ((q - 2 * k : ℕ) : ℝ)) *
          ((Bad_ZMod.card : ℝ) / (q.choose (2 * k) : ℝ)) := by rw [hchoose_ratio]
    _ ≤ ((q : ℝ) / ((q - 2 * k : ℕ) : ℝ)) *
          ((4 * (k : ℝ) * (q : ℝ) ^ 2) / (4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hsumset (by positivity)

/-- Explicit logarithmic-power Apéry failure density bound at `k = ⌊6 * log₂ q⌋₊`: whenever `q` is
prime, `2 * ⌊6 * log₂ q⌋₊ ≤ s ≤ q - 1`, and `2 * ⌊6 * log₂ q⌋₊ ≤ q / 2`, the probability under
`uniformOn ((Finset.Icc 1 (q - 1)).powersetCard s)` that `6 * q * log₂ q < max Ap(⟨B ∪ {q}⟩, q)`
is at most `(12 * log₂ q + 3) / q ^ 4`. -/
theorem aperyBadSubsets_div_choose_le_logb_div_pow {q s : ℕ} [Fact (Nat.Prime q)]
    (h2ks : 2 * ⌊(6 : ℝ) * Real.logb 2 (q : ℝ)⌋₊ ≤ s) (hsq : s ≤ q - 1)
    (h2kq_half : ((2 * ⌊(6 : ℝ) * Real.logb 2 (q : ℝ)⌋₊ : ℕ) : ℝ) ≤ (q : ℝ) / 2) :
    (ProbabilityTheory.uniformOn
        ((Finset.Icc 1 (q - 1)).powersetCard s : Set (Finset ℕ))).real
        {B : Finset ℕ | (6 : ℝ) * (q : ℝ) * Real.logb 2 (q : ℝ) <
          ((sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q) : ℕ) : ℝ)} ≤
      ((12 : ℝ) * Real.logb 2 (q : ℝ) + 3) / (q : ℝ) ^ (4 : ℕ) := by
  have hq : q.Prime := Fact.out
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.logb 2 (q : ℝ) :=
    (Real.logb_self_eq_one (b := 2) (by norm_num)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq_ge2)
  let k : ℕ := ⌊(6 : ℝ) * Real.logb 2 (q : ℝ)⌋₊
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ 6 * _))
  have hk_le : (k : ℝ) ≤ (6 : ℝ) * Real.logb 2 (q : ℝ) :=
    Nat.floor_le (by positivity)
  have hk_gt : (6 : ℝ) * Real.logb 2 (q : ℝ) - 1 < (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((6 : ℝ) * Real.logb 2 (q : ℝ))
    linarith
  have h2kq : 2 * k < q := by
    have hlt_real : ((2 * k : ℕ) : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast hlt_real
  have hmono_card :
      (ProbabilityTheory.uniformOn
        ((Finset.Icc 1 (q - 1)).powersetCard s : Set (Finset ℕ))).real
        {B : Finset ℕ | (6 : ℝ) * (q : ℝ) * Real.logb 2 (q : ℝ) <
          ((sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q) : ℕ) : ℝ)} ≤
      (ProbabilityTheory.uniformOn
        ((Finset.Icc 1 (q - 1)).powersetCard s : Set (Finset ℕ))).real
        {B : Finset ℕ |
          k * (q - 1) < sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q)} := by
    refine measureReal_mono fun B hgt ↦ ?_
    have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    have hkq_le : ((k * (q - 1) : ℕ) : ℝ) ≤ (6 : ℝ) * (q : ℝ) * Real.logb 2 (q : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hkq_le.trans_lt hgt
  have hbase := aperyBadSubsets_div_choose_le hk_ge1 h2ks hsq h2kq
  have hratio_le2 : (q : ℝ) / ((q - 2 * k : ℕ) : ℝ) ≤ 2 := by
    have hsub_cast : ((q - 2 * k : ℕ) : ℝ) = (q : ℝ) - ((2 * k : ℕ) : ℝ) :=
      Nat.cast_sub h2kq.le
    have hsub_pos : 0 < ((q - 2 * k : ℕ) : ℝ) := by
      rw [hsub_cast]
      linarith
    rw [div_le_iff₀ hsub_pos, hsub_cast]
    linarith
  have h4k_ge : (q : ℝ) ^ (12 : ℕ) / 4 ≤ (4 : ℝ) ^ k := by
    have hpow12 : (2 : ℝ) ^ ((12 : ℝ) * Real.logb 2 (q : ℝ)) = (q : ℝ) ^ (12 : ℕ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hq_pos]
      simp
    have hpow_sub : (2 : ℝ) ^ ((12 : ℝ) * Real.logb 2 (q : ℝ) - 2) =
        (q : ℝ) ^ (12 : ℕ) / 4 := by
      rw [Real.rpow_sub (by norm_num), hpow12]
      norm_num
    have h4k_eq : (4 : ℝ) ^ k = (2 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, ← pow_mul, ← Real.rpow_natCast]
      push_cast
      rfl
    rw [← hpow_sub, h4k_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hq12_pos : 0 < (q : ℝ) ^ (12 : ℕ) / 4 := by positivity
  have hq6_ge : (64 : ℝ) ≤ (q : ℝ) ^ (6 : ℕ) := by
    have h2_6 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h2_6]
    exact pow_le_pow_left₀ (by norm_num) hq_ge2 6
  refine (hmono_card.trans hbase).trans ?_
  calc ((q : ℝ) / ((q - 2 * k : ℕ) : ℝ)) * ((4 * (k : ℝ) * (q : ℝ) ^ 2) / (4 : ℝ) ^ k)
      ≤ 2 * ((4 * (k : ℝ) * (q : ℝ) ^ 2) / ((q : ℝ) ^ (12 : ℕ) / 4)) := by
          refine mul_le_mul hratio_le2 ?_ (by positivity) (by norm_num)
          exact div_le_div_of_nonneg_left (by positivity) hq12_pos h4k_ge
    _ = (32 * (k : ℝ)) / (q : ℝ) ^ (10 : ℕ) := by
          field_simp [hq_pos.ne']
          ring
    _ ≤ ((192 : ℝ) * Real.logb 2 (q : ℝ)) / ((64 : ℝ) * (q : ℝ) ^ (4 : ℕ)) := by
          have hnum : 32 * (k : ℝ) ≤ (192 : ℝ) * Real.logb 2 (q : ℝ) := by linarith
          have hden : (64 : ℝ) * (q : ℝ) ^ (4 : ℕ) ≤ (q : ℝ) ^ (10 : ℕ) := by
            calc (64 : ℝ) * (q : ℝ) ^ (4 : ℕ)
                ≤ (q : ℝ) ^ (6 : ℕ) * (q : ℝ) ^ (4 : ℕ) :=
                    mul_le_mul_of_nonneg_right hq6_ge (by positivity)
              _ = (q : ℝ) ^ (10 : ℕ) := by ring
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = ((3 : ℝ) * Real.logb 2 (q : ℝ)) / (q : ℝ) ^ (4 : ℕ) := by
          field_simp [hq_pos.ne']
          ring
    _ ≤ ((12 : ℝ) * Real.logb 2 (q : ℝ) + 3) / (q : ℝ) ^ (4 : ℕ) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### 2. Marginal Law and Fiber Averaging for `augmentedErMeasure` -/

/-- Pushing `augmentedErMeasure p s` forward along `Prod.fst` recovers
`unconstrainedErGeneratorMeasure p`. -/
theorem augmentedErMeasure_map_fst (p : ℝ) (s : ℕ → ℕ) :
    (augmentedErMeasure p s).map Prod.fst = unconstrainedErGeneratorMeasure p := by
  rw [augmentedErMeasure_def]
  exact Measure.fst_compProd (unconstrainedErGeneratorMeasure p) (subgeneratorKernel p s)

/-- Real-valued probability of a first-coordinate event `Prod.fst ⁻¹' E` under
`augmentedErMeasure p s` equals its probability under `unconstrainedErGeneratorMeasure p`. -/
theorem augmentedErMeasure_real_preimage_fst (p : ℝ) (s : ℕ → ℕ) {E : Set (Set ℕ)}
    (hE : MeasurableSet E) :
    (augmentedErMeasure p s).real (Prod.fst ⁻¹' E) =
      (unconstrainedErGeneratorMeasure p).real E := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_fst hE,
    augmentedErMeasure_map_fst]

private lemma measurable_selectedBelowFinset' (q : ℕ) :
    Measurable (selectedBelowFinset q) := by
  rw [measurable_finset_iff]
  intro x
  change Measurable (fun A : Set ℕ ↦ x ∈ selectedBelowFinset q A)
  simp_rw [mem_selectedBelowFinset_iff]
  exact (measurable_set_mem x).and (measurable_const.and measurable_const)

/-- Measurability of `{A : Set ℕ | selectedBelowFinset q A = T}`. -/
private lemma measurableSet_selectedBelowFinset_eq (q : ℕ) (T : Finset ℕ) :
    MeasurableSet {A : Set ℕ | selectedBelowFinset q A = T} :=
  (measurable_selectedBelowFinset' q) (MeasurableSet.singleton T)

/-- Exact evaluation of `augmentedErMeasure p s_fn` on a single `(q, g)` fiber intersected with the
complement of a coupled event `E` whose fiber condition on `(selectedBelowFinset q A).powersetCard
(s_fn q)` reduces to `P_q B`. -/
private lemma augmentedErMeasure_real_fiber_bad_eq {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (s_fn : ℕ → ℕ) {q g : ℕ} (hq : q ∈ primeWindow p)
    (hsg : s_fn q ≤ g) (hgq : g ≤ q - 1)
    {E : Set (Set ℕ × Finset ℕ)} (hE : MeasurableSet E)
    (P_q : Finset ℕ → Prop)
    (hfiber : ∀ A : Set ℕ, largestSelectedPrime p A = q → selectedBelowCount q A = g →
      ∀ B ∈ (selectedBelowFinset q A).powersetCard (s_fn q), (A, B) ∈ Eᶜ ↔ P_q B) :
    (augmentedErMeasure p s_fn).real
        ((Prod.fst ⁻¹' {A : Set ℕ | largestSelectedPrime p A = q ∧ selectedBelowCount q A = g}) ∩
          Eᶜ) =
      (ProbabilityTheory.uniformOn
        ((Finset.Icc 1 (q - 1)).powersetCard (s_fn q) : Set (Finset ℕ))).real
        {B : Finset ℕ | P_q B} *
        (unconstrainedErGeneratorMeasure p).real
          {A : Set ℕ | largestSelectedPrime p A = q ∧ selectedBelowCount q A = g} := by
  classical
  let μ := unconstrainedErGeneratorMeasure p
  let U : Finset ℕ := Finset.Icc 1 (q - 1)
  have hq_ge2 : 2 ≤ q := (mem_primeWindow_iff.mp hq).1.two_le
  have hU_card : U.card = q - 1 := by
    dsimp only [U]
    rw [Nat.card_Icc]
    omega
  let S_q : Set (Set ℕ) := {A : Set ℕ | largestSelectedPrime p A = q}
  have hSq_meas : MeasurableSet S_q :=
    (measurable_largestSelectedPrime p) (MeasurableSet.singleton q)
  let C : Finset ℕ → Set (Set ℕ) := fun T ↦
    {A : Set ℕ | largestSelectedPrime p A = q ∧ selectedBelowFinset q A = T}
  have hC_meas : ∀ T, MeasurableSet (C T) := fun T ↦
    hSq_meas.inter (measurableSet_selectedBelowFinset_eq q T)
  let F_qg : Set (Set ℕ) :=
    {A : Set ℕ | largestSelectedPrime p A = q ∧ selectedBelowCount q A = g}
  have hF_part : F_qg = ⋃ T ∈ U.powersetCard g, C T := by
    ext A
    simp only [F_qg, C, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_powersetCard, U]
    constructor
    · rintro ⟨hAq, hAg⟩
      refine ⟨selectedBelowFinset q A, ⟨fun x hx ↦ ?_, ?_⟩, hAq, rfl⟩
      · exact Finset.mem_Icc.mpr (mem_selectedBelowFinset_iff.mp hx).2
      · rw [card_selectedBelowFinset, hAg]
    · rintro ⟨T, ⟨_, hTcard⟩, hAq, hAT⟩
      exact ⟨hAq, by rw [← card_selectedBelowFinset, hAT, hTcard]⟩
  have hC_disj : Set.PairwiseDisjoint (U.powersetCard g : Set (Finset ℕ)) C :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hF_sum : μ.real F_qg = ∑ T ∈ U.powersetCard g, μ.real (C T) := by
    rw [hF_part]
    exact measureReal_biUnion_finset hC_disj fun T _ ↦ hC_meas T
  have hprod_part : (Prod.fst ⁻¹' F_qg) ∩ Eᶜ =
      ⋃ T ∈ U.powersetCard g, ((Prod.fst ⁻¹' C T) ∩ Eᶜ) := by
    rw [hF_part, Set.preimage_iUnion₂, Set.iUnion₂_inter]
  have hprod_disj : Set.PairwiseDisjoint (U.powersetCard g : Set (Finset ℕ))
      (fun T ↦ (Prod.fst ⁻¹' C T) ∩ Eᶜ) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.2.symm.trans h2.1.2)
  have hprod_sum : (augmentedErMeasure p s_fn).real ((Prod.fst ⁻¹' F_qg) ∩ Eᶜ) =
      ∑ T ∈ U.powersetCard g, (augmentedErMeasure p s_fn).real ((Prod.fst ⁻¹' C T) ∩ Eᶜ) := by
    rw [hprod_part]
    exact measureReal_biUnion_finset hprod_disj fun T _ ↦
      ((hC_meas T).preimage measurable_fst).inter hE.compl
  have hC_prob : ∀ T ∈ U.powersetCard g,
      μ.real (C T) = μ.real S_q * (p ^ g * (1 - p) ^ (q - 1 - g)) := by
    intro T hT
    obtain ⟨hTU, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hcond := cond_largestSelectedPrime_real_selectedBelowFinset_eq hp hq hTU
    have hcond_def : (μ[|S_q]).real {A : Set ℕ | selectedBelowFinset q A = T} =
        μ.real (C T) / μ.real S_q := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hSq_meas, ENNReal.toReal_mul,
        ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def, ← measureReal_def]
      rfl
    have hSq_pos : 0 < μ.real S_q := measureReal_largestSelectedPrime_eq_pos hp hq
    rw [hcond_def, div_eq_iff hSq_pos.ne'] at hcond
    have hsdiff : (Finset.Icc 1 (q - 1) \ T).card = q - 1 - g := by
      rw [Finset.card_sdiff_of_subset hTU, hU_card, hTcard]
    rw [hTcard, hsdiff] at hcond
    linarith
  have hC_aug : ∀ T ∈ U.powersetCard g,
      (augmentedErMeasure p s_fn).real ((Prod.fst ⁻¹' C T) ∩ Eᶜ) =
        (ProbabilityTheory.uniformOn (T.powersetCard (s_fn q) : Set (Finset ℕ))).real
          {B : Finset ℕ | P_q B} * μ.real (C T) := by
    intro T hT
    obtain ⟨_, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hmeas_inter : MeasurableSet ((Prod.fst ⁻¹' C T) ∩ Eᶜ) :=
      ((hC_meas T).preimage measurable_fst).inter hE.compl
    have heval : (augmentedErMeasure p s_fn) ((Prod.fst ⁻¹' C T) ∩ Eᶜ) =
        (ProbabilityTheory.uniformOn (T.powersetCard (s_fn q) : Set (Finset ℕ)))
          {B : Finset ℕ | P_q B} * μ (C T) := by
      rw [augmentedErMeasure_def, Measure.compProd_apply hmeas_inter]
      have hind : (fun A : Set ℕ ↦ subgeneratorKernel p s_fn A
            (Prod.mk A ⁻¹' ((Prod.fst ⁻¹' C T) ∩ Eᶜ))) =
          (C T).indicator (fun _ ↦
            (ProbabilityTheory.uniformOn (T.powersetCard (s_fn q) : Set (Finset ℕ)))
              {B : Finset ℕ | P_q B}) := by
        ext A
        by_cases hACT : A ∈ C T
        · have ⟨hAq, hAT⟩ := hACT
          have hAg : selectedBelowCount q A = g := by
            rw [← card_selectedBelowFinset, hAT, hTcard]
          have hle_A : s_fn (largestSelectedPrime p A) ≤
              selectedBelowCount (largestSelectedPrime p A) A := by
            rw [hAq, hAg]
            exact hsg
          rw [Set.indicator_of_mem hACT, subgeneratorKernel_apply_of_le p s_fn hle_A, hAq, hAT]
          have hpre_eq : (T.powersetCard (s_fn q) : Set (Finset ℕ)) ∩
              (Prod.mk A ⁻¹' ((Prod.fst ⁻¹' C T) ∩ Eᶜ)) =
              (T.powersetCard (s_fn q) : Set (Finset ℕ)) ∩ {B : Finset ℕ | P_q B} := by
            ext B
            simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage, hACT, true_and,
              Set.mem_ofPred_eq]
            exact and_congr_right fun hB ↦ hfiber A hAq hAg B (hAT ▸ hB)
          rw [← ProbabilityTheory.uniformOn_inter_self (T.powersetCard (s_fn q)).finite_toSet,
            hpre_eq,
            ProbabilityTheory.uniformOn_inter_self (T.powersetCard (s_fn q)).finite_toSet]
        · have hemp : Prod.mk A ⁻¹' ((Prod.fst ⁻¹' C T) ∩ Eᶜ) = ∅ := by
            ext B
            simp [hACT]
          rw [Set.indicator_of_notMem hACT, hemp, measure_empty]
      rw [hind, lintegral_indicator_const (hC_meas T)]
    rw [measureReal_def, heval, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  let c : ℝ := μ.real S_q * (p ^ g * (1 - p) ^ (q - 1 - g))
  have hF_val : μ.real F_qg = (U.card.choose g : ℝ) * c := by
    rw [hF_sum, Finset.sum_congr rfl hC_prob, Finset.sum_const, Finset.card_powersetCard,
      nsmul_eq_mul]
  rw [hprod_sum, measureReal_uniformOn_finset_filter (U.powersetCard (s_fn q)) P_q,
    Finset.card_powersetCard]
  have hsum_aug :
      ∑ T ∈ U.powersetCard g, (augmentedErMeasure p s_fn).real ((Prod.fst ⁻¹' C T) ∩ Eᶜ) =
        c * ∑ T ∈ U.powersetCard g,
          (ProbabilityTheory.uniformOn (T.powersetCard (s_fn q) : Set (Finset ℕ))).real
            {B : Finset ℕ | P_q B} := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [hC_aug T hT, hC_prob T hT, mul_comm]
  have hgU : g ≤ U.card := by rwa [hU_card]
  rw [hsum_aug, sum_powersetCard_uniformOn_filter hsg hgU P_q, hF_val]
  ring

/-- Unified conditional upper bound for a coupled Apéry event `E` over a base event `D` partitioned
by `q ∈ primeWindow p` and `g ∈ Finset.Icc (m q) (q - 1)`. -/
private lemma measureReal_cond_compl_aperyCoupled_le {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (s_fn m : ℕ → ℕ) {D : Set (Set ℕ)} (hD_meas : MeasurableSet D)
    (hD_pos : 0 < (unconstrainedErGeneratorMeasure p).real D)
    {E : Set (Set ℕ × Finset ℕ)} (hE_meas : MeasurableSet E)
    (hsm : ∀ q ∈ primeWindow p, s_fn q ≤ m q)
    (h2ks : ∀ q ∈ primeWindow p, 2 * ⌊(6 : ℝ) * Real.logb 2 (q : ℝ)⌋₊ ≤ s_fn q)
    (h2kq_half : ∀ q ∈ primeWindow p,
      ((2 * ⌊(6 : ℝ) * Real.logb 2 (q : ℝ)⌋₊ : ℕ) : ℝ) ≤ (q : ℝ) / 2)
    (hD_part : D = ⋃ q ∈ primeWindow p, ⋃ g ∈ Finset.Icc (m q) (q - 1),
      {A : Set ℕ | largestSelectedPrime p A = q ∧ selectedBelowCount q A = g})
    (hfiber : ∀ q ∈ primeWindow p, ∀ g ∈ Finset.Icc (m q) (q - 1),
      ∀ A : Set ℕ, largestSelectedPrime p A = q → selectedBelowCount q A = g →
        ∀ B ∈ (selectedBelowFinset q A).powersetCard (s_fn q),
          (A, B) ∈ Eᶜ ↔
            (6 : ℝ) * (q : ℝ) * Real.logb 2 (q : ℝ) <
              ((sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q) : ℕ) : ℝ)) :
    (ProbabilityTheory.cond (augmentedErMeasure p s_fn) (Prod.fst ⁻¹' D)).real Eᶜ ≤
      ((12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3) / (aperyScale p) ^ (4 : ℕ) := by
  let μ := unconstrainedErGeneratorMeasure p
  let ν := augmentedErMeasure p s_fn
  let M : ℝ := ((12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3) / (aperyScale p) ^ (4 : ℕ)
  have hf_pos : 0 < aperyScale p := aperyScale_pos hp.1 hp.2
  let F : ℕ → ℕ → Set (Set ℕ) := fun q g ↦
    {A : Set ℕ | largestSelectedPrime p A = q ∧ selectedBelowCount q A = g}
  have hF_meas : ∀ q g, MeasurableSet (F q g) := fun q g ↦
    ((measurable_largestSelectedPrime p) (MeasurableSet.singleton q)).inter
      (by
        simpa only [Set.preimage, Function.comp_apply, card_selectedBelowFinset] using
          ((Measurable.of_discrete (f := Finset.card)).comp (measurable_selectedBelowFinset' q))
            (MeasurableSet.singleton g))
  have hF_le : ∀ q ∈ primeWindow p, ∀ g ∈ Finset.Icc (m q) (q - 1),
      ν.real ((Prod.fst ⁻¹' F q g) ∩ Eᶜ) ≤ M * μ.real (F q g) := by
    intro q hq g hg
    obtain ⟨hmg, hgq⟩ := Finset.mem_Icc.mp hg
    have hsg : s_fn q ≤ g := (hsm q hq).trans hmg
    have hsq : s_fn q ≤ q - 1 := hsg.trans hgq
    have hq_win := mem_primeWindow_iff.mp hq
    have : Fact (Nat.Prime q) := ⟨hq_win.1⟩
    let P_q : Finset ℕ → Prop := fun B ↦
      (6 : ℝ) * (q : ℝ) * Real.logb 2 (q : ℝ) <
        ((sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q) : ℕ) : ℝ)
    rw [augmentedErMeasure_real_fiber_bad_eq hp s_fn hq hsg hgq hE_meas P_q (hfiber q hq g hg)]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hcomb := aperyBadSubsets_div_choose_le_logb_div_pow (q := q) (s := s_fn q)
      (h2ks q hq) hsq (h2kq_half q hq)
    refine hcomb.trans ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_win.1.pos
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_win.1.two_le
    have hlog_q_nn : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
    have hlog_le : Real.logb 2 (q : ℝ) ≤ Real.logb 2 (6 * aperyScale p) :=
      Real.logb_le_logb_of_le (by norm_num) hq_pos hq_win.2.2
    have hnum_le : (12 : ℝ) * Real.logb 2 (q : ℝ) + 3 ≤
        (12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3 := by linarith
    have hden_le : (aperyScale p) ^ (4 : ℕ) ≤ (q : ℝ) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hf_pos.le (by linarith [hq_win.2.1]) 4
    exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by linarith) (by positivity) hden_le)
  have hinner_disj : ∀ q : ℕ,
      Set.PairwiseDisjoint (Finset.Icc (m q) (q - 1) : Set ℕ) (F q) :=
    fun _ _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have houter_disj : Set.PairwiseDisjoint (primeWindow p : Set ℕ)
      (fun q ↦ ⋃ g ∈ Finset.Icc (m q) (q - 1), F q g) := by
    intro q₁ _ q₂ _ hne
    refine Set.disjoint_left.mpr fun A h1 h2 ↦ ?_
    obtain ⟨g₁, -, hg₁⟩ := Set.mem_iUnion₂.mp h1
    obtain ⟨g₂, -, hg₂⟩ := Set.mem_iUnion₂.mp h2
    exact hne (hg₁.1.symm.trans hg₂.1)
  have hD_sum : μ.real D =
      ∑ q ∈ primeWindow p, ∑ g ∈ Finset.Icc (m q) (q - 1), μ.real (F q g) := by
    rw [hD_part, measureReal_biUnion_finset houter_disj
      (fun q _ ↦ Finset.measurableSet_biUnion _ fun g _ ↦ hF_meas q g)
      (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact measureReal_biUnion_finset (hinner_disj q) (fun g _ ↦ hF_meas q g)
      (fun _ _ ↦ measure_ne_top _ _)
  have hprod_part : (Prod.fst ⁻¹' D) ∩ Eᶜ =
      ⋃ q ∈ primeWindow p, ⋃ g ∈ Finset.Icc (m q) (q - 1), ((Prod.fst ⁻¹' F q g) ∩ Eᶜ) := by
    rw [hD_part]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
    tauto
  have hprod_inner_disj : ∀ q : ℕ, Set.PairwiseDisjoint (Finset.Icc (m q) (q - 1) : Set ℕ)
      (fun g ↦ (Prod.fst ⁻¹' F q g) ∩ Eᶜ) :=
    fun _ _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.2.symm.trans h2.1.2)
  have hprod_outer_disj : Set.PairwiseDisjoint (primeWindow p : Set ℕ)
      (fun q ↦ ⋃ g ∈ Finset.Icc (m q) (q - 1), ((Prod.fst ⁻¹' F q g) ∩ Eᶜ)) := by
    intro q₁ _ q₂ _ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    obtain ⟨g₁, -, hg₁, -⟩ := Set.mem_iUnion₂.mp h1
    obtain ⟨g₂, -, hg₂, -⟩ := Set.mem_iUnion₂.mp h2
    exact hne (hg₁.1.symm.trans hg₂.1)
  have hprod_sum : ν.real ((Prod.fst ⁻¹' D) ∩ Eᶜ) =
      ∑ q ∈ primeWindow p, ∑ g ∈ Finset.Icc (m q) (q - 1),
        ν.real ((Prod.fst ⁻¹' F q g) ∩ Eᶜ) := by
    rw [hprod_part, measureReal_biUnion_finset hprod_outer_disj
      (fun q _ ↦ Finset.measurableSet_biUnion _ fun g _ ↦
        ((hF_meas q g).preimage measurable_fst).inter hE_meas.compl)
      (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact measureReal_biUnion_finset (hprod_inner_disj q)
      (fun g _ ↦ ((hF_meas q g).preimage measurable_fst).inter hE_meas.compl)
      (fun _ _ ↦ measure_ne_top _ _)
  have hνD : ν.real (Prod.fst ⁻¹' D) = μ.real D :=
    augmentedErMeasure_real_preimage_fst p s_fn hD_meas
  have hcond_eq : (ν[|Prod.fst ⁻¹' D]).real Eᶜ =
      ν.real ((Prod.fst ⁻¹' D) ∩ Eᶜ) / μ.real D := by
    rw [measureReal_def, ProbabilityTheory.cond_apply (hD_meas.preimage measurable_fst),
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def,
      ← measureReal_def, hνD]
  rw [hcond_eq, div_le_iff₀ hD_pos, hprod_sum, hD_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun g hg ↦ hF_le q hq g hg

/-! ### 3. Unconditional `D₂` Tail Bounds and Conditional `D₃` Bounds -/

/-- Unconditional `o(p ^ 4)` failure decay for `eventD2Ceil p` as `p → 0⁺`. -/
theorem measureReal_compl_eventD2Ceil_isLittleO :
    (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventD2Ceil p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  have hsum := measureReal_compl_eventD1_isLittleO.add
    (measureReal_cond_compl_eventD2Ceil_isLittleO_pow 4)
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) hsum
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, one_pos, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hIoo, eventually_primeWindow_nonempty] with p hp hne
  let μ := unconstrainedErGeneratorMeasure p
  have hsub : (eventD2Ceil p)ᶜ ⊆ (eventD1 p)ᶜ ∪ (eventD1 p ∩ (eventD2Ceil p)ᶜ) := by
    intro A hA
    by_cases h1 : A ∈ eventD1 p
    · exact Or.inr ⟨h1, hA⟩
    · exact Or.inl h1
  have hu : μ.real (eventD2Ceil p)ᶜ ≤
      μ.real (eventD1 p)ᶜ + μ.real (eventD1 p ∩ (eventD2Ceil p)ᶜ) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hD1_pos := measureReal_eventD1_pos hp hne
  have hD1_le1 : μ.real (eventD1 p) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hcond_eq : (μ[|eventD1 p]).real (eventD2Ceil p)ᶜ =
      μ.real (eventD1 p ∩ (eventD2Ceil p)ᶜ) / μ.real (eventD1 p) := by
    rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_eventD1 p),
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def,
      ← measureReal_def]
  have hinter_le : μ.real (eventD1 p ∩ (eventD2Ceil p)ᶜ) ≤
      (μ[|eventD1 p]).real (eventD2Ceil p)ᶜ := by
    have hmul : μ.real (eventD1 p ∩ (eventD2Ceil p)ᶜ) =
        (μ[|eventD1 p]).real (eventD2Ceil p)ᶜ * μ.real (eventD1 p) :=
      (div_eq_iff hD1_pos.ne').mp hcond_eq.symm
    nlinarith [ @measureReal_nonneg _ _ (μ[|eventD1 p]) (eventD2Ceil p)ᶜ ]
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
  linarith

/-- Unconditional `o(p ^ 4)` failure decay for `eventD2 p` as `p → 0⁺`. -/
theorem measureReal_compl_eventD2_isLittleO :
    (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventD2 p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) measureReal_compl_eventD2Ceil_isLittleO
  filter_upwards with p
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.compl_subset_compl.mpr (eventD2Ceil_subset_eventD2 p))

/-- As `p → 0⁺`, `(unconstrainedErGeneratorMeasure p).real (eventD2Ceil p) → 1`. -/
theorem tendsto_measureReal_eventD2Ceil_one :
    Tendsto (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventD2Ceil p))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hpow : Tendsto (fun p : ℝ ↦ p ^ (4 : ℕ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (by simpa using (continuous_pow 4).tendsto (0 : ℝ) :
      Tendsto (fun p : ℝ ↦ p ^ (4 : ℕ)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hcompl := measureReal_compl_eventD2Ceil_isLittleO.tendsto_zero_of_tendsto hpow
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl
  rw [sub_zero] at hsub
  refine hsub.congr fun p ↦ ?_
  have hadd := measureReal_add_measureReal_compl
    (μ := unconstrainedErGeneratorMeasure p) (measurableSet_eventD2Ceil p)
  rw [probReal_univ] at hadd
  linarith

/-- As `p → 0⁺`, `(unconstrainedErGeneratorMeasure p).real (eventD2 p) → 1`. -/
theorem tendsto_measureReal_eventD2_one :
    Tendsto (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventD2 p))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hpow : Tendsto (fun p : ℝ ↦ p ^ (4 : ℕ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (by simpa using (continuous_pow 4).tendsto (0 : ℝ) :
      Tendsto (fun p : ℝ ↦ p ^ (4 : ℕ)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hcompl := measureReal_compl_eventD2_isLittleO.tendsto_zero_of_tendsto hpow
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl
  rw [sub_zero] at hsub
  refine hsub.congr fun p ↦ ?_
  have hadd := measureReal_add_measureReal_compl
    (μ := unconstrainedErGeneratorMeasure p) (measurableSet_eventD2 p)
  rw [probReal_univ] at hadd
  linarith

/-- As `p → 0⁺`, `((12 * Real.logb 2 (6 * aperyScale p) + 3) / (aperyScale p) ^ 4) = o(p ^ 4)`. -/
theorem aperyWindowFailureBound_isLittleO :
    (fun p : ℝ ↦ ((12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3) / (aperyScale p) ^ (4 : ℕ))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  have hL : Tendsto (fun p : ℝ ↦ Real.log (1 / p)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  let C : ℝ := 72 / Real.log 2 + 3
  have htail : Tendsto (fun p : ℝ ↦ C / (Real.log (1 / p)) ^ (7 : ℕ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 7 ≠ 0)).comp hL)
  have hratio : Tendsto
      (fun p : ℝ ↦
        (((12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3) / (aperyScale p) ^ (4 : ℕ)) / p ^ (4 : ℕ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail ?_ ?_
    · have hIoo : Set.Ioo (0 : ℝ) (Real.exp (-1)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        mem_nhdsWithin.mpr ⟨Set.Iio (Real.exp (-1)), isOpen_Iio, Real.exp_pos (-1),
          fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
      filter_upwards [hIoo] with p ⟨hp0, hp_exp⟩
      have hexp1 : Real.exp 1 ≤ 1 / p := by
        rw [Real.exp_neg] at hp_exp
        exact (le_div_iff₀ hp0).mpr
          ((mul_le_mul_of_nonneg_left hp_exp.le (Real.exp_pos 1).le).trans_eq
            (mul_inv_cancel₀ (Real.exp_pos 1).ne'))
      have hL_ge1 : 1 ≤ Real.log (1 / p) := by
        simpa using Real.log_le_log (Real.exp_pos 1) hexp1
      have h1p_ge1 : 1 ≤ 1 / p := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hexp1
      have h6f_ge1 : 1 ≤ 6 * aperyScale p := by
        rw [aperyScale_def]
        nlinarith
      have hlogb_nn : 0 ≤ Real.logb 2 (6 * aperyScale p) :=
        Real.logb_nonneg (by norm_num) h6f_ge1
      have hf_nn := aperyScale_nonneg hp0.le
      positivity
    · have hIoo : Set.Ioo (0 : ℝ) (Real.exp (-1)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        mem_nhdsWithin.mpr ⟨Set.Iio (Real.exp (-1)), isOpen_Iio, Real.exp_pos (-1),
          fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
      filter_upwards [hIoo] with p ⟨hp0, hp_exp⟩
      let L : ℝ := Real.log (1 / p)
      have hexp1 : Real.exp 1 ≤ 1 / p := by
        rw [Real.exp_neg] at hp_exp
        exact (le_div_iff₀ hp0).mpr
          ((mul_le_mul_of_nonneg_left hp_exp.le (Real.exp_pos 1).le).trans_eq
            (mul_inv_cancel₀ (Real.exp_pos 1).ne'))
      have hL_ge1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hexp1
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog6_le : Real.log 6 ≤ 3 * L := by
        have h1 := Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ))
        rw [Real.log_pow] at h1
        push_cast at h1
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          simpa using Real.log_le_log (by norm_num)
            (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
        nlinarith
      have hlog_L2 : Real.log (L ^ 2) ≤ 2 * L := by
        rw [Real.log_pow]
        push_cast
        linarith [Real.log_le_sub_one_of_pos hL_pos]
      have h6f : 6 * aperyScale p = 6 * (1 / p) * L ^ 2 := by
        rw [aperyScale_def]
        dsimp [L]
        ring
      have hlog_6f : Real.log (6 * aperyScale p) ≤ 6 * L := by
        rw [h6f, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity)]
        linarith
      have hlogb_6f : Real.logb 2 (6 * aperyScale p) ≤ (6 / Real.log 2) * L := by
        rw [Real.logb, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
        exact mul_le_mul_of_nonneg_right hlog_6f (inv_nonneg.mpr hlog2_pos.le)
      have hnum_le : (12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3 ≤ C * L := by
        have h12 : (12 : ℝ) * Real.logb 2 (6 * aperyScale p) ≤ (72 / Real.log 2) * L := by
          calc (12 : ℝ) * Real.logb 2 (6 * aperyScale p)
              ≤ 12 * ((6 / Real.log 2) * L) := mul_le_mul_of_nonneg_left hlogb_6f (by norm_num)
            _ = (72 / Real.log 2) * L := by ring
        dsimp [C]
        linarith
      have hden_eq : (aperyScale p) ^ (4 : ℕ) * p ^ (4 : ℕ) = L ^ (8 : ℕ) := by
        calc (aperyScale p) ^ (4 : ℕ) * p ^ (4 : ℕ)
            = (p * aperyScale p) ^ (4 : ℕ) := by ring
          _ = (L ^ 2) ^ (4 : ℕ) := by rw [mul_aperyScale hp0.ne']
          _ = L ^ (8 : ℕ) := by ring
      rw [div_div, hden_eq]
      calc ((12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3) / L ^ (8 : ℕ)
          ≤ (C * L) / L ^ (8 : ℕ) := div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = C / L ^ (7 : ℕ) := by field_simp [hL_pos.ne']
  exact isLittleO_of_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with p hp h0
    have hp_pos : (0 : ℝ) < p := hp
    exact absurd h0 (pow_ne_zero 4 hp_pos.ne')) hratio

private lemma two_mul_floor_le_half_of_ceil_le {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {q : ℕ}
    (hceil : (2 * ⌈(6 : ℝ) * Real.logb 2 (q : ℝ)⌉₊ : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * p / 2) :
    ((2 * ⌊(6 : ℝ) * Real.logb 2 (q : ℝ)⌋₊ : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
  have h1 : ((2 * ⌊(6 : ℝ) * Real.logb 2 (q : ℝ)⌋₊ : ℕ) : ℝ) ≤
      (2 * ⌈(6 : ℝ) * Real.logb 2 (q : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.floor_le_ceil _)
  have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  have h2 : ((q - 1 : ℕ) : ℝ) * p / 2 ≤ (q : ℝ) / 2 := by nlinarith [hp.1, hp.2]
  exact (h1.trans hceil).trans h2

private lemma selectedBelowCount_le_pred {q : ℕ} (hq1 : 1 ≤ q) (A : Set ℕ) :
    selectedBelowCount q A ≤ q - 1 := by
  rw [← card_selectedBelowFinset]
  have hsub : selectedBelowFinset q A ⊆ Finset.Icc 1 (q - 1) :=
    fun _ hx ↦ Finset.mem_Icc.mpr (mem_selectedBelowFinset_iff.mp hx).2
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  omega

/-- Explicit conditional upper bound for `(eventD3Floor p)ᶜ` given `eventD1 p ∩ eventD2 p`
eventually as `p → 0⁺`. -/
theorem eventually_measureReal_cond_compl_eventD3Floor_le :
    ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (ProbabilityTheory.cond
          (augmentedErMeasure p (fun q ↦ ⌊(12 : ℝ) * Real.logb 2 q⌋₊))
          (Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p))).real (eventD3Floor p)ᶜ ≤
        ((12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3) / (aperyScale p) ^ (4 : ℕ) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, one_pos, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hev_D2_pos : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (unconstrainedErGeneratorMeasure p).real (eventD2 p) :=
    tendsto_measureReal_eventD2_one.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [hIoo, hev_D2_pos, eventually_two_mul_ceil_le_half_mean] with p hp hD2_pos hceil
  have hinter_D : eventD1 p ∩ eventD2 p = eventD2 p :=
    Set.inter_eq_right.mpr fun _ hA ↦ (mem_eventD2_iff.mp hA).1
  rw [hinter_D]
  refine measureReal_cond_compl_aperyCoupled_le hp
    (fun q ↦ ⌊(12 : ℝ) * Real.logb 2 q⌋₊)
    (fun q ↦ ⌈(12 : ℝ) * Real.logb 2 q⌉₊)
    (measurableSet_eventD2 p) hD2_pos (measurableSet_eventD3Floor p)
    (fun q _ ↦ Nat.floor_le_ceil _)
    (fun q hq ↦ ?_)
    (fun q hq ↦ two_mul_floor_le_half_of_ceil_le hp (hceil q hq)) ?_ ?_
  · have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (mem_primeWindow_iff.mp hq).1.two_le
    have hlog_nn : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
    have hfl := Nat.floor_le (a := (6 : ℝ) * Real.logb 2 (q : ℝ)) (by positivity)
    exact Nat.le_floor (by push_cast; linarith)
  · ext A
    simp only [mem_eventD2_iff, Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hA1, hG⟩
      let q := largestSelectedPrime p A
      have hq_win := largestSelectedPrime_mem_primeWindow hA1
      exact ⟨q, hq_win, selectedBelowCount q A,
        ⟨Nat.ceil_le.mpr hG,
          selectedBelowCount_le_pred (mem_primeWindow_iff.mp hq_win).1.one_lt.le A⟩,
        rfl, rfl⟩
    · rintro ⟨q, hq_win, g, ⟨hmg, -⟩, hAq, hAg⟩
      have hA1 : A ∈ eventD1 p := mem_eventD1_iff.mpr
        ⟨q, hq_win, ((largestSelectedPrime_eq_iff hq_win).mp hAq).1⟩
      refine ⟨hA1, ?_⟩
      rw [hAq, hAg]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hmg)
  · intro q hq g hg A hAq hAg B hB
    obtain ⟨hmg, -⟩ := Finset.mem_Icc.mp hg
    have hA1 : A ∈ eventD1 p := mem_eventD1_iff.mpr
      ⟨q, hq, ((largestSelectedPrime_eq_iff hq).mp hAq).1⟩
    have hA2 : A ∈ eventD2 p := by
      rw [mem_eventD2_iff, hAq, hAg]
      exact ⟨hA1, (Nat.le_ceil _).trans (Nat.cast_le.mpr hmg)⟩
    simp only [Set.mem_compl_iff, mem_eventD3Floor_iff, hA2, true_and, hAq, hB, not_le]

/-- Conditional `o(p ^ 4)` failure decay of `eventD3Floor p` given `eventD1 p ∩ eventD2 p` as
`p → 0⁺`. -/
theorem measureReal_cond_compl_eventD3Floor_isLittleO :
    (fun p : ℝ ↦
      (ProbabilityTheory.cond
          (augmentedErMeasure p (fun q ↦ ⌊(12 : ℝ) * Real.logb 2 q⌋₊))
          (Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p))).real (eventD3Floor p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) aperyWindowFailureBound_isLittleO
  filter_upwards [eventually_measureReal_cond_compl_eventD3Floor_le] with p hle
  have hrhs_nn : 0 ≤ ((12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3) /
      (aperyScale p) ^ (4 : ℕ) := le_trans measureReal_nonneg hle
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg hrhs_nn]
  exact hle

/-- Explicit conditional upper bound for `(eventD3 p)ᶜ` given `eventD2Ceil p` eventually as
`p → 0⁺`. -/
theorem eventually_measureReal_cond_eventD2Ceil_compl_eventD3_le :
    ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (ProbabilityTheory.cond
          (augmentedErMeasure p (fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊))
          (Prod.fst ⁻¹' eventD2Ceil p)).real (eventD3 p)ᶜ ≤
        ((12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3) / (aperyScale p) ^ (4 : ℕ) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, one_pos, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hev_pos : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (unconstrainedErGeneratorMeasure p).real (eventD2Ceil p) :=
    tendsto_measureReal_eventD2Ceil_one.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [hIoo, hev_pos, eventually_two_mul_ceil_le_half_mean] with p hp hpos hceil
  refine measureReal_cond_compl_aperyCoupled_le hp
    (fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊)
    (fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊)
    (measurableSet_eventD2Ceil p) hpos (measurableSet_eventD3 p)
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ Nat.mul_le_mul_left 2 (Nat.floor_le_ceil _))
    (fun q hq ↦ two_mul_floor_le_half_of_ceil_le hp (hceil q hq)) ?_ ?_
  · ext A
    simp only [mem_eventD2Ceil_iff, Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · rintro ⟨hA1, hG⟩
      let q := largestSelectedPrime p A
      have hq_win := largestSelectedPrime_mem_primeWindow hA1
      exact ⟨q, hq_win, selectedBelowCount q A,
        ⟨hG, selectedBelowCount_le_pred (mem_primeWindow_iff.mp hq_win).1.one_lt.le A⟩,
        rfl, rfl⟩
    · rintro ⟨q, hq_win, g, ⟨hmg, -⟩, hAq, hAg⟩
      have hA1 : A ∈ eventD1 p := mem_eventD1_iff.mpr
        ⟨q, hq_win, ((largestSelectedPrime_eq_iff hq_win).mp hAq).1⟩
      refine ⟨hA1, ?_⟩
      rw [hAq, hAg]
      exact hmg
  · intro q hq g hg A hAq hAg B hB
    obtain ⟨hmg, -⟩ := Finset.mem_Icc.mp hg
    have hA1 : A ∈ eventD1 p := mem_eventD1_iff.mpr
      ⟨q, hq, ((largestSelectedPrime_eq_iff hq).mp hAq).1⟩
    have hA2c : A ∈ eventD2Ceil p := by
      rw [mem_eventD2Ceil_iff, hAq, hAg]
      exact ⟨hA1, hmg⟩
    simp only [Set.mem_compl_iff, mem_eventD3_iff, hA2c, true_and, hAq, hB, not_le]

/-- Conditional `o(p ^ 4)` failure decay of `eventD3 p` given `eventD2Ceil p` as `p → 0⁺`. -/
theorem measureReal_cond_eventD2Ceil_compl_eventD3_isLittleO :
    (fun p : ℝ ↦
      (ProbabilityTheory.cond
          (augmentedErMeasure p (fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊))
          (Prod.fst ⁻¹' eventD2Ceil p)).real (eventD3 p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) aperyWindowFailureBound_isLittleO
  filter_upwards [eventually_measureReal_cond_eventD2Ceil_compl_eventD3_le] with p hle
  have hrhs_nn : 0 ≤ ((12 : ℝ) * Real.logb 2 (6 * aperyScale p) + 3) /
      (aperyScale p) ^ (4 : ℕ) := le_trans measureReal_nonneg hle
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg hrhs_nn]
  exact hle

/-- Conditional `o(p ^ 4)` failure decay of `eventD3 p` given `eventD1 p ∩ eventD2 p` as
`p → 0⁺`. -/
theorem measureReal_cond_compl_eventD3_isLittleO :
    (fun p : ℝ ↦
      (ProbabilityTheory.cond
          (augmentedErMeasure p (fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊))
          (Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p))).real (eventD3 p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  have hsum := measureReal_compl_eventD2Ceil_isLittleO.add
    measureReal_cond_eventD2Ceil_compl_eventD3_isLittleO
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 2 ?_) hsum
  have hev_D2_half : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 / 2 : ℝ) < (unconstrainedErGeneratorMeasure p).real (eventD2 p) :=
    tendsto_measureReal_eventD2_one.eventually (eventually_gt_nhds (by norm_num))
  have hev_D2c_pos : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (unconstrainedErGeneratorMeasure p).real (eventD2Ceil p) :=
    tendsto_measureReal_eventD2Ceil_one.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [hev_D2_half, hev_D2c_pos] with p hD2_half hD2c_pos
  let s_fn : ℕ → ℕ := fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊
  let ν := augmentedErMeasure p s_fn
  let μ := unconstrainedErGeneratorMeasure p
  have hinter_D : eventD1 p ∩ eventD2 p = eventD2 p :=
    Set.inter_eq_right.mpr fun _ hA ↦ (mem_eventD2_iff.mp hA).1
  have hsub : (Prod.fst ⁻¹' eventD2 p) ∩ (eventD3 p)ᶜ ⊆
      (Prod.fst ⁻¹' (eventD2Ceil p)ᶜ) ∪ ((Prod.fst ⁻¹' eventD2Ceil p) ∩ (eventD3 p)ᶜ) := by
    intro ω ⟨_, hω3⟩
    by_cases h2c : ω.1 ∈ eventD2Ceil p
    · exact Or.inr ⟨h2c, hω3⟩
    · exact Or.inl h2c
  have hu : ν.real ((Prod.fst ⁻¹' eventD2 p) ∩ (eventD3 p)ᶜ) ≤
      μ.real (eventD2Ceil p)ᶜ + ν.real ((Prod.fst ⁻¹' eventD2Ceil p) ∩ (eventD3 p)ᶜ) := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [augmentedErMeasure_real_preimage_fst p s_fn (measurableSet_eventD2Ceil p).compl]
  have hD2c_le1 : μ.real (eventD2Ceil p) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hcond_2c : (ν[|Prod.fst ⁻¹' eventD2Ceil p]).real (eventD3 p)ᶜ =
      ν.real ((Prod.fst ⁻¹' eventD2Ceil p) ∩ (eventD3 p)ᶜ) / μ.real (eventD2Ceil p) := by
    rw [measureReal_def,
      ProbabilityTheory.cond_apply ((measurableSet_eventD2Ceil p).preimage measurable_fst),
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def,
      ← measureReal_def, augmentedErMeasure_real_preimage_fst p s_fn (measurableSet_eventD2Ceil p)]
  have hinter_2c : ν.real ((Prod.fst ⁻¹' eventD2Ceil p) ∩ (eventD3 p)ᶜ) ≤
      (ν[|Prod.fst ⁻¹' eventD2Ceil p]).real (eventD3 p)ᶜ := by
    have hmul := (div_eq_iff hD2c_pos.ne').mp hcond_2c.symm
    nlinarith [ @measureReal_nonneg _ _ (ν[|Prod.fst ⁻¹' eventD2Ceil p]) (eventD3 p)ᶜ ]
  have hcond_2 : (ν[|Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p)]).real (eventD3 p)ᶜ =
      ν.real ((Prod.fst ⁻¹' eventD2 p) ∩ (eventD3 p)ᶜ) / μ.real (eventD2 p) := by
    rw [hinter_D, measureReal_def,
      ProbabilityTheory.cond_apply ((measurableSet_eventD2 p).preimage measurable_fst),
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def,
      ← measureReal_def, augmentedErMeasure_real_preimage_fst p s_fn (measurableSet_eventD2 p)]
  rw [Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
  have hD2_pos : 0 < μ.real (eventD2 p) := by linarith
  rw [hcond_2, div_le_iff₀ hD2_pos]
  have hsum_nn : 0 ≤ μ.real (eventD2Ceil p)ᶜ +
      (ν[|Prod.fst ⁻¹' eventD2Ceil p]).real (eventD3 p)ᶜ :=
    add_nonneg measureReal_nonneg measureReal_nonneg
  nlinarith

/-! ### 4. Unconditional `o(p ^ 4)` Failure Bounds for `D₃` and `eventAperyBounded` -/

/-- Unconditional `o(p ^ 4)` failure bound for the floor-rounded coupled event `eventD3Floor p`
as `p → 0⁺`. -/
theorem measureReal_compl_eventD3Floor_isLittleO :
    (fun p : ℝ ↦
      (augmentedErMeasure p (fun q ↦ ⌊(12 : ℝ) * Real.logb 2 q⌋₊)).real (eventD3Floor p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  have hsum := measureReal_compl_eventD2_isLittleO.add measureReal_cond_compl_eventD3Floor_isLittleO
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) hsum
  have hev_D2_pos : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (unconstrainedErGeneratorMeasure p).real (eventD2 p) :=
    tendsto_measureReal_eventD2_one.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [hev_D2_pos] with p hD2_pos
  let s_fn : ℕ → ℕ := fun q ↦ ⌊(12 : ℝ) * Real.logb 2 q⌋₊
  let ν := augmentedErMeasure p s_fn
  let μ := unconstrainedErGeneratorMeasure p
  have hinter_D : eventD1 p ∩ eventD2 p = eventD2 p :=
    Set.inter_eq_right.mpr fun _ hA ↦ (mem_eventD2_iff.mp hA).1
  have hsub : (eventD3Floor p)ᶜ ⊆
      (Prod.fst ⁻¹' (eventD2 p)ᶜ) ∪
        ((Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p)) ∩ (eventD3Floor p)ᶜ) := by
    intro ω hω
    by_cases h2 : ω.1 ∈ eventD2 p
    · exact Or.inr ⟨⟨(mem_eventD2_iff.mp h2).1, h2⟩, hω⟩
    · exact Or.inl h2
  have hu : ν.real (eventD3Floor p)ᶜ ≤
      μ.real (eventD2 p)ᶜ +
        ν.real ((Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p)) ∩ (eventD3Floor p)ᶜ) := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [augmentedErMeasure_real_preimage_fst p s_fn (measurableSet_eventD2 p).compl]
  have hD2_le1 : μ.real (eventD2 p) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hcond : (ν[|Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p)]).real (eventD3Floor p)ᶜ =
      ν.real ((Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p)) ∩ (eventD3Floor p)ᶜ) /
        μ.real (eventD2 p) := by
    rw [measureReal_def,
      ProbabilityTheory.cond_apply
        (((measurableSet_eventD1 p).inter (measurableSet_eventD2 p)).preimage measurable_fst),
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def,
      ← measureReal_def]
    congr 1
    rw [hinter_D, augmentedErMeasure_real_preimage_fst p s_fn (measurableSet_eventD2 p)]
  have hinter_le : ν.real ((Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p)) ∩ (eventD3Floor p)ᶜ) ≤
      (ν[|Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p)]).real (eventD3Floor p)ᶜ := by
    have hmul := (div_eq_iff hD2_pos.ne').mp hcond.symm
    nlinarith [ @measureReal_nonneg _ _
      (ν[|Prod.fst ⁻¹' (eventD1 p ∩ eventD2 p)]) (eventD3Floor p)ᶜ ]
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
  linarith

/-- Unconditional `o(p ^ 4)` failure bound for the ceiling-rounded coupled event `eventD3 p`
as `p → 0⁺`. -/
theorem measureReal_compl_eventD3_isLittleO :
    (fun p : ℝ ↦
      (augmentedErMeasure p (fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊)).real (eventD3 p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  have hsum := measureReal_compl_eventD2Ceil_isLittleO.add
    measureReal_cond_eventD2Ceil_compl_eventD3_isLittleO
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) hsum
  have hev_pos : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (unconstrainedErGeneratorMeasure p).real (eventD2Ceil p) :=
    tendsto_measureReal_eventD2Ceil_one.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [hev_pos] with p hpos
  let s_fn : ℕ → ℕ := fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊
  let ν := augmentedErMeasure p s_fn
  let μ := unconstrainedErGeneratorMeasure p
  have hsub : (eventD3 p)ᶜ ⊆
      (Prod.fst ⁻¹' (eventD2Ceil p)ᶜ) ∪ ((Prod.fst ⁻¹' eventD2Ceil p) ∩ (eventD3 p)ᶜ) := by
    intro ω hω
    by_cases h2c : ω.1 ∈ eventD2Ceil p
    · exact Or.inr ⟨h2c, hω⟩
    · exact Or.inl h2c
  have hu : ν.real (eventD3 p)ᶜ ≤
      μ.real (eventD2Ceil p)ᶜ + ν.real ((Prod.fst ⁻¹' eventD2Ceil p) ∩ (eventD3 p)ᶜ) := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [augmentedErMeasure_real_preimage_fst p s_fn (measurableSet_eventD2Ceil p).compl]
  have hle1 : μ.real (eventD2Ceil p) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hcond : (ν[|Prod.fst ⁻¹' eventD2Ceil p]).real (eventD3 p)ᶜ =
      ν.real ((Prod.fst ⁻¹' eventD2Ceil p) ∩ (eventD3 p)ᶜ) / μ.real (eventD2Ceil p) := by
    rw [measureReal_def,
      ProbabilityTheory.cond_apply ((measurableSet_eventD2Ceil p).preimage measurable_fst),
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def,
      ← measureReal_def, augmentedErMeasure_real_preimage_fst p s_fn (measurableSet_eventD2Ceil p)]
  have hinter_le : ν.real ((Prod.fst ⁻¹' eventD2Ceil p) ∩ (eventD3 p)ᶜ) ≤
      (ν[|Prod.fst ⁻¹' eventD2Ceil p]).real (eventD3 p)ᶜ := by
    have hmul := (div_eq_iff hpos.ne').mp hcond.symm
    nlinarith [ @measureReal_nonneg _ _ (ν[|Prod.fst ⁻¹' eventD2Ceil p]) (eventD3 p)ᶜ ]
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
  linarith

/-- Unconditional `o(p ^ 4)` failure bound on the base generator space `Set ℕ` for the event
`({A | (AddSubmonoid.closure A).IsNumericalSemigroup} ∩ eventAperyBounded p)ᶜ` as `p → 0⁺`. -/
theorem measureReal_compl_isNumericalSemigroup_inter_eventAperyBounded_isLittleO :
    (fun p : ℝ ↦
      (unconstrainedErGeneratorMeasure p).real
        ({A : Set ℕ | (AddSubmonoid.closure A).IsNumericalSemigroup} ∩ eventAperyBounded p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) measureReal_compl_eventD3Floor_isLittleO
  filter_upwards with p
  let s_fn : ℕ → ℕ := fun q ↦ ⌊(12 : ℝ) * Real.logb 2 q⌋₊
  have hmeas : MeasurableSet
      (({A : Set ℕ | (AddSubmonoid.closure A).IsNumericalSemigroup} ∩ eventAperyBounded p)ᶜ) :=
    ((measurableSet_isNumericalSemigroup.preimage measurable_addSubmonoid_closure).inter
      (measurableSet_eventAperyBounded p)).compl
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg,
    ← augmentedErMeasure_real_preimage_fst p s_fn hmeas]
  refine measureReal_mono fun ω hω hω3 ↦ hω ?_
  exact fst_mem_eventAperyBounded_of_mem_eventD3Floor hω3

/-- Unconditional `o(p ^ 4)` failure bound for `eventAperyBounded p` under
`unconstrainedErGeneratorMeasure p` as `p → 0⁺`. -/
theorem measureReal_compl_eventAperyBounded_isLittleO :
    (fun p : ℝ ↦ (unconstrainedErGeneratorMeasure p).real (eventAperyBounded p)ᶜ)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_)
    measureReal_compl_isNumericalSemigroup_inter_eventAperyBounded_isLittleO
  filter_upwards with p
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.compl_subset_compl.mpr Set.inter_subset_right)

/-- Under `unconstrainedErSemigroupMeasure p`, the probability that `S` fails to be a numerical
semigroup or has `(frobeniusNat S : ℝ) > 36 * aperyScale p * Real.logb 2 (6 * aperyScale p)` is
`o(p ^ 4)` as `p → 0⁺`. -/
theorem unconstrainedErSemigroupMeasure_real_frobeniusNat_gt_isLittleO :
    (fun p : ℝ ↦
      (unconstrainedErSemigroupMeasure p).real
        {S : AddSubmonoid ℕ | ¬ S.IsNumericalSemigroup ∨
          (36 : ℝ) * aperyScale p * Real.logb 2 (6 * aperyScale p) < (frobeniusNat S : ℝ)})
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ p ^ (4 : ℕ)) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_)
    measureReal_compl_isNumericalSemigroup_inter_eventAperyBounded_isLittleO
  filter_upwards with p
  let E_sem : Set (AddSubmonoid ℕ) :=
    {S : AddSubmonoid ℕ | ¬ S.IsNumericalSemigroup ∨
      (36 : ℝ) * aperyScale p * Real.logb 2 (6 * aperyScale p) < (frobeniusNat S : ℝ)}
  have hE_meas : MeasurableSet E_sem := by
    have hEq_E : E_sem = {S : AddSubmonoid ℕ | S.IsNumericalSemigroup}ᶜ ∪
        {S : AddSubmonoid ℕ |
          (36 : ℝ) * aperyScale p * Real.logb 2 (6 * aperyScale p) < (frobeniusNat S : ℝ)} := rfl
    rw [hEq_E]
    refine measurableSet_isNumericalSemigroup.compl.union ?_
    exact measurableSet_setOfPred.mpr
      ((Measurable.of_discrete (f := fun n : ℕ ↦
        (36 : ℝ) * aperyScale p * Real.logb 2 (6 * aperyScale p) < (n : ℝ))).comp
        measurable_frobeniusNat)
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg,
    measureReal_def, unconstrainedErSemigroupMeasure_def,
    Measure.map_apply measurable_addSubmonoid_closure hE_meas, ← measureReal_def]
  refine measureReal_mono fun A hA ⟨hS, hap⟩ ↦ ?_
  rcases hA with hnotS | hgt
  · exact hnotS hS
  · obtain ⟨hF1, hF2⟩ := frobeniusNat_le_of_mem_eventAperyBounded hap
    exact not_le_of_gt hgt (hF1.trans hF2)

end Papers.arxiv_2411_13767
