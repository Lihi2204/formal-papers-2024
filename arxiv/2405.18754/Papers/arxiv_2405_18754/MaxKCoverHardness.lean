module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18754.FeigeCover
import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness and NP-Hardness of Uniform Group-Partitioned Max `k`-Cover

This module completes the unconditional proof of the Feige (1998) / Kapralov–Post–Vondrák (2013)
Max `k`-Cover hardness primitive used in Section 4.1 (`main.tex`, lines 592–602) of Fahrbach
et al. (`arXiv:2405.18754`):

1. `soundnessBound_feigeMaxKCover`: on any `(dL, dR)`-bi-regular Label Cover instance with
   soundness `≤ δ₀`, any `ℓ ≤ c · k` sets of `feigeMaxKCover q dR lc` cover at most a
   `1 - (1 - 1 / k)^ℓ + c / q + c q² / T + q² T² δ₀` fraction of the universe (proved via
   collision-free hypercube counting, Jensen's inequality on `t ↦ (1 - 1 / q)^t`, heavy/light
   vertex splitting, and deterministic Label Cover averaging).
2. `exists_satToMaxKCover`: end-to-end polynomial-time reduction from `SAT` to uniform
   group-partitioned Max `k`-Cover for arbitrary constants `c ≥ 1` and `ε > 0`.

## Main results

* `Papers.arxiv_2405_18754.soundnessBound_feigeMaxKCover`.
* `Papers.arxiv_2405_18754.exists_satToMaxKCover`.
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

private theorem list_eq_map_finRange' {α : Type*} (l : List α) :
    (List.finRange l.length).map (fun i ↦ l[i.1]) = l :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-! ### Elementary exponential & power-gap inequalities -/

private theorem bernoulli_sub_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ c : ℕ, 1 - (c : ℝ) * x ≤ (1 - x) ^ c
  | 0 => by simp
  | c + 1 => by
    have ih := bernoulli_sub_le x hx0 hx1 c
    have hnn : 0 ≤ 1 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih hnn
    rw [← pow_succ] at hmul
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (sq_nonneg x)]

private theorem exp_neg_one_mul_le_pow {q : ℕ} (hq : 2 ≤ q) :
    Real.exp (-1) * (1 - 1 / (q : ℝ)) ≤ (1 - 1 / (q : ℝ)) ^ q := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have h1 : 1 + 1 / ((q : ℝ) - 1) ≤ Real.exp (1 / ((q : ℝ) - 1)) := by
    linarith [Real.add_one_le_exp (1 / ((q : ℝ) - 1))]
  have hpow : (1 + 1 / ((q : ℝ) - 1)) ^ (q - 1) ≤ Real.exp 1 := by
    have hnn : 0 ≤ 1 + 1 / ((q : ℝ) - 1) := by positivity
    calc (1 + 1 / ((q : ℝ) - 1)) ^ (q - 1)
        ≤ (Real.exp (1 / ((q : ℝ) - 1))) ^ (q - 1) := pow_le_pow_left₀ hnn h1 (q - 1)
      _ = Real.exp (((q - 1 : ℕ) : ℝ) * (1 / ((q : ℝ) - 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by
          congr 1
          rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast
          field_simp [hqm1.ne']
  have hfrac : (1 - 1 / (q : ℝ)) * (1 + 1 / ((q : ℝ) - 1)) = 1 := by
    field_simp [hqm1.ne', show (q : ℝ) ≠ 0 by linarith]
    ring
  have hbase_pos : 0 < 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hinv : Real.exp (-1) ≤ (1 - 1 / (q : ℝ)) ^ (q - 1) := by
    have hprod1 : (1 - 1 / (q : ℝ)) ^ (q - 1) * (1 + 1 / ((q : ℝ) - 1)) ^ (q - 1) = 1 := by
      rw [← mul_pow, hfrac, one_pow]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hexp_pos]
    calc (1 : ℝ) = (1 - 1 / (q : ℝ)) ^ (q - 1) * (1 + 1 / ((q : ℝ) - 1)) ^ (q - 1) := hprod1.symm
      _ ≤ (1 - 1 / (q : ℝ)) ^ (q - 1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg hbase_pos.le _)
  have hmul := mul_le_mul_of_nonneg_right hinv hbase_pos.le
  have hqeq : (q - 1) + 1 = q := by omega
  rw [← pow_succ, hqeq] at hmul
  exact hmul

private theorem pow_gap_le_div_q {q k ℓ c : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hℓ : ℓ ≤ c * k) :
    (1 - 1 / (k : ℝ)) ^ ℓ - (1 - 1 / (q : ℝ)) ^ ((q : ℝ) * ((ℓ : ℝ) / (k : ℝ))) ≤
      (c : ℝ) / (q : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set t : ℝ := (ℓ : ℝ) / (k : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have htc : t ≤ (c : ℝ) := by
    dsimp [t]; rw [div_le_iff₀ hkR]; exact_mod_cast hℓ
  have hbase_pos : 0 < 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hbase_le1 : 1 - 1 / (q : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) := by positivity
    linarith
  have hub : (1 - 1 / (k : ℝ)) ^ ℓ ≤ Real.exp (-t) := by
    have hstep : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]
    have hnn : 0 ≤ 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkR]; exact_mod_cast hk
      linarith
    calc (1 - 1 / (k : ℝ)) ^ ℓ
        ≤ (Real.exp (-(1 / (k : ℝ)))) ^ ℓ := pow_le_pow_left₀ hnn hstep ℓ
      _ = Real.exp ((ℓ : ℝ) * (-(1 / (k : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-t) := by congr 1; dsimp [t]; ring
  have hlb : Real.exp (-t) * (1 - (c : ℝ) / (q : ℝ)) ≤ (1 - 1 / (q : ℝ)) ^ ((q : ℝ) * t) := by
    have h1 := exp_neg_one_mul_le_pow hq
    have h2 : (Real.exp (-1) * (1 - 1 / (q : ℝ))) ^ t ≤ ((1 - 1 / (q : ℝ)) ^ q) ^ t :=
      Real.rpow_le_rpow (by positivity) h1 ht0
    rw [Real.mul_rpow (Real.exp_pos _).le hbase_pos.le,
      ← Real.exp_mul, ← Real.rpow_natCast (1 - 1 / (q : ℝ)) q,
      ← Real.rpow_mul hbase_pos.le] at h2
    have h3 : (1 - 1 / (q : ℝ)) ^ (c : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ t :=
      Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 htc
    rw [Real.rpow_natCast] at h3
    have h4 : 1 - (c : ℝ) / (q : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ c := by
      have hb := bernoulli_sub_le (1 / (q : ℝ)) (by positivity) (by
        rw [div_le_one (by linarith)]; linarith) c
      have heq : (c : ℝ) * (1 / (q : ℝ)) = (c : ℝ) / (q : ℝ) := by ring
      linarith
    have hexp_eq : -1 * t = -t := by ring
    rw [hexp_eq] at h2
    calc Real.exp (-t) * (1 - (c : ℝ) / (q : ℝ))
        ≤ Real.exp (-t) * (1 - 1 / (q : ℝ)) ^ c :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ ≤ Real.exp (-t) * (1 - 1 / (q : ℝ)) ^ t :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ ≤ (1 - 1 / (q : ℝ)) ^ ((q : ℝ) * t) := h2
  have hexp_le1 : Real.exp (-t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hc_nn : 0 ≤ (c : ℝ) / (q : ℝ) := by positivity
  nlinarith

/-! ### Factored helper lemmas for `soundnessBound_feigeMaxKCover` -/

/-- Collision-free hypercube block bound: when `proj : Fin q → Finset γ` are pairwise disjoint,
the fraction of colorings `f : γ → Fin q` hitting some `proj j` with value `j` is at most
`1 - (1 - 1 / q) ^ X` for any `X ≥ ∑ j, (proj j).card`. -/
private theorem collisionFree_hypercube_bound {γ : Type} [Fintype γ] [DecidableEq γ]
    {q : ℕ} (hq : 2 ≤ q) (proj : Fin q → Finset γ) {X : ℕ}
    (hX : (Finset.univ.biUnion proj).card ≤ X)
    (hdisj : ∀ j1 j2 : Fin q, j1 ≠ j2 → Disjoint (proj j1) (proj j2)) :
    (((Finset.univ : Finset (γ → Fin q)).filter fun f ↦
        ∃ j : Fin q, ∃ b ∈ proj j, f b = j).card : ℝ) / ((q : ℝ) ^ Fintype.card γ) ≤
      1 - (1 - 1 / (q : ℝ)) ^ X := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let Ublk : Finset γ := Finset.univ.biUnion proj
  let cov : Finset (γ → Fin q) := Finset.univ.filter fun f ↦ ∃ j : Fin q, ∃ b ∈ proj j, f b = j
  have huniq_j : ∀ b : γ, ∀ j1 j2 : Fin q, b ∈ proj j1 → b ∈ proj j2 → j1 = j2 := by
    intro b j1 j2 h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj j1 j2 hne) h1 h2
  let avail (b : γ) : Finset (Fin q) := Finset.univ.filter fun j ↦ b ∉ proj j
  have havail_card : ∀ b : γ, (avail b).card = if b ∈ Ublk then q - 1 else q := by
    intro b
    by_cases hb : b ∈ Ublk
    · simp only [hb, ↓reduceIte]
      obtain ⟨j0, -, hj0⟩ := Finset.mem_biUnion.1 hb
      have heq : avail b = Finset.univ.erase j0 := by
        ext j
        simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun hnot hEq ↦ hnot (hEq ▸ hj0), fun hne hmem ↦ hne (huniq_j b j j0 hmem hj0)⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    · simp only [hb, ↓reduceIte]
      have heq : avail b = Finset.univ := by
        ext j
        simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro hmem; exact hb (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hmem⟩)
      rw [heq, Finset.card_univ, Fintype.card_fin]
  have huncov_eq : (Finset.univ \ cov : Finset (γ → Fin q)) = Fintype.piFinset avail := by
    ext f
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, cov, Finset.mem_filter,
      Fintype.mem_piFinset, avail]
    exact ⟨fun hnot b hmem ↦ hnot ⟨f b, b, hmem, rfl⟩,
      fun hall ⟨_, b, hb, hfb⟩ ↦ hall b (hfb ▸ hb)⟩
  have huncov_card : (Finset.univ \ cov : Finset (γ → Fin q)).card =
      (q - 1) ^ Ublk.card * q ^ (Fintype.card γ - Ublk.card) := by
    rw [huncov_eq, Fintype.card_piFinset]
    simp_rw [havail_card]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter fun b : γ ↦ b ∈ Ublk) = Ublk := by ext b; simp
    have h2 : (Finset.univ.filter fun b : γ ↦ b ∉ Ublk) = Finset.univ \ Ublk := by ext b; simp
    rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ Ublk), Finset.card_univ]
  have hcov_plus :
      cov.card + (Finset.univ \ cov : Finset (γ → Fin q)).card = q ^ Fintype.card γ := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (γ → Fin q)) cov
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    omega
  have hUle : Ublk.card ≤ Fintype.card γ := by simpa using Finset.card_le_univ Ublk
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ Fintype.card γ := by positivity
  have huncov_frac : ((Finset.univ \ cov : Finset (γ → Fin q)).card : ℝ) /
      ((q : ℝ) ^ Fintype.card γ) = (1 - 1 / (q : ℝ)) ^ Ublk.card := by
    rw [huncov_card]
    have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rfl
    have hsub_pow : (q : ℝ) ^ Fintype.card γ =
        (q : ℝ) ^ Ublk.card * (q : ℝ) ^ (Fintype.card γ - Ublk.card) := by
      rw [← pow_add, Nat.add_sub_of_le hUle]
    push_cast
    rw [hqm1, hsub_pow]
    have h1 : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by
      field_simp [show (q : ℝ) ≠ 0 by linarith]
    rw [h1, div_pow]
    have hp1 : (q : ℝ) ^ Ublk.card ≠ 0 := by positivity
    have hp2 : (q : ℝ) ^ (Fintype.card γ - Ublk.card) ≠ 0 := by positivity
    field_simp [hp1, hp2]
  have hcov_frac : (cov.card : ℝ) / ((q : ℝ) ^ Fintype.card γ) =
      1 - (1 - 1 / (q : ℝ)) ^ Ublk.card := by
    have hR : (cov.card : ℝ) + ((Finset.univ \ cov : Finset (γ → Fin q)).card : ℝ) =
        (q : ℝ) ^ Fintype.card γ := by exact_mod_cast hcov_plus
    rw [← huncov_frac]
    field_simp [hqpow_pos.ne']
    linarith
  change (cov.card : ℝ) / ((q : ℝ) ^ Fintype.card γ) ≤ _
  rw [hcov_frac]
  have hbase0 : 0 ≤ 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hbase1 : 1 - 1 / (q : ℝ) ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity]
  have hmono : (1 - 1 / (q : ℝ)) ^ X ≤ (1 - 1 / (q : ℝ)) ^ Ublk.card :=
    pow_le_pow_of_le_one hbase0 hbase1 hX
  linarith

/-- Two-coordinate fixing count: for `j1 ≠ j2`,
`|{nbrs : Fin q → Fin dR | nbrs j1 = s1 ∧ nbrs j2 = s2}| * dR ^ 2 = dR ^ q`. -/
private theorem card_nbrs_fix_two {q dR : ℕ} {j1 j2 : Fin q} (hne : j1 ≠ j2) (s1 s2 : Fin dR) :
    ((Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦
      nbrs j1 = s1 ∧ nbrs j2 = s2).card * dR ^ 2 = dR ^ q := by
  have hpart : ∑ p : Fin dR × Fin dR,
      ((Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦
        nbrs j1 = p.1 ∧ nbrs j2 = p.2).card = dR ^ q := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ.biUnion fun p : Fin dR × Fin dR ↦
          (Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦
            nbrs j1 = p.1 ∧ nbrs j2 = p.2) = Finset.univ := by ext nbrs; simp
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    · intro p1 _ p2 _ hpne
      change Disjoint _ _; rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact hpne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hsame : ∀ p : Fin dR × Fin dR,
      ((Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦
        nbrs j1 = p.1 ∧ nbrs j2 = p.2).card =
      ((Finset.univ : Finset (Fin q → Fin dR)).filter fun nbrs ↦
        nbrs j1 = s1 ∧ nbrs j2 = s2).card := by
    intro ⟨r1, r2⟩
    refine Finset.card_bij
      (fun n _ ↦ fun j ↦ if j = j1 then s1 else if j = j2 then s2 else n j)
      (fun _ _ ↦ by simp [hne.symm])
      (fun n1 hn1 n2 hn2 h ↦ funext fun j ↦ by
        by_cases hj1 : j = j1
        · subst hj1; exact (Finset.mem_filter.1 hn1).2.1.trans (Finset.mem_filter.1 hn2).2.1.symm
        · by_cases hj2 : j = j2
          · subst hj2; exact (Finset.mem_filter.1 hn1).2.2.trans (Finset.mem_filter.1 hn2).2.2.symm
          · have := congrFun h j; simpa [hj1, hj2] using this)
      fun g hg ↦ ⟨fun j ↦ if j = j1 then r1 else if j = j2 then r2 else g j,
        by simp [hne.symm], funext fun j ↦ by
          by_cases hj1 : j = j1
          · subst hj1; simp [(Finset.mem_filter.1 hg).2.1]
          · by_cases hj2 : j = j2
            · subst hj2; simp [hne.symm, (Finset.mem_filter.1 hg).2.2]
            · simp [hj1, hj2]⟩
  simp_rw [hsame] at hpart
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hpart
  have : dR * dR = dR ^ 2 := by ring
  rw [this, Nat.mul_comm] at hpart
  exact hpart

/-- Label Cover averaging bound: given a light-label family `labSet : Fin lc.numLeft → Finset β`
with `|labSet u| ≤ T` on `Light`, the sum of maximum-frequency right labels satisfies
`∑ w, Mmax w ≤ T · δ₀ · (dR · lc.numRight)`. -/
private theorem sum_Mmax_le_labelCover {β γ : Type} [Fintype γ] [DecidableEq γ]
    [Nonempty β] [Nonempty γ] {dL dR T : ℕ} {δ₀ : ℝ} (hdR : 1 ≤ dR)
    {lc : BiRegularLC β γ} (hreg : lc.IsBiRegular dL dR)
    (hunsat : 1 - (lc.toPCPGraph.toGraph projectionEval).unsatVal ≤ δ₀)
    (Light : Finset (Fin lc.numLeft)) (labSet : Fin lc.numLeft → Finset β)
    (hlab_le : ∀ u ∈ Light, (labSet u).card ≤ T) :
    let M (w : Fin lc.numRight) (b : γ) : ℕ :=
      ((Finset.univ : Finset (Fin dR)).filter fun s ↦
        ∃ u ∈ Light, (incEdgeAt lc w.1 s.1).src = u.1 ∧
          ∃ a ∈ labSet u, (incEdgeAt lc w.1 s.1).constraint a = b).card
    ((∑ w : Fin lc.numRight, Finset.univ.sup (M w) : ℕ) : ℝ) ≤
      (T : ℝ) * δ₀ * ((dR : ℝ) * (lc.numRight : ℝ)) := by
  intro M
  have hdc := double_count_biRegular hreg
  have hdR0 : 0 < dR := by omega
  let σR : ℕ → γ := fun w ↦
    if hw : w < lc.numRight then
      (Finset.exists_mem_eq_sup (Finset.univ : Finset γ) Finset.univ_nonempty
        (M ⟨w, hw⟩)).choose
    else Classical.arbitrary γ
  have hσR_spec : ∀ w : Fin lc.numRight, M w (σR w.1) = Finset.univ.sup (M w) := by
    intro w
    dsimp only [σR]; simp only [w.2, ↓reduceDIte]
    exact ((Finset.exists_mem_eq_sup (Finset.univ : Finset γ) Finset.univ_nonempty
      (M w)).choose_spec.2).symm
  let σL (t : Fin T) : ℕ → β := fun u ↦
    if hu : u < lc.numLeft then
      (labSet ⟨u, hu⟩).toList.getD t.1 (Classical.arbitrary β)
    else Classical.arbitrary β
  have hper_t : ∀ t : Fin T,
      ((∑ w : Fin lc.numRight,
        ((Finset.univ : Finset (Fin dR)).filter fun s ↦
          (incEdgeAt lc w.1 s.1).constraint (σL t (incEdgeAt lc w.1 s.1).src) = σR w.1).card : ℕ) :
        ℝ) ≤ δ₀ * ((dR : ℝ) * (lc.numRight : ℝ)) := by
    intro t
    let τ : ℕ → β × γ := fun v ↦ (σL t v, σR v)
    have hunsat_le : 1 - (lc.toPCPGraph.toGraph projectionEval).unsatFrac τ ≤ δ₀ := by
      linarith [(lc.toPCPGraph.toGraph projectionEval).unsatVal_le τ]
    rw [Graph.unsatFrac_toGraph] at hunsat_le
    have hlen_pos : (0 : ℝ) < (lc.edges.length : ℝ) := by
      rw [hdc.2]; exact_mod_cast Nat.mul_pos hdR0 hreg.2.1
    have hsat_cnt_eq :
        lc.edges.countP (fun e ↦ projectionEval e.constraint (τ e.src) (τ e.dst)) +
        lc.edges.countP (fun e ↦ !projectionEval e.constraint (τ e.src) (τ e.dst)) =
        lc.edges.length := by
      have hgen : ∀ (l : List (Edge (β → γ))) (p : Edge (β → γ) → Bool),
          l.countP p + l.countP (fun e ↦ !p e) = l.length := by
        intro l p; induction l with
        | nil => simp
        | cons e es ih =>
          simp only [List.countP_cons, List.length_cons]
          cases p e <;> simp <;> omega
      exact hgen lc.edges _
    have hsat_eq_sum :
        ∑ w : Fin lc.numRight,
          ((Finset.univ : Finset (Fin dR)).filter fun s ↦
            (incEdgeAt lc w.1 s.1).constraint (σL t (incEdgeAt lc w.1 s.1).src) = σR w.1).card =
        lc.edges.countP (fun e ↦ projectionEval e.constraint (τ e.src) (τ e.dst)) := by
      have hrow : ∀ w : Fin lc.numRight,
          ((Finset.univ : Finset (Fin dR)).filter fun s ↦
            (incEdgeAt lc w.1 s.1).constraint (σL t (incEdgeAt lc w.1 s.1).src) = σR w.1).card =
          (incEdges lc w.1).countP (fun e ↦ projectionEval e.constraint (τ e.src) (τ e.dst)) := by
        intro w
        have hlen := length_incEdges_eq hreg w.2
        have hfin := list_eq_map_finRange' (incEdges lc w.1)
        conv_rhs => rw [← hfin, List.countP_map, List.countP_eq_length_filter]
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        refine Finset.card_bij (fun s _ ↦ ⟨s.1, hlen.symm ▸ s.2⟩) ?_ ?_ ?_
        · intro s hs
          have heq := (Finset.mem_filter.1 hs).2
          have hs' : s.1 < (incEdges lc w.1).length := hlen.symm ▸ s.2
          have hget : incEdgeAt lc w.1 s.1 = (incEdges lc w.1)[s.1]'hs' :=
            incEdgeAt_eq_getElem lc hs'
          have hdst : ((incEdges lc w.1)[s.1]'hs').dst = w.1 :=
            of_decide_eq_true (List.mem_filter.1 (List.getElem_mem hs')).2
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Function.comp_apply, projectionEval, decide_eq_true_eq, τ]
          rw [hdst, ← hget]; exact heq
        · intro s1 _ s2 _ h; exact Fin.ext (by injection h)
        · intro s hs
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Function.comp_apply, projectionEval, decide_eq_true_eq, τ] at hs
          have hdst : (incEdges lc w.1)[s.1].dst = w.1 :=
            of_decide_eq_true (List.mem_filter.1 (List.getElem_mem s.2)).2
          refine ⟨⟨s.1, hlen ▸ s.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [incEdgeAt_eq_getElem lc s.2]
          rwa [hdst] at hs
      simp_rw [hrow]
      have hpart : ∀ l : List (Edge (β → γ)), (∀ e ∈ l, e.dst < lc.numRight) →
          ∑ w : Fin lc.numRight,
            ((l.filter fun e ↦ decide (e.dst = w.1)).countP
              fun e ↦ projectionEval e.constraint (τ e.src) (τ e.dst)) =
          l.countP (fun e ↦ projectionEval e.constraint (τ e.src) (τ e.dst)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons e es ih =>
          intro hl
          have he := hl e List.mem_cons_self
          simp only [List.filter_cons, List.countP_cons]
          have hsp : ∀ w : Fin lc.numRight,
              (if decide (e.dst = w.1) = true then
                  e :: List.filter (fun d ↦ decide (d.dst = w.1)) es
                else List.filter (fun d ↦ decide (d.dst = w.1)) es).countP
                (fun d ↦ projectionEval d.constraint (τ d.src) (τ d.dst)) =
              ((List.filter (fun d ↦ decide (d.dst = w.1)) es).countP
                fun d ↦ projectionEval d.constraint (τ d.src) (τ d.dst)) +
              if w = ⟨e.dst, he⟩ then
                (if projectionEval e.constraint (τ e.src) (τ e.dst) = true then 1 else 0)
              else 0 := by
            intro w
            by_cases hw : w = ⟨e.dst, he⟩
            · subst hw; simp [List.countP_cons]
            · have hne : e.dst ≠ w.1 := fun h ↦ hw (Fin.ext h.symm)
              simp [hw, hne]
          simp_rw [hsp]
          rw [Finset.sum_add_distrib, ih (fun d hd ↦ hl d (List.mem_cons_of_mem e hd))]
          simp
      exact hpart lc.edges (fun e he ↦ (hreg.2.2.1 e he).2)
    rw [hsat_eq_sum]
    have hsatR :
        ((lc.edges.countP (fun e ↦ projectionEval e.constraint (τ e.src) (τ e.dst)) : ℕ) : ℝ) =
        (lc.edges.length : ℝ) -
          ((lc.edges.countP
            (fun e ↦ !projectionEval e.constraint (τ e.src) (τ e.dst)) : ℕ) : ℝ) := by
      have : ((lc.edges.countP (fun e ↦ projectionEval e.constraint (τ e.src) (τ e.dst)) : ℕ) : ℝ) +
          ((lc.edges.countP (fun e ↦ !projectionEval e.constraint (τ e.src) (τ e.dst)) : ℕ) : ℝ) =
          (lc.edges.length : ℝ) := by exact_mod_cast hsat_cnt_eq
      linarith
    have hdiv_le :
        ((lc.edges.countP (fun e ↦ projectionEval e.constraint (τ e.src) (τ e.dst)) : ℕ) : ℝ) /
        (lc.edges.length : ℝ) ≤ δ₀ := by
      rw [hsatR, sub_div, div_self hlen_pos.ne']
      exact hunsat_le
    rw [div_le_iff₀ hlen_pos] at hdiv_le
    rw [hdc.2] at hdiv_le
    push_cast at hdiv_le
    exact hdiv_le
  have hcover_M : ∑ w : Fin lc.numRight, Finset.univ.sup (M w) ≤
      ∑ t : Fin T, ∑ w : Fin lc.numRight,
        ((Finset.univ : Finset (Fin dR)).filter fun s ↦
          (incEdgeAt lc w.1 s.1).constraint (σL t (incEdgeAt lc w.1 s.1).src) = σR w.1).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← hσR_spec w]
    calc M w (σR w.1)
        ≤ (Finset.univ.biUnion fun t : Fin T ↦
            (Finset.univ : Finset (Fin dR)).filter fun s ↦
              (incEdgeAt lc w.1 s.1).constraint
                (σL t (incEdgeAt lc w.1 s.1).src) = σR w.1).card := by
          refine Finset.card_le_card fun s hs ↦ ?_
          obtain ⟨u, huL, hsrc, a, ha, heq⟩ := (Finset.mem_filter.1 hs).2
          have ha_list : a ∈ (labSet u).toList := Finset.mem_toList.2 ha
          obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.1 ha_list
          have hidx_T : idx < T := by
            rw [Finset.length_toList] at hidx_lt
            exact lt_of_lt_of_le hidx_lt (hlab_le u huL)
          refine Finset.mem_biUnion.2 ⟨⟨idx, hidx_T⟩, Finset.mem_univ _,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          have hσL_eq : σL ⟨idx, hidx_T⟩ (incEdgeAt lc w.1 s.1).src = a := by
            dsimp only [σL]; rw [hsrc]; simp only [u.2, ↓reduceDIte]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
              Option.getD_some, hget]
          rw [hσL_eq]; exact heq
      _ ≤ ∑ t : Fin T,
            ((Finset.univ : Finset (Fin dR)).filter fun s ↦
              (incEdgeAt lc w.1 s.1).constraint (σL t (incEdgeAt lc w.1 s.1).src) = σR w.1).card :=
          Finset.card_biUnion_le
  calc ((∑ w : Fin lc.numRight, Finset.univ.sup (M w) : ℕ) : ℝ)
      ≤ ((∑ t : Fin T, ∑ w : Fin lc.numRight,
          ((Finset.univ : Finset (Fin dR)).filter fun s ↦
            (incEdgeAt lc w.1 s.1).constraint
              (σL t (incEdgeAt lc w.1 s.1).src) = σR w.1).card : ℕ) :
          ℝ) := Nat.cast_le.2 hcover_M
    _ = ∑ t : Fin T, ((∑ w : Fin lc.numRight,
          ((Finset.univ : Finset (Fin dR)).filter fun s ↦
            (incEdgeAt lc w.1 s.1).constraint
              (σL t (incEdgeAt lc w.1 s.1).src) = σR w.1).card : ℕ) :
          ℝ) := by push_cast; rfl
    _ ≤ ∑ _t : Fin T, (δ₀ * ((dR : ℝ) * (lc.numRight : ℝ))) :=
        Finset.sum_le_sum fun t _ ↦ hper_t t
    _ = (T : ℝ) * δ₀ * ((dR : ℝ) * (lc.numRight : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Average active-label count across all blocks `(w, nbrs)` equals `dL · dR^(q - 1) · |C|`. -/
private theorem sum_active_blocks_eq {β γ : Type} [Fintype β] [DecidableEq β] [Nonempty γ]
    {q dL dR : ℕ} (hq : 1 ≤ q) (hdR : 1 ≤ dR) {lc : BiRegularLC β γ}
    (hreg : lc.IsBiRegular dL dR) (C : Finset ((Fin q × β) × Fin lc.numLeft)) :
    let Blk := Fin lc.numRight × (Fin q → Fin dR)
    let act (blk : Blk) (j : Fin q) : Finset β :=
      Finset.univ.filter fun a ↦
        ∃ u : Fin lc.numLeft, ((j, a), u) ∈ C ∧ (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1
    ∑ blk : Blk, ∑ j : Fin q, (act blk j).card = dL * dR ^ (q - 1) * C.card := by
  intro Blk act
  rw [Finset.sum_comm]
  have hfor_j : ∀ j : Fin q,
      ∑ blk : Blk, (act blk j).card = dL * dR ^ (q - 1) * (C.filter fun t ↦ t.1.1 = j).card := by
    intro j
    have hcard_act : ∀ blk : Blk,
        (act blk j).card =
          (C.filter fun t ↦ t.1.1 = j ∧ (incEdgeAt lc blk.1.1 (blk.2 j).1).src = t.2.1).card := by
      intro blk
      refine Finset.card_bij (fun a ha ↦ ((j, a), (Finset.mem_filter.1 ha).2.choose)) ?_ ?_ ?_
      · intro a ha
        have hspec := (Finset.mem_filter.1 ha).2.choose_spec
        exact Finset.mem_filter.2 ⟨hspec.1, rfl, hspec.2⟩
      · intro _ _ _ _ h; exact congrArg (fun x ↦ x.1.2) h
      · intro ⟨⟨j', a⟩, u⟩ ht
        obtain ⟨htC, hj', hsrc⟩ := Finset.mem_filter.1 ht
        subst hj'
        have ha : a ∈ act blk j' := Finset.mem_filter.2 ⟨Finset.mem_univ _, u, htC, hsrc⟩
        refine ⟨a, ha, ?_⟩
        have hspec := (Finset.mem_filter.1 ha).2.choose_spec
        exact Prod.ext rfl (Fin.ext (hspec.2.symm.trans hsrc))
    simp_rw [hcard_act]
    have hswap :
        ∑ blk : Blk,
          (C.filter fun t ↦ t.1.1 = j ∧ (incEdgeAt lc blk.1.1 (blk.2 j).1).src = t.2.1).card =
        ∑ t ∈ C.filter (fun t ↦ t.1.1 = j),
          ((Finset.univ : Finset Blk).filter fun blk ↦
            (incEdgeAt lc blk.1.1 (blk.2 j).1).src = t.2.1).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hj : t.1.1 = j <;> simp [hj]
    rw [hswap]
    have hper_t : ∀ t ∈ C.filter (fun t ↦ t.1.1 = j),
        ((Finset.univ : Finset Blk).filter fun blk ↦
          (incEdgeAt lc blk.1.1 (blk.2 j).1).src = t.2.1).card = dL * dR ^ (q - 1) := by
      intro t _
      have hmul := card_blk_src_eq_mul_dR hreg j t.2
      have hpow_eq : dL * dR ^ q = dL * dR ^ (q - 1) * dR := by
        have : q = (q - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      rw [hpow_eq] at hmul
      exact Nat.eq_of_mul_eq_mul_right hdR hmul
    rw [Finset.sum_congr rfl hper_t, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  simp_rw [hfor_j]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.card_biUnion]
  · congr 1; ext t; simp
  · intro j1 _ j2 _ hne
    change Disjoint _ _; rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact hne (h1.symm.trans h2)

/-- Light-collision block fraction bound: at most `q² · T² · δ₀` of blocks experience a collision
between two light left vertices. -/
private theorem badLight_frac_le {β γ : Type} [Fintype β] [DecidableEq β] [Finite γ] [DecidableEq γ]
    [Nonempty β] [Nonempty γ] {q dL dR T : ℕ} {δ₀ : ℝ}
    (hq : 2 ≤ q) (hdR : 1 ≤ dR)
    {lc : BiRegularLC β γ} (hreg : lc.IsBiRegular dL dR)
    (hunsat : 1 - (lc.toPCPGraph.toGraph projectionEval).unsatVal ≤ δ₀)
    (C : Finset ((Fin q × β) × Fin lc.numLeft))
    (Light : Finset (Fin lc.numLeft))
    (hLight : ∀ u ∈ Light, (C.filter fun t ↦ t.2 = u).card ≤ T) :
    let Blk := Fin lc.numRight × (Fin q → Fin dR)
    let act (blk : Blk) (j : Fin q) : Finset β :=
      Finset.univ.filter fun a ↦
        ∃ u : Fin lc.numLeft, ((j, a), u) ∈ C ∧ (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1
    let proj (blk : Blk) (j : Fin q) : Finset γ :=
      (act blk j).image (incEdgeAt lc blk.1.1 (blk.2 j).1).constraint
    let BadLight : Finset Blk := Finset.univ.filter fun blk ↦
      ∃ j1 j2 : Fin q, j1 ≠ j2 ∧
        (∀ u : Fin lc.numLeft, (incEdgeAt lc blk.1.1 (blk.2 j1).1).src = u.1 → u ∈ Light) ∧
        (∀ u : Fin lc.numLeft, (incEdgeAt lc blk.1.1 (blk.2 j2).1).src = u.1 → u ∈ Light) ∧
        ¬ Disjoint (proj blk j1) (proj blk j2)
    (BadLight.card : ℝ) / ((Finset.univ : Finset Blk).card : ℝ) ≤
      (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀ := by
  let _ : Fintype γ := Fintype.ofFinite γ
  intro Blk act proj BadLight
  have hq0 : 0 < q := by omega
  have hNblk_card : (Finset.univ : Finset Blk).card = lc.numRight * dR ^ q := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
  let labSet (u : Fin lc.numLeft) : Finset β :=
    Finset.univ.filter fun a ↦ ∃ j : Fin q, ((j, a), u) ∈ C
  have hlab_le : ∀ u ∈ Light, (labSet u).card ≤ T := by
    intro u hu
    have hcard_le : (labSet u).card ≤ (C.filter fun t ↦ t.2 = u).card := by
      refine Finset.card_le_card_of_injOn (fun a ↦
          if h : ∃ j : Fin q, ((j, a), u) ∈ C then ((h.choose, a), u)
          else ((⟨0, hq0⟩, a), u)) ?_ ?_
      · intro a ha
        have hex := (Finset.mem_filter.1 ha).2
        simp only [hex, ↓reduceDIte]
        exact Finset.mem_filter.2 ⟨hex.choose_spec, rfl⟩
      · intro a1 ha1 a2 ha2 heq
        have hex1 := (Finset.mem_filter.1 ha1).2
        have hex2 := (Finset.mem_filter.1 ha2).2
        simp only [hex1, hex2, ↓reduceDIte] at heq
        exact congrArg (fun x ↦ x.1.2) heq
    exact hcard_le.trans (hLight u hu)
  let M (w : Fin lc.numRight) (b : γ) : ℕ :=
    ((Finset.univ : Finset (Fin dR)).filter fun s ↦
      ∃ u ∈ Light, (incEdgeAt lc w.1 s.1).src = u.1 ∧
        ∃ a ∈ labSet u, (incEdgeAt lc w.1 s.1).constraint a = b).card
  let Mmax (w : Fin lc.numRight) : ℕ := Finset.univ.sup (M w)
  have hM_sum : ∀ w : Fin lc.numRight, ∑ b : γ, M w b ≤ T * dR := by
    intro w
    calc ∑ b : γ, M w b
        = ∑ s : Fin dR, ((Finset.univ : Finset γ).filter fun b ↦
            ∃ u ∈ Light, (incEdgeAt lc w.1 s.1).src = u.1 ∧
              ∃ a ∈ labSet u, (incEdgeAt lc w.1 s.1).constraint a = b).card := by
          simp_rw [M, Finset.card_filter]; rw [Finset.sum_comm]
      _ ≤ ∑ _s : Fin dR, T := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          by_cases hex : ∃ u ∈ Light, (incEdgeAt lc w.1 s.1).src = u.1
          · obtain ⟨u, huL, hsrc⟩ := hex
            have hsub : ((Finset.univ : Finset γ).filter fun b ↦
                ∃ u' ∈ Light, (incEdgeAt lc w.1 s.1).src = u'.1 ∧
                  ∃ a ∈ labSet u', (incEdgeAt lc w.1 s.1).constraint a = b) ⊆
                (labSet u).image (incEdgeAt lc w.1 s.1).constraint := by
              intro b hb
              obtain ⟨u', -, hsrc', a, ha, heq⟩ := (Finset.mem_filter.1 hb).2
              have hu_eq : u' = u := Fin.ext (hsrc'.symm.trans hsrc)
              subst hu_eq
              exact Finset.mem_image.2 ⟨a, ha, heq⟩
            exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hlab_le u huL)
          · have hemp : ((Finset.univ : Finset γ).filter fun b ↦
                ∃ u ∈ Light, (incEdgeAt lc w.1 s.1).src = u.1 ∧
                  ∃ a ∈ labSet u, (incEdgeAt lc w.1 s.1).constraint a = b) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro b _ ⟨u, huL, hsrc, _⟩; exact hex ⟨u, huL, hsrc⟩
            rw [hemp]; simp
      _ = T * dR := by simp [Nat.mul_comm]
  have hMmax_sum : ((∑ w : Fin lc.numRight, Mmax w : ℕ) : ℝ) ≤
      (T : ℝ) * δ₀ * ((dR : ℝ) * (lc.numRight : ℝ)) :=
    sum_Mmax_le_labelCover hdR hreg hunsat Light labSet hlab_le
  let pairBad (j1 j2 : Fin q) : Finset Blk :=
    Finset.univ.filter fun blk ↦
      ∃ b : γ,
        (∃ u ∈ Light, (incEdgeAt lc blk.1.1 (blk.2 j1).1).src = u.1 ∧
          ∃ a ∈ labSet u, (incEdgeAt lc blk.1.1 (blk.2 j1).1).constraint a = b) ∧
        (∃ u ∈ Light, (incEdgeAt lc blk.1.1 (blk.2 j2).1).src = u.1 ∧
          ∃ a ∈ labSet u, (incEdgeAt lc blk.1.1 (blk.2 j2).1).constraint a = b)
  have hsubL : BadLight ⊆
      ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 ≠ p.2).biUnion
        fun p ↦ pairBad p.1 p.2 := by
    intro blk hblk
    obtain ⟨j1, j2, hne, hL1, hL2, hnd⟩ := (Finset.mem_filter.1 hblk).2
    obtain ⟨b, hb1, hb2⟩ := Finset.not_disjoint_iff.1 hnd
    obtain ⟨a1, ha1, heq1⟩ := Finset.mem_image.1 hb1
    obtain ⟨a2, ha2, heq2⟩ := Finset.mem_image.1 hb2
    obtain ⟨u1, hu1C, hsrc1⟩ := (Finset.mem_filter.1 ha1).2
    obtain ⟨u2, hu2C, hsrc2⟩ := (Finset.mem_filter.1 ha2).2
    refine Finset.mem_biUnion.2 ⟨(j1, j2), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, b,
        ⟨u1, hL1 u1 hsrc1, hsrc1, a1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j1, hu1C⟩, heq1⟩,
        ⟨u2, hL2 u2 hsrc2, hsrc2, a2, Finset.mem_filter.2 ⟨Finset.mem_univ _, j2, hu2C⟩, heq2⟩⟩⟩
  have hper_pair : ∀ (j1 j2 : Fin q), j1 ≠ j2 →
      (pairBad j1 j2).card * dR ^ 2 ≤ dR ^ q * ∑ w : Fin lc.numRight, ∑ b : γ, M w b * M w b := by
    intro j1 j2 hne
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin q → Fin dR))
      (fun nbrs ↦ (nbrs j1, nbrs j2)), Finset.sum_mul]
    let goodPair (s1 s2 : Fin dR) : Prop :=
      ∃ b : γ,
        (∃ u ∈ Light, (incEdgeAt lc w.1 s1.1).src = u.1 ∧
          ∃ a ∈ labSet u, (incEdgeAt lc w.1 s1.1).constraint a = b) ∧
        (∃ u ∈ Light, (incEdgeAt lc w.1 s2.1).src = u.1 ∧
          ∃ a ∈ labSet u, (incEdgeAt lc w.1 s2.1).constraint a = b)
    have hfib : ∀ p : Fin dR × Fin dR,
        (∑ nbrs ∈ (Finset.univ : Finset (Fin q → Fin dR)).filter
            (fun nbrs ↦ (nbrs j1, nbrs j2) = p),
          if (w, nbrs) ∈ pairBad j1 j2 then 1 else 0) * dR ^ 2 =
        if goodPair p.1 p.2 then dR ^ q else 0 := by
      intro ⟨s1, s2⟩
      have hfilt_eq :
          (Finset.univ : Finset (Fin q → Fin dR)).filter
            (fun nbrs ↦ (nbrs j1, nbrs j2) = (s1, s2)) =
          (Finset.univ : Finset (Fin q → Fin dR)).filter
            (fun nbrs ↦ nbrs j1 = s1 ∧ nbrs j2 = s2) := by
        ext nbrs; simp [Prod.ext_iff]
      rw [hfilt_eq]
      have hconst : ∀ nbrs ∈ (Finset.univ : Finset (Fin q → Fin dR)).filter
          (fun nbrs ↦ nbrs j1 = s1 ∧ nbrs j2 = s2),
          (if (w, nbrs) ∈ pairBad j1 j2 then 1 else 0) = if goodPair s1 s2 then 1 else 0 := by
        intro nbrs hnbr
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hnbr).2
        simp only [pairBad, goodPair, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      by_cases hg : goodPair s1 s2
      · simp only [hg, ↓reduceIte, mul_one]; exact card_nbrs_fix_two hne s1 s2
      · simp [hg]
    have hrewrite :
        (∑ x : Fin dR × Fin dR,
          (∑ nbrs ∈ (Finset.univ : Finset (Fin q → Fin dR)).filter
              (fun nbrs ↦ (nbrs j1, nbrs j2) = x),
            if ∃ b : γ,
              (∃ u ∈ Light, (incEdgeAt lc w.1 (nbrs j1).1).src = u.1 ∧
                ∃ a ∈ labSet u, (incEdgeAt lc w.1 (nbrs j1).1).constraint a = b) ∧
              (∃ u ∈ Light, (incEdgeAt lc w.1 (nbrs j2).1).src = u.1 ∧
                ∃ a ∈ labSet u, (incEdgeAt lc w.1 (nbrs j2).1).constraint a = b)
            then 1 else 0) * dR ^ 2) =
        ∑ x : Fin dR × Fin dR, if goodPair x.1 x.2 then dR ^ q else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simpa only [pairBad, Finset.mem_filter, Finset.mem_univ, true_and] using hfib p
    rw [hrewrite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
    refine Nat.mul_le_mul_left (dR ^ q) ?_
    have hsub_b : ((Finset.univ : Finset (Fin dR × Fin dR)).filter fun p ↦ goodPair p.1 p.2) ⊆
        Finset.univ.biUnion fun b : γ ↦
          ((Finset.univ : Finset (Fin dR)).filter fun s ↦
            ∃ u ∈ Light, (incEdgeAt lc w.1 s.1).src = u.1 ∧
              ∃ a ∈ labSet u, (incEdgeAt lc w.1 s.1).constraint a = b) ×ˢ
          ((Finset.univ : Finset (Fin dR)).filter fun s ↦
            ∃ u ∈ Light, (incEdgeAt lc w.1 s.1).src = u.1 ∧
              ∃ a ∈ labSet u, (incEdgeAt lc w.1 s.1).constraint a = b) := by
      intro ⟨s1, s2⟩ hp
      obtain ⟨b, hb1, hb2⟩ := (Finset.mem_filter.1 hp).2
      exact Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hb1⟩,
         Finset.mem_filter.2 ⟨Finset.mem_univ _, hb2⟩⟩⟩
    calc ((Finset.univ : Finset (Fin dR × Fin dR)).filter fun p ↦ goodPair p.1 p.2).card
        ≤ _ := Finset.card_le_card hsub_b
      _ ≤ ∑ b : γ, _ := Finset.card_biUnion_le
      _ = ∑ b : γ, M w b * M w b := Finset.sum_congr rfl fun _ _ ↦ Finset.card_product ..
  have hsq_le : ∀ w : Fin lc.numRight, ∑ b : γ, M w b * M w b ≤ Mmax w * (T * dR) := by
    intro w
    calc ∑ b : γ, M w b * M w b
        ≤ ∑ b : γ, Mmax w * M w b :=
          Finset.sum_le_sum fun b _ ↦ Nat.mul_le_mul_right _
            (Finset.le_sup (f := M w) (Finset.mem_univ b))
      _ = Mmax w * ∑ b : γ, M w b := (Finset.mul_sum ..).symm
      _ ≤ Mmax w * (T * dR) := Nat.mul_le_mul_left _ (hM_sum w)
  have htot_le :
      BadLight.card * dR ^ 2 ≤ q ^ 2 * dR ^ q * (T * dR * ∑ w : Fin lc.numRight, Mmax w) := by
    have hcard_pairs : ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 ≠ p.2).card ≤
        q ^ 2 := by
      calc ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 ≠ p.2).card
          ≤ (Finset.univ : Finset (Fin q × Fin q)).card := Finset.card_filter_le _ _
        _ = q ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    calc BadLight.card * dR ^ 2
        ≤ (((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦ p.1 ≠ p.2).biUnion
            fun p ↦ pairBad p.1 p.2).card * dR ^ 2 :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsubL)
      _ ≤ (∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.1 ≠ p.2),
            (pairBad p.1 p.2).card) * dR ^ 2 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.1 ≠ p.2),
            (pairBad p.1 p.2).card * dR ^ 2 := Finset.sum_mul ..
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p ↦ p.1 ≠ p.2),
            (dR ^ q * ∑ w : Fin lc.numRight, ∑ b : γ, M w b * M w b) :=
          Finset.sum_le_sum fun p hp ↦ hper_pair p.1 p.2 (Finset.mem_filter.1 hp).2
      _ ≤ q ^ 2 * (dR ^ q * ∑ w : Fin lc.numRight, ∑ b : γ, M w b * M w b) := by
          rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard_pairs
      _ ≤ q ^ 2 * (dR ^ q * ∑ w : Fin lc.numRight, Mmax w * (T * dR)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun w _ ↦ hsq_le w))
      _ = q ^ 2 * dR ^ q * (T * dR * ∑ w : Fin lc.numRight, Mmax w) := by
          rw [← Finset.sum_mul]; ring
  have htotR : (BadLight.card : ℝ) * (dR : ℝ) ^ 2 ≤
      (q : ℝ) ^ 2 * (dR : ℝ) ^ q *
        ((T : ℝ) * (dR : ℝ) * ((∑ w : Fin lc.numRight, Mmax w : ℕ) : ℝ)) := by
    exact_mod_cast htot_le
  have hdR_pos : (0 : ℝ) < (dR : ℝ) := by exact_mod_cast hdR
  have hR_pos : (0 : ℝ) < (lc.numRight : ℝ) := Nat.cast_pos.2 hreg.2.1
  rw [hNblk_card]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have hstep : (BadLight.card : ℝ) * (dR : ℝ) ^ 2 ≤
      (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀ * ((lc.numRight : ℝ) * (dR : ℝ) ^ q) * (dR : ℝ) ^ 2 := by
    calc (BadLight.card : ℝ) * (dR : ℝ) ^ 2
        ≤ (q : ℝ) ^ 2 * (dR : ℝ) ^ q *
            ((T : ℝ) * (dR : ℝ) * ((T : ℝ) * δ₀ * ((dR : ℝ) * (lc.numRight : ℝ)))) :=
          htotR.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMmax_sum (by positivity)) (by positivity))
      _ = (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀ * ((lc.numRight : ℝ) * (dR : ℝ) ^ q) * (dR : ℝ) ^ 2 := by
          ring
  have hdR2_pos : (0 : ℝ) < (dR : ℝ) ^ 2 := by positivity
  nlinarith

/-! ### Main Soundness Theorem and Unconditional NP-Hardness of Max `k`-Cover -/

/-- Soundness bound for `feigeMaxKCover` in terms of Label Cover value `1 - unsatVal ≤ δ₀` and
heavy-vertex threshold `T ≥ 1`. -/
theorem soundnessBound_feigeMaxKCover {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    [Nonempty β] [Nonempty γ] {q dR dL c T : ℕ} {δ₀ : ℝ}
    (hq : 2 ≤ q) (hdR : 1 ≤ dR) (hT : 1 ≤ T)
    {lc : BiRegularLC β γ} (hreg : lc.IsBiRegular dL dR)
    (hunsat : 1 - (lc.toPCPGraph.toGraph projectionEval).unsatVal ≤ δ₀) :
    (feigeMaxKCover q dR lc).SoundnessBound c
      ((c : ℝ) / (q : ℝ) + (c : ℝ) * (q : ℝ) ^ 2 / (T : ℝ) +
        (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀) := by
  classical
  intro S hScard
  have hq0 : 0 < q := by omega
  have hdR0 : 0 < dR := by omega
  have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdR_R : (0 : ℝ) < (dR : ℝ) := by exact_mod_cast hdR0
  have hL_R : (0 : ℝ) < (lc.numLeft : ℝ) := Nat.cast_pos.2 hreg.1
  have hR_R : (0 : ℝ) < (lc.numRight : ℝ) := Nat.cast_pos.2 hreg.2.1
  have hdc := double_count_biRegular hreg
  let inst := feigeMaxKCover (β := β) (γ := γ) q dR lc
  have hnumG : inst.numGroups = q * lc.numLeft := numGroups_feigeMaxKCover q dR lc
  have hunivS : inst.univSize = lc.numRight * blkSize γ q dR := univSize_feigeMaxKCover q dR lc
  have hScard' : S.card ≤ c * (q * lc.numLeft) := hnumG ▸ hScard
  let C : Finset ((Fin q × β) × Fin lc.numLeft) := S.image (setEquiv q dR lc hreg.1)
  have hCcard : C.card = S.card :=
    Finset.card_image_of_injective S (setEquiv q dR lc hreg.1).injective
  let Blk := Fin lc.numRight × (Fin q → Fin dR)
  have hNblk_card : (Finset.univ : Finset Blk).card = lc.numRight * dR ^ q := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
  have hNblk_pos : (0 : ℝ) < ((Finset.univ : Finset Blk).card : ℝ) := by
    rw [hNblk_card]; exact_mod_cast Nat.mul_pos hreg.2.1 (Nat.pow_pos hdR0)
  let act (blk : Blk) (j : Fin q) : Finset β :=
    Finset.univ.filter fun a ↦
      ∃ u : Fin lc.numLeft, ((j, a), u) ∈ C ∧ (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1
  let proj (blk : Blk) (j : Fin q) : Finset γ :=
    (act blk j).image (incEdgeAt lc blk.1.1 (blk.2 j).1).constraint
  let cov (blk : Blk) : Finset (γ → Fin q) :=
    Finset.univ.filter fun f ↦ ∃ j : Fin q, ∃ b ∈ proj blk j, f b = j
  let X (blk : Blk) : ℕ := ∑ j : Fin q, (act blk j).card
  let HasCollision (blk : Blk) : Prop :=
    ∃ j1 j2 : Fin q, j1 ≠ j2 ∧ ¬ Disjoint (proj blk j1) (proj blk j2)
  -- Express `inst.coverCard S` as `∑ blk, (cov blk).card`.
  have hcov_sum : inst.coverCard S = ∑ blk : Blk, (cov blk).card := by
    rw [MaxKCoverInstance.coverCard_eq_card_biUnion]
    have hbij : (S.biUnion inst.setFinset).card =
        ((Finset.univ : Finset (Blk × (γ → Fin q))).filter fun p ↦ p.2 ∈ cov p.1).card := by
      refine Finset.card_bij
        (fun x _ ↦
          let y := univEquiv q dR hq0 hdR0 lc x
          ((y.1, y.2.1), y.2.2)) ?_ ?_ ?_
      · intro x hx
        obtain ⟨i, hiS, hxi⟩ := Finset.mem_biUnion.1 hx
        rw [mem_setFinset_feigeMaxKCover_iff hq0 hdR0 hreg.1] at hxi
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        set p := setEquiv q dR lc hreg.1 i
        refine ⟨p.1.1, (incEdgeAt lc (univEquiv q dR hq0 hdR0 lc x).1.1
            ((univEquiv q dR hq0 hdR0 lc x).2.1 p.1.1).1).constraint p.1.2, ?_, hxi.2⟩
        refine Finset.mem_image.2 ⟨p.1.2, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨p.2, Finset.mem_image_of_mem _ hiS, hxi.1⟩⟩, rfl⟩
      · intro x1 _ x2 _ heq
        apply (univEquiv q dR hq0 hdR0 lc).injective
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        exact Prod.ext (congrArg (fun p : Blk ↦ p.1) h1)
          (Prod.ext (congrArg (fun p : Blk ↦ p.2) h1) h2)
      · intro ⟨⟨w, nbrs⟩, f⟩ hf
        have hcov_f := (Finset.mem_filter.1 (Finset.mem_filter.1 hf).2).2
        obtain ⟨j, b, hb, hfb⟩ := hcov_f
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨u, huC, hsrc⟩ := (Finset.mem_filter.1 ha).2
        obtain ⟨i, hiS, hieq⟩ := Finset.mem_image.1 huC
        refine ⟨(univEquiv q dR hq0 hdR0 lc).symm (w, (nbrs, f)),
          Finset.mem_biUnion.2 ⟨i, hiS, ?_⟩, ?_⟩
        · rw [mem_setFinset_feigeMaxKCover_iff hq0 hdR0 hreg.1, Equiv.apply_symm_apply, hieq]
          exact ⟨hsrc, hfb⟩
        · simp
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun blk _ ↦ by simp
  -- Average of `X blk` over all blocks equals `q * (S.card / k)`.
  have hX_sum : ∑ blk : Blk, X blk = dL * dR ^ (q - 1) * S.card := by
    rw [← hCcard]; exact sum_active_blocks_eq (by omega) hdR hreg C
  have hX_avg : (∑ blk : Blk, (X blk : ℝ)) / ((Finset.univ : Finset Blk).card : ℝ) =
      (q : ℝ) * ((S.card : ℝ) / ((q * lc.numLeft : ℕ) : ℝ)) := by
    have hsumR : ∑ blk : Blk, (X blk : ℝ) = (dL : ℝ) * (dR : ℝ) ^ (q - 1) * (S.card : ℝ) := by
      exact_mod_cast hX_sum
    have hdcR : (dL : ℝ) * (lc.numLeft : ℝ) = (dR : ℝ) * (lc.numRight : ℝ) := by
      exact_mod_cast hdc.1
    have hpow : (dR : ℝ) ^ q = (dR : ℝ) ^ (q - 1) * (dR : ℝ) := by
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hsumR, hNblk_card]; push_cast; rw [hpow]
    have hq_ne : (q : ℝ) ≠ 0 := by linarith
    have hdRp_ne : (dR : ℝ) ^ (q - 1) ≠ 0 := by positivity
    field_simp [hR_R.ne', hdR_R.ne', hdRp_ne, hq_ne, hL_R.ne']
    nlinarith
  -- Jensen's inequality on `t ↦ (1 - 1/q)^t = exp(log(1 - 1/q) * t)`.
  have hbase_pos : 0 < 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hjensen :
      (1 - 1 / (q : ℝ)) ^ ((q : ℝ) * ((S.card : ℝ) / ((q * lc.numLeft : ℕ) : ℝ))) ≤
      (∑ blk : Blk, (1 - 1 / (q : ℝ)) ^ (X blk)) / ((Finset.univ : Finset Blk).card : ℝ) := by
    let α : ℝ := Real.log (1 - 1 / (q : ℝ))
    have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (α * t)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have harg : α * (a * x + b * y) = a * (α * x) + b * (α * y) := by ring
      simpa only [smul_eq_mul, harg] using convexOn_exp.2 (Set.mem_univ (α * x))
        (Set.mem_univ (α * y)) ha hb hab
    have hsum_w : ∑ _blk : Blk, (1 : ℝ) / ((Finset.univ : Finset Blk).card : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hNblk_pos.ne']
    have hmap := hconv.map_sum_le (t := (Finset.univ : Finset Blk))
      (w := fun _ ↦ (1 : ℝ) / ((Finset.univ : Finset Blk).card : ℝ))
      (p := fun blk ↦ (X blk : ℝ))
      (fun _ _ ↦ by positivity) hsum_w (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, one_div_mul_eq_div, ← Finset.sum_div] at hmap
    rw [hX_avg] at hmap
    have hlhs : Real.exp (α * ((q : ℝ) * ((S.card : ℝ) / ((q * lc.numLeft : ℕ) : ℝ)))) =
        (1 - 1 / (q : ℝ)) ^ ((q : ℝ) * ((S.card : ℝ) / ((q * lc.numLeft : ℕ) : ℝ))) := by
      rw [Real.rpow_def_of_pos hbase_pos, mul_comm]
    have hrhs : ∀ blk : Blk, Real.exp (α * (X blk : ℝ)) = (1 - 1 / (q : ℝ)) ^ (X blk) := by
      intro blk; rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
    rw [hlhs] at hmap
    simp_rw [hrhs] at hmap
    exact hmap
  -- Heavy / light decomposition of colliding blocks.
  let degC (u : Fin lc.numLeft) : ℕ := (C.filter fun t ↦ t.2 = u).card
  let Heavy : Finset (Fin lc.numLeft) := Finset.univ.filter fun u ↦ T < degC u
  let Light : Finset (Fin lc.numLeft) := Finset.univ.filter fun u ↦ degC u ≤ T
  let BadHeavy : Finset Blk := Finset.univ.filter fun blk ↦
    ∃ j : Fin q, ∃ u ∈ Heavy, (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1
  let BadLight : Finset Blk := Finset.univ.filter fun blk ↦
    ∃ j1 j2 : Fin q, j1 ≠ j2 ∧
      (∀ u : Fin lc.numLeft, (incEdgeAt lc blk.1.1 (blk.2 j1).1).src = u.1 → u ∈ Light) ∧
      (∀ u : Fin lc.numLeft, (incEdgeAt lc blk.1.1 (blk.2 j2).1).src = u.1 → u ∈ Light) ∧
      ¬ Disjoint (proj blk j1) (proj blk j2)
  have hcoll_sub : (Finset.univ.filter fun blk : Blk ↦ HasCollision blk) ⊆ BadHeavy ∪ BadLight := by
    intro blk hblk
    obtain ⟨j1, j2, hne, hnd⟩ := (Finset.mem_filter.1 hblk).2
    by_cases hH : blk ∈ BadHeavy
    · exact Finset.mem_union_left _ hH
    · refine Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, j1, j2, hne, ?_, ?_, hnd⟩)
      · intro u hu; by_contra hnotL
        have huH : u ∈ Heavy := by
          simp only [Light, Heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hnotL ⊢; omega
        exact hH (Finset.mem_filter.2 ⟨Finset.mem_univ _, j1, u, huH, hu⟩)
      · intro u hu; by_contra hnotL
        have huH : u ∈ Heavy := by
          simp only [Light, Heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hnotL ⊢; omega
        exact hH (Finset.mem_filter.2 ⟨Finset.mem_univ _, j2, u, huH, hu⟩)
  have hBadHeavy_frac :
      (BadHeavy.card : ℝ) / ((Finset.univ : Finset Blk).card : ℝ) ≤
        (c : ℝ) * (q : ℝ) ^ 2 / (T : ℝ) := by
    have hHeavy_card : T * Heavy.card ≤ c * (q * lc.numLeft) := by
      calc T * Heavy.card
          = ∑ _u ∈ Heavy, T := by simp [Nat.mul_comm]
        _ ≤ ∑ u ∈ Heavy, degC u := Finset.sum_le_sum fun u hu ↦ by
            have := (Finset.mem_filter.1 hu).2; omega
        _ ≤ ∑ u : Fin lc.numLeft, degC u :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = C.card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext t; simp
            · intro u1 _ u2 _ hne; change Disjoint _ _; rw [Finset.disjoint_filter]
              intro _ _ h1 h2; exact hne (h1.symm.trans h2)
        _ ≤ c * (q * lc.numLeft) := hCcard.symm ▸ hScard'
    have hsubH : BadHeavy ⊆ Finset.univ.biUnion fun j : Fin q ↦
        Heavy.biUnion fun u ↦ (Finset.univ : Finset Blk).filter fun blk ↦
          (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1 := by
      intro blk hblk
      obtain ⟨j, u, hu, hsrc⟩ := (Finset.mem_filter.1 hblk).2
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsrc⟩⟩⟩
    have hcard_le : BadHeavy.card * dR ≤ q * Heavy.card * (dL * dR ^ q) := by
      calc BadHeavy.card * dR
          ≤ (Finset.univ.biUnion fun j : Fin q ↦ Heavy.biUnion fun u ↦
              (Finset.univ : Finset Blk).filter fun blk ↦
                (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1).card * dR :=
            Nat.mul_le_mul_right dR (Finset.card_le_card hsubH)
        _ ≤ (∑ j : Fin q, (Heavy.biUnion fun u ↦
              (Finset.univ : Finset Blk).filter fun blk ↦
                (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1).card) * dR :=
            Nat.mul_le_mul_right dR Finset.card_biUnion_le
        _ ≤ (∑ j : Fin q, ∑ u ∈ Heavy,
              ((Finset.univ : Finset Blk).filter fun blk ↦
                (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1).card) * dR :=
            Nat.mul_le_mul_right dR (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
        _ = ∑ j : Fin q, ∑ u ∈ Heavy,
              (((Finset.univ : Finset Blk).filter fun blk ↦
                (incEdgeAt lc blk.1.1 (blk.2 j).1).src = u.1).card * dR) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
        _ = ∑ _j : Fin q, ∑ _u ∈ Heavy, (dL * dR ^ q) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
              card_blk_src_eq_mul_dR hreg j u
        _ = q * Heavy.card * (dL * dR ^ q) := by simp [Nat.mul_assoc]
    have hcardR : (BadHeavy.card : ℝ) * (dR : ℝ) ≤
        (q : ℝ) * (Heavy.card : ℝ) * ((dL : ℝ) * (dR : ℝ) ^ q) := by exact_mod_cast hcard_le
    have hHeavyR : (T : ℝ) * (Heavy.card : ℝ) ≤ (c : ℝ) * ((q : ℝ) * (lc.numLeft : ℝ)) := by
      exact_mod_cast hHeavy_card
    have hdcR : (dL : ℝ) * (lc.numLeft : ℝ) = (dR : ℝ) * (lc.numRight : ℝ) := by
      exact_mod_cast hdc.1
    rw [hNblk_card]; push_cast
    rw [div_le_div_iff₀ (by positivity) hT0]
    have hmul_L : (BadHeavy.card : ℝ) * (T : ℝ) * (dR : ℝ) * (lc.numLeft : ℝ) ≤
        (c : ℝ) * (q : ℝ) ^ 2 * ((lc.numRight : ℝ) * (dR : ℝ) ^ q) * (dR : ℝ) *
          (lc.numLeft : ℝ) := by
      calc (BadHeavy.card : ℝ) * (T : ℝ) * (dR : ℝ) * (lc.numLeft : ℝ)
          = ((BadHeavy.card : ℝ) * (dR : ℝ)) * ((T : ℝ) * (lc.numLeft : ℝ)) := by ring
        _ ≤ ((q : ℝ) * (Heavy.card : ℝ) * ((dL : ℝ) * (dR : ℝ) ^ q)) *
              ((T : ℝ) * (lc.numLeft : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = ((T : ℝ) * (Heavy.card : ℝ)) * (q : ℝ) * ((dL : ℝ) * (lc.numLeft : ℝ)) *
              (dR : ℝ) ^ q := by ring
        _ ≤ ((c : ℝ) * ((q : ℝ) * (lc.numLeft : ℝ))) * (q : ℝ) * ((dR : ℝ) * (lc.numRight : ℝ)) *
              (dR : ℝ) ^ q := by
            rw [hdcR]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hHeavyR (by positivity)) (by positivity))
              (by positivity)
        _ = (c : ℝ) * (q : ℝ) ^ 2 * ((lc.numRight : ℝ) * (dR : ℝ) ^ q) * (dR : ℝ) *
              (lc.numLeft : ℝ) := by ring
    have hdRL_pos : (0 : ℝ) < (dR : ℝ) * (lc.numLeft : ℝ) := by positivity
    nlinarith
  have hBadLight_frac :
      (BadLight.card : ℝ) / ((Finset.univ : Finset Blk).card : ℝ) ≤
        (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀ :=
    badLight_frac_le hq hdR hreg hunsat C Light fun u hu ↦ (Finset.mem_filter.1 hu).2
  -- Combine per-block bounds, Jensen, colliding fraction, and `(1-1/q)^(qt)` gap.
  have hcov_per_blk : ∀ blk : Blk,
      ((cov blk).card : ℝ) / ((q : ℝ) ^ Fintype.card γ) ≤
        (1 - (1 - 1 / (q : ℝ)) ^ (X blk)) + if HasCollision blk then 1 else 0 := by
    intro blk
    by_cases hc : HasCollision blk
    · simp only [hc, ↓reduceIte]
      have hle1 : ((cov blk).card : ℝ) / ((q : ℝ) ^ Fintype.card γ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (cov blk).card ≤ (Finset.univ : Finset (γ → Fin q)).card := Finset.card_le_univ _
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
        exact_mod_cast this
      have hpow_le1 : (1 - 1 / (q : ℝ)) ^ (X blk) ≤ 1 :=
        pow_le_one₀ hbase_pos.le (by linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity])
      linarith
    · simp only [hc, ↓reduceIte, add_zero]
      have hU_le : (Finset.univ.biUnion (proj blk)).card ≤ X blk :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      have hdisj : ∀ j1 j2 : Fin q, j1 ≠ j2 → Disjoint (proj blk j1) (proj blk j2) := by
        intro j1 j2 hne; by_contra hnd; exact hc ⟨j1, j2, hne, hnd⟩
      exact collisionFree_hypercube_bound hq (proj blk) hU_le hdisj
  have hcoll_frac :
      (((Finset.univ.filter fun blk : Blk ↦ HasCollision blk).card : ℝ)) /
        ((Finset.univ : Finset Blk).card : ℝ) ≤
      (c : ℝ) * (q : ℝ) ^ 2 / (T : ℝ) + (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀ := by
    have hle : ((Finset.univ.filter fun blk : Blk ↦ HasCollision blk).card : ℝ) ≤
        (BadHeavy.card : ℝ) + (BadLight.card : ℝ) := by
      have hN : (Finset.univ.filter fun blk : Blk ↦ HasCollision blk).card ≤
          BadHeavy.card + BadLight.card :=
        (Finset.card_le_card hcoll_sub).trans (Finset.card_union_le BadHeavy BadLight)
      exact_mod_cast hN
    calc ((Finset.univ.filter fun blk : Blk ↦ HasCollision blk).card : ℝ) /
            ((Finset.univ : Finset Blk).card : ℝ)
        ≤ ((BadHeavy.card : ℝ) + (BadLight.card : ℝ)) / ((Finset.univ : Finset Blk).card : ℝ) :=
          div_le_div_of_nonneg_right hle hNblk_pos.le
      _ = (BadHeavy.card : ℝ) / ((Finset.univ : Finset Blk).card : ℝ) +
          (BadLight.card : ℝ) / ((Finset.univ : Finset Blk).card : ℝ) := add_div ..
      _ ≤ (c : ℝ) * (q : ℝ) ^ 2 / (T : ℝ) + (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀ :=
          add_le_add hBadHeavy_frac hBadLight_frac
  have havg_cov :
      (inst.coverCard S : ℝ) / (inst.univSize : ℝ) ≤
        1 - (1 - 1 / (q : ℝ)) ^ ((q : ℝ) * ((S.card : ℝ) / ((q * lc.numLeft : ℕ) : ℝ))) +
        ((c : ℝ) * (q : ℝ) ^ 2 / (T : ℝ) + (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀) := by
    have huniv_eq : (inst.univSize : ℝ) =
        ((Finset.univ : Finset Blk).card : ℝ) * ((q : ℝ) ^ Fintype.card γ) := by
      rw [hunivS, blkSize_eq, hNblk_card]; push_cast; ring
    rw [hcov_sum, huniv_eq]
    have hsplit_div :
        ((∑ blk : Blk, (cov blk).card : ℕ) : ℝ) /
          (((Finset.univ : Finset Blk).card : ℝ) * ((q : ℝ) ^ Fintype.card γ)) =
        (∑ blk : Blk, ((cov blk).card : ℝ) / ((q : ℝ) ^ Fintype.card γ)) /
          ((Finset.univ : Finset Blk).card : ℝ) := by
      rw [Nat.cast_sum, ← Finset.sum_div, div_div, mul_comm]
    rw [hsplit_div]
    have hsum_step :
        (∑ blk : Blk, ((cov blk).card : ℝ) / ((q : ℝ) ^ Fintype.card γ)) /
          ((Finset.univ : Finset Blk).card : ℝ) ≤
        (1 - (∑ blk : Blk, (1 - 1 / (q : ℝ)) ^ (X blk)) / ((Finset.univ : Finset Blk).card : ℝ)) +
        (((Finset.univ.filter fun blk : Blk ↦ HasCollision blk).card : ℝ)) /
          ((Finset.univ : Finset Blk).card : ℝ) := by
      have h1 := Finset.sum_le_sum fun blk (_ : blk ∈ Finset.univ) ↦ hcov_per_blk blk
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_boole] at h1
      have h2 := div_le_div_of_nonneg_right h1 hNblk_pos.le
      rw [add_div, sub_div, div_self hNblk_pos.ne'] at h2
      exact h2
    linarith
  have hpow_gap := pow_gap_le_div_q (q := q) (k := q * lc.numLeft) (ℓ := S.card) (c := c)
    hq (Nat.mul_pos hq0 hreg.1) hScard'
  have huniv_pos : (0 : ℝ) < (inst.univSize : ℝ) := by
    rw [hunivS]
    exact_mod_cast Nat.mul_pos hreg.2.1 (blkSize_pos γ hq0 hdR0)
  rw [← div_le_iff₀ huniv_pos]
  change (inst.coverCard S : ℝ) / (inst.univSize : ℝ) ≤
    1 - (1 - 1 / (inst.numGroups : ℝ)) ^ S.card +
      ((c : ℝ) / (q : ℝ) + (c : ℝ) * (q : ℝ) ^ 2 / (T : ℝ) + (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀)
  rw [hnumG]
  linarith

/-- **Hardness of Max `k`-Cover (`main.tex`, Section 4.1, lines 592–602; Feige 1998,
Kapralov–Post–Vondrák 2013)**: For every constant integer `c ≥ 1` and real `ε > 0`, there is a
polynomial-time reduction from `SAT` to uniform group-partitioned Max `k`-Cover with
`k > 1 / ε + 1`, exact set size `|U| / k`, perfect disjoint full-universe cover in the YES case,
and `(1 - (1 - 1/k)^ℓ + ε)`-coverage upper bound for all `ℓ ≤ c · k` sets in the NO case. -/
theorem exists_satToMaxKCover {c : ℕ} (hc : 1 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : CNF ℕ → MaxKCoverInstance,
      ComputableInPolyTime f encCNF encMaxKCoverInstance ∧
      (∀ φ : CNF ℕ, (f φ).IsWellFormed) ∧
      (∀ φ : CNF ℕ, (f φ).IsUniform) ∧
      (∀ φ : CNF ℕ, 1 / ε + 1 < ((f φ).numGroups : ℝ)) ∧
      (∀ φ : CNF ℕ, φ.Satisfiable → (f φ).HasFullDisjointCover) ∧
      (∀ φ : CNF ℕ, ¬ φ.Satisfiable → (f φ).SoundnessBound c ε) := by
  let q : ℕ := max 2 (max (⌈1 / ε + 1⌉₊ + 1) (⌈3 * (c : ℝ) / ε⌉₊ + 1))
  have hq2 : 2 ≤ q := le_max_left ..
  have hq_pos : 0 < q := by omega
  have hq_gt : 1 / ε + 1 < (q : ℝ) := by
    have h1 : ⌈1 / ε + 1⌉₊ + 1 ≤ q := le_trans (le_max_left ..) (le_max_right ..)
    have h2 : 1 / ε + 1 ≤ (⌈1 / ε + 1⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈1 / ε + 1⌉₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 h1
    push_cast at h3; linarith
  have hcq_le : (c : ℝ) / (q : ℝ) ≤ ε / 3 := by
    have h1 : ⌈3 * (c : ℝ) / ε⌉₊ + 1 ≤ q := le_trans (le_max_right ..) (le_max_right ..)
    have h2 : 3 * (c : ℝ) / ε ≤ (⌈3 * (c : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈3 * (c : ℝ) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 h1
    push_cast at h3
    have hq_ge : 3 * (c : ℝ) / ε ≤ (q : ℝ) := by linarith
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    rw [div_le_iff₀ hqR]
    rw [div_le_iff₀ hε] at hq_ge
    linarith
  let T : ℕ := ⌈3 * (c : ℝ) * (q : ℝ) ^ 2 / ε⌉₊ + 1
  have hT1 : 1 ≤ T := by omega
  have hT_le : (c : ℝ) * (q : ℝ) ^ 2 / (T : ℝ) ≤ ε / 3 := by
    have h1 : 3 * (c : ℝ) * (q : ℝ) ^ 2 / ε ≤ (T : ℝ) := by
      have hceil : 3 * (c : ℝ) * (q : ℝ) ^ 2 / ε ≤ (⌈3 * (c : ℝ) * (q : ℝ) ^ 2 / ε⌉₊ : ℝ) :=
        Nat.le_ceil _
      dsimp [T]; push_cast; linarith
    have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    rw [div_le_iff₀ hTR]
    rw [div_le_iff₀ hε] at h1
    linarith
  let δ₀ : ℝ := ε / (3 * (q : ℝ) ^ 2 * (T : ℝ) ^ 2)
  have hδ0_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  obtain ⟨r, _, hreg, hsat, hunsat⟩ := exists_satToBiRegularLC hδ0_pos
  let dR := (2 * dReg) ^ r
  have hdR1 : 1 ≤ dR := Nat.one_le_pow r (2 * dReg) (by have := dReg_pos; omega)
  refine ⟨fun φ ↦ feigeMaxKCover q dR (satToBiRegularLC r φ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (computableInPolyTime_satToBiRegularLC r).trans
      (computableInPolyTime_feigeMaxKCover (encPi encPCPAlpha) q dR)
  · intro φ; exact isWellFormed_feigeMaxKCover hq_pos hdR1 (hreg φ)
  · intro φ; exact isUniform_feigeMaxKCover hq_pos hdR1 (hreg φ)
  · intro φ
    have hL1 : 1 ≤ (satToBiRegularLC r φ).numLeft := (hreg φ).1
    have hge : (q : ℝ) ≤ ((feigeMaxKCover q dR (satToBiRegularLC r φ)).numGroups : ℝ) := by
      rw [numGroups_feigeMaxKCover]
      exact_mod_cast Nat.le_mul_of_pos_right q hL1
    linarith
  · intro φ hφ
    exact hasFullDisjointCover_feigeMaxKCover hq_pos hdR1 (hreg φ) (hsat φ hφ)
  · intro φ hφ S hScard
    have hsb := soundnessBound_feigeMaxKCover (c := c) hq2 hdR1 hT1 (hreg φ) (hunsat φ hφ) S hScard
    have hδ_eq : (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀ = ε / 3 := by
      dsimp [δ₀]
      have hqne : (q : ℝ) ^ 2 ≠ 0 := by positivity
      have hTne : (T : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hqne, hTne]
    have hsum_le : (c : ℝ) / (q : ℝ) + (c : ℝ) * (q : ℝ) ^ 2 / (T : ℝ) +
        (q : ℝ) ^ 2 * (T : ℝ) ^ 2 * δ₀ ≤ ε := by linarith
    have huniv_nn : (0 : ℝ) ≤ ((feigeMaxKCover q dR (satToBiRegularLC r φ)).univSize : ℝ) :=
      Nat.cast_nonneg _
    exact hsb.trans (mul_le_mul_of_nonneg_right (by linarith) huniv_nn)

end Papers.arxiv_2405_18754
