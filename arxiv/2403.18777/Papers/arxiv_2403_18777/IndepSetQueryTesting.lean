module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18777.Defs
public import Papers.arxiv_2403_18777.IndepSetStarTester
import Papers.arxiv_2403_18777.HypergeometricChernoff
import Papers.arxiv_2403_18777.IndepSetStarContainer
import Papers.arxiv_2403_18777.IndepSetStarLemma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness and Query Complexity of Testing `ρ`-Independent Sets (Theorem 4)

This module completes Section 4.5 (`thm:cliques-queries`, `main.tex:234-237 & 1071-1142`) of
Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
Property Testing* (`arXiv:2403.18777`), proving soundness `≤ 1/8` of `indepSetStarTester` via
`graph_container_lemma_indepset_queries` and `powersetCard_inter_chernoff_upper`, and establishing
Theorem 4 unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2403_18777.indepSetStarTester_soundness`: soundness `≤ 1/8` for `ε`-far graphs.
* `Papers.arxiv_2403_18777.indepSet_query_complexity_of_ge_half`: `0` queries when `ε ≥ 1/2`.
* `Papers.arxiv_2403_18777.indepSet_query_complexity` (`thm:cliques-queries`): the query
  complexity `graphQueryComplexity n (HasRhoIndepSet ρ) ε` is
  `O((ρ^5 / ε^(7/2)) ln^5(1/ε))` for all `n : ℕ`, `0 < ρ ≤ 1`, and `0 < ε ≤ 1/2`.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Sections 1.1 & 4.5.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset SimpleGraph Cslib Cslib.DenseGraphTesting

/-! ### 1. Per-Fingerprint Chernoff Bounds (Case 1 & Case 2) -/

section FixedFingerprintBounds

/-- Case-1 fixed-fingerprint Chernoff bound (`t ≥ 4 ρ' L / √ε`, `main.tex:1105-1117`): for a fixed
fingerprint `F` of size `2 t` with `F ⊆ C` and `|C| ≤ (ρ' - δ) n`, at most
`(n - 2 t).choose (r - 2 t) * exp (-(32 t L))` sets `R ∈ univ.powersetCard r` satisfy `F ⊆ R` and
`kR - 2 t ≤ |(R \ F) ∩ (C \ F)|`. -/
private lemma case1_fixed_F_bound {n r t : ℕ} {ρ' ε : ℝ} (hρ'0 : 0 < ρ') (hε0 : 0 < ε)
    (hεlt : ε < ρ' ^ 2 / 2) (hLgt : (1.375 : ℝ) < Real.log (2 * ρ' / ε))
    (hrn : r < n) (ht1 : 1 ≤ t)
    (hbig : 4 * ρ' * Real.log (2 * ρ' / ε) / Real.sqrt ε ≤ (t : ℝ))
    (ht_le : (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * Real.log (2 * ρ' / ε))
    (hr_ge : (4096 : ℝ) * (ρ' ^ 2 / (ε * Real.sqrt ε)) * (Real.log (2 * ρ' / ε)) ^ 2 ≤ (r : ℝ))
    (h2t_lt_r : 2 * t < r) (h2t_le_kR : 2 * t ≤ Nat.floor (ρ' * (r : ℝ)))
    {F C : Finset (Fin n)} (hFk : #F = 2 * t) (hFC : F ⊆ C)
    (hCsz : (#C : ℝ) ≤
      (ρ' - (t : ℝ) * (ε / (8 * ρ' * Real.log (2 * ρ' / ε)))) * (n : ℝ)) :
    let L := Real.log (2 * ρ' / ε)
    let kR := Nat.floor (ρ' * (r : ℝ))
    (#(((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R =>
        F ⊆ R ∧ kR - 2 * t ≤ #((R \ F) ∩ (C \ F))) : ℝ) ≤
      ((n - 2 * t).choose (r - 2 * t) : ℝ) * Real.exp (-(32 * (t : ℝ) * L)) := by
  intro L kR
  have hL_pos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  set r_real := (4096 : ℝ) * (ρ' ^ 2 / (ε * Real.sqrt ε)) * L ^ 2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 0 < r_real := by positivity
    linarith
  set δ : ℝ := (t : ℝ) * (ε / (8 * ρ' * L))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_ρ' : δ ≤ ρ' := by
    dsimp only [δ]
    have h1 := mul_le_mul_of_nonneg_right ht_le (show 0 ≤ ε / (8 * ρ' * L) by positivity)
    have hR : (8 * ρ' ^ 2 / ε) * L * (ε / (8 * ρ' * L)) = ρ' := by
      field_simp [hε0.ne', hρ'0.ne', hL_pos.ne']
    linarith
  set U' : Finset (Fin n) := Finset.univ \ F
  have hU'_card : #U' = n - 2 * t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin, hFk]
  have hCF_sub : C \ F ⊆ U' := Finset.sdiff_subset_sdiff (Finset.subset_univ C) le_rfl
  set ϑ : ℝ := ((kR - 2 * t : ℕ) : ℝ)
  set μ : ℝ := (((r - 2 * t : ℕ) : ℝ) * (#(C \ F) : ℝ)) / (#U' : ℝ)
  have hcard_eq :
      #(((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R =>
          F ⊆ R ∧ kR - 2 * t ≤ #((R \ F) ∩ (C \ F))) =
      #((U'.powersetCard (r - 2 * t)).filter fun R' => ϑ ≤ (#(R' ∩ (C \ F)) : ℝ)) := by
    have h := card_filter_supset_eq (C := C) hFk h2t_lt_r.le (fun m => kR - 2 * t ≤ m)
    refine h.trans ?_
    congr 1; ext R'; simp [ϑ, U']
  rw [hcard_eq]
  have hμ_le : μ ≤ (ρ' - δ) * (r : ℝ) := by
    have hdens : (#(C \ F) : ℝ) / (#U' : ℝ) ≤ (#C : ℝ) / (n : ℝ) := by
      rw [hU'_card, Finset.card_sdiff_of_subset hFC, hFk]
      have hCn : #C ≤ n := by
        calc #C ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      exact sub_div_sub_le_div (hFk ▸ Finset.card_le_card hFC) hCn (by omega)
    have hdens2 : (#C : ℝ) / (n : ℝ) ≤ ρ' - δ := (div_le_iff₀ hn_pos).mpr hCsz
    have hr_sub_le : ((r - 2 * t : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r (2 * t)
    calc μ = ((r - 2 * t : ℕ) : ℝ) * ((#(C \ F) : ℝ) / (#U' : ℝ)) := by dsimp only [μ]; ring
      _ ≤ ((r - 2 * t : ℕ) : ℝ) * (ρ' - δ) :=
          mul_le_mul_of_nonneg_left (hdens.trans hdens2) (Nat.cast_nonneg _)
      _ ≤ (r : ℝ) * (ρ' - δ) := mul_le_mul_of_nonneg_right hr_sub_le (by linarith)
      _ = (ρ' - δ) * (r : ℝ) := by ring
  have hϑ_ge : ρ' * (r : ℝ) - 2 * (t : ℝ) - 1 ≤ ϑ := by
    have hkR_gt : ρ' * (r : ℝ) - 1 < (kR : ℝ) := by
      have := Nat.lt_floor_add_one (ρ' * (r : ℝ)); linarith
    have hsub : ϑ = (kR : ℝ) - 2 * (t : ℝ) := by
      dsimp only [ϑ]; rw [Nat.cast_sub h2t_le_kR]; push_cast; rfl
    linarith
  have hϑ_le : ϑ ≤ ρ' * (r : ℝ) := by
    have hkR_le : (kR : ℝ) ≤ ρ' * (r : ℝ) := Nat.floor_le (by positivity)
    have hsub : ϑ ≤ (kR : ℝ) := by dsimp only [ϑ]; exact_mod_cast Nat.sub_le kR (2 * t)
    linarith
  have hgap_ge : (1 / 2 : ℝ) * δ * (r : ℝ) ≤ ϑ - μ := by
    have hratio_gt : (1.41 : ℝ) < ρ' / Real.sqrt ε := by
      rw [lt_div_iff₀ hsqrt_pos]
      have hsq : (1.41 * Real.sqrt ε) ^ 2 < ρ' ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hε0.le]
        have : (1.41 : ℝ) ^ 2 < 2 := by norm_num
        nlinarith
      nlinarith
    have hδr_ge : (512 : ℝ) * (t : ℝ) * ((ρ' / Real.sqrt ε) * L) ≤ δ * (r : ℝ) := by
      have h1 : δ * r_real ≤ δ * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge hδ_pos.le
      have h2 : δ * r_real = (512 : ℝ) * (t : ℝ) * ((ρ' / Real.sqrt ε) * L) := by
        dsimp only [δ, r_real]
        field_simp [hε0.ne', hρ'0.ne', hL_pos.ne', hsqrt_pos.ne']
        ring
      linarith
    have ht1_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have hprod_gt : (1 : ℝ) < (ρ' / Real.sqrt ε) * L := by
      have : (1.41 : ℝ) * 1.375 < (ρ' / Real.sqrt ε) * L :=
        mul_lt_mul hratio_gt hLgt.le (by norm_num) (by positivity)
      linarith
    have hmul : (512 : ℝ) * (t : ℝ) * 1 < (512 : ℝ) * (t : ℝ) * ((ρ' / Real.sqrt ε) * L) :=
      mul_lt_mul_of_pos_left hprod_gt (by positivity)
    have hμ_r : μ ≤ ρ' * (r : ℝ) - δ * (r : ℝ) := by linarith
    linarith
  have hμ_le_ϑ : μ ≤ ϑ := by
    have : 0 < (1 / 2 : ℝ) * δ * (r : ℝ) := by positivity
    linarith
  have hchern := powersetCard_inter_chernoff_upper U' (C \ F) hCF_sub
    (by rw [hU'_card]; omega) (by rw [hU'_card]; omega) hμ_le_ϑ
  change (#((U'.powersetCard (r - 2 * t)).filter fun R' => ϑ ≤ (#(R' ∩ (C \ F)) : ℝ)) : ℝ) /
      ((#U').choose (r - 2 * t) : ℝ) ≤ Real.exp (-((ϑ - μ) ^ 2 / (ϑ + μ))) at hchern
  rw [hU'_card] at hchern
  have hch'_pos : (0 : ℝ) < ((n - 2 * t).choose (r - 2 * t) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show r - 2 * t ≤ n - 2 * t by omega)
  have hcard_exp :
      (#((U'.powersetCard (r - 2 * t)).filter fun R' => ϑ ≤ (#(R' ∩ (C \ F)) : ℝ)) : ℝ) ≤
        ((n - 2 * t).choose (r - 2 * t) : ℝ) * Real.exp (-((ϑ - μ) ^ 2 / (ϑ + μ))) := by
    have h := (div_le_iff₀ hch'_pos).mp hchern
    linarith [mul_comm (Real.exp (-((ϑ - μ) ^ 2 / (ϑ + μ)))) ((n - 2 * t).choose (r - 2 * t) : ℝ)]
  have hexp_ge : 32 * (t : ℝ) * L ≤ (ϑ - μ) ^ 2 / (ϑ + μ) := by
    have hden_pos : 0 < ϑ + μ := by
      have : 0 ≤ μ := by positivity
      have : 0 < (1 / 2 : ℝ) * δ * (r : ℝ) := by positivity
      linarith
    have hden_le : ϑ + μ ≤ 2 * ρ' * (r : ℝ) := by linarith
    have hnum_ge : ((1 / 2 : ℝ) * δ * (r : ℝ)) ^ 2 ≤ (ϑ - μ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap_ge 2
    have h1 : ((1 / 2 : ℝ) * δ * (r : ℝ)) ^ 2 / (2 * ρ' * (r : ℝ)) ≤
        (ϑ - μ) ^ 2 / (ϑ + μ) :=
      div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
    have h2 : ((1 / 2 : ℝ) * δ * (r : ℝ)) ^ 2 / (2 * ρ' * (r : ℝ)) =
        (t : ℝ) ^ 2 * ε ^ 2 * (r : ℝ) / (512 * ρ' ^ 3 * L ^ 2) := by
      dsimp only [δ]
      field_simp [hρ'0.ne', hL_pos.ne', hr_pos.ne']
      ring
    have h3 : 32 * (t : ℝ) * L ≤ (t : ℝ) ^ 2 * ε ^ 2 * (r : ℝ) / (512 * ρ' ^ 3 * L ^ 2) := by
      have ht_sq : (t : ℝ) * (4 * ρ' * L / Real.sqrt ε) ≤ (t : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg t)
      have hnum : (t : ℝ) * (4 * ρ' * L / Real.sqrt ε) * ε ^ 2 * r_real ≤
          (t : ℝ) ^ 2 * ε ^ 2 * (r : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht_sq (by positivity)) hr_ge
          (by positivity) (by positivity)
      have heq : (t : ℝ) * (4 * ρ' * L / Real.sqrt ε) * ε ^ 2 * r_real /
          (512 * ρ' ^ 3 * L ^ 2) = 32 * (t : ℝ) * L := by
        dsimp only [r_real]
        field_simp [hε0.ne', hρ'0.ne', hL_pos.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt hε0.le]; ring
      rw [← heq]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    linarith
  exact hcard_exp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hch'_pos.le)

/-- Case-2 fixed-fingerprint Chernoff bound (`s = s_target < n`, `main.tex:1119-1129`): for a fixed
outer container `D` with `|D| ≤ (ρ' - δ) n`, at most `(n.choose s) * exp (-(32 t L))` sets
`S ∈ univ.powersetCard s` satisfy `⌊ρ' s⌋ ≤ |S ∩ D|`. -/
private lemma case2_fixed_D_bound {n s t : ℕ} {ρ' ε : ℝ} (hρ'0 : 0 < ρ') (hε0 : 0 < ε)
    (hεlt : ε < ρ' ^ 2 / 2) (hLgt : (1.375 : ℝ) < Real.log (2 * ρ' / ε))
    (hsn : s ≤ n) (hn : 0 < n) (ht1 : 1 ≤ t)
    (hs_ge : (16384 : ℝ) * (ρ' ^ 3 / ε ^ 2) * (Real.log (2 * ρ' / ε)) ^ 3 ≤ (s : ℝ))
    {D : Finset (Fin n)}
    (hDsz : (#D : ℝ) ≤
      (ρ' - (t : ℝ) * (ε / (8 * ρ' * Real.log (2 * ρ' / ε)))) * (n : ℝ)) :
    let L := Real.log (2 * ρ' / ε)
    let kS := Nat.floor (ρ' * (s : ℝ))
    (#(((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S => kS ≤ #(S ∩ D)) : ℝ) ≤
      (n.choose s : ℝ) * Real.exp (-(32 * (t : ℝ) * L)) := by
  intro L kS
  have hL_pos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  set s_real := (16384 : ℝ) * (ρ' ^ 3 / ε ^ 2) * L ^ 3
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : 0 < s_real := by positivity
    linarith
  set δ : ℝ := (t : ℝ) * (ε / (8 * ρ' * L))
  have hδ_pos : 0 < δ := by positivity
  set ϑ : ℝ := (kS : ℝ)
  set μ : ℝ := ((s : ℝ) * (#D : ℝ)) / (n : ℝ)
  have hμ_le : μ ≤ (ρ' - δ) * (s : ℝ) := by
    have h1 : (#D : ℝ) / (n : ℝ) ≤ ρ' - δ := (div_le_iff₀ hn_pos).mpr hDsz
    calc μ = (s : ℝ) * ((#D : ℝ) / (n : ℝ)) := by dsimp only [μ]; ring
      _ ≤ (s : ℝ) * (ρ' - δ) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg s)
      _ = (ρ' - δ) * (s : ℝ) := by ring
  have hϑ_gt : ρ' * (s : ℝ) - 1 < ϑ := by
    have := Nat.lt_floor_add_one (ρ' * (s : ℝ)); linarith
  have hϑ_le : ϑ ≤ ρ' * (s : ℝ) := Nat.floor_le (by positivity)
  have hgap_ge : (1 / 2 : ℝ) * δ * (s : ℝ) ≤ ϑ - μ := by
    have hδs_ge : (2048 : ℝ) * (t : ℝ) * ((ρ' ^ 2 / ε) * L ^ 2) ≤ δ * (s : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hs_ge hδ_pos.le
      have h2 : δ * s_real = (2048 : ℝ) * (t : ℝ) * ((ρ' ^ 2 / ε) * L ^ 2) := by
        dsimp only [δ, s_real]
        field_simp [hε0.ne', hρ'0.ne', hL_pos.ne']
        ring
      linarith
    have h2lt : (2 : ℝ) < ρ' ^ 2 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
    have hL2 : (1 : ℝ) < L ^ 2 := by nlinarith
    have hprod : (2 : ℝ) < (ρ' ^ 2 / ε) * L ^ 2 := by nlinarith
    have ht1_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have hbig_δs : (4 : ℝ) ≤ δ * (s : ℝ) := by
      have h1 : (2048 : ℝ) * 1 ≤ (2048 : ℝ) * (t : ℝ) := by linarith
      have h2 : (2048 : ℝ) * 1 * 2 ≤ (2048 : ℝ) * (t : ℝ) * ((ρ' ^ 2 / ε) * L ^ 2) :=
        mul_le_mul h1 hprod.le (by norm_num) (by positivity)
      linarith
    have hμ_r : μ ≤ ρ' * (s : ℝ) - δ * (s : ℝ) := by linarith
    linarith
  have hμ_le_ϑ : μ ≤ ϑ := by
    have : 0 < (1 / 2 : ℝ) * δ * (s : ℝ) := by positivity
    linarith
  have hchern := powersetCard_inter_chernoff_upper (Finset.univ : Finset (Fin n)) D
    (Finset.subset_univ D) (by simpa using hsn) (by simpa using hn)
    (by simpa [μ] using hμ_le_ϑ)
  simp only [Finset.card_univ, Fintype.card_fin] at hchern
  have hchs_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  have hScnt_le :
      (#(((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S => kS ≤ #(S ∩ D)) : ℝ) ≤
        (n.choose s : ℝ) * Real.exp (-((ϑ - μ) ^ 2 / (ϑ + μ))) := by
    have hfilt :
        ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S => kS ≤ #(S ∩ D)) =
        ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S => ϑ ≤ (#(S ∩ D) : ℝ)) := by
      ext S; simp [ϑ]
    rw [hfilt]
    have h := (div_le_iff₀ hchs_pos).mp hchern
    linarith [mul_comm (Real.exp (-((ϑ - μ) ^ 2 / (ϑ + μ)))) (n.choose s : ℝ)]
  have hexp_ge : 32 * (t : ℝ) * L ≤ (ϑ - μ) ^ 2 / (ϑ + μ) := by
    have hden_pos : 0 < ϑ + μ := by
      have : 0 ≤ μ := by positivity
      have : 0 < (1 / 2 : ℝ) * δ * (s : ℝ) := by positivity
      linarith
    have hden_le : ϑ + μ ≤ 2 * ρ' * (s : ℝ) := by linarith
    have hnum_ge : ((1 / 2 : ℝ) * δ * (s : ℝ)) ^ 2 ≤ (ϑ - μ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap_ge 2
    have h1 : ((1 / 2 : ℝ) * δ * (s : ℝ)) ^ 2 / (2 * ρ' * (s : ℝ)) ≤
        (ϑ - μ) ^ 2 / (ϑ + μ) :=
      div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
    have h2 : ((1 / 2 : ℝ) * δ * (s : ℝ)) ^ 2 / (2 * ρ' * (s : ℝ)) =
        (t : ℝ) ^ 2 * ε ^ 2 * (s : ℝ) / (512 * ρ' ^ 3 * L ^ 2) := by
      dsimp only [δ]
      field_simp [hρ'0.ne', hL_pos.ne', hs_pos.ne']
      ring
    have h3 : 32 * (t : ℝ) * L ≤ (t : ℝ) ^ 2 * ε ^ 2 * (s : ℝ) / (512 * ρ' ^ 3 * L ^ 2) := by
      have ht1_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      have ht_le_sq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right ht_pos.le ht1_r
      have hnum : (t : ℝ) * ε ^ 2 * s_real ≤ (t : ℝ) ^ 2 * ε ^ 2 * (s : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht_le_sq (by positivity)) hs_ge
          (by positivity) (by positivity)
      have heq : (t : ℝ) * ε ^ 2 * s_real / (512 * ρ' ^ 3 * L ^ 2) = 32 * (t : ℝ) * L := by
        dsimp only [s_real]
        field_simp [hε0.ne', hρ'0.ne', hL_pos.ne']
        ring
      rw [← heq]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    linarith
  exact hScnt_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hchs_pos.le)

end FixedFingerprintBounds

/-! ### 2. Union-Bound Soundness of `indepSetStarTester` (`main.tex:1090-1141`) -/

section Soundness

/-- **Case 1 union bound (`t ≥ 4 ρ' L / √ε`)**: any finset `A₁` of `r`-subsets covered by Case-1
inner-container events has density at most `1 / 16`. -/
private lemma soundness_case1_bound {n r : ℕ} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) {G : SimpleGraph (Fin n)}
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    (hr_eq : r = Nat.ceil ((4096 : ℝ) *
      (((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) ^ 2 / (ε * Real.sqrt ε)) *
      (Real.log (2 * ((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) / ε)) ^ 2))
    (hrn : r < n)
    (A₁ : Finset (Finset (Fin n)))
    (hA₁ : ∀ R ∈ A₁,
      R ∈ (Finset.univ : Finset (Fin n)).powersetCard r ∧
      let ρ' : ℝ := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
      let L : ℝ := Real.log (2 * ρ' / ε)
      let kR := Nat.floor (ρ' * (r : ℝ))
      ∃ t ∈ Finset.Icc 1 (Nat.floor ((8 * ρ' ^ 2 / ε) * L)),
        4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ) ∧
        ∃ F ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * t),
          F ⊆ R ∧ F ⊆ starInnerContainer G F t ∧
          (#(starInnerContainer G F t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) ∧
          kR - 2 * t ≤ #((R \ F) ∩ (starInnerContainer G F t \ F))) :
    (#A₁ : ℝ) / (n.choose r : ℝ) ≤ (1 / 16 : ℝ) := by
  classical
  set M := Nat.ceil (ρ * (n : ℝ))
  set ρ' : ℝ := (M : ℝ) / (n : ℝ)
  set L : ℝ := Real.log (2 * ρ' / ε)
  set kR := Nat.floor (ρ' * (r : ℝ))
  set Tmax_nat := Nat.floor ((8 * ρ' ^ 2 / ε) * L)
  have ⟨hM2, hMn, hρle, hρ'1, hεlt, _, hLgt, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  rw [Fintype.card_fin] at hM2 hMn hρle hρ'1 hεlt hLgt
  change 2 ≤ M at hM2; change M ≤ n at hMn; change ρ ≤ ρ' at hρle
  change ρ' ≤ 1 at hρ'1; change ε < ρ' ^ 2 / 2 at hεlt; change (1.375 : ℝ) < L at hLgt
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  set r_real := (4096 : ℝ) * (ρ' ^ 2 / (ε * Real.sqrt ε)) * L ^ 2
  have ⟨hr1, hr2, hlog_r, h2Tmax_ρr, h2Tmax_r⟩ :=
    r_target_props hρ'_pos hρ'1 hε0 hε_half hεlt hLgt
  rw [← hr_eq] at hr2 hlog_r h2Tmax_ρr h2Tmax_r
  have hr_ge : r_real ≤ (r : ℝ) := hr_eq ▸ Nat.le_ceil r_real
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn.le
  -- Explicit covering family `E_t t` built without nested existential `DecidablePred`
  let goodF : ℕ → Finset (Finset (Fin n)) := fun t =>
    ((Finset.univ : Finset (Fin n)).powersetCard (2 * t)).filter fun F =>
      F ⊆ starInnerContainer G F t ∧
      (#(starInnerContainer G F t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ)
  let B_F : ℕ → Finset (Fin n) → Finset (Finset (Fin n)) := fun t F =>
    ((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R =>
      F ⊆ R ∧ kR - 2 * t ≤ #((R \ F) ∩ (starInnerContainer G F t \ F))
  let E_t : ℕ → Finset (Finset (Fin n)) := fun t =>
    if 4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ) then (goodF t).biUnion (B_F t) else ∅
  have hA₁_sub : A₁ ⊆ (Finset.Icc 1 Tmax_nat).biUnion E_t := by
    intro R hR
    rcases hA₁ R hR with ⟨hRpow, t, ht, hbig, F, hFpow, hFR, hFC, hCsz, hcnt⟩
    change 4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ) at hbig
    refine Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩
    dsimp only [E_t]
    simp only [hbig, ↓reduceIte]
    exact Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨hFpow, hFC, hCsz⟩,
      Finset.mem_filter.mpr ⟨hRpow, hFR, hcnt⟩⟩
  have hcard_union : (#A₁ : ℝ) / (n.choose r : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 Tmax_nat, (#(E_t t) : ℝ) / (n.choose r : ℝ) := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hch_pos.le
    exact_mod_cast (Finset.card_le_card hA₁_sub).trans Finset.card_biUnion_le
  have hterm_le : ∀ t ∈ Finset.Icc 1 Tmax_nat,
      (#(E_t t) : ℝ) / (n.choose r : ℝ) ≤ Real.exp (-(11 * (t : ℝ))) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    dsimp only [E_t]
    by_cases hbig : 4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ)
    · simp only [hbig, ↓reduceIte]
      have ht_le_Tmax : (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * L :=
        (Nat.cast_le.mpr ht.2).trans (Nat.floor_le (by positivity))
      have h2t_lt_r : 2 * t < r := by
        have : (2 * t : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast this
      have h2t_le_kR : 2 * t ≤ kR := by
        refine Nat.le_floor ?_
        push_cast; linarith
      have hBF_le : ∀ F ∈ goodF t,
          (#(B_F t F) : ℝ) ≤
            ((n - 2 * t).choose (r - 2 * t) : ℝ) * Real.exp (-(32 * (t : ℝ) * L)) := by
        intro F hF
        rcases Finset.mem_filter.mp hF with ⟨hFpow, hFC, hCsz⟩
        have hFk : #F = 2 * t := (Finset.mem_powersetCard.mp hFpow).2
        exact case1_fixed_F_bound hρ'_pos hε0 hεlt hLgt hrn ht.1 hbig ht_le_Tmax
          hr_ge h2t_lt_r h2t_le_kR hFk hFC hCsz
      have hEt_card : (#((goodF t).biUnion (B_F t)) : ℝ) ≤
          (n.choose (2 * t) : ℝ) * ((n - 2 * t).choose (r - 2 * t) : ℝ) *
            Real.exp (-(32 * (t : ℝ) * L)) := by
        have h1 : (#((goodF t).biUnion (B_F t)) : ℝ) ≤ ∑ F ∈ goodF t, (#(B_F t F) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have h2 := Finset.sum_le_sum hBF_le
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have hgoodF_le : (#(goodF t) : ℝ) ≤ (n.choose (2 * t) : ℝ) := by
          have hsub : #(goodF t) ≤ #((Finset.univ : Finset (Fin n)).powersetCard (2 * t)) :=
            Finset.card_le_card (Finset.filter_subset _ _)
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsub
          exact_mod_cast hsub
        calc _ ≤ (#(goodF t) : ℝ) * (((n - 2 * t).choose (r - 2 * t) : ℝ) *
              Real.exp (-(32 * (t : ℝ) * L))) := h1.trans h2
          _ ≤ (n.choose (2 * t) : ℝ) * (((n - 2 * t).choose (r - 2 * t) : ℝ) *
              Real.exp (-(32 * (t : ℝ) * L))) :=
              mul_le_mul_of_nonneg_right hgoodF_le (by positivity)
          _ = _ := by ring
      have hch_id : (n.choose (2 * t) : ℝ) * ((n - 2 * t).choose (r - 2 * t) : ℝ) =
          (n.choose r : ℝ) * (r.choose (2 * t) : ℝ) := by
        exact_mod_cast choose_mul_choose_sub h2t_lt_r.le hrn.le
      have hdiv_le : (#((goodF t).biUnion (B_F t)) : ℝ) / (n.choose r : ℝ) ≤
          (r.choose (2 * t) : ℝ) * Real.exp (-(32 * (t : ℝ) * L)) := by
        rw [div_le_iff₀ hch_pos]
        calc _ ≤ (n.choose (2 * t) : ℝ) * ((n - 2 * t).choose (r - 2 * t) : ℝ) *
              Real.exp (-(32 * (t : ℝ) * L)) := hEt_card
          _ = (n.choose r : ℝ) * (r.choose (2 * t) : ℝ) *
              Real.exp (-(32 * (t : ℝ) * L)) := by rw [hch_id]
          _ = (r.choose (2 * t) : ℝ) * Real.exp (-(32 * (t : ℝ) * L)) * (n.choose r : ℝ) := by ring
      have hr_pow : (r.choose (2 * t) : ℝ) ≤ Real.exp (2 * (t : ℝ) * Real.log (r : ℝ)) := by
        calc (r.choose (2 * t) : ℝ) ≤ (r : ℝ) ^ (2 * t) := choose_le_pow_self r (2 * t)
          _ = (Real.exp (Real.log (r : ℝ))) ^ (2 * t) := by rw [Real.exp_log hr_pos]
          _ = Real.exp (((2 * t : ℕ) : ℝ) * Real.log (r : ℝ)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (2 * (t : ℝ) * Real.log (r : ℝ)) := by push_cast; ring_nf
      calc _ ≤ (r.choose (2 * t) : ℝ) * Real.exp (-(32 * (t : ℝ) * L)) := hdiv_le
        _ ≤ Real.exp (2 * (t : ℝ) * Real.log (r : ℝ)) * Real.exp (-(32 * (t : ℝ) * L)) :=
            mul_le_mul_of_nonneg_right hr_pow (Real.exp_pos _).le
        _ = Real.exp (2 * (t : ℝ) * Real.log (r : ℝ) + -(32 * (t : ℝ) * L)) :=
          (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(11 * (t : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : 2 * (t : ℝ) * Real.log (r : ℝ) ≤ 2 * (t : ℝ) * (12 * L) :=
              mul_le_mul_of_nonneg_left hlog_r (by positivity)
            have h2 : (11 : ℝ) * (t : ℝ) ≤ 8 * (t : ℝ) * L := by
              have : (11 : ℝ) ≤ 8 * L := by linarith
              have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg t)
              linarith
            linarith
    · simp only [hbig, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le
  exact hcard_union.trans ((Finset.sum_le_sum hterm_le).trans (sum_exp_neg_eleven_le Tmax_nat))

/-- **Case 2 union bound (`t < 4 ρ' L / √ε`)**: any finset `A₂` of pairs `(R, S)` covered by Case-2
outer-container events has density at most `1 / 16`. -/
private lemma soundness_case2_bound {n r s : ℕ} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) {G : SimpleGraph (Fin n)}
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    (hr_eq : r = Nat.ceil ((4096 : ℝ) *
      (((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) ^ 2 / (ε * Real.sqrt ε)) *
      (Real.log (2 * ((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) / ε)) ^ 2))
    (hs_eq : s = min n (Nat.ceil ((16384 : ℝ) *
      (((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) ^ 3 / ε ^ 2) *
      (Real.log (2 * ((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) / ε)) ^ 3)))
    (hrn : r < n)
    (A₂ : Finset (Finset (Fin n) × Finset (Fin n)))
    (hA₂ : ∀ q ∈ A₂,
      q.1 ∈ (Finset.univ : Finset (Fin n)).powersetCard r ∧
      q.2 ∈ (Finset.univ : Finset (Fin n)).powersetCard s ∧
      let ρ' : ℝ := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
      let L : ℝ := Real.log (2 * ρ' / ε)
      let kS := Nat.floor (ρ' * (s : ℝ))
      ∃ t ∈ Finset.Icc 1 (Nat.floor ((8 * ρ' ^ 2 / ε) * L)),
        (t : ℝ) < 4 * ρ' * L / Real.sqrt ε ∧
        ∃ F ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * t),
          F ⊆ q.1 ∧
          (#(starOuterContainer G F t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) ∧
          kS ≤ #(q.2 ∩ starOuterContainer G F t)) :
    (#A₂ : ℝ) / ((n.choose r : ℝ) * (n.choose s : ℝ)) ≤ (1 / 16 : ℝ) := by
  classical
  set M := Nat.ceil (ρ * (n : ℝ))
  set ρ' : ℝ := (M : ℝ) / (n : ℝ)
  set L : ℝ := Real.log (2 * ρ' / ε)
  set kS := Nat.floor (ρ' * (s : ℝ))
  have ⟨hM2, hMn, hρle, hρ'1, hεlt, _, hLgt, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  rw [Fintype.card_fin] at hM2 hMn hρle hρ'1 hεlt hLgt
  change 2 ≤ M at hM2; change M ≤ n at hMn; change ρ ≤ ρ' at hρle
  change ρ' ≤ 1 at hρ'1; change ε < ρ' ^ 2 / 2 at hεlt; change (1.375 : ℝ) < L at hLgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  have hL_pos : 0 < L := by linarith
  set r_real := (4096 : ℝ) * (ρ' ^ 2 / (ε * Real.sqrt ε)) * L ^ 2
  set s_real := (16384 : ℝ) * (ρ' ^ 3 / ε ^ 2) * L ^ 3
  set s_target := Nat.ceil s_real
  have hsn : s ≤ n := hs_eq ▸ min_le_left n s_target
  have hch_pos : (0 : ℝ) < (n.choose r : ℝ) * (n.choose s : ℝ) := by
    have : 0 < n.choose r := Nat.choose_pos hrn.le
    have : 0 < n.choose s := Nat.choose_pos hsn
    positivity
  -- Subcase 2a: `n ≤ s_target`, so `s = n`, `kS = M`, and `|D_t| < M` forces `A₂ = ∅`
  by_cases hns : n ≤ s_target
  · have hs_n : s = n := hs_eq.trans (min_eq_left hns)
    have hkS_M : kS = M := by
      dsimp only [kS, ρ']
      rw [hs_n, div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast]
    have hemp : A₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases hA₂ q hq with ⟨_, _, t, ht, _, F, _, _, hDsz, hcnt⟩
      rw [Finset.mem_Icc] at ht
      have hM_eq : ρ' * (n : ℝ) = (M : ℝ) := div_mul_cancel₀ (M : ℝ) hn_pos.ne'
      have hD_lt_M : (#(starOuterContainer G F t) : ℝ) < (M : ℝ) := by
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        have hdrop : 0 < (t : ℝ) * (ε / (8 * ρ' * L)) * (n : ℝ) := by positivity
        have hrew : (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) =
            ρ' * (n : ℝ) - (t : ℝ) * (ε / (8 * ρ' * L)) * (n : ℝ) := by ring
        linarith
      have hcnt_le : #(q.2 ∩ starOuterContainer G F t) ≤ #(starOuterContainer G F t) :=
        Finset.card_le_card Finset.inter_subset_right
      change kS ≤ #(q.2 ∩ starOuterContainer G F t) at hcnt
      have hM_le : (M : ℝ) ≤ (#(starOuterContainer G F t) : ℝ) := by
        exact_mod_cast (hkS_M ▸ hcnt).trans hcnt_le
      linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    norm_num
  -- Subcase 2b: `s_target < n`, so `s = s_target ≥ s_real`
  push Not at hns
  have hs_tgt : s = s_target := hs_eq.trans (min_eq_right hns.le)
  have hs_ge : s_real ≤ (s : ℝ) := hs_tgt ▸ Nat.le_ceil s_real
  have ⟨hr1, hr2, hlog_r, _, h2Tmax_r⟩ := r_target_props hρ'_pos hρ'1 hε0 hε_half hεlt hLgt
  rw [← hr_eq] at hr2 hlog_r h2Tmax_r
  have hr_ge : r_real ≤ (r : ℝ) := hr_eq ▸ Nat.le_ceil r_real
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  set Tmax_nat := Nat.floor ((8 * ρ' ^ 2 / ε) * L)
  let goodF : ℕ → Finset (Finset (Fin n)) := fun t =>
    ((Finset.univ : Finset (Fin n)).powersetCard (2 * t)).filter fun F =>
      (#(starOuterContainer G F t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ)
  let B_F : ℕ → Finset (Fin n) → Finset (Finset (Fin n) × Finset (Fin n)) := fun t F =>
    (((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R => F ⊆ R) ×ˢ
    (((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S =>
      kS ≤ #(S ∩ starOuterContainer G F t))
  let E_t : ℕ → Finset (Finset (Fin n) × Finset (Fin n)) := fun t =>
    if (t : ℝ) < 4 * ρ' * L / Real.sqrt ε then (goodF t).biUnion (B_F t) else ∅
  have hA₂_sub : A₂ ⊆ (Finset.Icc 1 Tmax_nat).biUnion E_t := by
    intro ⟨R, S⟩ hq
    rcases hA₂ (R, S) hq with ⟨hRpow, hSpow, t, ht, hsmall, F, hFpow, hFR, hDsz, hcnt⟩
    change (t : ℝ) < 4 * ρ' * L / Real.sqrt ε at hsmall
    refine Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩
    dsimp only [E_t]
    simp only [hsmall, ↓reduceIte]
    exact Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨hFpow, hDsz⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hRpow, hFR⟩,
        Finset.mem_filter.mpr ⟨hSpow, hcnt⟩⟩⟩
  have hcard_union : (#A₂ : ℝ) / ((n.choose r : ℝ) * (n.choose s : ℝ)) ≤
      ∑ t ∈ Finset.Icc 1 Tmax_nat, (#(E_t t) : ℝ) / ((n.choose r : ℝ) * (n.choose s : ℝ)) := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hch_pos.le
    exact_mod_cast (Finset.card_le_card hA₂_sub).trans Finset.card_biUnion_le
  have hterm_le : ∀ t ∈ Finset.Icc 1 Tmax_nat,
      (#(E_t t) : ℝ) / ((n.choose r : ℝ) * (n.choose s : ℝ)) ≤ Real.exp (-(11 * (t : ℝ))) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    dsimp only [E_t]
    by_cases hsmall : (t : ℝ) < 4 * ρ' * L / Real.sqrt ε
    · simp only [hsmall, ↓reduceIte]
      have ht_le_Tmax : (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * L :=
        (Nat.cast_le.mpr ht.2).trans (Nat.floor_le (by positivity))
      have h2t_lt_r : 2 * t < r := by
        have : (2 * t : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast this
      have hBF_le : ∀ F ∈ goodF t,
          (#(B_F t F) : ℝ) ≤
            ((n - 2 * t).choose (r - 2 * t) : ℝ) * (n.choose s : ℝ) *
              Real.exp (-(32 * (t : ℝ) * L)) := by
        intro F hF
        rcases Finset.mem_filter.mp hF with ⟨hFpow, hDsz⟩
        have hFk : #F = 2 * t := (Finset.mem_powersetCard.mp hFpow).2
        have hRcnt : #(((Finset.univ : Finset (Fin n)).powersetCard r).filter fun R => F ⊆ R) =
            (n - 2 * t).choose (r - 2 * t) := card_powersetCard_supset hFk h2t_lt_r.le
        have hScnt := case2_fixed_D_bound hρ'_pos hε0 hεlt hLgt hsn (show 0 < n by omega)
          ht.1 hs_ge hDsz
        dsimp only [B_F]
        rw [Finset.card_product, Nat.cast_mul, hRcnt]
        calc ((n - 2 * t).choose (r - 2 * t) : ℝ) *
              (#(((Finset.univ : Finset (Fin n)).powersetCard s).filter fun S =>
                kS ≤ #(S ∩ starOuterContainer G F t)) : ℝ)
            ≤ ((n - 2 * t).choose (r - 2 * t) : ℝ) *
              ((n.choose s : ℝ) * Real.exp (-(32 * (t : ℝ) * L))) :=
              mul_le_mul_of_nonneg_left hScnt (Nat.cast_nonneg _)
          _ = _ := by ring
      have hEt_card : (#((goodF t).biUnion (B_F t)) : ℝ) ≤
          (n.choose (2 * t) : ℝ) * ((n - 2 * t).choose (r - 2 * t) : ℝ) * (n.choose s : ℝ) *
            Real.exp (-(32 * (t : ℝ) * L)) := by
        have h1 : (#((goodF t).biUnion (B_F t)) : ℝ) ≤ ∑ F ∈ goodF t, (#(B_F t F) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have h2 := Finset.sum_le_sum hBF_le
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have hgoodF_le : (#(goodF t) : ℝ) ≤ (n.choose (2 * t) : ℝ) := by
          have hsub : #(goodF t) ≤ #((Finset.univ : Finset (Fin n)).powersetCard (2 * t)) :=
            Finset.card_le_card (Finset.filter_subset _ _)
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsub
          exact_mod_cast hsub
        calc _ ≤ (#(goodF t) : ℝ) * (((n - 2 * t).choose (r - 2 * t) : ℝ) *
              (n.choose s : ℝ) * Real.exp (-(32 * (t : ℝ) * L))) := h1.trans h2
          _ ≤ (n.choose (2 * t) : ℝ) * (((n - 2 * t).choose (r - 2 * t) : ℝ) *
              (n.choose s : ℝ) * Real.exp (-(32 * (t : ℝ) * L))) :=
              mul_le_mul_of_nonneg_right hgoodF_le (by positivity)
          _ = _ := by ring
      have hch_id : (n.choose (2 * t) : ℝ) * ((n - 2 * t).choose (r - 2 * t) : ℝ) =
          (n.choose r : ℝ) * (r.choose (2 * t) : ℝ) := by
        exact_mod_cast choose_mul_choose_sub h2t_lt_r.le hrn.le
      have hdiv_le : (#((goodF t).biUnion (B_F t)) : ℝ) / ((n.choose r : ℝ) * (n.choose s : ℝ)) ≤
          (r.choose (2 * t) : ℝ) * Real.exp (-(32 * (t : ℝ) * L)) := by
        rw [div_le_iff₀ hch_pos]
        calc _ ≤ (n.choose (2 * t) : ℝ) * ((n - 2 * t).choose (r - 2 * t) : ℝ) * (n.choose s : ℝ) *
              Real.exp (-(32 * (t : ℝ) * L)) := hEt_card
          _ = (n.choose r : ℝ) * (r.choose (2 * t) : ℝ) * (n.choose s : ℝ) *
              Real.exp (-(32 * (t : ℝ) * L)) := by rw [hch_id]
          _ = (r.choose (2 * t) : ℝ) * Real.exp (-(32 * (t : ℝ) * L)) *
              ((n.choose r : ℝ) * (n.choose s : ℝ)) := by ring
      have hr_pow : (r.choose (2 * t) : ℝ) ≤ Real.exp (2 * (t : ℝ) * Real.log (r : ℝ)) := by
        calc (r.choose (2 * t) : ℝ) ≤ (r : ℝ) ^ (2 * t) := choose_le_pow_self r (2 * t)
          _ = (Real.exp (Real.log (r : ℝ))) ^ (2 * t) := by rw [Real.exp_log hr_pos]
          _ = Real.exp (((2 * t : ℕ) : ℝ) * Real.log (r : ℝ)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (2 * (t : ℝ) * Real.log (r : ℝ)) := by push_cast; ring_nf
      calc _ ≤ (r.choose (2 * t) : ℝ) * Real.exp (-(32 * (t : ℝ) * L)) := hdiv_le
        _ ≤ Real.exp (2 * (t : ℝ) * Real.log (r : ℝ)) * Real.exp (-(32 * (t : ℝ) * L)) :=
            mul_le_mul_of_nonneg_right hr_pow (Real.exp_pos _).le
        _ = Real.exp (2 * (t : ℝ) * Real.log (r : ℝ) + -(32 * (t : ℝ) * L)) :=
          (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(11 * (t : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : 2 * (t : ℝ) * Real.log (r : ℝ) ≤ 2 * (t : ℝ) * (12 * L) :=
              mul_le_mul_of_nonneg_left hlog_r (by positivity)
            have h2 : (11 : ℝ) * (t : ℝ) ≤ 8 * (t : ℝ) * L := by
              have : (11 : ℝ) ≤ 8 * L := by linarith
              have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg t)
              linarith
            linarith
    · simp only [hsmall, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le
  exact hcard_union.trans ((Finset.sum_le_sum hterm_le).trans (sum_exp_neg_eleven_le Tmax_nat))

/-- **Soundness (`main.tex:1090-1141`)**: if `G` is `ε`-far from `HasRhoIndepSet ρ` (`0 < ε ≤ 1/2`),
`r = r_target < n`, and `s = min n s_target`, then `indepSetStarTester` accepts `G` with
probability at most `1 / 8`. -/
theorem indepSetStarTester_soundness {n r s : ℕ} {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) {G : SimpleGraph (Fin n)}
    (hfar : IsFar G (HasRhoIndepSet ρ) ε)
    (hr_eq : r = Nat.ceil ((4096 : ℝ) *
      (((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) ^ 2 / (ε * Real.sqrt ε)) *
      (Real.log (2 * ((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) / ε)) ^ 2))
    (hs_eq : s = min n (Nat.ceil ((16384 : ℝ) *
      (((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) ^ 3 / ε ^ 2) *
      (Real.log (2 * ((Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)) / ε)) ^ 3)))
    (hrn : r < n) (hsn : s ≤ n) :
    let ρ' : ℝ := (Nat.ceil (ρ * (n : ℝ)) : ℝ) / (n : ℝ)
    acceptProb (indepSetStarTester n r s hrn.le hsn (Nat.floor (ρ' * (r : ℝ)))
      (Nat.floor (ρ' * (s : ℝ)))) G ≤ (1 / 8 : ℝ) := by
  classical
  intro ρ'
  rw [acceptProb_indepSetStarTester]
  set L : ℝ := Real.log (2 * ρ' / ε)
  set kR := Nat.floor (ρ' * (r : ℝ))
  set kS := Nat.floor (ρ' * (s : ℝ))
  set Tmax_nat := Nat.floor ((8 * ρ' ^ 2 / ε) * L)
  have ⟨hM2, hMn, hρle, hρ'1, hεlt, _, hLgt, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar
  rw [Fintype.card_fin] at hM2 hMn hρle hρ'1 hεlt hLgt
  change ρ ≤ ρ' at hρle; change ρ' ≤ 1 at hρ'1; change ε < ρ' ^ 2 / 2 at hεlt
  change (1.375 : ℝ) < L at hLgt
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
  have ⟨_, _, _, h2Tmax_ρr, _⟩ := r_target_props hρ'_pos hρ'1 hε0 hε_half hεlt hLgt
  rw [← hr_eq] at h2Tmax_ρr
  let P₁ : Finset (Fin n) → Prop := fun R =>
    ∃ t ∈ Finset.Icc 1 Tmax_nat,
      4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ) ∧
      ∃ F ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * t),
        F ⊆ R ∧ F ⊆ starInnerContainer G F t ∧
        (#(starInnerContainer G F t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) ∧
        kR - 2 * t ≤ #((R \ F) ∩ (starInnerContainer G F t \ F))
  let P₂ : Finset (Fin n) × Finset (Fin n) → Prop := fun q =>
    ∃ t ∈ Finset.Icc 1 Tmax_nat,
      (t : ℝ) < 4 * ρ' * L / Real.sqrt ε ∧
      ∃ F ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * t),
        F ⊆ q.1 ∧
        (#(starOuterContainer G F t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ) ∧
        kS ≤ #(q.2 ∩ starOuterContainer G F t)
  let A₁ := ((Finset.univ : Finset (Fin n)).powersetCard r).filter P₁
  let A₂ := (((Finset.univ : Finset (Fin n)).powersetCard r) ×ˢ
      ((Finset.univ : Finset (Fin n)).powersetCard s)).filter P₂
  have hcover :
      (((Finset.univ.powersetCard r) ×ˢ (Finset.univ.powersetCard s)).filter
        fun q => HasSampleIndepSetStar G kR kS q.1 q.2) ⊆
      (A₁ ×ˢ (Finset.univ.powersetCard s)) ∪ A₂ := by
    intro ⟨R, S⟩ hRS
    rcases Finset.mem_filter.mp hRS with ⟨hqProd, hstar⟩
    rcases Finset.mem_product.mp hqProd with ⟨hRpow, hSpow⟩
    rcases hasSampleIndepSetStar_iff.mp hstar with ⟨I, J, hIR, hJS, hIind, hIc, hJc, hno⟩
    obtain ⟨t, ht1, ht_le, hcase⟩ := graph_container_lemma_indepset_queries hρ0 hρ1 hε0 hfar hIind
    rw [Fintype.card_fin] at ht_le hcase
    change (t : ℝ) ≤ (8 * ρ' ^ 2 / ε) * L at ht_le
    change (((4 * ρ' * L / Real.sqrt ε ≤ (t : ℝ)) ∧
      (#(starInnerContainer G I t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ)) ∨
      (((t : ℝ) < 4 * ρ' * L / Real.sqrt ε) ∧
      (#(starOuterContainer G I t) : ℝ) ≤ (ρ' - (t : ℝ) * (ε / (8 * ρ' * L))) * (n : ℝ))) at hcase
    have ht_mem : t ∈ Finset.Icc 1 Tmax_nat := Finset.mem_Icc.mpr ⟨ht1, Nat.le_floor ht_le⟩
    have h2t_le_kR : 2 * t ≤ kR := by
      refine Nat.le_floor ?_
      push_cast; linarith
    set F := starFingerprint G I t
    have hFI : F ⊆ I := starFingerprint_subset_core G hIind t
    have hF_card : #F = 2 * t := by
      rw [card_starFingerprint G hIind t, hIc, min_eq_right h2t_le_kR]
    have hFpow : F ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * t) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, hF_card⟩
    have ⟨hCcl, hDcl⟩ := starContainer_closure G hIind t
    rw [Finset.mem_union]
    rcases hcase with ⟨hbig, hCsz⟩ | ⟨hsmall, hDsz⟩
    · left
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hRpow, t, ht_mem, hbig, F, hFpow,
        hFI.trans hIR, ?_, hCcl.symm ▸ hCsz, ?_⟩, hSpow⟩
      · rw [hCcl]; exact hFI.trans (core_subset_starInnerContainer G hIind t)
      · rw [hCcl]
        have hsub_inter : I \ F ⊆ (R \ F) ∩ (starInnerContainer G I t \ F) :=
          Finset.subset_inter (Finset.sdiff_subset_sdiff hIR le_rfl)
            (Finset.sdiff_subset_sdiff (core_subset_starInnerContainer G hIind t) le_rfl)
        have hcard_IF : kR - 2 * t = #(I \ F) := by
          rw [Finset.card_sdiff_of_subset hFI, hIc, hF_card]
        exact hcard_IF ▸ Finset.card_le_card hsub_inter
    · right
      refine Finset.mem_filter.mpr ⟨hqProd, t, ht_mem, hsmall, F, hFpow, hFI.trans hIR,
        hDcl.symm ▸ hDsz, ?_⟩
      rw [hDcl]
      have hIJstar : IsIndepSetStar G I (J \ I) := by
        rw [isIndepSetStar_iff]
        exact ⟨hIind, Finset.disjoint_sdiff, fun u hu v hv => hno u hu v (Finset.sdiff_subset hv)⟩
      have hJ_sub_D : J ⊆ starOuterContainer G I t := by
        have hU := indepSetStar_subset_starOuterContainer G hIJstar t
        intro v hv
        exact hU (by
          by_cases hvI : v ∈ I
          · exact Finset.mem_union_left _ hvI
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvI⟩))
      have hJ_inter : J ⊆ S ∩ starOuterContainer G I t := Finset.subset_inter hJS hJ_sub_D
      exact hJc ▸ Finset.card_le_card hJ_inter
  have hch_r_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn.le
  have hch_s_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  have hcard_le :
      (#(((Finset.univ.powersetCard r) ×ˢ (Finset.univ.powersetCard s)).filter
        fun q => HasSampleIndepSetStar G kR kS q.1 q.2) : ℝ) ≤
      (#A₁ : ℝ) * (n.choose s : ℝ) + (#A₂ : ℝ) := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hbound1 : (#A₁ : ℝ) / (n.choose r : ℝ) ≤ (1 / 16 : ℝ) :=
    soundness_case1_bound hρ0 hρ1 hε0 hε_half hfar hr_eq hrn A₁ fun R hR =>
      Finset.mem_filter.mp hR
  have hbound2 : (#A₂ : ℝ) / ((n.choose r : ℝ) * (n.choose s : ℝ)) ≤ (1 / 16 : ℝ) :=
    soundness_case2_bound hρ0 hρ1 hε0 hε_half hfar hr_eq hs_eq hrn A₂ fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqP, hP₂⟩
      rcases Finset.mem_product.mp hqP with ⟨h1, h2⟩
      exact ⟨h1, h2, hP₂⟩
  have hsplit : ((#A₁ : ℝ) * (n.choose s : ℝ) + (#A₂ : ℝ)) /
      ((n.choose r : ℝ) * (n.choose s : ℝ)) =
      (#A₁ : ℝ) / (n.choose r : ℝ) + (#A₂ : ℝ) / ((n.choose r : ℝ) * (n.choose s : ℝ)) := by
    field_simp [hch_r_pos.ne', hch_s_pos.ne']
  calc _ ≤ ((#A₁ : ℝ) * (n.choose s : ℝ) + (#A₂ : ℝ)) /
          ((n.choose r : ℝ) * (n.choose s : ℝ)) :=
        div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = (#A₁ : ℝ) / (n.choose r : ℝ) + (#A₂ : ℝ) / ((n.choose r : ℝ) * (n.choose s : ℝ)) := hsplit
    _ ≤ (1 / 16 : ℝ) + (1 / 16 : ℝ) := add_le_add hbound1 hbound2
    _ = (1 / 8 : ℝ) := by norm_num

end Soundness

/-! ### 3. Theorem 4 (`thm:cliques-queries`, `main.tex:234-237 & 1071-1142`) -/

section Theorem4

/-- Helper: `ε ^ (7/2 : ℝ) = ε ^ 3 * Real.sqrt ε` for `ε > 0`. -/
private lemma rpow_seven_halves {ε : ℝ} (hε0 : 0 < ε) :
    ε ^ ((7 : ℝ) / 2) = ε ^ 3 * Real.sqrt ε := by
  have h7 : ((7 : ℝ) / 2) = (3 : ℝ) + (1 : ℝ) / 2 := by norm_num
  rw [h7, Real.rpow_add hε0, Real.sqrt_eq_rpow]
  norm_cast

/-- Query budget conversion: `r_tgt^2 + r_tgt * s_tgt ≤ C * (ρ^5 / ε^(7/2)) * ln^5(1/ε)`
whenever `0 < ρ ≤ ρ' ≤ 1`, `ρ' < 2 ρ`, `0 < ε ≤ 1/2`, `ε < ρ'^2 / 2`, and `1.375 < L`. -/
private lemma query_budget_bound {ρ ρ' ε : ℝ} (hρ0 : 0 < ρ) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    (hρ'_lt : ρ' < 2 * ρ) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (hεlt : ε < ρ' ^ 2 / 2)
    (hLgt : (1.375 : ℝ) < Real.log (2 * ρ' / ε)) :
    let L := Real.log (2 * ρ' / ε)
    let r_tgt := Nat.ceil ((4096 : ℝ) * (ρ' ^ 2 / (ε * Real.sqrt ε)) * L ^ 2)
    let s_tgt := Nat.ceil ((16384 : ℝ) * (ρ' ^ 3 / ε ^ 2) * L ^ 3)
    ((r_tgt : ℝ) ^ 2) + (r_tgt : ℝ) * (s_tgt : ℝ) ≤
      ((4 : ℝ) * 4096 * (4096 + 16384) * 1024) *
        (ρ ^ 5 / ε ^ ((7 : ℝ) / 2)) * (Real.log (1 / ε)) ^ 5 := by
  intro L r_tgt s_tgt
  have hL_pos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hlogε_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hL_le_2log : L ≤ 2 * Real.log (1 / ε) := by
    have hle : 2 * ρ' / ε ≤ (1 / ε) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hε0 (by positivity)]
      nlinarith
    calc L = Real.log (2 * ρ' / ε) := rfl
      _ ≤ Real.log ((1 / ε) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_cast
  set r_real := (4096 : ℝ) * (ρ' ^ 2 / (ε * Real.sqrt ε)) * L ^ 2
  set s_real := (16384 : ℝ) * (ρ' ^ 3 / ε ^ 2) * L ^ 3
  have ⟨_, hr2, _, _, _⟩ := r_target_props hρ'0 hρ'1 hε0 hε_half hεlt hLgt
  have hs1 : (1 : ℝ) ≤ s_real := by
    dsimp only [s_real]
    have h1 : (2 : ℝ) < ρ' ^ 2 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
    have h2 : (1.41 : ℝ) < ρ' / Real.sqrt ε := by
      rw [lt_div_iff₀ hsqrt_pos]
      have hsq : (1.41 * Real.sqrt ε) ^ 2 < ρ' ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hε0.le]
        have : (1.41 : ℝ) ^ 2 < 2 := by norm_num
        nlinarith
      nlinarith
    have h3 : (1 : ℝ) < 1 / Real.sqrt ε := by
      rw [lt_div_iff₀ hsqrt_pos, one_mul]
      have : Real.sqrt ε ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt hε0.le]; linarith
      nlinarith
    have h4 : (1 : ℝ) < L ^ 3 := by
      have : (1 : ℝ) ^ 3 < L ^ 3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      simpa using this
    have hrew : ρ' ^ 3 / ε ^ 2 = (ρ' ^ 2 / ε) * (ρ' / Real.sqrt ε) * (1 / Real.sqrt ε) := by
      field_simp [hε0.ne', hsqrt_pos.ne']
      exact Real.sq_sqrt hε0.le
    rw [hrew]
    have ha : (2 : ℝ) < (ρ' ^ 2 / ε) * (ρ' / Real.sqrt ε) := by nlinarith
    have hb : (2 : ℝ) < (ρ' ^ 2 / ε) * (ρ' / Real.sqrt ε) * (1 / Real.sqrt ε) := by nlinarith
    nlinarith
  have hs2 : (s_tgt : ℝ) ≤ 2 * s_real := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ s_real)
    linarith
  have hsqrt_lt_ρ' : Real.sqrt ε < ρ' := by
    have hsq : Real.sqrt ε ^ 2 < ρ' ^ 2 := by rw [Real.sq_sqrt hε0.le]; linarith
    nlinarith
  have hr_sq : (r_tgt : ℝ) ^ 2 ≤
      (4 : ℝ) * 4096 * 4096 * (ρ' ^ 5 / (ε ^ 3 * Real.sqrt ε)) * L ^ 5 := by
    have h1 : (r_tgt : ℝ) ^ 2 ≤ (2 * r_real) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr2 2
    have h2 : (2 * r_real) ^ 2 =
        (4 : ℝ) * 4096 * 4096 * (ρ' ^ 4 * Real.sqrt ε / (ε ^ 3 * Real.sqrt ε)) * L ^ 4 := by
      dsimp only [r_real]
      field_simp [hε0.ne', hsqrt_pos.ne']
      rw [show (Real.sqrt ε) ^ 2 = ε from Real.sq_sqrt hε0.le]
      ring
    have h3 : ρ' ^ 4 * Real.sqrt ε ≤ ρ' ^ 5 := by
      rw [show ρ' ^ 5 = ρ' ^ 4 * ρ' by ring]
      exact mul_le_mul_of_nonneg_left hsqrt_lt_ρ'.le (by positivity)
    have h4 : L ^ 4 ≤ L ^ 5 := by
      rw [show L ^ 5 = L ^ 4 * L by ring]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    have h5 : (ρ' ^ 4 * Real.sqrt ε / (ε ^ 3 * Real.sqrt ε)) * L ^ 4 ≤
        (ρ' ^ 5 / (ε ^ 3 * Real.sqrt ε)) * L ^ 5 :=
      mul_le_mul (div_le_div_of_nonneg_right h3 (by positivity)) h4 (by positivity) (by positivity)
    calc (r_tgt : ℝ) ^ 2 ≤ (2 * r_real) ^ 2 := h1
      _ = (4 : ℝ) * 4096 * 4096 *
            ((ρ' ^ 4 * Real.sqrt ε / (ε ^ 3 * Real.sqrt ε)) * L ^ 4) := by rw [h2]; ring
      _ ≤ (4 : ℝ) * 4096 * 4096 * ((ρ' ^ 5 / (ε ^ 3 * Real.sqrt ε)) * L ^ 5) :=
          mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ = _ := by ring
  have hrs : (r_tgt : ℝ) * (s_tgt : ℝ) ≤
      (4 : ℝ) * 4096 * 16384 * (ρ' ^ 5 / (ε ^ 3 * Real.sqrt ε)) * L ^ 5 := by
    have h1 : (r_tgt : ℝ) * (s_tgt : ℝ) ≤ (2 * r_real) * (2 * s_real) :=
      mul_le_mul hr2 hs2 (Nat.cast_nonneg _) (by positivity)
    have h2 : (2 * r_real) * (2 * s_real) =
        (4 : ℝ) * 4096 * 16384 * (ρ' ^ 5 / (ε ^ 3 * Real.sqrt ε)) * L ^ 5 := by
      dsimp only [r_real, s_real]; ring
    linarith
  have hρ'5 : ρ' ^ 5 ≤ 32 * ρ ^ 5 := by
    have h := pow_le_pow_left₀ hρ'0.le hρ'_lt.le 5
    rw [mul_pow] at h
    norm_num at h
    exact h
  have hL5 : L ^ 5 ≤ 32 * (Real.log (1 / ε)) ^ 5 := by
    have h := pow_le_pow_left₀ hL_pos.le hL_le_2log 5
    rw [mul_pow, show (2 : ℝ) ^ 5 = 32 by norm_num] at h
    exact h
  have hconv : (ρ' ^ 5 / (ε ^ 3 * Real.sqrt ε)) * L ^ 5 ≤
      1024 * ((ρ ^ 5 / ε ^ ((7 : ℝ) / 2)) * (Real.log (1 / ε)) ^ 5) := by
    rw [rpow_seven_halves hε0]
    have h1 : ρ' ^ 5 / (ε ^ 3 * Real.sqrt ε) ≤ (32 * ρ ^ 5) / (ε ^ 3 * Real.sqrt ε) :=
      div_le_div_of_nonneg_right hρ'5 (by positivity)
    have h2 := mul_le_mul h1 hL5 (by positivity) (by positivity)
    have h3 : (32 * ρ ^ 5 / (ε ^ 3 * Real.sqrt ε)) * (32 * (Real.log (1 / ε)) ^ 5) =
        1024 * ((ρ ^ 5 / (ε ^ 3 * Real.sqrt ε)) * (Real.log (1 / ε)) ^ 5) := by ring
    linarith
  have hsum : (r_tgt : ℝ) ^ 2 + (r_tgt : ℝ) * (s_tgt : ℝ) ≤
      (4 : ℝ) * 4096 * (4096 + 16384) * ((ρ' ^ 5 / (ε ^ 3 * Real.sqrt ε)) * L ^ 5) := by
    linarith
  calc (r_tgt : ℝ) ^ 2 + (r_tgt : ℝ) * (s_tgt : ℝ)
      ≤ (4 : ℝ) * 4096 * (4096 + 16384) * ((ρ' ^ 5 / (ε ^ 3 * Real.sqrt ε)) * L ^ 5) := hsum
    _ ≤ (4 : ℝ) * 4096 * (4096 + 16384) *
          (1024 * ((ρ ^ 5 / ε ^ ((7 : ℝ) / 2)) * (Real.log (1 / ε)) ^ 5)) :=
        mul_le_mul_of_nonneg_left hconv (by norm_num)
    _ = _ := by ring

/-- Trivial-regime observation (`main.tex:239 & 1081`): whenever `1 / 2 ≤ ε`, no graph on `Fin n`
is `ε`-far from `HasRhoIndepSet ρ` (`0 < ρ ≤ 1`), so `graphQueryComplexity` is `0`. -/
theorem indepSet_query_complexity_of_ge_half (n : ℕ) {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hε : (1 / 2 : ℝ) ≤ ε) :
    graphQueryComplexity n (HasRhoIndepSet ρ) ε = 0 := by
  have hnofar : ∀ G : SimpleGraph (Fin n), ¬ IsFar G (HasRhoIndepSet ρ) ε := by
    intro G hfar
    have ⟨_, _, _, hρ'1, hεlt, _, _, _⟩ := rhoFar_basic hρ0 hρ1 (by linarith) hfar
    have hsq : ((Nat.ceil (ρ * (Fintype.card (Fin n) : ℝ)) : ℝ) /
        (Fintype.card (Fin n) : ℝ)) ^ 2 ≤ 1 := by nlinarith
    linarith
  have htester :
      IsTwoSidedGraphTester (pure true : Tester n) (HasRhoIndepSet ρ) ε (1 / 8) (1 / 4) 0 :=
    { queryBounded := .pure _ _
      zero_le_c0 := by norm_num
      c0_lt_c1 := by norm_num
      c1_le_one := by norm_num
      accept := fun G _ => by
        rw [acceptProb_eq, OracleComp.evalWith_pure]
        simp only [PMF.pure_apply_self, ENNReal.toReal_one]
        norm_num
      reject := fun G hfar => (hnofar G hfar).elim }
  exact Nat.eq_zero_of_le_zero (graphQueryComplexity_le (pure true) htester)

/-- **Theorem 4 (`thm:cliques-queries`, precise formulation, `main.tex:234-237 & 1071-1077`)**:
there exists an absolute constant `C > 0` such that for every `n : ℕ`, `0 < ρ ≤ 1`, and
`0 < ε ≤ 1 / 2`, the query complexity of `ε`-testing `HasRhoIndepSet ρ` on `n`-vertex graphs is at
most `C * (ρ ^ 5 / ε ^ (7 / 2)) * (Real.log (1 / ε)) ^ 5`. -/
theorem indepSet_query_complexity :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (ρ ε : ℝ), 0 < ρ → ρ ≤ 1 → 0 < ε → ε ≤ 1 / 2 →
        (graphQueryComplexity n (HasRhoIndepSet ρ) ε : ℝ) ≤
          C * (ρ ^ 5 / ε ^ ((7 : ℝ) / 2)) * (Real.log (1 / ε)) ^ 5 := by
  refine ⟨(4 : ℝ) * 4096 * (4096 + 16384) * 1024, by norm_num,
    fun n ρ ε hρ0 hρ1 hε0 hε_half => ?_⟩
  have hlogε_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hrhs_nn : 0 ≤ ((4 : ℝ) * 4096 * (4096 + 16384) * 1024) *
      (ρ ^ 5 / ε ^ ((7 : ℝ) / 2)) * (Real.log (1 / ε)) ^ 5 := by
    have : 0 < ε ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
    positivity
  by_cases hex_far : ∃ G₀ : SimpleGraph (Fin n), IsFar G₀ (HasRhoIndepSet ρ) ε
  · rcases hex_far with ⟨G₀, hfar₀⟩
    set M := Nat.ceil (ρ * (n : ℝ))
    set ρ' : ℝ := (M : ℝ) / (n : ℝ)
    set L : ℝ := Real.log (2 * ρ' / ε)
    have ⟨hM2, hMn, hρle, hρ'1, hεlt, _, hLgt, _⟩ := rhoFar_basic hρ0 hρ1 hε0 hfar₀
    rw [Fintype.card_fin] at hM2 hMn hρle hρ'1 hεlt hLgt
    change 2 ≤ M at hM2; change M ≤ n at hMn; change ρ ≤ ρ' at hρle
    change ρ' ≤ 1 at hρ'1; change ε < ρ' ^ 2 / 2 at hεlt; change (1.375 : ℝ) < L at hLgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρle
    have hρ'_lt_2ρ : ρ' < 2 * ρ := by
      have hM_lt : (M : ℝ) < ρ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      have h2ρn : (M : ℝ) < 2 * ρ * (n : ℝ) := by linarith
      dsimp only [ρ']
      rw [div_lt_iff₀ hn_pos]; linarith
    set r_tgt := Nat.ceil ((4096 : ℝ) * (ρ' ^ 2 / (ε * Real.sqrt ε)) * L ^ 2)
    set s_tgt := Nat.ceil ((16384 : ℝ) * (ρ' ^ 3 / ε ^ 2) * L ^ 3)
    have hbudget := query_budget_bound hρ0 hρ'_pos hρ'1 hρ'_lt_2ρ hε0 hε_half hεlt hLgt
    by_cases hnr : n ≤ r_tgt
    · have htester : IsTwoSidedGraphTester (exactIndepSetTester n ρ) (HasRhoIndepSet ρ) ε
          (1 / 8) (1 / 4) (n.choose 2) :=
        { queryBounded := isQueryBounded_exactIndepSetTester n ρ
          zero_le_c0 := by norm_num
          c0_lt_c1 := by norm_num
          c1_le_one := by norm_num
          accept := fun G hG => by
            rw [acceptProb_exactIndepSetTester_of_pos n ρ hG]; norm_num
          reject := fun G hfar => by
            have hnot : ¬ HasRhoIndepSet ρ G := fun hG =>
              not_isFar_of_property hG hε0.le hfar
            rw [acceptProb_exactIndepSetTester_of_neg n ρ hnot]; norm_num }
      have hq_le : graphQueryComplexity n (HasRhoIndepSet ρ) ε ≤ n.choose 2 :=
        graphQueryComplexity_le _ htester
      have hch_le : n.choose 2 ≤ r_tgt * r_tgt := by
        have h1 : n.choose 2 ≤ n * n := by
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
        exact h1.trans (Nat.mul_le_mul hnr hnr)
      have hq_r : (graphQueryComplexity n (HasRhoIndepSet ρ) ε : ℝ) ≤ (r_tgt : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast hq_le.trans hch_le
      have hnn : 0 ≤ (r_tgt : ℝ) * (s_tgt : ℝ) := by positivity
      linarith
    · push Not at hnr
      set s := min n s_tgt
      have hsn : s ≤ n := min_le_left n s_tgt
      have hs_le_tgt : s ≤ s_tgt := min_le_right n s_tgt
      have htester : IsTwoSidedGraphTester
          (indepSetStarTester n r_tgt s hnr.le hsn (Nat.floor (ρ' * (r_tgt : ℝ)))
            (Nat.floor (ρ' * (s : ℝ))))
          (HasRhoIndepSet ρ) ε (1 / 8) (1 / 4) (r_tgt.choose 2 + r_tgt * s) :=
        { queryBounded := isQueryBounded_indepSetStarTester n r_tgt s hnr.le hsn _ _
          zero_le_c0 := by norm_num
          c0_lt_c1 := by norm_num
          c1_le_one := by norm_num
          accept := fun G hG =>
            indepSetStarTester_completeness hnr.le hsn (show 0 < n by omega) hG
          reject := fun G hfar =>
            indepSetStarTester_soundness hρ0 hρ1 hε0 hε_half hfar rfl rfl hnr hsn }
      have hq_le : graphQueryComplexity n (HasRhoIndepSet ρ) ε ≤ r_tgt.choose 2 + r_tgt * s :=
        graphQueryComplexity_le _ htester
      have hch_le : r_tgt.choose 2 ≤ r_tgt * r_tgt := by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left r_tgt (Nat.sub_le r_tgt 1))
      have hq_nat : r_tgt.choose 2 + r_tgt * s ≤ r_tgt * r_tgt + r_tgt * s_tgt :=
        Nat.add_le_add hch_le (Nat.mul_le_mul_left r_tgt hs_le_tgt)
      have hq_r : (graphQueryComplexity n (HasRhoIndepSet ρ) ε : ℝ) ≤
          (r_tgt : ℝ) ^ 2 + (r_tgt : ℝ) * (s_tgt : ℝ) := by
        rw [sq]; exact_mod_cast hq_le.trans hq_nat
      exact hq_r.trans hbudget
  · push Not at hex_far
    have htester : IsTwoSidedGraphTester (pure true : Tester n) (HasRhoIndepSet ρ) ε
        (1 / 8) (1 / 4) 0 :=
      { queryBounded := .pure _ _
        zero_le_c0 := by norm_num
        c0_lt_c1 := by norm_num
        c1_le_one := by norm_num
        accept := fun G _ => by
          rw [acceptProb_eq, OracleComp.evalWith_pure]
          simp only [PMF.pure_apply_self, ENNReal.toReal_one]
          norm_num
        reject := fun G hfar => (hex_far G hfar).elim }
    have hq0 : graphQueryComplexity n (HasRhoIndepSet ρ) ε = 0 :=
      Nat.eq_zero_of_le_zero (graphQueryComplexity_le (pure true) htester)
    rw [hq0, Nat.cast_zero]
    exact hrhs_nn

end Theorem4

end Papers.arxiv_2403_18777
