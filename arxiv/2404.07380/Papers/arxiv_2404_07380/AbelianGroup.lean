module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Jaber, Shachar Lovett, Anthony
   Ostuni, "Strong Bounds for Skew-Corner-Free Sets", arXiv:2404.07380,
   https://arxiv.org/abs/2404.07380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BohrConvolution
public import PaperLib.Combinatorics.Additive.RegularBohr
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2404_07380.Defs

import PaperLib.Combinatorics.Additive.AlmostPeriodicity
import PaperLib.Combinatorics.Additive.BohrDilationBound
import PaperLib.Combinatorics.Additive.BourgainRegularBohr
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2404_07380.AbelianUnbalance
import Papers.arxiv_2404_07380.Sifting

/-!
# Bohr Robust Witnesses, Density Increment, and Structure vs. Pseudorandomness

Formalizes Sections 4.2.3–4.2.4 (`ostuni_2025.tex`, lines 746–760 and 994–1112) of
`arXiv:2404.07380` for regular Bohr sets in finite additive abelian groups `G`:

- `Papers.arxiv_2404_07380.bohr_robust_witness` (`cor:robust_witness_int`): proved under
  standard Lean axioms via `exists_sifted_subsets_diagConvSum` with `μ_{M₁} ∗ μ_{M₂}` and no
  extra ambient-sumset hypothesis.
- `Papers.arxiv_2404_07380.bohr_robust_witness_of_symm`: symmetric-set corollary (`-B = B`)
  giving `μ_{M₁} ∘ μ_{M₂}` directly.
- `Papers.arxiv_2404_07380.robust_witness_int_nonsym_counterexample`: `ZMod 5` sharpness
  counterexample showing that `μ_{M₁} ∘ μ_{M₂}` fails without `-B = B`.
- `Papers.arxiv_2404_07380.bohr_density_increment` (`cor:density_increment`): translated
  Bohr almost periodicity depending on `AddChar.bohrAlmostPeriodicity_pillar`.
- `Papers.arxiv_2404_07380.bohr_struc_vs_pseudo` (`thm:strucvspseudo`): structure vs.
  pseudorandomness dichotomy depending on `AddChar.bohrAlmostPeriodicity_pillar`.

## Source correspondence

- Corollary `\label{cor:robust_witness_int}` (`ostuni_2025.tex:998-1016`): `bohr_robust_witness`,
  `bohr_robust_witness_of_symm`, `robust_witness_int_nonsym_counterexample`.
- Corollary `\label{cor:density_increment}` (`ostuni_2025.tex:1039-1060`):
  `bohr_density_increment`.
- Theorem `\label{thm:strucvspseudo}` (`ostuni_2025.tex:750-760, 1066-1112`):
  `bohr_struc_vs_pseudo`.

## Formalization notes

In `cor:robust_witness_int` (`ostuni_2025.tex:998-1012`), the `L^p` hypothesis uses
`μ_B ∗ μ_{B'}` while the printed conclusion writes `μ_{M₁} ∘ μ_{M₂}` without assuming `-B = B`;
`bohr_robust_witness` proves the general result with `μ_{M₁} ∗ μ_{M₂}`,
`bohr_robust_witness_of_symm` recovers `μ_{M₁} ∘ μ_{M₂}` under `-B = B`, and
`robust_witness_int_nonsym_counterexample` shows on `ZMod 5` that `μ_{M₁} ∘ μ_{M₂}` fails for
non-symmetric `B`. `bohr_struc_vs_pseudo` pairs `bohr_nonuniform`, `bohr_unbalancing` (`ε / 2`),
`bohr_robust_witness_of_symm` (`ε / 32`), and `bohr_density_increment` (`ε / 64`) so that
`(1 - ε / 64) ^ 2 * (1 + ε / 16) ≥ 1 + ε / 80`.
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07380

/-! ### Localized Robust Witnesses on Bohr Sets (`cor:robust_witness_int`) -/

section RobustWitnessBohr

private lemma mem_neg_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {y : G} : y ∈ -B ↔ -y ∈ B := by
  rw [Finset.mem_neg]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, neg_neg]; exact hz, fun hy ↦ ⟨-y, hy, neg_neg y⟩⟩

private lemma expectLpNormWeighted_diagConvSum_le_two_pow {G : Type*} [AddCommGroup G] [Fintype G]
    {R C : Finset G} (hR : R.Nonempty) (hC : C.Nonempty) {d : ℝ}
    (col : G → Finset G)
    (hsum : (2 : ℝ) ^ (-d) * (#R : ℝ) * (#C : ℝ) ≤ ∑ g ∈ C, (#(col g) : ℝ))
    {ν : G → ℝ} (hν : IsProbDist ν) {p : ℕ} (hp : 1 ≤ p) :
    expectLpNormWeighted ν p (normalizedDensity (diagConvSum col C)) ≤
      (2 : ℝ) ^ d * ((Fintype.card G : ℝ) / (#R : ℝ)) := by
  have hG_ne : Nonempty G := ⟨0⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < #R := Nat.cast_pos.mpr hR.card_pos
  have hC_pos : (0 : ℝ) < #C := Nat.cast_pos.mpr hC.card_pos
  let S_col : ℝ := ∑ g ∈ C, (#(col g) : ℝ)
  have hS_pos : 0 < S_col := lt_of_lt_of_le (by positivity) hsum
  have hcs : S_col ^ 2 ≤ (#C : ℝ) * ∑ g ∈ C, (#(col g) : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq (s := C) (f := fun g ↦ (#(col g) : ℝ))
  have hE_ge : S_col ^ 2 / ((#C : ℝ) * (Fintype.card G : ℝ) ^ 2) ≤
      𝔼 z : G, diagConvSum col C z := by
    rw [expect_diagConvSum]; simp_rw [div_pow, ← Finset.sum_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc S_col ^ 2 * (Fintype.card G : ℝ) ^ 2
        ≤ ((#C : ℝ) * ∑ g ∈ C, (#(col g) : ℝ) ^ 2) * (Fintype.card G : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = (∑ g ∈ C, (#(col g) : ℝ) ^ 2) * ((#C : ℝ) * (Fintype.card G : ℝ) ^ 2) := by ring
  have hE_pos : 0 < 𝔼 z : G, diagConvSum col C z := lt_of_lt_of_le (by positivity) hE_ge
  refine expectLpNormWeighted_le_of_forall_le hν hp (by positivity) fun y _ ↦ ?_
  rw [abs_of_nonneg (normalizedDensity_nonneg (diagConvSum_nonneg col C) y)]
  have hf_le : diagConvSum col C y ≤ S_col / (Fintype.card G : ℝ) := by
    rw [diagConvSum_apply]
    calc ∑ g ∈ C, diffConv (indicatorFun (col g)) (indicatorFun (col g)) y
        ≤ ∑ g ∈ C, (#(col g) : ℝ) / (Fintype.card G : ℝ) :=
          Finset.sum_le_sum fun g _ ↦ by
            rw [diffConv_apply, ← expect_indicatorFun (col g)]
            exact Finset.expect_le_expect fun z _ ↦
              mul_le_of_le_one_right (indicatorFun_nonneg _ _) (indicatorFun_le_one _ _)
      _ = S_col / (Fintype.card G : ℝ) := by rw [← Finset.sum_div]
  have hnd_le : normalizedDensity (diagConvSum col C) y ≤
      ((#C : ℝ) * (Fintype.card G : ℝ)) / S_col := by
    rw [normalizedDensity_apply, div_le_div_iff₀ hE_pos hS_pos]
    calc diagConvSum col C y * S_col
        ≤ (S_col / (Fintype.card G : ℝ)) * S_col := mul_le_mul_of_nonneg_right hf_le hS_pos.le
      _ = ((#C : ℝ) * (Fintype.card G : ℝ)) *
            (S_col ^ 2 / ((#C : ℝ) * (Fintype.card G : ℝ) ^ 2)) := by
          field_simp [hC_pos.ne', hG_pos.ne']
      _ ≤ ((#C : ℝ) * (Fintype.card G : ℝ)) * (𝔼 z : G, diagConvSum col C z) :=
          mul_le_mul_of_nonneg_left hE_ge (by positivity)
  have hS_bound : ((#C : ℝ) * (Fintype.card G : ℝ)) / S_col ≤
      (2 : ℝ) ^ d * ((Fintype.card G : ℝ) / (#R : ℝ)) := by
    rw [div_le_iff₀ hS_pos]
    have h2d_pos' : (0 : ℝ) < (2 : ℝ) ^ d := Real.rpow_pos_of_pos zero_lt_two _
    calc (#C : ℝ) * (Fintype.card G : ℝ)
        = (2 : ℝ) ^ d * ((Fintype.card G : ℝ) / (#R : ℝ)) *
            ((2 : ℝ) ^ (-d) * (#R : ℝ) * (#C : ℝ)) := by
          rw [Real.rpow_neg zero_le_two d]; field_simp [h2d_pos'.ne', hR_pos.ne']
      _ ≤ (2 : ℝ) ^ d * ((Fintype.card G : ℝ) / (#R : ℝ)) * S_col :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  exact hnd_le.trans hS_bound

private lemma diffConv_normalizedIndicator_neg_left {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (B₁ B₂ : Finset G) :
    diffConv (normalizedIndicator (-B₁)) (normalizedIndicator B₂) =
      expectConv (normalizedIndicator B₁) (normalizedIndicator B₂) := by
  ext x; rw [diffConv_apply, expectConv_apply]
  refine Fintype.expect_equiv (Equiv.neg G) _ _ fun y ↦ ?_
  simp only [Equiv.neg_apply, sub_neg_eq_add]; congr 1
  by_cases hy : -y ∈ B₁
  · rw [normalizedIndicator_eq_of_mem (mem_neg_iff.mpr hy),
      normalizedIndicator_eq_of_mem hy, Finset.card_neg]
  · rw [normalizedIndicator_eq_zero_of_notMem (fun h ↦ hy (mem_neg_iff.mp h)),
      normalizedIndicator_eq_zero_of_notMem hy]

/-- **Bohr localized robust witness** (`cor:robust_witness_int`, `ostuni_2025.tex:998-1016`):
given `ε ∈ (0, 1)`, nonempty sets `R, C, B, B' ⊆ G`, subsets `col g ⊆ R` (`g ∈ C`) with
`∑_{g ∈ C} |col g| ≥ 2^{-d} |R| |C|`, and `‖μ_f‖_{p(μ_B ∗ μ_{B'})} ≥ (1 + ε) |G| / |R|`,
there exist nonempty `M₁ ⊆ B` and `M₂ ⊆ B'` with `⟨μ_{M₁} ∗ μ_{M₂}, 1_S⟩ ≥ 1 - ε / 4` and
`min(|M₁|/|B|, |M₂|/|B'|) ≥ 2^{-C_w d p}` on
`S = {x : μ_f(x) > (1 - ε / 2) ‖μ_f‖_{p(μ_B ∗ μ_{B'})}}`. Proved under standard Lean axioms. -/
theorem bohr_robust_witness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_w : ℕ, 0 < C_w ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {R C B B' : Finset G}, R.Nonempty → C.Nonempty → B.Nonempty → B'.Nonempty →
      ∀ {d : ℝ}, 0 ≤ d →
      ∀ (col : G → Finset G), (∀ g ∈ C, col g ⊆ R) →
      (2 : ℝ) ^ (-d) * (#R : ℝ) * (#C : ℝ) ≤ ∑ g ∈ C, (#(col g) : ℝ) →
      ∀ {p : ℕ}, 1 ≤ p →
      (1 + ε) * ((Fintype.card G : ℝ) / (#R : ℝ)) ≤
        expectLpNormWeighted (expectConv (normalizedIndicator B) (normalizedIndicator B')) p
          (normalizedDensity (diagConvSum col C)) →
      let ν := expectConv (normalizedIndicator B) (normalizedIndicator B')
      let f := diagConvSum col C
      let S := Finset.univ.filter fun x : G ↦
        (1 - ε / 2) * expectLpNormWeighted ν p (normalizedDensity f) < normalizedDensity f x
      ∃ M₁ ⊆ B, ∃ M₂ ⊆ B', M₁.Nonempty ∧ M₂.Nonempty ∧
        1 - ε / 4 ≤ expectInner (expectConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun S) ∧
        (2 : ℝ) ^ (-(C_w : ℝ) * d * (p : ℝ)) ≤
          min ((#M₁ : ℝ) / (#B : ℝ)) ((#M₂ : ℝ) / (#B' : ℝ)) := by
  obtain ⟨C_w, hCw0, hSift⟩ := exists_sifted_subsets_diagConvSum
    (show 0 < ε / 2 by linarith) (show ε / 2 < 1 by linarith)
    (show 0 < ε / 4 by linarith) (show ε / 4 < 1 by linarith)
  refine ⟨C_w, hCw0, ?_⟩
  intro G _ _ _ R C B B' hR _ hB hB' d _ col _ hsum p hp hL
  have hG_ne : Nonempty G := ⟨0⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < #R := Nat.cast_pos.mpr hR.card_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d_gen : ℝ := d + Real.log ((Fintype.card G : ℝ) / (#R : ℝ)) / Real.log 2
  have h2_dgen : (2 : ℝ) ^ (-d_gen) = (2 : ℝ) ^ (-d) * ((#R : ℝ) / (Fintype.card G : ℝ)) := by
    have hlog_eq : (2 : ℝ) ^ (Real.log ((Fintype.card G : ℝ) / (#R : ℝ)) / Real.log 2) =
        (Fintype.card G : ℝ) / (#R : ℝ) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      have harg : Real.log 2 * (Real.log ((Fintype.card G : ℝ) / (#R : ℝ)) / Real.log 2) =
          Real.log ((Fintype.card G : ℝ) / (#R : ℝ)) := by field_simp [hlog2_pos.ne']
      rw [harg, Real.exp_log (div_pos hG_pos hR_pos)]
    rw [show -d_gen = -d + -(Real.log ((Fintype.card G : ℝ) / (#R : ℝ)) / Real.log 2) by
      dsimp only [d_gen]; ring]
    rw [Real.rpow_add zero_lt_two,
      Real.rpow_neg zero_le_two (Real.log ((Fintype.card G : ℝ) / (#R : ℝ)) / Real.log 2),
      hlog_eq, inv_div]
  have hcol_gen : (2 : ℝ) ^ (-d_gen) * (Fintype.card G : ℝ) * (#C : ℝ) ≤
      ∑ g ∈ C, (#(col g) : ℝ) := by
    rw [h2_dgen]
    have heq : (2 : ℝ) ^ (-d) * ((#R : ℝ) / (Fintype.card G : ℝ)) * (Fintype.card G : ℝ) *
        (#C : ℝ) = (2 : ℝ) ^ (-d) * (#R : ℝ) * (#C : ℝ) := by field_simp [hG_pos.ne']
    rwa [heq]
  have hconv_eq := diffConv_normalizedIndicator_neg_left B B'
  have hLp_pos : 0 < expectLpNormWeighted
      (diffConv (normalizedIndicator (-B)) (normalizedIndicator B')) p
      (normalizedDensity (diagConvSum col C)) := by
    rw [hconv_eq]; exact lt_of_lt_of_le (by positivity) hL
  obtain ⟨M₁', hM₁'_sub, M₂, hM₂_sub, hM₁'_ne, hM₂_ne, hS_in, hM_dens⟩ :=
    hSift (B₁ := -B) (B₂ := B') (C_idx := C) (col := col) (d := d_gen)
      hB.neg hB' hcol_gen hp hLp_pos
  let M₁ : Finset G := -M₁'
  have hM₁_sub : M₁ ⊆ B := fun x hx ↦ by
    have hnx : -x ∈ -B := hM₁'_sub (mem_neg_iff.mp hx)
    rwa [mem_neg_iff, neg_neg] at hnx
  have hM₁_conv : diffConv (normalizedIndicator M₁') (normalizedIndicator M₂) =
      expectConv (normalizedIndicator M₁) (normalizedIndicator M₂) := by
    rw [← neg_neg M₁']; exact diffConv_normalizedIndicator_neg_left M₁ M₂
  refine ⟨M₁, hM₁_sub, M₂, hM₂_sub, hM₁'_ne.neg, hM₂_ne, ?_, ?_⟩
  · simpa only [hconv_eq, hM₁_conv] using hS_in
  · have hbase : (2 : ℝ) ^ (-d) ≤ (2 : ℝ) ^ (-d_gen) *
        expectLpNormWeighted (diffConv (normalizedIndicator (-B)) (normalizedIndicator B')) p
          (normalizedDensity (diagConvSum col C)) := by
      rw [h2_dgen, hconv_eq]
      calc (2 : ℝ) ^ (-d)
          ≤ (2 : ℝ) ^ (-d) * (1 + ε) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = (2 : ℝ) ^ (-d) * ((#R : ℝ) / (Fintype.card G : ℝ)) *
              ((1 + ε) * ((Fintype.card G : ℝ) / (#R : ℝ))) := by
            field_simp [hG_pos.ne', hR_pos.ne']
        _ ≤ (2 : ℝ) ^ (-d) * ((#R : ℝ) / (Fintype.card G : ℝ)) *
              expectLpNormWeighted (expectConv (normalizedIndicator B) (normalizedIndicator B')) p
                (normalizedDensity (diagConvSum col C)) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
    have hpow : (2 : ℝ) ^ (-(C_w : ℝ) * d * (p : ℝ)) ≤
        ((2 : ℝ) ^ (-d_gen) *
          expectLpNormWeighted (diffConv (normalizedIndicator (-B)) (normalizedIndicator B')) p
            (normalizedDensity (diagConvSum col C))) ^ (C_w * p) := by
      calc (2 : ℝ) ^ (-(C_w : ℝ) * d * (p : ℝ))
          = (2 : ℝ) ^ ((-d) * ((C_w * p : ℕ) : ℝ)) := by congr 1; push_cast; ring
        _ = ((2 : ℝ) ^ (-d)) ^ (C_w * p) := by
            rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase (C_w * p)
    have hcard : (#M₁ : ℝ) = (#M₁' : ℝ) ∧ (#B : ℝ) = (#(-B) : ℝ) := by
      simp only [M₁, Finset.card_neg, and_self]
    rw [hcard.1, hcard.2]
    exact hpow.trans hM_dens

/-- **Symmetric Bohr localized robust witness** (`cor:robust_witness_int`,
`ostuni_2025.tex:998-1016`): when `-B = B` (for example, any Bohr set `B = C'.toFinset`),
negating `M₁` in `bohr_robust_witness` yields nonempty `M₁ ⊆ B` and `M₂ ⊆ B'` with
`⟨μ_{M₁} ∘ μ_{M₂}, 1_S⟩ ≥ 1 - ε / 4` and `min(|M₁|/|B|, |M₂|/|B'|) ≥ 2^{-C_w d p}`.
Proved under standard Lean axioms. -/
theorem bohr_robust_witness_of_symm {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_w : ℕ, 0 < C_w ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {R C B B' : Finset G}, R.Nonempty → C.Nonempty → B.Nonempty → B'.Nonempty →
      -B = B →
      ∀ {d : ℝ}, 0 ≤ d →
      ∀ (col : G → Finset G), (∀ g ∈ C, col g ⊆ R) →
      (2 : ℝ) ^ (-d) * (#R : ℝ) * (#C : ℝ) ≤ ∑ g ∈ C, (#(col g) : ℝ) →
      ∀ {p : ℕ}, 1 ≤ p →
      (1 + ε) * ((Fintype.card G : ℝ) / (#R : ℝ)) ≤
        expectLpNormWeighted (expectConv (normalizedIndicator B) (normalizedIndicator B')) p
          (normalizedDensity (diagConvSum col C)) →
      let ν := expectConv (normalizedIndicator B) (normalizedIndicator B')
      let f := diagConvSum col C
      let S := Finset.univ.filter fun x : G ↦
        (1 - ε / 2) * expectLpNormWeighted ν p (normalizedDensity f) < normalizedDensity f x
      ∃ M₁ ⊆ B, ∃ M₂ ⊆ B', M₁.Nonempty ∧ M₂.Nonempty ∧
        1 - ε / 4 ≤ expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun S) ∧
        (2 : ℝ) ^ (-(C_w : ℝ) * d * (p : ℝ)) ≤
          min ((#M₁ : ℝ) / (#B : ℝ)) ((#M₂ : ℝ) / (#B' : ℝ)) := by
  obtain ⟨C_w, hCw0, hWit⟩ := bohr_robust_witness hε0 hε1
  refine ⟨C_w, hCw0, ?_⟩
  intro G _ _ _ R C B B' hR hC hB hB' hB_sym d hd col hsub hsum p hp hL
  obtain ⟨M₁, hM₁, M₂, hM₂, hM₁_ne, hM₂_ne, hS_in, hM_dens⟩ :=
    hWit hR hC hB hB' hd col hsub hsum hp hL
  have hneg_sub : -M₁ ⊆ B := fun x hx ↦ by
    have hnx : -x ∈ B := hM₁ (mem_neg_iff.mp hx)
    rw [← hB_sym]; exact mem_neg_iff.mpr hnx
  refine ⟨-M₁, hneg_sub, M₂, hM₂, hM₁_ne.neg, hM₂_ne, ?_, ?_⟩
  · rwa [diffConv_normalizedIndicator_neg_left M₁ M₂]
  · simpa only [Finset.card_neg] using hM_dens

/-- **Sharpness counterexample for non-symmetric `B`** (`cor:robust_witness_int`,
`ostuni_2025.tex:998-1012`): on `G = ZMod 5` with `R = univ`, `C = {0}`, `col _ = {0, 2}`,
`B = {1}`, `B' = {2}`, `ε = 1 / 8`, `p = 1`, and `d = log₂(5 / 2)`, all hypotheses of
`cor:robust_witness_int` hold, yet no subsets `M₁ ⊆ B` and `M₂ ⊆ B'` satisfy
`1 - ε / 4 ≤ ⟨μ_{M₁} ∘ μ_{M₂}, 1_S⟩`. Thus the conclusion requires either `μ_{M₁} ∗ μ_{M₂}`
(`bohr_robust_witness`) or symmetry `-B = B` (`bohr_robust_witness_of_symm`). -/
theorem robust_witness_int_nonsym_counterexample :
    let R : Finset (ZMod 5) := Finset.univ
    let C : Finset (ZMod 5) := {0}
    let col : ZMod 5 → Finset (ZMod 5) := fun _ ↦ {0, 2}
    let B : Finset (ZMod 5) := {1}
    let B' : Finset (ZMod 5) := {2}
    let ε : ℝ := 1 / 8
    let d : ℝ := Real.log (5 / 2 : ℝ) / Real.log 2
    let ν := expectConv (normalizedIndicator B) (normalizedIndicator B')
    let f := diagConvSum col C
    let S := Finset.univ.filter fun x : ZMod 5 ↦
      (1 - ε / 2) * expectLpNormWeighted ν 1 (normalizedDensity f) < normalizedDensity f x
    R.Nonempty ∧ C.Nonempty ∧ B.Nonempty ∧ B'.Nonempty ∧
      0 < ε ∧ ε < 1 ∧ 0 < d ∧ (∀ g ∈ C, col g ⊆ R) ∧
      (2 : ℝ) ^ (-d) * (#R : ℝ) * (#C : ℝ) = ∑ g ∈ C, (#(col g) : ℝ) ∧
      (1 + ε) * ((Fintype.card (ZMod 5) : ℝ) / (#R : ℝ)) ≤
        expectLpNormWeighted ν 1 (normalizedDensity f) ∧
      ∀ M₁ ⊆ B, ∀ M₂ ⊆ B',
        ¬ (1 - ε / 4 ≤ expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun S)) := by
  intro R C col B B' ε d ν f S
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_pos : 0 < d := div_pos (Real.log_pos (by norm_num)) hlog2
  have h2d : (2 : ℝ) ^ (-d) = 2 / 5 := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_def_of_pos zero_lt_two]
    have harg : Real.log 2 * d = Real.log (5 / 2 : ℝ) := by dsimp only [d]; field_simp [hlog2.ne']
    rw [harg, Real.exp_log (by norm_num)]; norm_num
  have hR_card : (#R : ℝ) = 5 := by simp [R]
  have hC_card : (#C : ℝ) = 1 := by simp [C]
  have hcol_card : #({0, 2} : Finset (ZMod 5)) = 2 := by decide
  have hsum_eq : ∑ g ∈ C, (#(col g) : ℝ) = 2 := by
    simp only [C, Finset.sum_singleton, col, hcol_card]; norm_num
  have hEf : 𝔼 z : ZMod 5, f z = 4 / 25 := by
    dsimp only [f]; rw [expect_diagConvSum]
    simp only [C, Finset.sum_singleton, col, hcol_card, ZMod.card]; norm_num
  have hf_val : ∀ x : ZMod 5,
      f x = (∑ y : ZMod 5, indicatorFun ({0, 2} : Finset (ZMod 5)) y *
        indicatorFun ({0, 2} : Finset (ZMod 5)) (x + y)) / 5 := fun x ↦ by
    dsimp only [f, C, col]; rw [diagConvSum_apply, Finset.sum_singleton, diffConv_apply,
      Fintype.expect_eq_sum_div_card, ZMod.card]; norm_num
  have hf1 : f 1 = 0 := by
    rw [hf_val 1, Finset.sum_eq_zero fun y _ ↦ ?_, zero_div]
    by_cases hy : y ∈ ({0, 2} : Finset (ZMod 5))
    · have hnot : (1 : ZMod 5) + y ∉ ({0, 2} : Finset (ZMod 5)) := by
        rcases Finset.mem_insert.mp hy with rfl | hy2
        · decide
        · rw [Finset.mem_singleton.mp hy2]; decide
      rw [indicatorFun_eq_zero_of_notMem hnot, mul_zero]
    · rw [indicatorFun_eq_zero_of_notMem hy, zero_mul]
  have hf3 : f 3 = 1 / 5 := by
    rw [hf_val 3, Finset.sum_eq_single (2 : ZMod 5)]
    · have h2 : (2 : ZMod 5) ∈ ({0, 2} : Finset (ZMod 5)) := by decide
      have h32 : (3 : ZMod 5) + 2 ∈ ({0, 2} : Finset (ZMod 5)) := by decide
      rw [indicatorFun_eq_one_of_mem h2, indicatorFun_eq_one_of_mem h32, mul_one]
    · intro y _ hy
      by_cases hy02 : y ∈ ({0, 2} : Finset (ZMod 5))
      · have hy0 : y = 0 := by
          rcases Finset.mem_insert.mp hy02 with h0 | h2
          · exact h0
          · exact absurd (Finset.mem_singleton.mp h2) hy
        subst hy0
        have hnot : (3 : ZMod 5) + 0 ∉ ({0, 2} : Finset (ZMod 5)) := by decide
        rw [indicatorFun_eq_zero_of_notMem hnot, mul_zero]
      · rw [indicatorFun_eq_zero_of_notMem hy02, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnd1 : normalizedDensity f 1 = 0 := by rw [normalizedDensity_apply, hf1, zero_div]
  have hnd3 : normalizedDensity f 3 = 5 / 4 := by
    rw [normalizedDensity_apply, hf3, hEf]; norm_num
  have hν_eq : ∀ x : ZMod 5, ν x = if x = 3 then 5 else 0 := fun x ↦ by
    dsimp only [ν]
    rw [expectConv_apply, Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_eq_single (1 : ZMod 5)]
    · have h1B : (1 : ZMod 5) ∈ B := Finset.mem_singleton_self 1
      rw [normalizedIndicator_eq_of_mem h1B, Finset.card_singleton, ZMod.card]
      by_cases hx : x = 3
      · subst hx
        have h31 : (3 : ZMod 5) - 1 = 2 := by decide
        have h2B' : (2 : ZMod 5) ∈ B' := Finset.mem_singleton_self 2
        rw [h31, normalizedIndicator_eq_of_mem h2B', Finset.card_singleton, ZMod.card]
        norm_num
      · have hnot : x - 1 ∉ B' := fun hm ↦ hx (by
          have h2 : x - 1 = 2 := Finset.mem_singleton.mp hm
          have : x = 2 + 1 := eq_add_of_sub_eq h2
          rw [this]; decide)
        rw [normalizedIndicator_eq_zero_of_notMem hnot, mul_zero, zero_div,
          ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    · intro y _ hy
      have hnot : y ∉ B := fun hm ↦ hy (Finset.mem_singleton.mp hm)
      rw [normalizedIndicator_eq_zero_of_notMem hnot, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLp : expectLpNormWeighted ν 1 (normalizedDensity f) = 5 / 4 := by
    rw [expectLpNormWeighted_def]
    simp only [Nat.cast_one, pow_one, inv_one, Real.rpow_one]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_eq_single (3 : ZMod 5)]
    · rw [hν_eq 3, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hnd3, ZMod.card]; norm_num
    · intro x _ hx; rw [hν_eq x, ite_eq_right_iff.mpr fun h ↦ absurd h hx, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1_notMem_S : (1 : ZMod 5) ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hLp, hnd1, ε]; norm_num
  refine ⟨Finset.univ_nonempty, Finset.singleton_nonempty 0, Finset.singleton_nonempty 1,
    Finset.singleton_nonempty 2, by dsimp only [ε]; norm_num, by dsimp only [ε]; norm_num,
    hd_pos, fun _ _ ↦ Finset.subset_univ _, ?_, ?_, ?_⟩
  · rw [h2d, hR_card, hC_card, hsum_eq]; norm_num
  · rw [hLp, hR_card, ZMod.card]; dsimp only [ε]; norm_num
  · intro M₁ hM₁ M₂ hM₂ hle
    have hinner_zero :
        expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun S) = 0 := by
      rw [expectInner_def, Fintype.expect_eq_sum_div_card]
      have hsum0 : ∑ x : ZMod 5,
          diffConv (normalizedIndicator M₁) (normalizedIndicator M₂) x * indicatorFun S x = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx : x = 1
        · subst hx; rw [indicatorFun_eq_zero_of_notMem h1_notMem_S, mul_zero]
        · have hd0 : diffConv (normalizedIndicator M₁) (normalizedIndicator M₂) x = 0 := by
            rw [diffConv_apply, Fintype.expect_eq_sum_div_card]
            have hysum : ∑ y : ZMod 5,
                normalizedIndicator M₁ y * normalizedIndicator M₂ (x + y) = 0 := by
              refine Finset.sum_eq_zero fun y _ ↦ ?_
              by_cases hy : y = 1
              · subst hy
                have hnot : x + 1 ∉ M₂ := fun hm ↦ hx (by
                  have h2 : x + 1 = 2 := Finset.mem_singleton.mp (hM₂ hm)
                  have : x = 2 - 1 := eq_sub_of_add_eq h2
                  rw [this]; decide)
                rw [normalizedIndicator_eq_zero_of_notMem hnot, mul_zero]
              · have hnot : y ∉ M₁ := fun hm ↦ hy (Finset.mem_singleton.mp (hM₁ hm))
                rw [normalizedIndicator_eq_zero_of_notMem hnot, zero_mul]
            rw [hysum, zero_div]
          rw [hd0, zero_mul]
      rw [hsum0, zero_div]
    rw [hinner_zero] at hle; dsimp only [ε] at hle; norm_num at hle

end RobustWitnessBohr

/-! ### Translated Bohr Density Increment (`cor:density_increment`) -/

section DensityIncrementBohr

private lemma diffConv_normalizedIndicator_vadd_right {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (M₁ M₂ : Finset G) (x w : G) :
    diffConv (normalizedIndicator M₁) (normalizedIndicator (x +ᵥ M₂)) w =
      diffConv (normalizedIndicator M₁) (normalizedIndicator M₂) (w - x) := by
  rw [diffConv_apply, diffConv_apply]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  congr 1
  have hmem : w + y ∈ x +ᵥ M₂ ↔ (w - x) + y ∈ M₂ := by
    rw [Finset.mem_vadd_finset]
    constructor
    · rintro ⟨m, hm, hmeq⟩
      rw [vadd_eq_add] at hmeq
      have heq : (w - x) + y = m := by
        calc (w - x) + y = (w + y) - x := by abel
          _ = (x + m) - x := by rw [hmeq]
          _ = m := by abel
      exact heq ▸ hm
    · intro hm; exact ⟨(w - x) + y, hm, by rw [vadd_eq_add]; abel⟩
  by_cases h : (w - x) + y ∈ M₂
  · rw [normalizedIndicator_eq_of_mem (hmem.mpr h), normalizedIndicator_eq_of_mem h,
      Finset.card_vadd_finset]
  · rw [normalizedIndicator_eq_zero_of_notMem (fun h' ↦ h (hmem.mp h')),
      normalizedIndicator_eq_zero_of_notMem h]

private lemma expectConv_vadd_diffConv_eq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (B M₁ M₂ : Finset G) (x z : G) :
    expectConv (normalizedIndicator B)
        (diffConv (normalizedIndicator M₁) (normalizedIndicator (x +ᵥ M₂))) (z + x) =
      expectConv (normalizedIndicator B)
        (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)) z := by
  rw [expectConv_apply, expectConv_apply]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [diffConv_normalizedIndicator_vadd_right, show z + x - b - x = z - b by abel]

private lemma expectInner_shift_eq {G : Type*} [AddCommGroup G] [Fintype G] (x : G)
    (f g : G → ℝ) :
    expectInner (fun w ↦ f (w + x)) (fun w ↦ g (w + x)) = expectInner f g := by
  rw [expectInner_def, expectInner_def]
  exact Fintype.expect_equiv (Equiv.addRight x) _ _ fun _ ↦ rfl

private lemma mem_vadd_add_right_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (x z : G) : z + x ∈ x +ᵥ S ↔ z ∈ S := by
  rw [Finset.mem_vadd_finset]
  exact ⟨fun ⟨s, hs, hse⟩ ↦ by
      rw [vadd_eq_add] at hse
      exact (add_left_cancel (hse.trans (add_comm z x))) ▸ hs,
    fun hz ↦ ⟨z, hz, by rw [vadd_eq_add, add_comm]⟩⟩

/-- **Translated Bohr density increment** (`cor:density_increment`, `ostuni_2025.tex:1039-1060`):
given regular Bohr sets `C', C'' = C'.dilate σ` with `0 ≤ σ ≤ 1 / (100 * C'.rank)` and
`C'.width ≤ 2`, dense subsets `M₁ ⊆ C'` and `M₂ ⊆ -x +ᵥ C''`, and
`⟨μ_{M₁} ∘ μ_{M₂}, 1_S⟩ ≥ 1 - ε/2`, there exists a regular sub-Bohr set `B ≤ C''` satisfying
the rank and cardinality bounds of
`AddChar.exists_regular_subBohr_expectInner_expectConv_diffConv_ge` and
`⟨μ_B ∗ μ_{M₁} ∘ μ_{M₂}, 1_S⟩ ≥ 1 - ε`. Depends on `AddChar.bohrAlmostPeriodicity_pillar`. -/
theorem bohr_density_increment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {C' C'' : BohrSpec G}, C'.IsRegular → C''.IsRegular →
      (∀ ψ ∈ C'.freq, C'.width ψ ≤ 2) →
      ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ 1 / (100 * (C'.rank : ℝ)) →
      C'' = C'.dilate σ →
      ∀ {d₁ d₂ : ℝ}, 0 ≤ d₁ → 0 ≤ d₂ →
      ∀ (x : G) {M₁ M₂ : Finset G}, M₁ ⊆ C'.toFinset → M₂ ⊆ -x +ᵥ C''.toFinset →
      (2 : ℝ) ^ (-d₁) ≤ (#M₁ : ℝ) / (#C'.toFinset : ℝ) →
      (2 : ℝ) ^ (-d₂) ≤ (#M₂ : ℝ) / (#C''.toFinset : ℝ) →
      ∀ (S : Finset G),
      1 - ε / 2 ≤ expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun S) →
      ∃ B : BohrSpec G, B.IsRegular ∧ B ≤ C'' ∧
        B.rank ≤ C'.rank + ⌈C * d₁ ^ 3 * d₂⌉₊ ∧
        Real.exp (-C * (d₁ ^ 3 * d₂ + (C'.rank : ℝ)) *
          (1 + d₁ + d₂ + Real.log (C'.rank : ℝ))) * (#C''.toFinset : ℝ) ≤
          (#B.toFinset : ℝ) ∧
        1 - ε ≤ expectInner
          (expectConv (normalizedIndicator B.toFinset)
            (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
          (indicatorFun S) := by
  classical
  obtain ⟨C, hC1, hPer⟩ := AddChar.bohrAlmostPeriodicity_pillar (half_pos hε)
  refine ⟨C, hC1, ?_⟩
  intro G _ _ _ C' C'' hC' hC'' hwC' σ hσ0 hσ_le hC''_eq d₁ d₂ hd₁ hd₂ x M₁ M₂
    hM₁ hM₂ hd₁M hd₂M S hinner
  have hrk1 : (1 : ℝ) ≤ C'.rank := Nat.one_le_cast.mpr C'.rank_pos
  have hσ1 : σ ≤ 1 :=
    hσ_le.trans ((div_le_one (by positivity : (0 : ℝ) < 100 * C'.rank)).mpr (by linarith))
  have hC''_le : C'' ≤ C' := by
    rw [hC''_eq]; conv_rhs => rw [← C'.dilate_one]
    exact C'.dilate_le_dilate hσ1
  have hC''_rk : C''.rank = C'.rank := by rw [hC''_eq, C'.dilate_rank]
  let M₂' : Finset G := x +ᵥ M₂
  let S' : Finset G := (x +ᵥ S) ∩ (C'.toFinset + C''.toFinset)
  have hM₂'_sub : M₂' ⊆ C''.toFinset := fun y hy ↦ by
    rcases Finset.mem_vadd_finset.mp hy with ⟨m, hm, rfl⟩
    rcases Finset.mem_vadd_finset.mp (hM₂ hm) with ⟨c, hc, hmc⟩
    rw [vadd_eq_add] at hmc ⊢
    rw [← hmc, add_neg_cancel_left]; exact hc
  have hd₂M' : (2 : ℝ) ^ (-d₂) ≤ (#M₂' : ℝ) / (#C''.toFinset : ℝ) := by
    rwa [Finset.card_vadd_finset x M₂]
  have hsum_sub : C'.toFinset + C''.toFinset ⊆ (C'.dilate (1 + σ)).toFinset := fun y hy ↦ by
    rcases Finset.mem_add.mp hy with ⟨a, ha, b, hb, rfl⟩
    have ha1 : a ∈ (C'.dilate 1).toFinset := by simpa only [C'.dilate_one] using ha
    exact C'.add_dilate_toFinset_subset zero_le_one hσ0
      (Finset.add_mem_add ha1 (hC''_eq ▸ hb))
  have hS'_card : #S' ≤ 2 * #C'.toFinset := by
    have h1 : #S' ≤ #(C'.dilate (1 + σ)).toFinset :=
      Finset.card_le_card (Finset.inter_subset_right.trans hsum_sub)
    have hcard_dil := hC'.card_dilate_add_le hσ0 hσ_le
    have hprod : 1 + 100 * σ * (C'.rank : ℝ) ≤ 2 := by
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 100 * C'.rank)).mp hσ_le
      linarith
    have h2 : (#(C'.dilate (1 + σ)).toFinset : ℝ) ≤ 2 * (#C'.toFinset : ℝ) :=
      hcard_dil.trans (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _))
    exact h1.trans (by exact_mod_cast h2)
  have hsupp_M' : ∀ w : G,
      diffConv (normalizedIndicator M₁) (normalizedIndicator M₂') w ≠ 0 →
        w ∈ C'.toFinset + C''.toFinset := fun w hw ↦ by
    rw [diffConv_apply, Fintype.expect_eq_sum_div_card] at hw
    have hne : ∑ y : G, normalizedIndicator M₁ y * normalizedIndicator M₂' (w + y) ≠ 0 :=
      fun h ↦ hw (by rw [h, zero_div])
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hy1 : y ∈ C'.toFinset := hM₁ (by
      by_contra hn; exact hy (by rw [normalizedIndicator_eq_zero_of_notMem hn, zero_mul]))
    have hy2 : w + y ∈ C''.toFinset := hM₂'_sub (by
      by_contra hn; exact hy (by rw [normalizedIndicator_eq_zero_of_notMem hn, mul_zero]))
    have hnegy : -y ∈ C'.toFinset := (BohrSpec.neg_mem_toFinset_iff).mpr hy1
    simpa only [add_comm (-y) (w + y), add_neg_cancel_right] using
      Finset.add_mem_add hnegy hy2
  have hinner_eq :
      expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂'))
          (indicatorFun S') =
        expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun S) := by
    have h1 :
        expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂'))
            (indicatorFun S') =
          expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂'))
            (indicatorFun (x +ᵥ S)) := by
      rw [expectInner_def, expectInner_def]
      refine Finset.expect_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ C'.toFinset + C''.toFinset
      · congr 1
        have hmem : w ∈ S' ↔ w ∈ x +ᵥ S := by simp only [S', Finset.mem_inter, hw, and_true]
        by_cases hwx : w ∈ x +ᵥ S
        · rw [indicatorFun_eq_one_of_mem (hmem.mpr hwx), indicatorFun_eq_one_of_mem hwx]
        · rw [indicatorFun_eq_zero_of_notMem (fun h ↦ hwx (hmem.mp h)),
            indicatorFun_eq_zero_of_notMem hwx]
      · have h0 : diffConv (normalizedIndicator M₁) (normalizedIndicator M₂') w = 0 := by
          by_contra hne; exact hw (hsupp_M' w hne)
        rw [h0, zero_mul, zero_mul]
    rw [h1, ← expectInner_shift_eq x
      (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂')) (indicatorFun (x +ᵥ S))]
    congr 1 <;> ext z
    · rw [diffConv_normalizedIndicator_vadd_right, add_sub_cancel_right]
    · by_cases hz : z ∈ S
      · rw [indicatorFun_eq_one_of_mem ((mem_vadd_add_right_iff S x z).mpr hz),
          indicatorFun_eq_one_of_mem hz]
      · rw [indicatorFun_eq_zero_of_notMem (fun h ↦ hz ((mem_vadd_add_right_iff S x z).mp h)),
          indicatorFun_eq_zero_of_notMem hz]
  obtain ⟨B, hB_reg, hB_le, hB_rk, hB_sz, hB_approx⟩ :=
    hPer hC' hC'' hC''_le hwC' hd₁ hd₂ hM₁ hM₂'_sub hd₁M hd₂M' S' hS'_card
  have hB_in : 1 - ε ≤ expectInner
      (expectConv (normalizedIndicator B.toFinset)
        (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂')))
      (indicatorFun S') := by
    linarith [(abs_le.mp hB_approx).1, hinner_eq]
  refine ⟨B, hB_reg, hB_le, ?_, ?_, ?_⟩
  · simpa only [hC''_rk] using hB_rk
  · simpa only [hC''_rk] using hB_sz
  · have hmono :
        expectInner
            (expectConv (normalizedIndicator B.toFinset)
              (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂')))
            (indicatorFun S') ≤
          expectInner
            (expectConv (normalizedIndicator B.toFinset)
              (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂')))
            (indicatorFun (x +ᵥ S)) := by
      rw [expectInner_comm, expectInner_comm (expectConv _ _)]
      refine expectInner_mono_left (fun w ↦ ?_) (expectConv_nonneg (normalizedIndicator_nonneg _)
        (diffConv_nonneg (normalizedIndicator_nonneg _) (normalizedIndicator_nonneg _)))
      by_cases hw : w ∈ S'
      · rw [indicatorFun_eq_one_of_mem hw,
          indicatorFun_eq_one_of_mem (Finset.inter_subset_left hw)]
      · rw [indicatorFun_eq_zero_of_notMem hw]; exact indicatorFun_nonneg _ _
    have hshift_back :
        expectInner
            (expectConv (normalizedIndicator B.toFinset)
              (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂')))
            (indicatorFun (x +ᵥ S)) =
          expectInner
            (expectConv (normalizedIndicator B.toFinset)
              (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
            (indicatorFun S) := by
      rw [← expectInner_shift_eq x
        (expectConv (normalizedIndicator B.toFinset)
          (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂')))
        (indicatorFun (x +ᵥ S))]
      congr 1 <;> ext z
      · exact expectConv_vadd_diffConv_eq B.toFinset M₁ M₂ x z
      · by_cases hz : z ∈ S
        · rw [indicatorFun_eq_one_of_mem ((mem_vadd_add_right_iff S x z).mpr hz),
            indicatorFun_eq_one_of_mem hz]
        · rw [indicatorFun_eq_zero_of_notMem (fun h ↦ hz ((mem_vadd_add_right_iff S x z).mp h)),
            indicatorFun_eq_zero_of_notMem hz]
    exact hB_in.trans (hmono.trans_eq hshift_back)

end DensityIncrementBohr

/-! ### Structure vs. Pseudorandomness for Regular Bohr Sets (`thm:strucvspseudo`) -/

section StrucVsPseudoBohr

private noncomputable def capBohr {G : Type*} [AddCommGroup G] (B : BohrSpec G) : BohrSpec G where
  freq := B.freq
  freq_nonempty := B.freq_nonempty
  width := fun ψ ↦ min (200 / 99 : ℝ) (B.width ψ)
  width_nonneg := fun ψ ↦ le_min (by norm_num) (B.width_nonneg ψ)
  width_eq_zero_of_notMem := fun ψ hψ ↦ by
    rw [B.width_eq_zero_of_notMem ψ hψ, min_eq_right (by norm_num)]

private lemma capBohr_rank {G : Type*} [AddCommGroup G] (B : BohrSpec G) :
    (capBohr B).rank = B.rank := rfl

private lemma capBohr_width_le {G : Type*} [AddCommGroup G] (B : BohrSpec G) (ψ : AddChar G ℂ) :
    (capBohr B).width ψ ≤ 200 / 99 := min_le_left _ _

private lemma capBohr_le {G : Type*} [AddCommGroup G] {B R : BohrSpec G} (hle : B ≤ R) :
    capBohr B ≤ R := by
  rw [BohrSpec.le_def] at hle ⊢
  exact ⟨hle.1, fun ψ hψ ↦ (min_le_right _ _).trans (hle.2 ψ hψ)⟩

private lemma norm_char_sub_one_le_two {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (x : G) : ‖ψ x - 1‖ ≤ 2 := by
  calc ‖ψ x - 1‖ ≤ ‖ψ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [ψ.norm_apply x, norm_one]
    _ = 2 := by norm_num

private lemma capBohr_dilate_toFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (B : BohrSpec G) {t : ℝ} (ht : 99 / 100 ≤ t) :
    ((capBohr B).dilate t).toFinset = (B.dilate t).toFinset := by
  have ht0 : 0 ≤ t := by linarith
  ext x; simp only [BohrSpec.mem_toFinset_iff, BohrSpec.dilate_freq]
  refine forall₂_congr fun ψ _ ↦ ?_
  rw [BohrSpec.dilate_width_of_nonneg _ ht0, BohrSpec.dilate_width_of_nonneg _ ht0]
  dsimp [capBohr]
  rcases le_total (B.width ψ) (200 / 99 : ℝ) with hw | hw
  · rw [min_eq_right hw]
  · rw [min_eq_left hw]
    have h2 : ‖ψ x - 1‖ ≤ 2 := norm_char_sub_one_le_two ψ x
    have ht_cap : 2 ≤ t * (200 / 99 : ℝ) := by nlinarith
    exact iff_of_true (h2.trans ht_cap)
      (h2.trans (ht_cap.trans (mul_le_mul_of_nonneg_left hw ht0)))

private lemma capBohr_isRegular {G : Type*} [AddCommGroup G] [Fintype G]
    {B : BohrSpec G} (hB : B.IsRegular) : (capBohr B).IsRegular := by
  intro κ hκ0 hκ1
  rw [capBohr_rank] at hκ1 ⊢
  have hrk1 : (1 : ℝ) ≤ B.rank := Nat.one_le_cast.mpr B.rank_pos
  have hκ_le : κ ≤ 1 / 100 :=
    hκ1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hbase : (capBohr B).toFinset = B.toFinset := by
    simpa only [BohrSpec.dilate_one] using
      capBohr_dilate_toFinset B (t := 1) (by norm_num : (99 / 100 : ℝ) ≤ 1)
  rw [capBohr_dilate_toFinset B (by linarith), capBohr_dilate_toFinset B (by linarith), hbase]
  exact hB κ hκ0 hκ1

private lemma bohr_density_exponent_bound {C_inc K_d K_2 d₀ r : ℝ} (hC : 0 ≤ C_inc)
    (hKd : 0 ≤ K_d) (hK2 : 0 ≤ K_2) (hd₀ : 0 < d₀) (hr1 : 1 ≤ r) {d σ : ℝ}
    (hd : d₀ ≤ d) (hσ : σ ≤ 1 / 19200) (hσ0 : 0 < σ)
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hd₁_le : d₁ ≤ K_d * d ^ 2) (hd₂_le : d₂ ≤ K_d * d ^ 2)
    (h1d_le : 1 + d₁ + d₂ ≤ K_2 * d ^ 2) :
    let E := r * Real.log (1 / σ) + r * d ^ 2 + r * d * Real.log r + d ^ 10
    C_inc * (d₁ ^ 3 * d₂ + r) * (1 + d₁ + d₂ + Real.log r) +
        r * (Real.log 4 + Real.log (1 / σ) + 2 * Real.log 6400 + 2 * Real.log r) ≤
      (C_inc * (K_d ^ 4 * K_2 + 7 * K_d ^ 4 / d₀ + K_d ^ 4 + K_2 + 1 / d₀) +
        (Real.log 4 + 1 + 2 * Real.log 6400 + 2 / d₀)) * E := by
  intro E
  have hd_pos : 0 < d := hd₀.trans_le hd
  have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hlogσ_ge : 1 ≤ Real.log (1 / σ) := by
    have hinv_ge : (19200 : ℝ) ≤ 1 / σ := by rw [le_div_iff₀ hσ0]; nlinarith
    have hexp1 : Real.exp 1 ≤ 1 / σ :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 19200)).trans hinv_ge
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
  have hE1 : 0 ≤ r * Real.log (1 / σ) := mul_nonneg (by linarith) (by linarith)
  have hE2 : 0 ≤ r * d ^ 2 := by positivity
  have hE3 : 0 ≤ r * d * Real.log r := mul_nonneg (mul_nonneg (by linarith) hd_pos.le) hlogr_nn
  have hE4 : 0 ≤ d ^ 10 := by positivity
  have hE_ge1 : r * Real.log (1 / σ) ≤ E := by dsimp only [E]; linarith
  have hE_ge2 : r * d ^ 2 ≤ E := by dsimp only [E]; linarith
  have hE_ge3 : r * d * Real.log r ≤ E := by dsimp only [E]; linarith
  have hE_ge4 : d ^ 10 ≤ E := by dsimp only [E]; linarith
  have hd132 : d₁ ^ 3 * d₂ ≤ K_d ^ 4 * d ^ 8 := by
    calc d₁ ^ 3 * d₂ ≤ (K_d * d ^ 2) ^ 3 * (K_d * d ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ hd₁ hd₁_le 3) hd₂_le hd₂ (by positivity)
      _ = K_d ^ 4 * d ^ 8 := by ring
  have hd8_logr : d ^ 8 * Real.log r ≤ (7 / d₀) * d ^ 10 + r * d * Real.log r := by
    rcases le_or_gt (d ^ 7) r with hle | hlt
    · have h1 : d ^ 8 * Real.log r ≤ r * d * Real.log r := by
        calc d ^ 8 * Real.log r = (d ^ 7 * d) * Real.log r := by ring
          _ ≤ (r * d) * Real.log r := by gcongr
      linarith [show (0 : ℝ) ≤ (7 / d₀) * d ^ 10 by positivity]
    · have hlog_le : Real.log r ≤ 7 * d := by
        have h1 : Real.log r ≤ Real.log (d ^ 7) := Real.log_le_log (by linarith) hlt.le
        have h2 : Real.log (d ^ 7) = 7 * Real.log d := by rw [Real.log_pow]; norm_num
        have h3 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
        linarith
      have hmul : d ^ 8 * Real.log r ≤ 7 * d ^ 9 :=
        (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)
      have h9_10 : 7 * d ^ 9 ≤ (7 / d₀) * d ^ 10 := by
        have h1 : 1 ≤ d / d₀ := (one_le_div hd₀).mpr hd
        calc 7 * d ^ 9 = 7 * d ^ 9 * 1 := by ring
          _ ≤ 7 * d ^ 9 * (d / d₀) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (7 / d₀) * d ^ 10 := by ring
      linarith [hmul.trans h9_10]
  have hr_logr : r * Real.log r ≤ (1 / d₀) * (r * d * Real.log r) := by
    have h1 : 1 ≤ d / d₀ := (one_le_div hd₀).mpr hd
    have hnn : 0 ≤ r * Real.log r := mul_nonneg (by linarith) hlogr_nn
    calc r * Real.log r = (r * Real.log r) * 1 := by ring
      _ ≤ (r * Real.log r) * (d / d₀) := mul_le_mul_of_nonneg_left h1 hnn
      _ = (1 / d₀) * (r * d * Real.log r) := by ring
  have hterm1 : (d₁ ^ 3 * d₂ + r) * (1 + d₁ + d₂ + Real.log r) ≤
      (K_d ^ 4 * K_2 + 7 * K_d ^ 4 / d₀ + K_d ^ 4 + K_2 + 1 / d₀) * E := by
    have hmul : (d₁ ^ 3 * d₂ + r) * (1 + d₁ + d₂ + Real.log r) ≤
        (K_d ^ 4 * K_2 + 7 * K_d ^ 4 / d₀) * d ^ 10 +
          (K_d ^ 4 + 1 / d₀) * (r * d * Real.log r) + K_2 * (r * d ^ 2) := by
      calc (d₁ ^ 3 * d₂ + r) * (1 + d₁ + d₂ + Real.log r)
          ≤ (K_d ^ 4 * d ^ 8 + r) * (K_2 * d ^ 2 + Real.log r) :=
            mul_le_mul (add_le_add hd132 le_rfl) (add_le_add h1d_le le_rfl)
              (by linarith [hlogr_nn]) (by positivity)
        _ = K_d ^ 4 * K_2 * d ^ 10 + K_d ^ 4 * (d ^ 8 * Real.log r) + K_2 * (r * d ^ 2) +
              r * Real.log r := by ring
        _ ≤ K_d ^ 4 * K_2 * d ^ 10 + K_d ^ 4 * ((7 / d₀) * d ^ 10 + r * d * Real.log r) +
              K_2 * (r * d ^ 2) + (1 / d₀) * (r * d * Real.log r) := by gcongr
        _ = (K_d ^ 4 * K_2 + 7 * K_d ^ 4 / d₀) * d ^ 10 +
              (K_d ^ 4 + 1 / d₀) * (r * d * Real.log r) + K_2 * (r * d ^ 2) := by ring
    have ha := mul_le_mul_of_nonneg_left hE_ge4
      (by positivity : 0 ≤ K_d ^ 4 * K_2 + 7 * K_d ^ 4 / d₀)
    have hb := mul_le_mul_of_nonneg_left hE_ge3 (by positivity : 0 ≤ K_d ^ 4 + 1 / d₀)
    have hc := mul_le_mul_of_nonneg_left hE_ge2 hK2
    linarith
  have hterm2 : r * (Real.log 4 + Real.log (1 / σ) + 2 * Real.log 6400 + 2 * Real.log r) ≤
      (Real.log 4 + 1 + 2 * Real.log 6400 + 2 / d₀) * E := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog6400_nn : 0 ≤ Real.log 6400 := Real.log_nonneg (by norm_num)
    have hconst : Real.log 4 + Real.log (1 / σ) + 2 * Real.log 6400 ≤
        (Real.log 4 + 1 + 2 * Real.log 6400) * Real.log (1 / σ) := by
      have h1 : Real.log 4 + 2 * Real.log 6400 ≤
          (Real.log 4 + 2 * Real.log 6400) * Real.log (1 / σ) :=
        le_mul_of_one_le_right (by positivity) hlogσ_ge
      linarith
    have hmul : r * (Real.log 4 + Real.log (1 / σ) + 2 * Real.log 6400 + 2 * Real.log r) ≤
        (Real.log 4 + 1 + 2 * Real.log 6400) * (r * Real.log (1 / σ)) +
          (2 / d₀) * (r * d * Real.log r) := by
      have h1 : r * (Real.log 4 + Real.log (1 / σ) + 2 * Real.log 6400) ≤
          (Real.log 4 + 1 + 2 * Real.log 6400) * (r * Real.log (1 / σ)) :=
        (mul_le_mul_of_nonneg_left hconst (by linarith : 0 ≤ r)).trans (le_of_eq (by ring))
      have h2 : 2 * (r * Real.log r) ≤ (2 / d₀) * (r * d * Real.log r) :=
        (mul_le_mul_of_nonneg_left hr_logr zero_le_two).trans (le_of_eq (by ring))
      calc r * (Real.log 4 + Real.log (1 / σ) + 2 * Real.log 6400 + 2 * Real.log r)
          = r * (Real.log 4 + Real.log (1 / σ) + 2 * Real.log 6400) +
              2 * (r * Real.log r) := by ring
        _ ≤ (Real.log 4 + 1 + 2 * Real.log 6400) * (r * Real.log (1 / σ)) +
              (2 / d₀) * (r * d * Real.log r) := add_le_add h1 h2
    have hnn_c : 0 ≤ Real.log 4 + 1 + 2 * Real.log 6400 := by positivity
    have ha := mul_le_mul_of_nonneg_left hE_ge1 hnn_c
    have hb := mul_le_mul_of_nonneg_left hE_ge3 (by positivity : 0 ≤ 2 / d₀)
    linarith
  linarith [add_le_add (mul_le_mul_of_nonneg_left hterm1 hC) hterm2]

private lemma bohr_sub_dilates_exist {G : Type*} [AddCommGroup G] [Fintype G]
    (R : BohrSpec G) {σ : ℝ} (hσ_lt1 : σ < 1) (hC_reg : (R.dilate σ).IsRegular) :
    let τ := 1 / (800 * (R.rank : ℝ))
    ∃ C₀ C' C'' : BohrSpec G, ∃ σ₁ σ₂ : ℝ,
      C₀ = capBohr (R.dilate σ) ∧
      C₀.IsRegular ∧ C₀.rank = R.rank ∧ C₀.toFinset = (R.dilate σ).toFinset ∧
      C₀ ≤ R.dilate σ ∧ R.dilate σ ≤ R ∧
      0 < σ₁ ∧ σ₁ ≤ τ ∧ σ₁ < 1 ∧ C' = C₀.dilate σ₁ ∧ C'.IsRegular ∧ C'.rank = R.rank ∧
      C' ≤ C₀ ∧ C'.toFinset ⊆ ((R.dilate σ).dilate τ).toFinset ∧
      (∀ ψ ∈ C'.freq, C'.width ψ ≤ 2) ∧
      0 < σ₂ ∧ σ₂ ≤ τ ∧ σ₂ < 1 ∧ C'' = C'.dilate σ₂ ∧ C''.IsRegular ∧
      C'' ≤ C' ∧ C''.toFinset ⊆ ((R.dilate σ).dilate τ).toFinset ∧
      1 / (6400 * (R.rank : ℝ)) ≤ σ₁ / 4 ∧ 1 / (6400 * (R.rank : ℝ)) ≤ σ₂ / 4 := by
  intro τ
  have hrk1 : (1 : ℝ) ≤ R.rank := Nat.one_le_cast.mpr R.rank_pos
  have hrk_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
  let C_orig := R.dilate σ
  let C₀ := capBohr C_orig
  have hC₀_reg : C₀.IsRegular := capBohr_isRegular hC_reg
  have hC₀_rk : C₀.rank = R.rank := by rw [capBohr_rank, R.dilate_rank]
  have hC₀_toFinset : C₀.toFinset = C_orig.toFinset := by
    simpa only [BohrSpec.dilate_one] using capBohr_dilate_toFinset C_orig (t := 1) (by norm_num)
  have hC_orig_le : C_orig ≤ R := by
    simpa only [C_orig, R.dilate_one] using R.dilate_le_dilate hσ_lt1.le
  have hC₀_le : C₀ ≤ C_orig := capBohr_le le_rfl
  have hτ0 : 0 < τ := by positivity
  have hτ_le_800 : τ ≤ 1 / 800 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hτ_le_half : τ ≤ 1 / 2 := hτ_le_800.trans (by norm_num)
  obtain ⟨c₁, hc₁, hC'_reg⟩ := BohrSpec.exists_regular_dilate (C₀.dilate τ)
  let σ₁ := τ * c₁
  have hσ₁0 : 0 < σ₁ := mul_pos hτ0 (by linarith [hc₁.1])
  have hσ₁_le_τ : σ₁ ≤ τ := mul_le_of_le_one_right hτ0.le hc₁.2
  have hσ₁_lt1 : σ₁ < 1 := lt_of_le_of_lt (hσ₁_le_τ.trans hτ_le_half) (by norm_num)
  let C' := C₀.dilate σ₁
  have hC'_reg' : C'.IsRegular := by
    simpa only [C', σ₁, C₀.dilate_dilate hτ0.le c₁] using hC'_reg
  have hC'_rk : C'.rank = R.rank := by rw [BohrSpec.dilate_rank, hC₀_rk]
  have hC'_le_C₀ : C' ≤ C₀ := by
    simpa only [C', C₀.dilate_one] using C₀.dilate_le_dilate hσ₁_lt1.le
  have hC'_le_tau : C' ≤ C_orig.dilate τ :=
    (BohrSpec.subBohr_dilate hC₀_le hσ₁0.le).trans (C_orig.dilate_le_dilate hσ₁_le_τ)
  have hwC' : ∀ ψ ∈ C'.freq, C'.width ψ ≤ 2 := fun ψ _ ↦ by
    rw [BohrSpec.dilate_width_of_nonneg _ hσ₁0.le]
    nlinarith [capBohr_width_le C_orig ψ, hσ₁_le_τ.trans hτ_le_800]
  obtain ⟨c₂, hc₂, hC''_reg⟩ := BohrSpec.exists_regular_dilate (C'.dilate τ)
  let σ₂ := τ * c₂
  have hσ₂0 : 0 < σ₂ := mul_pos hτ0 (by linarith [hc₂.1])
  have hσ₂_le_τ : σ₂ ≤ τ := mul_le_of_le_one_right hτ0.le hc₂.2
  have hσ₂_lt1 : σ₂ < 1 := lt_of_le_of_lt (hσ₂_le_τ.trans hτ_le_half) (by norm_num)
  let C'' := C'.dilate σ₂
  have hC''_reg' : C''.IsRegular := by
    simpa only [C'', σ₂, C'.dilate_dilate hτ0.le c₂] using hC''_reg
  have hC''_le_C' : C'' ≤ C' := by
    simpa only [C'', C'.dilate_one] using C'.dilate_le_dilate hσ₂_lt1.le
  have h6400₁ : 1 / (6400 * (R.rank : ℝ)) ≤ σ₁ / 4 := by
    have hdiv : 1 / (6400 * (R.rank : ℝ)) = (τ * (1 / 2 : ℝ)) / 4 := by dsimp only [τ]; ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc₁.1 hτ0.le) (by norm_num)
  have h6400₂ : 1 / (6400 * (R.rank : ℝ)) ≤ σ₂ / 4 := by
    have hdiv : 1 / (6400 * (R.rank : ℝ)) = (τ * (1 / 2 : ℝ)) / 4 := by dsimp only [τ]; ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc₂.1 hτ0.le) (by norm_num)
  exact ⟨C₀, C', C'', σ₁, σ₂, rfl, hC₀_reg, hC₀_rk, hC₀_toFinset, hC₀_le, hC_orig_le,
    hσ₁0, hσ₁_le_τ, hσ₁_lt1, rfl, hC'_reg', hC'_rk, hC'_le_C₀,
    BohrSpec.subBohr_toFinset_subset hC'_le_tau, hwC', hσ₂0, hσ₂_le_τ, hσ₂_lt1, rfl,
    hC''_reg', hC''_le_C', BohrSpec.subBohr_toFinset_subset (hC''_le_C'.trans hC'_le_tau),
    h6400₁, h6400₂⟩

private lemma bohr_card_dilate_chain {G : Type*} [AddCommGroup G] [Fintype G]
    (R C₀ C' C'' : BohrSpec G) {σ σ₁ σ₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1) (hσ₂0 : 0 < σ₂) (hσ₂1 : σ₂ < 1)
    (hC₀_rk : C₀.rank = R.rank) (hC₀_fs : C₀.toFinset = (R.dilate σ).toFinset)
    (hC'_rk : C'.rank = R.rank) (hC'eq : C' = C₀.dilate σ₁) (hC''eq : C'' = C'.dilate σ₂)
    (h6400₁ : 1 / (6400 * (R.rank : ℝ)) ≤ σ₁ / 4)
    (h6400₂ : 1 / (6400 * (R.rank : ℝ)) ≤ σ₂ / 4) :
    Real.exp (-((R.rank : ℝ) * (Real.log 4 + Real.log (1 / σ) +
      2 * Real.log 6400 + 2 * Real.log (R.rank : ℝ)))) * (#R.toFinset : ℝ) ≤
      (#C''.toFinset : ℝ) := by
  have hrk_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
  have h1 : (σ / 4) ^ R.rank * (#R.toFinset : ℝ) ≤ (#C₀.toFinset : ℝ) := by
    rw [hC₀_fs]; exact R.card_dilate_ge hσ0 hσ1
  have h2 : (1 / (6400 * (R.rank : ℝ))) ^ R.rank * (#C₀.toFinset : ℝ) ≤ (#C'.toFinset : ℝ) := by
    have hdil := C₀.card_dilate_ge hσ₁0 hσ₁1
    rw [← hC'eq, hC₀_rk] at hdil
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6400₁ R.rank)
      (Nat.cast_nonneg _)).trans hdil
  have h3 : (1 / (6400 * (R.rank : ℝ))) ^ R.rank * (#C'.toFinset : ℝ) ≤ (#C''.toFinset : ℝ) := by
    have hdil := C'.card_dilate_ge hσ₂0 hσ₂1
    rw [← hC''eq, hC'_rk] at hdil
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6400₂ R.rank)
      (Nat.cast_nonneg _)).trans hdil
  let fac : ℝ := (σ / 4) * (1 / (6400 * (R.rank : ℝ))) * (1 / (6400 * (R.rank : ℝ)))
  have hfac_pos : 0 < fac := by positivity
  have hchain : fac ^ R.rank * (#R.toFinset : ℝ) ≤ (#C''.toFinset : ℝ) := by
    have hfac_eq : fac ^ R.rank * (#R.toFinset : ℝ) =
        (1 / (6400 * (R.rank : ℝ))) ^ R.rank *
          ((1 / (6400 * (R.rank : ℝ))) ^ R.rank * ((σ / 4) ^ R.rank * (#R.toFinset : ℝ))) := by
      dsimp only [fac]; rw [mul_pow, mul_pow]; ring
    rw [hfac_eq]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
      (by positivity)).trans h3
  have hfac_exp :
      Real.exp (-((R.rank : ℝ) * (Real.log 4 + Real.log (1 / σ) +
        2 * Real.log 6400 + 2 * Real.log (R.rank : ℝ)))) = fac ^ R.rank := by
    have hinv : fac⁻¹ = (4 / σ) * (6400 * (R.rank : ℝ)) ^ 2 := by
      dsimp only [fac]; field_simp [hσ0.ne', hrk_pos.ne']
    have hlog : Real.log fac = -(Real.log 4 + Real.log (1 / σ) +
        2 * Real.log 6400 + 2 * Real.log (R.rank : ℝ)) := by
      have hli : Real.log fac = -Real.log (fac⁻¹) := by rw [Real.log_inv, neg_neg]
      rw [hli, hinv, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by norm_num) hσ0.ne', Real.log_pow,
        Real.log_mul (by norm_num) hrk_pos.ne', Real.log_div (by norm_num) hσ0.ne',
        Real.log_one, zero_sub]
      push_cast; ring
    rw [← Real.rpow_natCast fac R.rank, Real.rpow_def_of_pos hfac_pos, hlog]
    congr 1; ring
  rwa [hfac_exp]

private lemma bohr_expectLinfNorm_of_expectInner_ge {G : Type*} [AddCommGroup G] [Fintype G]
    {ε M L : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hM_nn : 0 ≤ M) (hL_ge : (1 + ε / 16) * M ≤ L)
    (B : BohrSpec G) (f : G → ℝ) (hf_nn : ∀ z, 0 ≤ f z) {M₁' M₂ : Finset G}
    (hM₁' : M₁'.Nonempty) (hM₂ : M₂.Nonempty)
    (hB_in : 1 - ε / 64 ≤ expectInner
      (expectConv (normalizedIndicator B.toFinset)
        (diffConv (normalizedIndicator M₁') (normalizedIndicator M₂)))
      (indicatorFun (Finset.univ.filter fun y : G ↦ (1 - ε / 64) * L < normalizedDensity f y))) :
    (1 + ε / 80) * M ≤ expectLinfNorm (expectConv (normalizedDensity f)
      (normalizedIndicator B.toFinset)) := by
  have hG_ne : Nonempty G := ⟨0⟩
  let S := Finset.univ.filter fun y : G ↦ (1 - ε / 64) * L < normalizedDensity f y
  let μB := normalizedIndicator B.toFinset
  let μF' := normalizedDensity f
  let μM := diffConv (normalizedIndicator M₁') (normalizedIndicator M₂)
  have hS_le : ∀ z : G, ((1 - ε / 64) * (1 + ε / 16) * M) * indicatorFun S z ≤ μF' z := fun z ↦ by
    by_cases hz : z ∈ S
    · have hmul : (1 - ε / 64) * ((1 + ε / 16) * M) ≤ (1 - ε / 64) * L :=
        mul_le_mul_of_nonneg_left hL_ge (by linarith)
      rw [← mul_assoc] at hmul
      rw [indicatorFun_eq_one_of_mem hz, mul_one]
      exact hmul.trans (Finset.mem_filter.mp hz).2.le
    · rw [indicatorFun_eq_zero_of_notMem hz, mul_zero]
      exact normalizedDensity_nonneg hf_nn z
  have hconv_nn : ∀ z : G, 0 ≤ expectConv μB μM z := fun z ↦
    expectConv_nonneg (normalizedIndicator_nonneg _)
      (diffConv_nonneg (normalizedIndicator_nonneg _) (normalizedIndicator_nonneg _)) z
  have h80_prod : (1 + ε / 80) * M ≤ (1 - ε / 64) * (1 - ε / 64) * (1 + ε / 16) * M := by
    refine mul_le_mul_of_nonneg_right ?_ hM_nn
    have hsq : ε * ε ≤ ε := mul_le_of_le_one_right hε0.le hε1.le
    nlinarith
  have hinner_80 : (1 + ε / 80) * M ≤ expectInner (expectConv μB μM) μF' := by
    calc (1 + ε / 80) * M
        ≤ ((1 - ε / 64) * (1 + ε / 16) * M) * (1 - ε / 64) := by linarith
      _ ≤ ((1 - ε / 64) * (1 + ε / 16) * M) *
            expectInner (expectConv μB μM) (indicatorFun S) :=
          mul_le_mul_of_nonneg_left hB_in (mul_nonneg (by nlinarith) hM_nn)
      _ = expectInner (fun z ↦ ((1 - ε / 64) * (1 + ε / 16) * M) * indicatorFun S z)
            (expectConv μB μM) := by rw [expectInner_comm, ← expectInner_smul_left]
      _ ≤ expectInner μF' (expectConv μB μM) := expectInner_mono_left hS_le hconv_nn
      _ = expectInner (expectConv μB μM) μF' := expectInner_comm _ _
  have hdiff_eq : diffConv μB μF' = expectConv μF' μB := by
    ext z; rw [diffConv_apply, expectConv_comm, expectConv_apply]
    refine (Fintype.expect_equiv (Equiv.neg G) _ _ fun y ↦ ?_).symm
    rw [Equiv.neg_apply, sub_eq_add_neg z y]; congr 1
    dsimp only [μB]
    by_cases hy : y ∈ B.toFinset
    · rw [normalizedIndicator_eq_of_mem hy,
        normalizedIndicator_eq_of_mem ((BohrSpec.neg_mem_toFinset_iff).mpr hy)]
    · rw [normalizedIndicator_eq_zero_of_notMem hy,
        normalizedIndicator_eq_zero_of_notMem (fun h ↦ hy ((BohrSpec.neg_mem_toFinset_iff).mp h))]
  have hμM_L1 : expectLpNorm 1 μM = 1 := by
    obtain ⟨hnn, hexp⟩ := (isProbDist_def μM).mp (isProbDist_diffConv
      (isProbDist_normalizedIndicator hM₁') (isProbDist_normalizedIndicator hM₂))
    rw [expectLpNorm_one]
    calc 𝔼 x : G, |μM x| = 𝔼 x : G, μM x := Finset.expect_congr rfl fun x _ ↦ abs_of_nonneg (hnn x)
      _ = 1 := hexp
  have hinner_eq : expectInner (expectConv μB μM) μF' = expectInner (expectConv μF' μB) μM := by
    rw [expectInner_comm, expectConv_comm μB μM, expectInner_expectConv_right, hdiff_eq]
  have hlinf := abs_expectInner_le_expectLinfNorm_mul_expectLpNorm_one (expectConv μF' μB) μM
  rw [hμM_L1, mul_one, ← hinner_eq] at hlinf
  exact hinner_80.trans (hlinf.trans' (le_abs_self _))

/-- **Abelian-group structure vs. pseudorandomness dichotomy** (`thm:strucvspseudo`,
`ostuni_2025.tex:750-760, 1066-1112`): there is an absolute constant `c > 0` such that for
any `ε ∈ (0, 1)`, regular Bohr set `R` of rank `r`, regular dilate `C = R_σ` with
`0 < σ ≤ c ε / (r · 2^d)`, and column family `col g ⊆ R` (`g ∈ C`) satisfying
`∑_{g ∈ C} |col g| ≥ 2^{-d} |R| |C|`, either `|⟨μ_F, μ_D⟩ - μ(R)⁻¹| ≤ ε μ(R)⁻¹` or there
exists a regular sub-Bohr set `B ≤ R` of rank `≤ r + C_rk · d^8` and cardinality
`≥ exp(-C_d · (r log(1/σ) + r d^2 + r d log r + d^{10})) |R|` such that
`‖μ_{F'} ∗ μ_B‖_∞ ≥ (1 + ε / 80) μ(R)⁻¹`. Depends on `AddChar.bohrAlmostPeriodicity_pillar`. -/
theorem bohr_struc_vs_pseudo :
    ∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ C_rk C_d : ℝ, 0 < C_rk ∧ 0 < C_d ∧
        ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
          {R : BohrSpec G}, R.IsRegular →
          ∀ {σ : ℝ}, 0 < σ → ∀ {d : ℝ}, 0 ≤ d →
          σ ≤ c * ε / ((R.rank : ℝ) * (2 : ℝ) ^ d) →
          (R.dilate σ).IsRegular →
          ∀ (col : G → Finset G),
          (∀ g ∈ (R.dilate σ).toFinset, col g ⊆ R.toFinset) →
          (2 : ℝ) ^ (-d) * (#R.toFinset : ℝ) * (#(R.dilate σ).toFinset : ℝ) ≤
            ∑ g ∈ (R.dilate σ).toFinset, (#(col g) : ℝ) →
          |expectInner (normalizedDensity (skewConvSum col (R.dilate σ).toFinset))
              (normalizedDensity fun x ↦
                if x ∈ (R.dilate σ).toFinset then (#(col x) : ℝ) else 0) -
            (Fintype.card G : ℝ) / (#R.toFinset : ℝ)| ≤
              ε * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ∨
          ∃ B : BohrSpec G, B.IsRegular ∧ B ≤ R ∧
            (B.rank : ℝ) ≤ (R.rank : ℝ) + C_rk * d ^ 8 ∧
            Real.exp (-C_d * ((R.rank : ℝ) * Real.log (1 / σ) + (R.rank : ℝ) * d ^ 2 +
              (R.rank : ℝ) * d * Real.log (R.rank : ℝ) + d ^ 10)) * (#R.toFinset : ℝ) ≤
                (#B.toFinset : ℝ) ∧
            (1 + ε / 80) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
              expectLinfNorm
                (expectConv (normalizedDensity (diagConvSum col (R.dilate σ).toFinset))
                  (normalizedIndicator B.toFinset)) := by
  classical
  refine ⟨1 / 19200, by norm_num, ?_⟩
  intro ε hε0 hε1
  obtain ⟨C_u, _, hUnbal⟩ :=
    bohr_unbalancing (show 0 < ε / 2 by linarith) (show ε / 2 < 1 by linarith)
  obtain ⟨C_w, _, hWitness⟩ := bohr_robust_witness_of_symm
    (show 0 < ε / 32 by linarith) (show ε / 32 < 1 by linarith)
  obtain ⟨C_inc, hCinc1, hInc⟩ := bohr_density_increment (show 0 < ε / 64 by linarith)
  let d₀ : ℝ := Real.log (1 + ε / 16) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd₀_pos : 0 < d₀ := div_pos (Real.log_pos (by linarith)) hlog2_pos
  let K_d : ℝ := (C_w : ℝ) * (C_u : ℝ) * (2 * (1 + 2 / d₀))
  let K_2 : ℝ := 1 / d₀ ^ 2 + 2 * K_d
  let C_rk : ℝ := C_inc * K_d ^ 4 + 1 / d₀ ^ 8
  let C_d : ℝ := C_inc * (K_d ^ 4 * K_2 + 7 * K_d ^ 4 / d₀ + K_d ^ 4 + K_2 + 1 / d₀) +
    (Real.log 4 + 1 + 2 * Real.log 6400 + 2 / d₀)
  have hKd_nn : 0 ≤ K_d := by positivity
  have hK2_nn : 0 ≤ K_2 := by positivity
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog6400_nn : 0 ≤ Real.log 6400 := Real.log_nonneg (by norm_num)
  refine ⟨C_rk, C_d, by positivity, by positivity, ?_⟩
  intro G _ _ _ R hR σ hσ0 d hd hσ_le hC_reg col hsub hsum
  have hσ_r_le : σ ≤ ε / (19200 * (R.rank : ℝ) * (2 : ℝ) ^ d) := hσ_le.trans_eq (by ring)
  have hσ_nonu : σ ≤ ε / (4800 * (R.rank : ℝ) * (2 : ℝ) ^ d) := by
    refine hσ_r_le.trans ?_
    have hrk_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := Real.rpow_pos_of_pos zero_lt_two _
    gcongr; norm_num
  rcases bohr_nonuniform hε0 hR hσ0 hd hσ_nonu col hsub hsum with
    hleft | ⟨p, hp_even, hp2, hp_le, hnonu⟩
  · exact Or.inl hleft
  right
  have hG_ne : Nonempty G := ⟨0⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hR_pos : (0 : ℝ) < #R.toFinset := Nat.cast_pos.mpr R.card_toFinset_pos
  have hrk1 : (1 : ℝ) ≤ R.rank := Nat.one_le_cast.mpr R.rank_pos
  have hrk_pos : (0 : ℝ) < R.rank := Nat.cast_pos.mpr R.rank_pos
  have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := Real.one_le_rpow (by norm_num) hd
  have hσ_19200 : σ ≤ 1 / 19200 := by
    refine hσ_r_le.trans ?_
    have hden : 19200 ≤ 19200 * (R.rank : ℝ) * (2 : ℝ) ^ d := by
      have hprod : 1 ≤ (R.rank : ℝ) * (2 : ℝ) ^ d := one_le_mul_of_one_le_of_one_le hrk1 h2d_ge1
      linarith
    exact div_le_div₀ zero_le_one hε1.le (by norm_num) hden
  have hσ_lt1 : σ < 1 := lt_of_le_of_lt hσ_19200 (by norm_num)
  let τ : ℝ := 1 / (800 * (R.rank : ℝ))
  have hτ0 : 0 < τ := by positivity
  obtain ⟨C₀, C', C'', σ₁, σ₂, hC₀_eq, _, hC₀_rk, hC₀_fs, hC₀_le, hC_orig_le,
      hσ₁0, hσ₁_τ, hσ₁_lt1, hC'eq, hC'_reg, hC'_rk, hC'_le_C₀, hC'_sub, hwC',
      hσ₂0, hσ₂_τ, hσ₂_lt1, hC''eq, hC''_reg, hC''_le_C', hC''_sub, h6400₁, h6400₂⟩ :=
    bohr_sub_dilates_exist R hσ_lt1 hC_reg
  have hτ_Corig : τ ≤ 1 / (800 * ((R.dilate σ).rank : ℝ)) := by
    dsimp only [τ]; rw [R.dilate_rank]
  have hσ_unbal : σ ≤ (ε / 2) / (9600 * (R.rank : ℝ) * (2 : ℝ) ^ d) :=
    hσ_r_le.trans_eq (by ring)
  obtain ⟨x, _, p', hp'1, hp'_le, hp'_ge⟩ :=
    hUnbal hR hσ0 hd hσ_unbal hC_reg hτ0 hτ_Corig hC'_sub hC''_sub col hsub hsum hp_even hp2 hnonu
  have hp'_ge' : (1 + ε / 16) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
      expectLpNormWeighted
        (expectConv (normalizedIndicator C'.toFinset)
          (normalizedIndicator (-x +ᵥ C''.toFinset)))
        p' (normalizedDensity (diagConvSum col (R.dilate σ).toFinset)) :=
    hp'_ge.trans_eq' (by ring)
  let ν := expectConv (normalizedIndicator C'.toFinset)
    (normalizedIndicator (-x +ᵥ C''.toFinset))
  let f := diagConvSum col (R.dilate σ).toFinset
  have hν_prob : IsProbDist ν :=
    isProbDist_expectConv (isProbDist_normalizedIndicator C'.toFinset_nonempty)
      (isProbDist_normalizedIndicator (Finset.Nonempty.vadd_finset C''.toFinset_nonempty))
  have hLf_ub := expectLpNormWeighted_diagConvSum_le_two_pow R.toFinset_nonempty
    (R.dilate σ).toFinset_nonempty col hsum hν_prob hp'1
  have hd_ge_min : d₀ ≤ d := by
    have h1eps_le_2d : 1 + ε / 16 ≤ (2 : ℝ) ^ d :=
      le_of_mul_le_mul_right (hp'_ge'.trans hLf_ub) (div_pos hG_pos hR_pos)
    have h2_min : (2 : ℝ) ^ d₀ = 1 + ε / 16 := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      have harg : Real.log 2 * d₀ = Real.log (1 + ε / 16) := by
        dsimp [d₀]; field_simp [hlog2_pos.ne']
      rw [harg, Real.exp_log (by linarith)]
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (h2_min.symm ▸ h1eps_le_2d)
  have hL_witness : (1 + ε / 32) * ((Fintype.card G : ℝ) / (#R.toFinset : ℝ)) ≤
      expectLpNormWeighted ν p' (normalizedDensity f) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hp'_ge'
  obtain ⟨M₁, hM₁_sub, M₂, hM₂_sub, hM₁_ne, hM₂_ne, hS_in, hM_dens⟩ :=
    hWitness R.toFinset_nonempty (R.dilate σ).toFinset_nonempty C'.toFinset_nonempty
      (Finset.Nonempty.vadd_finset C''.toFinset_nonempty) C'.neg_toFinset hd col hsub hsum hp'1
      hL_witness
  let S := Finset.univ.filter fun y : G ↦
    (1 - (ε / 32) / 2) * expectLpNormWeighted ν p' (normalizedDensity f) < normalizedDensity f y
  let d₁ : ℝ := (C_w : ℝ) * d * (p' : ℝ)
  have hd₁_nn : 0 ≤ d₁ := by positivity
  have hd₁M : (2 : ℝ) ^ (-d₁) ≤ (#M₁ : ℝ) / (#C'.toFinset : ℝ) := by
    rw [show (-d₁) = -(C_w : ℝ) * d * (p' : ℝ) by dsimp only [d₁]; ring]
    exact hM_dens.trans (min_le_left _ _)
  have hd₂M : (2 : ℝ) ^ (-d₁) ≤ (#M₂ : ℝ) / (#C''.toFinset : ℝ) := by
    rw [← Finset.card_vadd_finset (-x) C''.toFinset,
      show (-d₁) = -(C_w : ℝ) * d * (p' : ℝ) by dsimp only [d₁]; ring]
    exact hM_dens.trans (min_le_right _ _)
  have hS_in' : 1 - (ε / 64) / 2 ≤
      expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun S) := hS_in.trans_eq' (by ring)
  have hσ₂_100 : σ₂ ≤ 1 / (100 * (C'.rank : ℝ)) := by
    rw [hC'_rk]; exact hσ₂_τ.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  obtain ⟨B, hB_reg, hB_le_C'', hB_rk, hB_sz, hB_in⟩ :=
    hInc hC'_reg hC''_reg hwC' hσ₂0.le hσ₂_100 hC''eq hd₁_nn hd₁_nn x hM₁_sub hM₂_sub
      hd₁M hd₂M S hS_in'
  have hd₁_bound : d₁ ≤ K_d * d ^ 2 := by
    have hceil : (⌈d⌉₊ : ℝ) < d + 1 := Nat.ceil_lt_add_one hd
    have h1_le : 1 ≤ (1 / d₀) * d := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hd₀_pos, one_mul]; exact hd_ge_min
    have hdist : (1 + 2 / d₀) * d = d + 2 * ((1 / d₀) * d) := by ring
    have hmax : max (1 : ℝ) (⌈d⌉₊ : ℝ) ≤ (1 + 2 / d₀) * d :=
      max_le (by linarith) (by linarith)
    have hp_real : (p : ℝ) ≤ 2 * (1 + 2 / d₀) * d := by
      have hp_cast : (p : ℝ) ≤ 2 * max (1 : ℝ) (⌈d⌉₊ : ℝ) := by exact_mod_cast hp_le
      linarith
    have hp'_real : (p' : ℝ) ≤ (C_u : ℝ) * (2 * (1 + 2 / d₀) * d) := by
      have hp'_cast : (p' : ℝ) ≤ (C_u : ℝ) * (p : ℝ) := by exact_mod_cast hp'_le
      exact hp'_cast.trans (mul_le_mul_of_nonneg_left hp_real (Nat.cast_nonneg _))
    dsimp only [d₁, K_d]
    exact (mul_le_mul_of_nonneg_left hp'_real (by positivity)).trans_eq (by ring)
  refine ⟨B, hB_reg,
    hB_le_C''.trans (hC''_le_C'.trans (hC'_le_C₀.trans (hC₀_le.trans hC_orig_le))),
    ?_, ?_, ?_⟩
  · have h1_d8 : 1 ≤ (1 / d₀ ^ 8) * d ^ 8 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hd₀_pos 8), one_mul]
      exact pow_le_pow_left₀ hd₀_pos.le hd_ge_min 8
    have hd₁_4 : d₁ ^ 3 * d₁ ≤ K_d ^ 4 * d ^ 8 :=
      (pow_le_pow_left₀ hd₁_nn hd₁_bound 4).trans_eq' (by ring) |>.trans_eq (by ring)
    have hB_rk_real : (B.rank : ℝ) ≤ (R.rank : ℝ) + C_inc * d₁ ^ 3 * d₁ + 1 := by
      have hceil : (⌈C_inc * d₁ ^ 3 * d₁⌉₊ : ℝ) ≤ C_inc * d₁ ^ 3 * d₁ + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hcast : (B.rank : ℝ) ≤ (C'.rank : ℝ) + (⌈C_inc * d₁ ^ 3 * d₁⌉₊ : ℝ) := by
        exact_mod_cast hB_rk
      rw [hC'_rk] at hcast; linarith
    have hmul := mul_le_mul_of_nonneg_left hd₁_4 (by linarith : 0 ≤ C_inc)
    dsimp only [C_rk]; linarith
  · have hC''_from_R := bohr_card_dilate_chain R C₀ C' C'' hσ0 hσ_lt1 hσ₁0 hσ₁_lt1 hσ₂0 hσ₂_lt1
      hC₀_rk hC₀_fs hC'_rk hC'eq hC''eq h6400₁ h6400₂
    have hcomb :
        Real.exp (-(C_inc * (d₁ ^ 3 * d₁ + (R.rank : ℝ)) *
            (1 + d₁ + d₁ + Real.log (R.rank : ℝ)) +
            (R.rank : ℝ) * (Real.log 4 + Real.log (1 / σ) +
              2 * Real.log 6400 + 2 * Real.log (R.rank : ℝ)))) * (#R.toFinset : ℝ) ≤
          (#B.toFinset : ℝ) := by
      rw [neg_add, Real.exp_add, mul_assoc]
      rw [hC'_rk] at hB_sz
      rw [neg_mul, neg_mul] at hB_sz
      exact (mul_le_mul_of_nonneg_left hC''_from_R (Real.exp_nonneg _)).trans hB_sz
    have h1d_le : 1 + d₁ + d₁ ≤ K_2 * d ^ 2 := by
      have h1_d2 : 1 ≤ (1 / d₀ ^ 2) * d ^ 2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hd₀_pos 2), one_mul]
        exact pow_le_pow_left₀ hd₀_pos.le hd_ge_min 2
      dsimp only [K_2]; linarith [hd₁_bound]
    have hexp_bd := bohr_density_exponent_bound (C_inc := C_inc) (show 0 ≤ C_inc by linarith)
      hKd_nn hK2_nn hd₀_pos hrk1 hd_ge_min hσ_19200 hσ0 hd₁_nn hd₁_nn hd₁_bound hd₁_bound h1d_le
    have hexp_mono :
        Real.exp (-C_d * ((R.rank : ℝ) * Real.log (1 / σ) + (R.rank : ℝ) * d ^ 2 +
            (R.rank : ℝ) * d * Real.log (R.rank : ℝ) + d ^ 10)) ≤
          Real.exp (-(C_inc * (d₁ ^ 3 * d₁ + (R.rank : ℝ)) *
              (1 + d₁ + d₁ + Real.log (R.rank : ℝ)) +
              (R.rank : ℝ) * (Real.log 4 + Real.log (1 / σ) +
                2 * Real.log 6400 + 2 * Real.log (R.rank : ℝ)))) := by
      apply Real.exp_le_exp.mpr; dsimp only [C_d]; linarith
    exact (mul_le_mul_of_nonneg_right hexp_mono (Nat.cast_nonneg _)).trans hcomb
  · have hB_in' : 1 - ε / 64 ≤ expectInner (expectConv (normalizedIndicator B.toFinset)
        (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
        (indicatorFun (Finset.univ.filter fun y : G ↦
          (1 - ε / 64) * expectLpNormWeighted ν p' (normalizedDensity f) <
            normalizedDensity f y)) := by
      dsimp only [S] at hB_in
      simpa only [show (ε / 32) / 2 = ε / 64 by ring] using hB_in
    exact bohr_expectLinfNorm_of_expectInner_ge hε0 hε1 (by positivity) hp'_ge' B f
      (diagConvSum_nonneg col (R.dilate σ).toFinset) hM₁_ne hM₂_ne hB_in'

end StrucVsPseudoBohr

end Papers.arxiv_2404_07380
