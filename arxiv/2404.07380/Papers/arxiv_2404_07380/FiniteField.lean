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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2404_07380.Defs
public import Papers.arxiv_2404_07380.Sifting
public import Papers.arxiv_2404_07380.SpreadSets

import PaperLib.Combinatorics.Additive.AlmostPeriodicity
import PaperLib.Combinatorics.Additive.SpectralMoments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Finite-Field Simultaneous Spreadness and Structure-vs.-Pseudorandomness

Formalizes Section 3 (`ostuni_2025.tex`, lines 400–660) of `arXiv:2404.07380`:

- `Papers.arxiv_2404_07380.exists_subspace_isSimSpreadSubspace` (`lem:spreadness_ff`)
- `Papers.arxiv_2404_07380.expectInner_normalizedDensity_sub_le_or_expectLpNorm_ge`
  (`lem:nonuniform_ff`)
- `Papers.arxiv_2404_07380.expectLpNorm_sum_diffConv_translateFun_le` (`lem:decoupling_ff`)
- `Papers.arxiv_2404_07380.exists_expectLpNorm_normalizedDensity_diagConvSum_ge`
  (`cor:unbalancing_ff`)
- `Papers.arxiv_2404_07380.exists_sifted_subsets_diagConvSum_univ` (`cor:robust_witness_ff`),
  built on `Papers.arxiv_2404_07380.exists_sifted_subsets_diagConvSum` from `Sifting`
- `Papers.arxiv_2404_07380.exists_subspace_expectInner_expectConv_diffConv_ge_half`
  (`cor:periodicity_ff`)
- `Papers.arxiv_2404_07380.strucvspseudo_ff` (`thm:strucvspseudo_ff`)

Results 1–5 use only standard Lean axioms; `cor:periodicity_ff` and `thm:strucvspseudo_ff` depend
on `AddChar.finiteFieldAlmostPeriodicity_pillar`.
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07380

/-! ### Iterative Simultaneous Spreadness (`lem:spreadness_ff`) -/

section SpreadnessFF

private lemma sum_vadd_eq_sum {E : Type*} [AddCommGroup E] [DecidableEq E]
    (a : E) (s : Finset E) (φ : E → ℝ) : ∑ g ∈ a +ᵥ s, φ g = ∑ u ∈ s, φ (a + u) := by
  rw [Finset.vadd_finset_def, Finset.sum_image fun _ _ _ _ h ↦ by simpa [vadd_eq_add] using h]; rfl

private lemma sum_vadd_subFinset {E : Type*} [AddCommGroup E] [Finite E] [DecidableEq E]
    {F : Type*} [Field F] [Module F E] (W V : Submodule F E) (hVW : V ≤ W) (w : E) (φ : E → ℝ) :
    let Wf := (Set.toFinite (W : Set E)).toFinset
    let Vf := (Set.toFinite (V : Set E)).toFinset
    ∑ v ∈ Wf, ∑ g ∈ (w + v) +ᵥ Vf, φ g = (#Vf : ℝ) * ∑ g ∈ w +ᵥ Wf, φ g := by
  classical
  intro Wf Vf; simp_rw [sum_vadd_eq_sum]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_bij (fun v _ ↦ v + u)
    (fun _ hv ↦ (Set.Finite.mem_toFinset _).mpr
      (W.add_mem ((Set.Finite.mem_toFinset _).mp hv) (hVW ((Set.Finite.mem_toFinset _).mp hu))))
    (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun x hx ↦ ⟨x - u, (Set.Finite.mem_toFinset _).mpr
      (W.sub_mem ((Set.Finite.mem_toFinset _).mp hx) (hVW ((Set.Finite.mem_toFinset _).mp hu))),
      sub_add_cancel x u⟩) (fun x _ ↦ congrArg φ (add_assoc w x u))

private lemma card_subFinset_eq_natCard {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    [Finite E] (W : Submodule F E) : #((Set.toFinite (W : Set E)).toFinset) = Nat.card W := by
  classical
  have := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe ((Set.toFinite (W : Set E)).toFinset)]
  exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩,
    fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma two_pow_lt_one_add_pow_ceil {ε d : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hd : 0 ≤ d) :
    (2 : ℝ) ^ d < (1 + ε) ^ (⌈2 * d / ε⌉₊ + 1) := by
  have hpos : 0 < 1 - ε / 2 := by linarith
  have h1 : 1 - ε / 2 ≤ (Real.exp (ε / 2))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(ε / 2))]
  have hexp_le : Real.exp (ε / 2) ≤ 1 + ε :=
    (by simpa only [inv_inv] using inv_anti₀ hpos h1 : Real.exp (ε / 2) ≤ (1 - ε / 2)⁻¹).trans
      ((inv_le_iff_one_le_mul₀ hpos).mpr (by nlinarith))
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hd_le : d ≤ (⌈2 * d / ε⌉₊ : ℝ) * (ε / 2) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * d / ε)) hε0.le
    rw [div_mul_cancel₀ _ hε0.ne'] at this; linarith
  calc (2 : ℝ) ^ d = Real.exp (Real.log 2 * d) := Real.rpow_def_of_pos (by norm_num) d
    _ < Real.exp (((⌈2 * d / ε⌉₊ + 1 : ℕ) : ℝ) * (ε / 2)) := Real.exp_lt_exp.mpr (by
        have := mul_le_of_le_one_left hd hlog2; push_cast; linarith)
    _ = (Real.exp (ε / 2)) ^ (⌈2 * d / ε⌉₊ + 1) := Real.exp_nat_mul _ _
    _ ≤ (1 + ε) ^ (⌈2 * d / ε⌉₊ + 1) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le _

private lemma spreadness_ff_dens_step
    {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [Fintype E] [DecidableEq E]
    {ε d : ℝ} (hε0 : 0 < ε) {r k : ℕ} (col : E → Finset E) (W : Submodule F E) (w : E) (x : E → E)
    (hdens : (1 + ε) ^ k * (2 : ℝ) ^ (-d) * (#((Set.toFinite (W : Set E)).toFinset) : ℝ) ^ 3 ≤
      ∑ g ∈ w +ᵥ (Set.toFinite (W : Set E)).toFinset,
        (#((-x g +ᵥ col g) ∩ (Set.toFinite (W : Set E)).toFinset) : ℝ) ^ 2)
    (hnot : ¬ IsSimSpreadSubspace W (w +ᵥ (Set.toFinite (W : Set E)).toFinset) r (1 + ε)
      (fun g ↦ (-x g +ᵥ col g) ∩ (Set.toFinite (W : Set E)).toFinset)) :
    ∃ V : Submodule F E, ∃ x' : E → E, ∃ w' : E,
      let Vf := (Set.toFinite (V : Set E)).toFinset
      Module.finrank F (E ⧸ V) ≤ Module.finrank F (E ⧸ W) + r ∧
      (1 + ε) ^ (k + 1) * (2 : ℝ) ^ (-d) * (#Vf : ℝ) ^ 3 <
        ∑ g ∈ w' +ᵥ Vf, (#((-x' g +ᵥ col g) ∩ Vf) : ℝ) ^ 2 := by
  classical
  let Wf := (Set.toFinite (W : Set E)).toFinset
  rw [isSimSpreadSubspace_def] at hnot; push Not at hnot
  obtain ⟨U, hU_rk, y, hnot_le⟩ := hnot
  let V : Submodule F E := U.map W.subtype; have hVW : V ≤ W := Submodule.map_subtype_le W U
  let Vf := (Set.toFinite (V : Set E)).toFinset
  have hVf_eq : Vf = ((Subtype.val '' (U : Set W)) |> Set.toFinite).toFinset := by
    ext z; simp [Vf, V]
  have : Module.Finite F E := Module.Finite.of_finite
  have : Module.Finite F W := Module.Finite.of_finite
  have hcodim : Module.finrank F (E ⧸ V) ≤ Module.finrank F (E ⧸ W) + r := by
    have := Submodule.finrank_quotient_add_finrank V
    have := Submodule.finrank_quotient_add_finrank W
    have := Submodule.finrank_quotient_add_finrank U
    have hUV : Module.finrank F U = Module.finrank F V :=
      (U.equivMapOfInjective W.subtype Subtype.val_injective).finrank_eq
    omega
  have hinter_eq : ∀ g : E,
      (-(y g : E) +ᵥ ((-x g +ᵥ col g) ∩ Wf)) ∩ Vf = (-(x g + (y g : E)) +ᵥ col g) ∩ Vf := by
    intro g; ext z; simp only [Finset.mem_inter, Finset.mem_vadd_finset, vadd_eq_add]
    refine ⟨fun ⟨⟨_, ⟨⟨c, hc, hca⟩, _⟩, haz⟩, hzV⟩ ↦ ⟨⟨c, hc, by rw [← haz, ← hca]; abel⟩, hzV⟩,
      fun ⟨⟨c, hc, hcz⟩, hzV⟩ ↦ ⟨⟨(y g : E) + z, ⟨⟨c, hc, by rw [← hcz]; abel⟩,
        by simpa [Wf] using W.add_mem (y g).2 (hVW (by simpa [Vf] using hzV))⟩, by abel⟩, hzV⟩⟩
  set wcard : ℝ := (#Wf : ℝ); set vcard : ℝ := (#Vf : ℝ)
  have hWf_pos : 0 < wcard := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨0, by simp [Wf]⟩)
  have hVf_pos : 0 < vcard := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨0, by simp [Vf]⟩)
  have hW_card : (Nat.card W : ℝ) = wcard := by
    dsimp only [wcard]; exact_mod_cast (card_subFinset_eq_natCard W).symm
  let φ : E → ℝ := fun g ↦ (#((-(x g + (y g : E)) +ᵥ col g) ∩ Vf) : ℝ) ^ 2
  set S_old : ℝ := ∑ g ∈ w +ᵥ Wf, (#((-x g +ᵥ col g) ∩ Wf) : ℝ) ^ 2
  set S_new : ℝ := ∑ g ∈ w +ᵥ Wf, φ g
  have hsum_gt : (1 + ε) * (vcard / wcard) ^ 2 * S_old < S_new := by
    have hlt' : (1 + ε) * ∑ g ∈ w +ᵥ Wf, ((#((-x g +ᵥ col g) ∩ Wf) : ℝ) / wcard) ^ 2 <
        ∑ g ∈ w +ᵥ Wf, φ g / vcard ^ 2 := by
      rw [← hW_card]; refine lt_of_lt_of_eq (lt_of_not_ge hnot_le) (Finset.sum_congr rfl fun g _ ↦
        by dsimp only [φ, vcard]; rw [← hVf_eq, hinter_eq g, div_pow])
    have hmul := mul_lt_mul_of_pos_right hlt' (pow_pos hVf_pos 2)
    rw [← Finset.sum_div, div_mul_cancel₀ _ (pow_ne_zero 2 hVf_pos.ne')] at hmul
    have hlhs : ((1 + ε) * ∑ g ∈ w +ᵥ Wf, ((#((-x g +ᵥ col g) ∩ Wf) : ℝ) / wcard) ^ 2) *
        vcard ^ 2 = (1 + ε) * (vcard / wcard) ^ 2 * S_old := by
      simp_rw [div_pow, ← Finset.sum_div]; dsimp only [S_old]; ring
    linarith
  have havg_lt : ∑ _v ∈ Wf, ((1 + ε) * (vcard / wcard) ^ 3 * S_old) <
      ∑ v ∈ Wf, ∑ g ∈ (w + v) +ᵥ Vf, φ g := by
    rw [sum_vadd_subFinset W V hVW w φ, Finset.sum_const, nsmul_eq_mul]
    have := mul_lt_mul_of_pos_left hsum_gt hVf_pos
    have : wcard * ((1 + ε) * (vcard / wcard) ^ 3 * S_old) =
        vcard * ((1 + ε) * (vcard / wcard) ^ 2 * S_old) := by field_simp [hWf_pos.ne']
    change wcard * ((1 + ε) * (vcard / wcard) ^ 3 * S_old) < vcard * S_new; linarith
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_lt_of_sum_lt havg_lt
  have hleft : (1 + ε) ^ (k + 1) * (2 : ℝ) ^ (-d) * vcard ^ 3 =
      (1 + ε) * (vcard / wcard) ^ 3 * ((1 + ε) ^ k * (2 : ℝ) ^ (-d) * wcard ^ 3) := by
    rw [pow_succ', div_pow]; field_simp [pow_ne_zero 3 hWf_pos.ne']
  exact ⟨V, fun g ↦ x g + (y g : E), w + v₀, hcodim,
    lt_of_le_of_lt (hleft.symm ▸ mul_le_mul_of_nonneg_left hdens (by positivity)) hv₀⟩

/-- **Finite-field simultaneous spreadness** (`lem:spreadness_ff`, `ostuni_2025.tex:403-424`;
holds for all `r : ℕ`). -/
theorem exists_subspace_isSimSpreadSubspace
    {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [Fintype E] [DecidableEq E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (r : ℕ)
    {d : ℝ} (hd : 0 ≤ d) (col : E → Finset E)
    (hcol : (2 : ℝ) ^ (-d) * (Fintype.card E : ℝ) ^ 3 ≤ ∑ g : E, (#(col g) : ℝ) ^ 2) :
    ∃ V : Submodule F E, ∃ x : E → E, ∃ w : E,
      let Vf := (Set.toFinite (V : Set E)).toFinset
      Module.finrank F (E ⧸ V) ≤ r * ⌈2 * d / ε⌉₊ ∧
      IsSimSpreadSubspace V (w +ᵥ Vf) r (1 + ε) (fun g ↦ (-x g +ᵥ col g) ∩ Vf) ∧
      (2 : ℝ) ^ (-d) * (#Vf : ℝ) ^ 3 ≤ ∑ g ∈ w +ᵥ Vf, (#((-x g +ᵥ col g) ∩ Vf) : ℝ) ^ 2 := by
  classical
  have hdrop : ∀ {W : Submodule F E} {x : E → E} {w : E} {k : ℕ},
      (1 + ε) ^ k * (2 : ℝ) ^ (-d) * (#((Set.toFinite (W : Set E)).toFinset) : ℝ) ^ 3 ≤
        ∑ g ∈ w +ᵥ (Set.toFinite (W : Set E)).toFinset,
          (#((-x g +ᵥ col g) ∩ (Set.toFinite (W : Set E)).toFinset) : ℝ) ^ 2 →
      (2 : ℝ) ^ (-d) * (#((Set.toFinite (W : Set E)).toFinset) : ℝ) ^ 3 ≤
        ∑ g ∈ w +ᵥ (Set.toFinite (W : Set E)).toFinset,
          (#((-x g +ᵥ col g) ∩ (Set.toFinite (W : Set E)).toFinset) : ℝ) ^ 2 := fun h ↦
    (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (show (1 : ℝ) ≤ 1 + ε by linarith))).trans (by simpa only [mul_assoc] using h)
  have hrec : ∀ k : ℕ,
      (∃ V : Submodule F E, ∃ x : E → E, ∃ w : E,
        let Vf := (Set.toFinite (V : Set E)).toFinset
        Module.finrank F (E ⧸ V) ≤ r * k ∧
        IsSimSpreadSubspace V (w +ᵥ Vf) r (1 + ε) (fun g ↦ (-x g +ᵥ col g) ∩ Vf) ∧
        (2 : ℝ) ^ (-d) * (#Vf : ℝ) ^ 3 ≤ ∑ g ∈ w +ᵥ Vf, (#((-x g +ᵥ col g) ∩ Vf) : ℝ) ^ 2) ∨
      (∃ W : Submodule F E, ∃ x : E → E, ∃ w : E,
        let Wf := (Set.toFinite (W : Set E)).toFinset
        Module.finrank F (E ⧸ W) ≤ r * k ∧
        (1 + ε) ^ k * (2 : ℝ) ^ (-d) * (#Wf : ℝ) ^ 3 ≤
          ∑ g ∈ w +ᵥ Wf, (#((-x g +ᵥ col g) ∩ Wf) : ℝ) ^ 2) := by
    intro k; induction k with
    | zero =>
        right; refine ⟨⊤, fun _ ↦ 0, 0, ?_, ?_⟩
        · have : Subsingleton (E ⧸ (⊤ : Submodule F E)) :=
            Submodule.Quotient.subsingleton_iff.mpr rfl
          rw [Module.finrank_zero_of_subsingleton]; omega
        · have htop : (Set.toFinite ((⊤ : Submodule F E) : Set E)).toFinset = Finset.univ := by
            ext g; simp
          dsimp only; rw [htop, zero_vadd, Finset.card_univ, pow_zero, one_mul]
          simpa [neg_zero, zero_vadd] using hcol
    | succ k ih =>
        rcases ih with ⟨V, x, w, hcodim, hsp, hdens⟩ | ⟨W, x, w, hcodim, hdens⟩
        · exact Or.inl ⟨V, x, w, hcodim.trans (Nat.mul_le_mul_left r (Nat.le_succ k)), hsp, hdens⟩
        · by_cases hsp : IsSimSpreadSubspace W (w +ᵥ (Set.toFinite (W : Set E)).toFinset) r
              (1 + ε) (fun g ↦ (-x g +ᵥ col g) ∩ (Set.toFinite (W : Set E)).toFinset)
          · exact Or.inl ⟨W, x, w, hcodim.trans (Nat.mul_le_mul_left r (Nat.le_succ k)), hsp,
              hdrop hdens⟩
          · obtain ⟨V, x', w', hcodim', hlt⟩ := spreadness_ff_dens_step hε0 col W w x hdens hsp
            exact Or.inr ⟨V, x', w', hcodim'.trans (by nlinarith), hlt.le⟩
  rcases hrec ⌈2 * d / ε⌉₊ with h | ⟨W, x, w, hcodim, hdens⟩
  · exact h
  · by_cases hsp : IsSimSpreadSubspace W (w +ᵥ (Set.toFinite (W : Set E)).toFinset) r (1 + ε)
        (fun g ↦ (-x g +ᵥ col g) ∩ (Set.toFinite (W : Set E)).toFinset)
    · exact ⟨W, x, w, hcodim, hsp, hdrop hdens⟩
    · exfalso; obtain ⟨V, x', w', _, hlt_rhs⟩ := spreadness_ff_dens_step hε0 col W w x hdens hsp
      let Vf := (Set.toFinite (V : Set E)).toFinset
      have hVf_pos : (0 : ℝ) < #Vf := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨0, by simp [Vf]⟩)
      have hrhs_le : ∑ g ∈ w' +ᵥ Vf, (#((-x' g +ᵥ col g) ∩ Vf) : ℝ) ^ 2 ≤ (#Vf : ℝ) ^ 3 :=
        (Finset.sum_le_sum fun g _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
          (show (#((-x' g +ᵥ col g) ∩ Vf) : ℝ) ≤ #Vf from by
            exact_mod_cast Finset.card_le_card
              (Finset.inter_subset_right : (-x' g +ᵥ col g) ∩ Vf ⊆ Vf)) 2).trans_eq
          (by rw [Finset.sum_const, Finset.card_vadd_finset, nsmul_eq_mul]; ring)
      have hlt_one : (1 + ε) ^ (⌈2 * d / ε⌉₊ + 1) * (2 : ℝ) ^ (-d) < 1 :=
        lt_of_mul_lt_mul_right (by linarith : _ < 1 * (#Vf : ℝ) ^ 3) (pow_nonneg hVf_pos.le 3)
      rw [Real.rpow_neg (by norm_num), mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d),
        one_mul] at hlt_one
      linarith [two_pow_lt_one_add_pow_ceil hε0 hε1 hd]

end SpreadnessFF

/-! ### Non-Uniformity (`lem:nonuniform_ff`) -/

section NonuniformFF

/-- **Non-uniformity from few skew corners** (`lem:nonuniform_ff`, `ostuni_2025.tex:475-489`).
Uses `p = 2 * max 1 ⌈d⌉₊` so `p` is always even and `≥ 2` even when `d = 0`. -/
theorem expectInner_normalizedDensity_sub_le_or_expectLpNorm_ge
    {G : Type*} [AddCommGroup G] [Fintype G]
    {ε d : ℝ} (hε : 0 < ε) (f : G → ℝ) (col : G → Finset G)
    (hcol : (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) ^ 2 ≤ ∑ g : G, (#(col g) : ℝ)) :
    |expectInner (normalizedDensity f)
        (normalizedDensity (fun x : G ↦ (#(col x) : ℝ))) - 1| ≤ ε ∨
      ∃ p : ℕ, Even p ∧ 2 ≤ p ∧ p ≤ 2 * max 1 ⌈d⌉₊ ∧
        ε / 2 ≤ expectLpNorm p (fun x : G ↦ normalizedDensity f x - 1) := by
  have hG_ne : Nonempty G := ⟨0⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  set p : ℕ := 2 * max 1 ⌈d⌉₊
  have hp_even : Even p := ⟨max 1 ⌈d⌉₊, by ring⟩
  have hp2 : 2 ≤ p := by dsimp only [p]; omega
  have hp1 : 1 ≤ p := by omega
  by_cases hf0 : 𝔼 x : G, f x = 0
  · have hμ0 : normalizedDensity f = 0 := by ext x; simp [normalizedDensity_apply, hf0]
    by_cases hε1 : 1 ≤ ε
    · exact Or.inl (by simp [hμ0, expectInner_def, hε1])
    · refine Or.inr ⟨p, hp_even, hp2, le_rfl, ?_⟩
      rw [show (fun x : G ↦ normalizedDensity f x - 1) = fun _ ↦ (-1 : ℝ) from
          funext fun x ↦ by rw [hμ0, Pi.zero_apply, zero_sub], expectLpNorm_def]
      simp_rw [abs_neg, abs_one, one_pow]; rw [Fintype.expect_const, Real.one_rpow]; linarith
  · by_cases h1 : |expectInner (normalizedDensity f)
        (normalizedDensity (fun x : G ↦ (#(col x) : ℝ))) - 1| ≤ ε
    · exact Or.inl h1
    refine Or.inr ⟨p, hp_even, hp2, le_rfl, ?_⟩
    have hgt := lt_of_not_ge h1
    let D : G → ℝ := fun x ↦ (#(col x) : ℝ); let D' : G → ℝ := fun x ↦ D x / Fintype.card G
    have hED' : (2 : ℝ) ^ (-d) ≤ 𝔼 x : G, D' x := by
      rw [Fintype.expect_eq_sum_div_card]; dsimp only [D']
      rw [← Finset.sum_div, div_div, le_div_iff₀ (mul_pos hG_pos hG_pos)]
      simpa only [D, ← sq, mul_assoc] using hcol
    have hED'_pos : 0 < 𝔼 x : G, D' x := lt_of_lt_of_le (by positivity) hED'
    have hED_pos : 0 < 𝔼 x : G, D x := by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_pos (lt_of_lt_of_le (by positivity) hcol) hG_pos
    have hsub_eq : expectInner (normalizedDensity f) (normalizedDensity D) - 1 =
        expectInner (fun x ↦ normalizedDensity f x - 1) (normalizedDensity D) := by
      have h1_eq : expectInner (fun _ ↦ 1) (normalizedDensity D) = 1 := by
        simp only [expectInner_def, one_mul, expect_normalizedDensity_eq_one hED_pos.ne']
      conv_lhs => rw [← h1_eq, ← expectInner_sub_left]
      rfl
    have hμD_eq : normalizedDensity D = fun x ↦ (𝔼 y : G, D' y)⁻¹ * D' x := by
      ext x; have hED_eq : 𝔼 y : G, D y = (Fintype.card G : ℝ) * 𝔼 y : G, D' y := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
        dsimp only [D']; rw [← Finset.sum_div, mul_div_cancel₀ _ hG_pos.ne']
      rw [normalizedDensity_apply, hED_eq]; dsimp only [D']; field_simp [hG_pos.ne']
    have hhold := abs_expectInnerWeighted_le_expectLpNormWeighted (ν := fun _ ↦ (1 : ℝ))
      (f := fun x ↦ normalizedDensity f x - 1) (g := D') (fun _ ↦ zero_le_one)
      (fun x ↦ div_nonneg (Nat.cast_nonneg _) hG_pos.le) (fun x ↦ (div_le_one hG_pos).mpr
        (by dsimp only [D]; exact_mod_cast Finset.card_le_univ (col x))) hp1
    rw [expectInnerWeighted_one, expectLpNormWeighted_one] at hhold; simp only [one_mul] at hhold
    have hbound : |expectInner (fun x ↦ normalizedDensity f x - 1) (normalizedDensity D)| ≤
        expectLpNorm p (fun x ↦ normalizedDensity f x - 1) * (𝔼 y : G, D' y) ^ (-(p : ℝ)⁻¹) := by
      rw [hμD_eq, expectInner_comm, expectInner_smul_left, expectInner_comm, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hED'_pos.le)]
      calc (𝔼 y : G, D' y)⁻¹ * |expectInner (fun x ↦ normalizedDensity f x - 1) D'|
          ≤ (𝔼 y : G, D' y)⁻¹ * (expectLpNorm p (fun x ↦ normalizedDensity f x - 1) *
              (𝔼 y : G, D' y) ^ (1 - (p : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hED'_pos.le)
        _ = expectLpNorm p (fun x ↦ normalizedDensity f x - 1) * (𝔼 y : G, D' y) ^ (-(p : ℝ)⁻¹) :=
            by rw [← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add hED'_pos]; ring_nf
    have hpow_le : (𝔼 y : G, D' y) ^ (-(p : ℝ)⁻¹) ≤ 2 := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
      have h2 : (𝔼 y : G, D' y)⁻¹ ≤ (2 : ℝ) ^ d := inv_le_of_inv_le₀ (by positivity)
        (by rw [Real.rpow_neg (by norm_num)] at hED'; exact hED')
      have hd_le_p : d ≤ p := (Nat.le_ceil d).trans
        (by exact_mod_cast (le_max_right 1 ⌈d⌉₊).trans (by omega : max 1 ⌈d⌉₊ ≤ p))
      calc (𝔼 y : G, D' y) ^ (-(p : ℝ)⁻¹) = ((𝔼 y : G, D' y)⁻¹) ^ ((p : ℝ)⁻¹) := by
            rw [Real.inv_rpow hED'_pos.le, Real.rpow_neg hED'_pos.le]
        _ ≤ ((2 : ℝ) ^ d) ^ ((p : ℝ)⁻¹) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hED'_pos.le) h2 (inv_nonneg.mpr hp_pos.le)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((mul_inv_le_iff₀ hp_pos).mpr (by linarith))
        _ = 2 := Real.rpow_one 2
    have hnorm_nn : 0 ≤ expectLpNorm p (fun x ↦ normalizedDensity f x - 1) := by
      rw [expectLpNorm_def]; exact Real.rpow_nonneg (Finset.expect_nonneg fun _ _ ↦ by positivity) _
    rw [hsub_eq] at hgt
    linarith [hgt.trans_le (hbound.trans (mul_le_mul_of_nonneg_left hpow_le hnorm_nn))]

end NonuniformFF

/-! ### Decoupling and Unbalancing (`lem:decoupling_ff`, `cor:unbalancing_ff`) -/

section DecouplingAndUnbalancingFF

private lemma addChar_norm_eq_one {G : Type*} [AddCommGroup G] [Finite G]
    (γ : AddChar G ℂ) (g : G) : ‖γ g‖ = 1 := by
  have hord := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hord.ne').mp (by
    rw [← norm_pow, ← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero,
      AddChar.map_zero_eq_one, norm_one, one_pow])

/-- **Finite-field decoupling inequality** (`lem:decoupling_ff`, `ostuni_2025.tex:494-508`).
Holds for all even integers `p ≥ 1` (`Even p` is necessary for general real-valued `f`). -/
theorem expectLpNorm_sum_diffConv_translateFun_le
    {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (f : G → G → ℝ) {p : ℕ} (hp_even : Even p) (hp : 1 ≤ p) :
    expectLpNorm p (fun x : G ↦ ∑ g ∈ S, diffConv (f g) (translateFun (f g) g) x) ≤
      expectLpNorm p (fun x : G ↦ ∑ g ∈ S, diffConv (f g) (f g) x) := by
  let F₁ : G → ℝ := fun x ↦ ∑ g ∈ S, diffConv (f g) (translateFun (f g) g) x
  let F₂ : G → ℝ := fun x ↦ ∑ g ∈ S, diffConv (f g) (f g) x
  let Φ : AddChar G ℂ → ℝ := fun χ ↦ ∑ g ∈ S, ‖fourierTransform (fun x ↦ (f g x : ℂ)) χ‖ ^ 2
  have hre : ∀ H : G → ℝ, 𝔼 x : G, H x ^ p =
      (iterFourierConv p (fourierTransform (fun x ↦ (H x : ℂ))) 0).re := fun H ↦ by
    rw [← fourierTransform_pow_eq_iterFourierConv _ hp, fourierTransform_zero_char,
      Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hF₂_re : 𝔼 x : G, F₂ x ^ p = (iterFourierConv p (fun χ ↦ (Φ χ : ℂ)) 0).re := by
    have hft : fourierTransform (fun x ↦ (F₂ x : ℂ)) = fun χ ↦ (Φ χ : ℂ) := by
      ext χ; rw [show (fun x ↦ (F₂ x : ℂ)) = ∑ g ∈ S, fun x ↦ (diffConv (f g) (f g) x : ℂ) from
        funext fun _ ↦ by simp [F₂], fourierTransform_sum, Finset.sum_apply]
      simp_rw [fourierTransform_diffConv, Complex.star_def, mul_comm (starRingEnd ℂ _),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Φ, Complex.ofReal_sum]
    rw [hre F₂, hft]
  have hnorm_le : ∀ χ : AddChar G ℂ, ‖fourierTransform (fun x ↦ (F₁ x : ℂ)) χ‖ ≤ Φ χ := by
    intro χ; rw [show (fun x ↦ (F₁ x : ℂ)) =
        ∑ g ∈ S, fun x ↦ (diffConv (f g) (translateFun (f g) g) x : ℂ) from
        funext fun _ ↦ by simp [F₁], fourierTransform_sum, Finset.sum_apply]
    refine (norm_sum_le S _).trans_eq (Finset.sum_congr rfl fun g _ ↦ ?_)
    have htr : (fun x ↦ (translateFun (f g) g x : ℂ)) = fun x ↦ (f g (x - g) : ℂ) :=
      funext fun _ ↦ by simp [translateFun_apply]
    rw [fourierTransform_diffConv, htr, fourierTransform_translate (fun x ↦ (f g x : ℂ)) g χ,
      mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_mul, addChar_norm_eq_one, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  have hexp_le : 𝔼 x : G, |F₁ x| ^ p ≤ 𝔼 x : G, |F₂ x| ^ p := by
    simp_rw [hp_even.pow_abs]
    calc 𝔼 x : G, F₁ x ^ p
        = (iterFourierConv p (fourierTransform (fun x ↦ (F₁ x : ℂ))) 0).re := hre F₁
      _ ≤ ‖iterFourierConv p (fourierTransform (fun x ↦ (F₁ x : ℂ))) 0‖ := Complex.re_le_norm _
      _ ≤ (iterFourierConv p (fun χ ↦ (‖fourierTransform (fun x ↦ (F₁ x : ℂ)) χ‖ : ℂ)) 0).re :=
          iterFourierConv_norm_le _ 0
      _ ≤ (iterFourierConv p (fun χ ↦ (Φ χ : ℂ)) 0).re :=
          iterFourierConv_mono_real (fun χ ↦ norm_nonneg _) hnorm_le 0
      _ = 𝔼 x : G, F₂ x ^ p := hF₂_re.symm
  rw [expectLpNorm_def, expectLpNorm_def]
  exact Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ ↦ by positivity) hexp_le
    (inv_nonneg.mpr (Nat.cast_nonneg p))

private lemma diffConv_sub_const_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (u v : G → ℝ) (c : ℝ) (hu : 𝔼 x : G, u x = c) (hv : 𝔼 x : G, v x = c) (x : G) :
    diffConv (fun y ↦ u y - c) (fun y ↦ v y - c) x = diffConv u v x - c ^ 2 := by
  have hvx : 𝔼 y : G, v (x + y) = c := by
    rw [← hv]; exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
  have hsplit : (fun y : G ↦ (u y - c) * (v (x + y) - c)) =
      fun y ↦ (u y * v (x + y) - c * v (x + y)) - (c * u y - c ^ 2) := by ext y; ring
  rw [diffConv_apply, diffConv_apply, hsplit, Finset.expect_sub_distrib, Finset.expect_sub_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty, hvx, hu]; ring

private lemma isSpectrallyNonneg_one {G : Type*} [AddCommGroup G] [Fintype G] :
    IsSpectrallyNonneg (fun _ : G ↦ (1 : ℝ)) := by
  rw [isSpectrallyNonneg_def]; intro γ; by_cases hγ : γ = 0
  · exact ⟨1, zero_le_one, (fourierTransform_const (1 : ℂ) γ).trans (by simp [hγ])⟩
  · exact ⟨0, le_rfl, (fourierTransform_const (1 : ℂ) γ).trans (by simp [hγ])⟩

private lemma isSpectrallyNonneg_normalizedDensity_sub_one {G : Type*} [AddCommGroup G] [Fintype G]
    {h : G → ℝ} (hh : IsSpectrallyNonneg h) (hpos : 0 < 𝔼 x : G, h x) :
    IsSpectrallyNonneg (fun x : G ↦ normalizedDensity h x - 1) := by
  rw [isSpectrallyNonneg_def] at hh ⊢; intro γ; by_cases hγ : γ = 0
  · subst hγ; refine ⟨0, le_rfl, ?_⟩; rw [fourierTransform_zero_char]
    have hnorm : (𝔼 x : G, ((normalizedDensity h x - 1 : ℝ) : ℂ)) =
        ((𝔼 x : G, (normalizedDensity h x - 1) : ℝ) : ℂ) := by
      simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
    rw [hnorm, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
      expect_normalizedDensity_eq_one hpos.ne', sub_self, Complex.ofReal_zero]
  · obtain ⟨r, hr0, hr_eq⟩ := hh γ
    refine ⟨(𝔼 y : G, h y)⁻¹ * r, mul_nonneg (inv_nonneg.mpr hpos.le) hr0, ?_⟩
    have hfun : (fun x : G ↦ ((normalizedDensity h x - 1 : ℝ) : ℂ)) =
        ((𝔼 y : G, h y : ℝ)⁻¹ : ℂ) • (fun x : G ↦ (h x : ℂ)) - (fun _ : G ↦ (1 : ℂ)) := by
      ext x; simp [normalizedDensity_apply, div_eq_inv_mul]
    rw [hfun, fourierTransform_sub, fourierTransform_smul, Pi.sub_apply, Pi.smul_apply,
      fourierTransform_const, smul_eq_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hγ),
      sub_zero, hr_eq]; push_cast; rfl

/-- **Finite-field unbalancing** (`cor:unbalancing_ff`, `ostuni_2025.tex:518-531`).
Requires `∃ g, (col g).Nonempty` (false when all `col g = ∅`). -/
theorem exists_expectLpNorm_normalizedDensity_diagConvSum_ge
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (col : G → Finset G), (∃ g : G, (col g).Nonempty) → ∀ {p : ℕ}, 1 ≤ p →
      ε ≤ expectLpNorm p (fun x : G ↦ normalizedDensity (skewConvSum col Finset.univ) x - 1) →
      ∃ p' : ℕ, 1 ≤ p' ∧ p' ≤ C * (p + 1) ∧
        1 + ε / 2 ≤ expectLpNorm p' (normalizedDensity (diagConvSum col Finset.univ)) := by
  obtain ⟨C, hC0, hUnbal⟩ := exists_expectLpNormWeighted_add_one_ge hε0 hε1
  refine ⟨C, hC0, ?_⟩
  intro G _ _ _ col ⟨g₀, hg₀⟩ p hp hskew
  have hG_ne : Nonempty G := ⟨0⟩
  let α_g : G → ℝ := fun g ↦ (#(col g) : ℝ) / Fintype.card G
  set α : ℝ := ∑ g : G, α_g g ^ 2
  have hα_pos : 0 < α := by
    have : (0 : ℝ) < #(col g₀) := Nat.cast_pos.mpr hg₀.card_pos
    have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    exact lt_of_lt_of_le (by dsimp only [α_g]; positivity)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ g₀))
  have hE_skew := expect_skewConvSum col Finset.univ
  have hE_diag := expect_diagConvSum col Finset.univ
  let f : G → G → ℝ := fun g x ↦ indicatorFun (col g) x - α_g g
  have htr : ∀ g x : G, translateFun (indicatorFun (col g)) g x = indicatorFun (g +ᵥ col g) x := by
    intro g x; rw [translateFun_apply]; by_cases hx : x - g ∈ col g
    · rw [indicatorFun_eq_one_of_mem hx, indicatorFun_eq_one_of_mem
        (Finset.mem_vadd_finset.mpr ⟨x - g, hx, by rw [vadd_eq_add]; abel⟩)]
    · have hn : x ∉ g +ᵥ col g := fun hm ↦ by
        rcases Finset.mem_vadd_finset.mp hm with ⟨y, hy, rfl⟩
        rw [vadd_eq_add, add_sub_cancel_left] at hx; exact hx hy
      rw [indicatorFun_eq_zero_of_notMem hx, indicatorFun_eq_zero_of_notMem hn]
  have hdiag_eq : ∀ x : G,
      ∑ g : G, diffConv (f g) (f g) x = diagConvSum col Finset.univ x - α := fun x ↦ by
    rw [diagConvSum_apply]; dsimp only [α]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ ↦
      diffConv_sub_const_eq _ _ (α_g g) (expect_indicatorFun _) (expect_indicatorFun _) x
  have hskew_eq : ∀ x : G,
      ∑ g : G, diffConv (f g) (translateFun (f g) g) x = skewConvSum col Finset.univ x - α := by
    intro x; rw [skewConvSum_apply]; dsimp only [α]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hft : translateFun (f g) g = fun y ↦ indicatorFun (g +ᵥ col g) y - α_g g := by
      ext y; dsimp only [f]; rw [translateFun_apply, ← htr g y, translateFun_apply]
    rw [hft]; exact diffConv_sub_const_eq _ _ (α_g g) (expect_indicatorFun _)
      (by rw [expect_indicatorFun, Finset.card_vadd_finset]) x
  let q : ℕ := if Even p then p else p + 1
  have hq_even : Even q := by by_cases h : Even p <;> simp [q, h, Nat.even_add_one]
  have hp_le_q : p ≤ q := by by_cases h : Even p <;> simp [q, h]
  have hq_le : q ≤ p + 1 := by by_cases h : Even p <;> simp [q, h]
  have hq1 : 1 ≤ q := hp.trans hp_le_q
  have hscale : ∀ (H : G → ℝ), 𝔼 x : G, H x = α → ∀ (D : G → ℝ), (∀ x, D x = H x - α) →
      expectLpNorm q (fun x ↦ normalizedDensity H x - 1) = α⁻¹ * expectLpNorm q D := by
    intro H hH D hD
    rw [show (fun x : G ↦ normalizedDensity H x - 1) = fun x ↦ α⁻¹ * D x from
        funext fun x ↦ by rw [normalizedDensity_apply, hH, hD x]; field_simp [hα_pos.ne'],
      ← expectLpNormWeighted_one, ← expectLpNormWeighted_one]
    exact expectLpNormWeighted_smul_of_nonneg _ (fun _ ↦ zero_le_one) hq1
      (inv_nonneg.mpr hα_pos.le) D
  have hq_skew : ε ≤ expectLpNormWeighted (fun _ ↦ 1) q
      (fun x : G ↦ normalizedDensity (skewConvSum col Finset.univ) x - 1) :=
    (by rwa [expectLpNormWeighted_one] : ε ≤ expectLpNormWeighted (fun _ ↦ 1) p _).trans
      (expectLpNormWeighted_mono isProbDist_const_one hp hp_le_q _)
  have hq_diag : ε ≤ expectLpNormWeighted (fun _ ↦ 1) q
      (fun x : G ↦ normalizedDensity (diagConvSum col Finset.univ) x - 1) := by
    rw [expectLpNormWeighted_one] at hq_skew ⊢
    rw [hscale (skewConvSum col Finset.univ) hE_skew _ hskew_eq] at hq_skew
    rw [hscale (diagConvSum col Finset.univ) hE_diag _ hdiag_eq]
    exact hq_skew.trans (mul_le_mul_of_nonneg_left
      (expectLpNorm_sum_diffConv_translateFun_le Finset.univ f hq_even hq1)
      (inv_nonneg.mpr hα_pos.le))
  obtain ⟨p', hp'1, hp'le, hgoal⟩ := hUnbal isProbDist_const_one isSpectrallyNonneg_one
    (isSpectrallyNonneg_normalizedDensity_sub_one (isSpectrallyNonneg_diagConvSum col Finset.univ)
      (hE_diag.symm ▸ hα_pos)) hq1 hq_diag
  rw [expectLpNormWeighted_one] at hgoal
  exact ⟨p', hp'1, hp'le.trans (Nat.mul_le_mul_left C hq_le),
    by simpa only [sub_add_cancel] using hgoal⟩

end DecouplingAndUnbalancingFF

/-! ### Uniform-Ambient Robust Witnesses (`cor:robust_witness_ff`) -/

section RobustWitness

/-- **Uniform-ambient localized robust witness** (`cor:robust_witness_ff`,
`ostuni_2025.tex:603-612`). -/
theorem exists_sifted_subsets_diagConvSum_univ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      (col : G → Finset G) {d : ℝ}, 0 ≤ d →
      (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) ^ 2 ≤ ∑ g : G, (#(col g) : ℝ) →
      ∀ {p : ℕ}, 1 ≤ p →
      1 + ε ≤ expectLpNorm p (normalizedDensity (diagConvSum col Finset.univ)) →
      ∃ M₁ M₂ : Finset G, M₁.Nonempty ∧ M₂.Nonempty ∧
        1 - ε / 8 ≤ expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun (Finset.univ.filter fun x : G ↦
            1 + ε / 2 < normalizedDensity (diagConvSum col Finset.univ) x)) ∧
        (2 : ℝ) ^ (-d * ((C * p : ℕ) : ℝ)) ≤
          min ((#M₁ : ℝ) / Fintype.card G) ((#M₂ : ℝ) / Fintype.card G) := by
  classical
  obtain ⟨C, hC0, hGen⟩ := exists_sifted_subsets_diagConvSum
    (show 0 < ε / 4 by linarith) (show ε / 4 < 1 by linarith)
    (show 0 < ε / 8 by linarith) (show ε / 8 < 1 by linarith)
  refine ⟨C, hC0, ?_⟩
  intro G _ _ col d _ hcol p hp hnorm
  have hG_ne : Nonempty G := ⟨0⟩
  have hν_univ : diffConv (normalizedIndicator (Finset.univ : Finset G))
      (normalizedIndicator (Finset.univ : Finset G)) = fun _ ↦ (1 : ℝ) := by
    ext x
    have h1 : normalizedIndicator (Finset.univ : Finset G) = fun _ ↦ (1 : ℝ) := by
      ext y; rw [normalizedIndicator_eq_of_mem (Finset.mem_univ y), Finset.card_univ,
        div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    rw [diffConv_apply, h1]; simp [Fintype.expect_const (1 : ℝ)]
  have hLp_eq : expectLpNormWeighted
      (diffConv (normalizedIndicator (Finset.univ : Finset G))
        (normalizedIndicator (Finset.univ : Finset G))) p
      (normalizedDensity (diagConvSum col Finset.univ)) =
      expectLpNorm p (normalizedDensity (diagConvSum col Finset.univ)) := by
    rw [hν_univ, expectLpNormWeighted_one]
  have hcol' : (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) * (#(Finset.univ : Finset G) : ℝ) ≤
      ∑ g ∈ (Finset.univ : Finset G), (#(col g) : ℝ) := by
    rw [Finset.card_univ]; linarith [show (Fintype.card G : ℝ) ^ 2 =
      (Fintype.card G : ℝ) * (Fintype.card G : ℝ) from sq _]
  obtain ⟨M₁, _, M₂, _, hM₁_ne, hM₂_ne, hin, hdens⟩ :=
    hGen (B₁ := Finset.univ) (B₂ := Finset.univ) (C_idx := Finset.univ)
      Finset.univ_nonempty Finset.univ_nonempty hcol' hp (by rw [hLp_eq]; linarith)
  refine ⟨M₁, M₂, hM₁_ne, hM₂_ne, ?_, ?_⟩
  · have hmono : ∀ x : G,
        indicatorFun (Finset.univ.filter fun y : G ↦
          (1 - ε / 4) * expectLpNorm p (normalizedDensity (diagConvSum col Finset.univ)) <
            normalizedDensity (diagConvSum col Finset.univ) y) x ≤
        indicatorFun (Finset.univ.filter fun y : G ↦
          1 + ε / 2 < normalizedDensity (diagConvSum col Finset.univ) y) x := fun x ↦ by
      by_cases hx : (1 - ε / 4) * expectLpNorm p (normalizedDensity (diagConvSum col Finset.univ)) <
          normalizedDensity (diagConvSum col Finset.univ) x
      · have hx2 : 1 + ε / 2 < normalizedDensity (diagConvSum col Finset.univ) x := by
          have : 1 + ε / 2 ≤ (1 - ε / 4) * (1 + ε) := by nlinarith
          linarith [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 1 - ε / 4 by linarith)]
        rw [indicatorFun_eq_one_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩),
          indicatorFun_eq_one_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx2⟩)]
      · have hnx : x ∉ Finset.univ.filter fun y : G ↦
            (1 - ε / 4) * expectLpNorm p (normalizedDensity (diagConvSum col Finset.univ)) <
              normalizedDensity (diagConvSum col Finset.univ) y := by simpa using hx
        rw [indicatorFun_eq_zero_of_notMem hnx]; exact indicatorFun_nonneg _ _
    rw [hLp_eq] at hin; refine hin.trans ?_
    rw [expectInner_comm, expectInner_comm (diffConv _ _)]
    exact expectInner_mono_left hmono fun _ ↦
      diffConv_nonneg (normalizedIndicator_nonneg _) (normalizedIndicator_nonneg _) _
  · have hpow_le : (2 : ℝ) ^ (-d * ((C * p : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ (-d) *
          expectLpNorm p (normalizedDensity (diagConvSum col Finset.univ))) ^ (C * p) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (by linarith)) _
    rw [hLp_eq, Finset.card_univ] at hdens; exact hpow_le.trans hdens

end RobustWitness

/-! ### Almost Periodicity and Structure vs. Pseudorandomness (`cor:periodicity_ff`,
`thm:strucvspseudo_ff`) -/

section StrucVsPseudoFF

private lemma diffConv_normalizedIndicator_eq_expectConv_neg_ff {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (M₁ M₂ : Finset G) :
    diffConv (normalizedIndicator M₁) (normalizedIndicator M₂) =
      expectConv (normalizedIndicator M₂) (normalizedIndicator (-M₁)) := by
  ext x
  simp only [diffConv_apply, expectConv_apply, normalizedIndicator_apply]
  have hcard : (#(-M₁) : ℝ) = (#M₁ : ℝ) := by simp
  have hind : ∀ y : G, indicatorFun (-M₁) (x - y) = indicatorFun M₁ (y - x) := fun y ↦ by
    by_cases hy : y - x ∈ M₁
    · have hneg : x - y ∈ -M₁ := Finset.mem_neg.mpr ⟨y - x, hy, by abel⟩
      rw [indicatorFun_eq_one_of_mem hneg, indicatorFun_eq_one_of_mem hy]
    · have hneg : x - y ∉ -M₁ := fun hm ↦ by
        rcases Finset.mem_neg.mp hm with ⟨z, hz, hzeq⟩
        exact hy (by
          have h : y - x = z := by rw [← neg_sub, ← hzeq, neg_neg]
          exact h ▸ hz)
      rw [indicatorFun_eq_zero_of_notMem hneg, indicatorFun_eq_zero_of_notMem hy]
  simp_rw [hcard, hind]
  refine Fintype.expect_equiv (Equiv.addRight x) _ _ fun z ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [add_comm z x]
  ring

/-- **Two-sided finite-field almost periodicity** (`cor:periodicity_ff`,
`ostuni_2025.tex:625-637`). Depends on `AddChar.finiteFieldAlmostPeriodicity_pillar`. -/
theorem exists_subspace_expectInner_expectConv_diffConv_ge_half
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Type*} [Field F] [Fintype F]
      {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]
      {d : ℝ}, 0 ≤ d → ∀ (M₁ M₂ S : Finset E),
      (2 : ℝ) ^ (-d) ≤ (#M₁ : ℝ) / Fintype.card E →
      (2 : ℝ) ^ (-d) ≤ (#M₂ : ℝ) / Fintype.card E →
      1 - ε / 2 ≤ expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun S) →
      ∃ V : Submodule F E,
        Module.finrank F (E ⧸ V) ≤ ⌈C * (d + 1) ^ 4⌉₊ ∧
        1 - ε ≤ expectInner
          (expectConv (normalizedIndicator (Set.toFinite (V : Set E)).toFinset)
            (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
          (indicatorFun S) := by
  classical
  obtain ⟨C, hC1, hpillar⟩ := AddChar.finiteFieldAlmostPeriodicity_pillar
    (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1)
  refine ⟨C, hC1, ?_⟩
  intro F _ _ E _ _ _ d hd M₁ M₂ S hM₁ hM₂ hinner
  have hnegM₁ : (2 : ℝ) ^ (-d) ≤ (#(-M₁) : ℝ) / Fintype.card E := by simpa using hM₁
  obtain ⟨V, hcodim, happrox⟩ := hpillar (F := F) hd M₂ (-M₁) S hM₂ hnegM₁
  refine ⟨V, hcodim, ?_⟩
  rw [← diffConv_normalizedIndicator_eq_expectConv_neg_ff M₁ M₂] at happrox
  linarith [(abs_le.mp happrox).1]

private lemma expectLpNorm_normalizedDensity_diagConvSum_le_two_rpow
    {E : Type*} [AddCommGroup E] [Fintype E] (col : E → Finset E) {d : ℝ}
    (hcol : (2 : ℝ) ^ (-d) * (Fintype.card E : ℝ) ^ 2 ≤ ∑ g : E, (#(col g) : ℝ))
    {p : ℕ} (hp : 1 ≤ p) :
    expectLpNorm p (normalizedDensity (diagConvSum col Finset.univ)) ≤ (2 : ℝ) ^ d := by
  have hE_ne : Nonempty E := ⟨0⟩
  set N : ℝ := (Fintype.card E : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set S : ℝ := ∑ g : E, (#(col g) : ℝ)
  set Q : ℝ := ∑ g : E, (#(col g) : ℝ) ^ 2
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (sq_pos_of_pos hN_pos)) hcol
  have hcs : S ^ 2 ≤ N * Q := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset E)) (f :=
      fun g ↦ (#(col g) : ℝ))
    rw [Finset.card_univ] at h
    exact h
  have hEf_eq : 𝔼 y : E, diagConvSum col Finset.univ y = Q / N ^ 2 := by
    rw [expect_diagConvSum]; simp_rw [div_pow, ← Finset.sum_div]; rfl
  have hEf_ge : S ^ 2 / N ^ 3 ≤ 𝔼 y : E, diagConvSum col Finset.univ y := by
    rw [hEf_eq, div_le_div_iff₀ (pow_pos hN_pos 3) (sq_pos_of_pos hN_pos)]
    calc S ^ 2 * N ^ 2 ≤ (N * Q) * N ^ 2 := mul_le_mul_of_nonneg_right hcs (sq_nonneg N)
      _ = Q * N ^ 3 := by ring
  have hN2_le : N ^ 2 / S ≤ (2 : ℝ) ^ d := by
    rw [div_le_iff₀ hS_pos]
    have hmul := mul_le_mul_of_nonneg_left hcol (Real.rpow_nonneg zero_le_two d)
    have h1 : (2 : ℝ) ^ d * ((2 : ℝ) ^ (-d) * N ^ 2) = N ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
    linarith
  have hdiv : (S / N) / (S ^ 2 / N ^ 3) = N ^ 2 / S := by
    rw [div_div_div_eq,
      div_eq_div_iff (mul_ne_zero hN_pos.ne' (pow_ne_zero 2 hS_pos.ne')) hS_pos.ne']
    ring
  have hpt : ∀ x : E, normalizedDensity (diagConvSum col Finset.univ) x ≤ (2 : ℝ) ^ d := fun x ↦ by
    have hfx_le : diagConvSum col Finset.univ x ≤ S / N := by
      rw [diagConvSum_apply, Finset.sum_div]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [diffConv_apply, ← expect_indicatorFun (col g)]
      exact Finset.expect_le_expect fun y _ ↦
        mul_le_of_le_one_right (indicatorFun_nonneg _ _) (indicatorFun_le_one _ _)
    rw [normalizedDensity_apply]
    calc diagConvSum col Finset.univ x / 𝔼 y : E, diagConvSum col Finset.univ y
        ≤ (S / N) / (S ^ 2 / N ^ 3) :=
          div_le_div₀ (div_nonneg hS_pos.le hN_pos.le) hfx_le
            (div_pos (sq_pos_of_pos hS_pos) (pow_pos hN_pos 3)) hEf_ge
      _ = N ^ 2 / S := hdiv
      _ ≤ (2 : ℝ) ^ d := hN2_le
  rw [← expectLpNormWeighted_one]
  exact expectLpNormWeighted_le_of_forall_le isProbDist_const_one hp
    (Real.rpow_nonneg zero_le_two d) fun x _ ↦ by
      rw [abs_of_nonneg (normalizedDensity_nonneg (diagConvSum_nonneg col Finset.univ) x)]
      exact hpt x

/-- **Finite-field structure vs. pseudorandomness dichotomy** (`thm:strucvspseudo_ff`,
`ostuni_2025.tex:429-439, 641-660`). Depends on `AddChar.finiteFieldAlmostPeriodicity_pillar`. -/
theorem strucvspseudo_ff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [Field F] [Fintype F]
      {E : Type*} [AddCommGroup E] [Module F E] [Fintype E] [DecidableEq E]
      (col : E → Finset E) {d : ℝ}, 0 ≤ d →
      (2 : ℝ) ^ (-d) * (Fintype.card E : ℝ) ^ 2 ≤ ∑ g : E, (#(col g) : ℝ) →
      |expectInner (normalizedDensity (skewConvSum col Finset.univ))
          (normalizedDensity (fun x : E ↦ (#(col x) : ℝ))) - 1| ≤ ε ∨
        ∃ V : Submodule F E,
          Module.finrank F (E ⧸ V) ≤ ⌈C * d ^ 8⌉₊ ∧
          1 + ε / 32 ≤ expectLinfNorm
            (expectConv (normalizedDensity (diagConvSum col Finset.univ))
              (normalizedIndicator (Set.toFinite (V : Set E)).toFinset)) := by
  classical
  obtain ⟨C₁, _, hUnbal⟩ := exists_expectLpNorm_normalizedDensity_diagConvSum_ge
    (show 0 < ε / 2 by linarith) (show ε / 2 < 1 by linarith)
  obtain ⟨C₂, _, hWitness⟩ := exists_sifted_subsets_diagConvSum_univ
    (show 0 < ε / 4 by linarith) (show ε / 4 < 1 by linarith)
  obtain ⟨C₃, hC₃, hPer⟩ := exists_subspace_expectInner_expectConv_diffConv_ge_half
    (show 0 < ε / 16 by linarith) (show ε / 16 < 1 by linarith)
  set d₀ : ℝ := Real.log (1 + ε / 4) / Real.log 2
  have hd₀_pos : 0 < d₀ := div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  set M : ℝ := 1 + 1 / d₀
  have hM_pos : 0 < M := by positivity
  set K : ℝ := 3 * (C₁ : ℝ) * (C₂ : ℝ)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨C₃ * (K + 1) ^ 4 * M ^ 8, by positivity, ?_⟩
  intro F _ _ E _ _ _ _ col d hd hcol
  rcases expectInner_normalizedDensity_sub_le_or_expectLpNorm_ge hε0
      (skewConvSum col Finset.univ) col hcol with hleft | ⟨p, _, _, hp_le, hLp⟩
  · exact Or.inl hleft
  right
  have hne_col : ∃ g : E, (col g).Nonempty := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ g : E, (#(col g) : ℝ) = 0 := Finset.sum_eq_zero fun g _ ↦ by simp [hall g]
    have : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr (@Fintype.card_pos E _ ⟨0⟩)
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (-d) * (Fintype.card E : ℝ) ^ 2 by positivity]
  obtain ⟨p', hp'1, hp'le, hdiag_Lp⟩ := hUnbal col hne_col (by omega : 1 ≤ p) hLp
  have hd_ge : d₀ ≤ d := by
    have h2d : 1 + ε / 4 ≤ (2 : ℝ) ^ d :=
      (by linarith : 1 + ε / 4 ≤
        expectLpNorm p' (normalizedDensity (diagConvSum col Finset.univ))).trans
        (expectLpNorm_normalizedDensity_diagConvSum_le_two_rpow col hcol hp'1)
    have hlog := Real.log_le_log (by linarith) h2d
    rw [Real.log_rpow (by norm_num)] at hlog
    exact (div_le_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  obtain ⟨M₁, M₂, hM₁_ne, hM₂_ne, hS_in, hM_dens⟩ :=
    hWitness col hd hcol hp'1 (by linarith : 1 + ε / 4 ≤ _)
  have hS_in' : 1 - (ε / 16) / 2 ≤ expectInner
      (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
      (indicatorFun (Finset.univ.filter fun x : E ↦
        1 + ε / 8 < normalizedDensity (diagConvSum col Finset.univ) x)) := by
    rwa [show (ε / 16) / 2 = (ε / 4) / 8 by ring, show ε / 8 = (ε / 4) / 2 by ring]
  set d' : ℝ := K * (d + 1) ^ 2
  have hexp_bound : d * ((C₂ * p' : ℕ) : ℝ) ≤ d' := by
    have hmax : max (1 : ℝ) (⌈d⌉₊ : ℝ) ≤ d + 1 := max_le (by linarith) (Nat.ceil_lt_add_one hd).le
    have hp_real : (p : ℝ) ≤ 2 * (d + 1) :=
      (by exact_mod_cast hp_le : (p : ℝ) ≤ 2 * max (1 : ℝ) (⌈d⌉₊ : ℝ)).trans (by linarith)
    have hp'r : (p' : ℝ) ≤ 3 * (C₁ : ℝ) * (d + 1) :=
      (by exact_mod_cast hp'le : (p' : ℝ) ≤ (C₁ : ℝ) * ((p : ℝ) + 1)).trans
        (by nlinarith [show (0 : ℝ) ≤ C₁ from Nat.cast_nonneg C₁])
    have : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg C₂
    calc d * ((C₂ * p' : ℕ) : ℝ) = d * ((C₂ : ℝ) * (p' : ℝ)) := by push_cast; rfl
      _ ≤ (d + 1) * ((C₂ : ℝ) * (3 * (C₁ : ℝ) * (d + 1))) := by gcongr; linarith
      _ = d' := by dsimp only [d', K]; ring
  have hM_dens' : (2 : ℝ) ^ (-d') ≤
      min ((#M₁ : ℝ) / Fintype.card E) ((#M₂ : ℝ) / Fintype.card E) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : -d' ≤ -d * ((C₂ * p' : ℕ) : ℝ))).trans hM_dens
  obtain ⟨V, hV_rk, hV_in⟩ := hPer (F := F) (mul_nonneg hK_nn (sq_nonneg _)) M₁ M₂ _
    (hM_dens'.trans (min_le_left _ _)) (hM_dens'.trans (min_le_right _ _)) hS_in'
  refine ⟨V, hV_rk.trans (Nat.ceil_mono ?_), ?_⟩
  · have hd1 : 1 ≤ d + 1 := by linarith
    have hsq1 : 1 ≤ (d + 1) ^ 2 := by nlinarith
    have hd'_le : d' + 1 ≤ (K + 1) * (d + 1) ^ 2 := by dsimp only [d']; nlinarith
    have hd_add : d + 1 ≤ M * d := by
      have h1 : 1 ≤ (1 / d₀) * d := by
        calc (1 : ℝ) = (1 / d₀) * d₀ := by field_simp [hd₀_pos.ne']
          _ ≤ (1 / d₀) * d := mul_le_mul_of_nonneg_left hd_ge (by positivity)
      dsimp only [M]; linarith
    have : 0 ≤ C₃ := by linarith
    calc C₃ * (d' + 1) ^ 4 ≤ C₃ * ((K + 1) * (d + 1) ^ 2) ^ 4 := by gcongr
      _ = C₃ * (K + 1) ^ 4 * (d + 1) ^ 8 := by ring
      _ ≤ C₃ * (K + 1) ^ 4 * (M * d) ^ 8 := by gcongr
      _ = C₃ * (K + 1) ^ 4 * M ^ 8 * d ^ 8 := by ring
  · let Vf := (Set.toFinite (V : Set E)).toFinset
    let μV := normalizedIndicator Vf; let μF' := normalizedDensity (diagConvSum col Finset.univ)
    let μM := diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)
    have hS_le : ∀ x : E, (1 + ε / 8) *
        indicatorFun (Finset.univ.filter fun y : E ↦ 1 + ε / 8 < μF' y) x ≤ μF' x := fun x ↦ by
      by_cases hx : 1 + ε / 8 < μF' x
      · rw [indicatorFun_eq_one_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩), mul_one]
        exact hx.le
      · have hnx : x ∉ Finset.univ.filter fun y : E ↦ 1 + ε / 8 < μF' y := by simpa using hx
        rw [indicatorFun_eq_zero_of_notMem hnx, mul_zero]
        exact normalizedDensity_nonneg (diagConvSum_nonneg col Finset.univ) x
    have hconv_nn : ∀ x : E, 0 ≤ expectConv μV μM x := fun x ↦
      expectConv_nonneg (normalizedIndicator_nonneg _)
        (fun y ↦ diffConv_nonneg (normalizedIndicator_nonneg _) (normalizedIndicator_nonneg _) y) x
    have h32 : 1 + ε / 32 ≤ expectInner (expectConv μV μM) μF' := by
      calc 1 + ε / 32 ≤ (1 + ε / 8) * (1 - ε / 16) := by nlinarith
        _ ≤ (1 + ε / 8) * expectInner (expectConv μV μM)
              (indicatorFun (Finset.univ.filter fun y : E ↦ 1 + ε / 8 < μF' y)) :=
            mul_le_mul_of_nonneg_left hV_in (by linarith)
        _ = expectInner (fun x ↦ (1 + ε / 8) *
              indicatorFun (Finset.univ.filter fun y : E ↦ 1 + ε / 8 < μF' y) x)
              (expectConv μV μM) := by rw [expectInner_comm, ← expectInner_smul_left]
        _ ≤ expectInner μF' (expectConv μV μM) := expectInner_mono_left hS_le hconv_nn
        _ = expectInner (expectConv μV μM) μF' := expectInner_comm _ _
    have hdiff_eq : diffConv μV μF' = expectConv μF' μV := by
      ext z; rw [diffConv_apply, expectConv_comm, expectConv_apply]
      refine (Fintype.expect_equiv (Equiv.neg E) _ _ fun y ↦ ?_).symm
      rw [Equiv.neg_apply, sub_eq_add_neg z y]
      by_cases hy : y ∈ Vf
      · have hy' : -y ∈ Vf := by simpa [Vf] using V.neg_mem (by simpa [Vf] using hy)
        dsimp only [μV]; rw [normalizedIndicator_eq_of_mem hy, normalizedIndicator_eq_of_mem hy']
      · have hy' : -y ∉ Vf := fun h ↦ hy (by simpa [Vf] using V.neg_mem (by simpa [Vf] using h))
        dsimp only [μV]
        rw [normalizedIndicator_eq_zero_of_notMem hy, normalizedIndicator_eq_zero_of_notMem hy']
    have hμM_L1 : expectLpNorm 1 μM = 1 := by
      obtain ⟨hnn, hexp⟩ := (isProbDist_def μM).mp
        (isProbDist_diffConv (isProbDist_normalizedIndicator hM₁_ne)
          (isProbDist_normalizedIndicator hM₂_ne))
      rw [expectLpNorm_one]; simpa only [abs_of_nonneg (hnn _)] using hexp
    have hEq : expectInner (expectConv μV μM) μF' = expectInner (expectConv μF' μV) μM := by
      rw [← hdiff_eq, ← expectInner_expectConv_right, expectConv_comm μM μV, expectInner_comm]
    have hlinf := abs_expectInner_le_expectLinfNorm_mul_expectLpNorm_one (expectConv μF' μV) μM
    rw [hμM_L1, mul_one, ← hEq] at hlinf
    exact h32.trans (hlinf.trans' (le_abs_self _))

end StrucVsPseudoFF

end Papers.arxiv_2404_07380
