module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.Defs
public import TauCeti.Algebra.Lie.Sl2.Embedding
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Lie.Sl2.Killing

/-!
# Triviality of Symmetric Biderivations on `sl₂(ℂ)` (`arXiv:2407.05581` §2)

Proves the repaired versions of Lemma 2.3 and Corollary 2.4 of
Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`), and lifts the vanishing result to any `sl₂` triple
(`IsSl2Triple`) inside an arbitrary complex Lie algebra. (The infinite-dimensional irreducible
Verma module `M(-2)` counterexample showing finite-dimensionality is essential in Lemma 2.3 lives
in `Papers.arxiv_2407_05581.Sl2VermaCounterexample`.)

## Main declarations

- `Papers.arxiv_2407_05581.symmetric_biderivation_sl2_eq_zero`: every symmetric biderivation
  from `sl (Fin 2) ℂ` into a finite-dimensional `sl (Fin 2) ℂ`-module is zero (repaired
  Corollary 2.4).
- `Papers.arxiv_2407_05581.symmetric_biderivation_sl2_eq_zero_of_isIrreducible`: specialization
  to finite-dimensional irreducible `sl (Fin 2) ℂ`-modules (repaired Lemma 2.3).
- `Papers.arxiv_2407_05581.symmetric_biderivation_eq_zero_on_isSl2Triple`: for any `sl₂` triple
  `(h, e, f)` in a complex Lie algebra `L` and any finite-dimensional `L`-module `V`, every
  symmetric biderivation `δ : L →ₗ[ℂ] L →ₗ[ℂ] V` vanishes on `span ℂ {e, f, h}`.

## Source correspondence

- Section 2 (`main.tex`, lines 251–266):
  - Repaired Lemma 2.3: `symmetric_biderivation_sl2_eq_zero_of_isIrreducible`
  - Repaired Corollary 2.4: `symmetric_biderivation_sl2_eq_zero`
  - Restriction to root `sl₂` triples (used in Section 3, Theorem 3.1):
    `symmetric_biderivation_eq_zero_on_isSl2Triple`

## Formalization notes

Lemma 2.3 (, lines 251–253) and Corollary 2.4 (, lines 257–266) in
`main.tex` state that all biderivations from `sl₂(ℂ)` to a finite-dimensional (or irreducible)
`sl₂(ℂ)`-module are trivial, omitting the word "symmetric" (which appears in the proof of
Corollary 2.4 on line 265; cf. `sl2_adjoint_bracket_isBiderivation_ne_zero` in `Defs.lean`).
Moreover, Lemma 2.3 omits the finite-dimensionality assumption on `V`: even symmetric
biderivations into an infinite-dimensional irreducible `sl₂(ℂ)`-module need not vanish, as
witnessed by `sl2_verma_negTwo_isIrreducible_symmetricBiderivation_ne_zero` on the Verma module
`M(-2)`.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti

/-! ### Finite-dimensional `sl₂(ℂ)` weight-chain vanishing lemmas -/

section Sl2Chains

private abbrev Sl2C := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

private noncomputable def sl2E : Sl2C := TauCeti.slFinTwoBasis ℂ 0
private noncomputable def sl2F : Sl2C := TauCeti.slFinTwoBasis ℂ 1
private noncomputable def sl2H : Sl2C := TauCeti.slFinTwoBasis ℂ 2

private theorem bracket_sl2E_sl2F : ⁅sl2E, sl2F⁆ = sl2H :=
  TauCeti.lie_slFinTwoBasis_zero_one ℂ

private theorem bracket_sl2H_sl2E : ⁅sl2H, sl2E⁆ = (2 : ℂ) • sl2E :=
  TauCeti.lie_slFinTwoBasis_two_zero ℂ

private theorem bracket_sl2H_sl2F : ⁅sl2H, sl2F⁆ = -((2 : ℂ) • sl2F) :=
  TauCeti.lie_slFinTwoBasis_two_one ℂ

private theorem bracket_sl2F_sl2E : ⁅sl2F, sl2E⁆ = -sl2H := by
  rw [← lie_skew, bracket_sl2E_sl2F]

private theorem bracket_sl2F_sl2H : ⁅sl2F, sl2H⁆ = (2 : ℂ) • sl2F := by
  rw [← lie_skew, bracket_sl2H_sl2F, neg_neg]

private theorem bracket_sl2E_sl2H : ⁅sl2E, sl2H⁆ = -((2 : ℂ) • sl2E) := by
  rw [← lie_skew, bracket_sl2H_sl2E]

private lemma linearMap_iterate_map_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) (k : ℕ) : (T^[k]) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma linearMap_iterate_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) (k : ℕ) (c : ℂ) (v : V) : (T^[k]) (c • v) = c • (T^[k]) v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

private lemma linearMap_iterate_sum {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) (k : ℕ) (s : Finset ι) (f : ι → V) :
    (T^[k]) (∑ i ∈ s, f i) = ∑ i ∈ s, (T^[k]) (f i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_sum]; simp [Function.iterate_succ_apply']

private lemma eq_zero_of_step_triangular {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) (y : ℕ → V) (hy0 : T (y 0) = 0)
    (hstep : ∀ k : ℕ, ∃ c : ℂ, c ≠ 0 ∧ T (y (k + 1)) = c • y k) : y 0 = 0 := by
  have hiter_succ (j : ℕ) : (T^[j + 1]) (y j) = 0 := by
    induction j with
    | zero => simpa using hy0
    | succ j ih =>
      obtain ⟨c, -, hc⟩ := hstep j
      rw [Function.iterate_succ_apply, hc, linearMap_iterate_smul, ih, smul_zero]
  have hiter_gt {r j : ℕ} (hjr : j < r) : (T^[r]) (y j) = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = d + (j + 1) := ⟨r - (j + 1), by omega⟩
    rw [Function.iterate_add_apply, hiter_succ j, linearMap_iterate_map_zero]
  have hiter_top (m : ℕ) : ∃ a : ℂ, a ≠ 0 ∧ (T^[m]) (y m) = a • y 0 := by
    induction m with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ m ih =>
      obtain ⟨a, ha, hma⟩ := ih
      obtain ⟨c, hc, hmc⟩ := hstep m
      refine ⟨a * c, mul_ne_zero ha hc, ?_⟩
      rw [Function.iterate_succ_apply, hmc, linearMap_iterate_smul, hma, smul_smul, mul_comm]
  let N := Module.finrank ℂ V + 1
  have hnotlin : ¬ LinearIndependent ℂ (fun i : Fin N ↦ y i.1) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp [N] at hcard
  rw [Fintype.not_linearIndependent_iff] at hnotlin
  obtain ⟨c, hsum, i₀, hi₀⟩ := hnotlin
  let s : Finset (Fin N) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hs : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let m : Fin N := s.max' hs
  have hm_ne : c m ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hgt_zero : ∀ i : Fin N, m < i → c i = 0 := by
    intro i hi
    by_contra hci
    exact not_lt_of_ge (s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)) hi
  have happly := congrArg (T^[m.1]) hsum
  rw [linearMap_iterate_map_zero, linearMap_iterate_sum] at happly
  have hsingle : ∑ i : Fin N, (T^[m.1]) (c i • y i.1) = (T^[m.1]) (c m • y m.1) := by
    refine Finset.sum_eq_single m (fun i _ him ↦ ?_) (fun h ↦ absurd (Finset.mem_univ m) h)
    rcases lt_trichotomy i m with hlt | rfl | hgt'
    · rw [linearMap_iterate_smul, hiter_gt (Fin.lt_def.mp hlt), smul_zero]
    · exact absurd rfl him
    · rw [hgt_zero i hgt', zero_smul, linearMap_iterate_map_zero]
  rw [hsingle, linearMap_iterate_smul] at happly
  obtain ⟨a, ha, htop_m⟩ := hiter_top m.1
  rw [htop_m, smul_smul] at happly
  exact (smul_eq_zero.mp happly).resolve_left (mul_ne_zero hm_ne ha)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V]
  [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V] [FiniteDimensional ℂ V]

/-- If `z : V` satisfies `⁅sl2H, z⁆ = (2 : ℂ) • z` and `⁅sl2F, z⁆ = 0` in a finite-dimensional
`sl₂(ℂ)`-module `V`, then `z = 0`. -/
private theorem eq_zero_of_sl2H_two_of_sl2F {z : V}
    (hzH : ⁅sl2H, z⁆ = (2 : ℂ) • z) (hzF : ⁅sl2F, z⁆ = 0) : z = 0 := by
  let adF : V →ₗ[ℂ] V := LieModule.toEnd ℂ Sl2C V sl2F
  let y : ℕ → V := Nat.rec z (fun _ prev ↦ ⁅sl2E, prev⁆)
  have hy0 : y 0 = z := rfl
  have hy_succ (k : ℕ) : y (k + 1) = ⁅sl2E, y k⁆ := rfl
  have hyH (k : ℕ) : ⁅sl2H, y k⁆ = (2 * ((k + 1 : ℂ))) • y k := by
    induction k with
    | zero => simpa [hy0] using hzH
    | succ k ih =>
      rw [hy_succ, leibniz_lie, bracket_sl2H_sl2E, ih, smul_lie, lie_smul]
      push_cast
      module
  have hyF (k : ℕ) : adF (y (k + 1)) = -(((k + 1 : ℂ)) * (k + 2 : ℂ)) • y k := by
    induction k with
    | zero =>
      simp only [adF, LieModule.toEnd_apply_apply, hy_succ, hy0, Nat.cast_zero, zero_add, one_mul]
      rw [leibniz_lie, bracket_sl2F_sl2E, neg_lie, hzH, hzF, lie_zero, add_zero]
      module
    | succ k ih =>
      simp only [adF, LieModule.toEnd_apply_apply] at ih ⊢
      rw [hy_succ (k + 1), leibniz_lie, bracket_sl2F_sl2E, neg_lie, hyH (k + 1), ih, lie_smul,
        hy_succ]
      push_cast
      module
  exact eq_zero_of_step_triangular adF y (by simpa [adF, hy0] using hzF) fun k ↦
    ⟨-(((k + 1 : ℂ)) * (k + 2 : ℂ)), neg_ne_zero.mpr (mul_ne_zero (Nat.cast_add_one_ne_zero k)
      (by exact_mod_cast (Nat.succ_ne_zero (k + 1)))), hyF k⟩

/-- Symmetric counterpart of `eq_zero_of_sl2H_two_of_sl2F`: if `⁅sl2H, z⁆ = -((2 : ℂ) • z)` and
`⁅sl2E, z⁆ = 0`, then `z = 0`. -/
private theorem eq_zero_of_sl2H_neg_two_of_sl2E {z : V}
    (hzH : ⁅sl2H, z⁆ = -((2 : ℂ) • z)) (hzE : ⁅sl2E, z⁆ = 0) : z = 0 := by
  let adE : V →ₗ[ℂ] V := LieModule.toEnd ℂ Sl2C V sl2E
  let y : ℕ → V := Nat.rec z (fun _ prev ↦ ⁅sl2F, prev⁆)
  have hy0 : y 0 = z := rfl
  have hy_succ (k : ℕ) : y (k + 1) = ⁅sl2F, y k⁆ := rfl
  have hyH (k : ℕ) : ⁅sl2H, y k⁆ = (-2 * ((k + 1 : ℂ))) • y k := by
    induction k with
    | zero => simpa [hy0] using hzH
    | succ k ih =>
      rw [hy_succ, leibniz_lie, bracket_sl2H_sl2F, ih, neg_lie, smul_lie, lie_smul]
      push_cast
      module
  have hyE (k : ℕ) : adE (y (k + 1)) = -(((k + 1 : ℂ)) * (k + 2 : ℂ)) • y k := by
    induction k with
    | zero =>
      simp only [adE, LieModule.toEnd_apply_apply, hy_succ, hy0, Nat.cast_zero, zero_add, one_mul]
      rw [leibniz_lie, bracket_sl2E_sl2F, hzH, hzE, lie_zero, add_zero]
      module
    | succ k ih =>
      simp only [adE, LieModule.toEnd_apply_apply] at ih ⊢
      rw [hy_succ (k + 1), leibniz_lie, bracket_sl2E_sl2F, hyH (k + 1), ih, lie_smul, hy_succ]
      push_cast
      module
  exact eq_zero_of_step_triangular adE y (by simpa [adE, hy0] using hzE) fun k ↦
    ⟨-(((k + 1 : ℂ)) * (k + 2 : ℂ)), neg_ne_zero.mpr (mul_ne_zero (Nat.cast_add_one_ne_zero k)
      (by exact_mod_cast (Nat.succ_ne_zero (k + 1)))), hyE k⟩

theorem isKilling_sl2C :
    LieAlgebra.IsKilling ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  refine ⟨eq_bot_iff.mpr fun x hx ↦ ?_⟩
  rw [LieSubmodule.mem_bot]
  change x ∈ LieIdeal.killingCompl ℂ Sl2C ⊤ at hx
  rw [LieIdeal.mem_killingCompl] at hx
  have hx' : x =
      ((TauCeti.slFinTwoBasis ℂ).repr x 0) • sl2E +
        ((TauCeti.slFinTwoBasis ℂ).repr x 1) • sl2F +
        ((TauCeti.slFinTwoBasis ℂ).repr x 2) • sl2H := by
    conv_lhs => rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr x, Fin.sum_univ_three]
    rfl
  have hkill (i j : Fin 3) :
      killingForm ℂ Sl2C (TauCeti.slFinTwoBasis ℂ i) (TauCeti.slFinTwoBasis ℂ j) =
        ![![(0 : ℂ), 4, 0], ![4, 0, 0], ![0, 0, 8]] i j :=
    TauCeti.killingForm_slFinTwoBasis i j
  have hkill_symm (z : Sl2C) : killingForm ℂ Sl2C x z = 0 := by
    have hzx : killingForm ℂ Sl2C z x = 0 := hx z trivial
    have hcomm : killingForm ℂ Sl2C x z = killingForm ℂ Sl2C z x :=
      LieModule.traceForm_comm ℂ Sl2C Sl2C x z
    exact hcomm.trans hzx
  let c₀ := (TauCeti.slFinTwoBasis ℂ).repr x 0
  let c₁ := (TauCeti.slFinTwoBasis ℂ).repr x 1
  let c₂ := (TauCeti.slFinTwoBasis ℂ).repr x 2
  have hc₁ : c₁ = 0 := by
    have h0 := hkill_symm sl2E
    conv_lhs at h0 => rw [hx']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at h0
    have h00 : killingForm ℂ Sl2C sl2E sl2E = 0 := hkill 0 0
    have h10 : killingForm ℂ Sl2C sl2F sl2E = 4 := hkill 1 0
    have h20 : killingForm ℂ Sl2C sl2H sl2E = 0 := hkill 2 0
    rw [h00, h10, h20] at h0
    linear_combination h0 / 4
  have hc₀ : c₀ = 0 := by
    have h1 := hkill_symm sl2F
    conv_lhs at h1 => rw [hx']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at h1
    have h01 : killingForm ℂ Sl2C sl2E sl2F = 4 := hkill 0 1
    have h11 : killingForm ℂ Sl2C sl2F sl2F = 0 := hkill 1 1
    have h21 : killingForm ℂ Sl2C sl2H sl2F = 0 := hkill 2 1
    rw [h01, h11, h21] at h1
    linear_combination h1 / 4
  have hc₂ : c₂ = 0 := by
    have h2 := hkill_symm sl2H
    conv_lhs at h2 => rw [hx']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at h2
    have h02 : killingForm ℂ Sl2C sl2E sl2H = 0 := hkill 0 2
    have h12 : killingForm ℂ Sl2C sl2F sl2H = 0 := hkill 1 2
    have h22 : killingForm ℂ Sl2C sl2H sl2H = 8 := hkill 2 2
    rw [h02, h12, h22] at h2
    linear_combination h2 / 8
  rw [hx']
  change c₀ • sl2E + c₁ • sl2F + c₂ • sl2H = 0
  rw [hc₀, hc₁, hc₂, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

private noncomputable def sl2Casimir (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule Sl2C W] [LieModule ℂ Sl2C W] : W →ₗ⁅ℂ, Sl2C⁆ W :=
  let T : W →ₗ[ℂ] W :=
    (4 : ℂ) • ((LieModule.toEnd ℂ Sl2C W sl2E).comp (LieModule.toEnd ℂ Sl2C W sl2F)) -
      (2 : ℂ) • LieModule.toEnd ℂ Sl2C W sl2H +
      (LieModule.toEnd ℂ Sl2C W sl2H).comp (LieModule.toEnd ℂ Sl2C W sl2H)
  have hT_H (u : W) : T ⁅sl2H, u⁆ = ⁅sl2H, T u⁆ := by
    simp only [T, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LieModule.toEnd_apply_apply]
    have hHEF : ⁅sl2E, ⁅sl2F, ⁅sl2H, u⁆⁆⁆ = ⁅sl2H, ⁅sl2E, ⁅sl2F, u⁆⁆⁆ := by
      have h1 : ⁅sl2H, ⁅sl2F, u⁆⁆ = -((2 : ℂ) • ⁅sl2F, u⁆) + ⁅sl2F, ⁅sl2H, u⁆⁆ := by
        rw [leibniz_lie, bracket_sl2H_sl2F, neg_lie, smul_lie]
      have hF : ⁅sl2F, ⁅sl2H, u⁆⁆ = ⁅sl2H, ⁅sl2F, u⁆⁆ + (2 : ℂ) • ⁅sl2F, u⁆ := by
        rw [h1]; module
      rw [hF, lie_add, lie_smul, leibniz_lie sl2H sl2E ⁅sl2F, u⁆, bracket_sl2H_sl2E, smul_lie]
      abel
    simp only [lie_add, lie_sub, lie_smul]
    rw [hHEF]
  have hT_E (u : W) : T ⁅sl2E, u⁆ = ⁅sl2E, T u⁆ := by
    simp only [T, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LieModule.toEnd_apply_apply]
    have hFE : ⁅sl2F, ⁅sl2E, u⁆⁆ = ⁅sl2E, ⁅sl2F, u⁆⁆ - ⁅sl2H, u⁆ := by
      rw [leibniz_lie, bracket_sl2F_sl2E, neg_lie]
      abel
    have hHE : ⁅sl2H, ⁅sl2E, u⁆⁆ = (2 : ℂ) • ⁅sl2E, u⁆ + ⁅sl2E, ⁅sl2H, u⁆⁆ := by
      rw [leibniz_lie, bracket_sl2H_sl2E, smul_lie]
    have hHHE : ⁅sl2H, ⁅sl2H, ⁅sl2E, u⁆⁆⁆ =
        (4 : ℂ) • ⁅sl2E, u⁆ + (4 : ℂ) • ⁅sl2E, ⁅sl2H, u⁆⁆ + ⁅sl2E, ⁅sl2H, ⁅sl2H, u⁆⁆⁆ := by
      rw [hHE, lie_add, lie_smul, hHE, leibniz_lie sl2H sl2E ⁅sl2H, u⁆, bracket_sl2H_sl2E, smul_lie]
      module
    rw [hHHE, hFE, hHE]
    simp only [lie_add, lie_sub, lie_smul]
    module
  have hT_F (u : W) : T ⁅sl2F, u⁆ = ⁅sl2F, T u⁆ := by
    simp only [T, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LieModule.toEnd_apply_apply]
    have hHF : ⁅sl2H, ⁅sl2F, u⁆⁆ = -((2 : ℂ) • ⁅sl2F, u⁆) + ⁅sl2F, ⁅sl2H, u⁆⁆ := by
      rw [leibniz_lie, bracket_sl2H_sl2F, neg_lie, smul_lie]
    have hEF : ⁅sl2E, ⁅sl2F, ⁅sl2F, u⁆⁆⁆ =
        -((2 : ℂ) • ⁅sl2F, u⁆) + ⁅sl2F, ⁅sl2H, u⁆⁆ + ⁅sl2F, ⁅sl2E, ⁅sl2F, u⁆⁆⁆ := by
      rw [leibniz_lie sl2E sl2F ⁅sl2F, u⁆, bracket_sl2E_sl2F, hHF]
    have hHHF : ⁅sl2H, ⁅sl2H, ⁅sl2F, u⁆⁆⁆ =
        (4 : ℂ) • ⁅sl2F, u⁆ - (4 : ℂ) • ⁅sl2F, ⁅sl2H, u⁆⁆ + ⁅sl2F, ⁅sl2H, ⁅sl2H, u⁆⁆⁆ := by
      rw [hHF, lie_add, lie_neg, lie_smul, hHF, leibniz_lie sl2H sl2F ⁅sl2H, u⁆,
        bracket_sl2H_sl2F, neg_lie, smul_lie]
      module
    rw [hHHF, hEF, hHF]
    simp only [lie_add, lie_sub, lie_smul]
    module
  { toLinearMap := T
    map_lie' := fun {x u} ↦ by
      rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr x, Fin.sum_univ_three]
      change T ⁅_ • sl2E + _ • sl2F + _ • sl2H, u⁆ = ⁅_ • sl2E + _ • sl2F + _ • sl2H, T u⁆
      simp only [add_lie, smul_lie, map_add, map_smul, hT_E, hT_F, hT_H] }

omit [FiniteDimensional ℂ V] in
private theorem sl2Casimir_apply (u : V) :
    sl2Casimir V u =
      (4 : ℂ) • ⁅sl2E, ⁅sl2F, u⁆⁆ - (2 : ℂ) • ⁅sl2H, u⁆ + ⁅sl2H, ⁅sl2H, u⁆⁆ := by
  simp [sl2Casimir]

/-! ### Repaired Lemma 2.3 and Corollary 2.4 on `sl₂(ℂ)` -/

/-- **Repaired Lemma 2.3**: every symmetric biderivation from `sl₂(ℂ)` into a
finite-dimensional irreducible `sl₂(ℂ)`-module is trivial. -/
theorem symmetric_biderivation_sl2_eq_zero_of_isIrreducible
    [LieModule.IsIrreducible ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V]
    {δ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] V}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  have _instKilling : LieAlgebra.IsKilling ℂ Sl2C := isKilling_sl2C
  have _instNontriv : Nontrivial V :=
    LieModule.nontrivial_of_isIrreducible (R := ℂ) (L := Sl2C) (M := V)
  have hsymm : ∀ a b : Sl2C, δ a b = δ b a := (isSymmetricBiderivation_iff.mp hδ).2
  have hbidL : ∀ a b c : Sl2C, δ ⁅a, b⁆ c = ⁅a, δ b c⁆ - ⁅b, δ a c⁆ :=
    (isBiderivation_iff.mp (isSymmetricBiderivation_iff.mp hδ).1).1
  have ht : IsSl2Triple sl2H sl2E sl2F := by
    simpa only [sl2E, sl2F, sl2H, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
      TauCeti.slFinTwoBasis_two] using
      TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  obtain ⟨μ, m, hm0, hprim⟩ := ht.exists_hasPrimitiveVectorWith (R := ℂ) (M := V)
  obtain ⟨n, rfl⟩ := hprim.exists_nat
  by_cases hn : n = 0
  · subst hn
    have hmF : ⁅sl2F, m⁆ = 0 := by
      simpa using hprim.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) rfl
    have hmH : ⁅sl2H, m⁆ = 0 := by simpa using hprim.lie_h
    have hmE : ⁅sl2E, m⁆ = 0 := hprim.lie_e
    have hm_triv : m ∈ LieModule.maxTrivSubmodule ℂ Sl2C V := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro x
      rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr x, Fin.sum_univ_three]
      change ⁅_ • sl2E + _ • sl2F + _ • sl2H, m⁆ = 0
      simp only [add_lie, smul_lie, hmE, hmF, hmH, smul_zero, add_zero]
    have htriv_top : LieModule.maxTrivSubmodule ℂ Sl2C V = ⊤ := by
      refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦ ?_
      rw [hbot] at hm_triv
      exact hm0 ((LieSubmodule.mem_bot _).mp hm_triv)
    have hact_zero (x : Sl2C) (v : V) : ⁅x, v⁆ = 0 := by
      have hv : v ∈ LieModule.maxTrivSubmodule ℂ Sl2C V := by rw [htriv_top]; trivial
      exact (LieModule.mem_maxTrivSubmodule ℂ Sl2C V v).mp hv x
    have hbr_zero (a b c : Sl2C) : δ ⁅a, b⁆ c = 0 := by
      rw [hbidL a b c, hact_zero a (δ b c), hact_zero b (δ a c), sub_zero]
    have hE (z : Sl2C) : δ sl2E z = 0 := by
      have h := hbr_zero sl2H sl2E z
      rw [bracket_sl2H_sl2E, map_smul, LinearMap.smul_apply] at h
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    have hF (z : Sl2C) : δ sl2F z = 0 := by
      have h := hbr_zero sl2H sl2F z
      rw [bracket_sl2H_sl2F, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply] at h
      have h' : -((2 : ℂ) • δ sl2F z) = 0 := h
      rw [neg_eq_zero] at h'
      exact (smul_eq_zero.mp h').resolve_left (by norm_num)
    have hH (z : Sl2C) : δ sl2H z = 0 := by
      rw [← bracket_sl2E_sl2F]
      exact hbr_zero sl2E sl2F z
    ext x z
    rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr x, Fin.sum_univ_three]
    change δ (_ • sl2E + _ • sl2F + _ • sl2H) z = 0
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hE, hF, hH, smul_zero,
      add_zero]
  · obtain ⟨v₀, hv₀⟩ :=
      LieDerivation.IsKilling.exists_eq_inner
        ((isSymmetricBiderivation_iff.mp hδ).1.toLieDerivationRight sl2H)
    have hv₀_apply (x : Sl2C) : δ x sl2H = ⁅x, v₀⁆ := by
      have hx := congrArg (fun D : LieDerivation ℂ Sl2C V ↦ D x) hv₀
      simpa [LieDerivation.inner_apply_apply] using hx.symm
    have hEF_rel : (4 : ℂ) • δ sl2E sl2F = -⁅sl2H, v₀⁆ := by
      have hcyc := hδ.cyclic_bracket_eq_zero sl2E sl2H sl2F
      rw [bracket_sl2H_sl2F, bracket_sl2F_sl2E, bracket_sl2E_sl2H, map_neg, map_neg, map_neg,
        map_smul, map_smul, hsymm sl2F sl2E, hv₀_apply sl2H] at hcyc
      have hsum : (4 : ℂ) • δ sl2E sl2F + ⁅sl2H, v₀⁆ = 0 := by
        calc (4 : ℂ) • δ sl2E sl2F + ⁅sl2H, v₀⁆
            = -(δ sl2E (-((2 : ℂ) • sl2F)) + (-⁅sl2H, v₀⁆ + -((2 : ℂ) • δ sl2E sl2F))) := by
              rw [map_neg, map_smul]; module
          _ = -0 := by
              rw [show δ sl2E (-((2 : ℂ) • sl2F)) + (-⁅sl2H, v₀⁆ + -((2 : ℂ) • δ sl2E sl2F)) = 0
                from by simpa [map_neg, map_smul, add_assoc] using hcyc]
          _ = 0 := neg_zero
      exact eq_neg_of_add_eq_zero_left hsum
    have hCas_v₀ : sl2Casimir V v₀ = 0 := by
      have h1 : (2 : ℂ) • δ sl2E sl2F = ⁅sl2H, δ sl2E sl2F⁆ - ⁅sl2E, ⁅sl2F, v₀⁆⁆ := by
        have h := hbidL sl2H sl2E sl2F
        rw [bracket_sl2H_sl2E, map_smul, LinearMap.smul_apply, hsymm sl2H sl2F,
          hv₀_apply sl2F] at h
        exact h
      have h4 := congrArg (fun u : V ↦ (4 : ℂ) • u) h1
      rw [smul_sub, ← lie_smul, smul_smul] at h4
      have h8 : (4 * 2 : ℂ) • δ sl2E sl2F = (2 : ℂ) • ((4 : ℂ) • δ sl2E sl2F) := by
        rw [smul_smul]; norm_num
      rw [h8, hEF_rel, lie_neg, smul_neg] at h4
      rw [sl2Casimir_apply]
      have hsub := sub_eq_zero.mpr h4
      calc (4 : ℂ) • ⁅sl2E, ⁅sl2F, v₀⁆⁆ - (2 : ℂ) • ⁅sl2H, v₀⁆ + ⁅sl2H, ⁅sl2H, v₀⁆⁆
          = -((2 : ℂ) • ⁅sl2H, v₀⁆) - (-⁅sl2H, ⁅sl2H, v₀⁆⁆ - (4 : ℂ) • ⁅sl2E, ⁅sl2F, v₀⁆⁆) := by
            module
        _ = 0 := hsub
    have hCas_m : sl2Casimir V m = ((n : ℂ) * ((n : ℂ) + 2)) • m := by
      rw [sl2Casimir_apply]
      have hEFm : ⁅sl2E, ⁅sl2F, m⁆⁆ = (n : ℂ) • m := by
        rw [leibniz_lie, bracket_sl2E_sl2F, hprim.lie_e, lie_zero, add_zero, hprim.lie_h]
      rw [hEFm, hprim.lie_h, lie_smul, hprim.lie_h, smul_smul]
      module
    have hker_bot : (sl2Casimir V).ker = ⊥ := by
      refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun htop ↦ ?_
      have hm_ker : m ∈ (sl2Casimir V).ker := by rw [htop]; trivial
      rw [LieModuleHom.mem_ker, hCas_m, smul_eq_zero] at hm_ker
      rcases hm_ker with hcoef | rfl
      · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hn2_ne : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
        exact mul_ne_zero hn_ne hn2_ne hcoef
      · exact hm0 rfl
    have hv₀_zero : v₀ = 0 := by
      have hv₀_mem : v₀ ∈ (sl2Casimir V).ker := LieModuleHom.mem_ker.mpr hCas_v₀
      rw [hker_bot] at hv₀_mem
      exact (LieSubmodule.mem_bot _).mp hv₀_mem
    have hHH : δ sl2H sl2H = 0 := by rw [hv₀_apply sl2H, hv₀_zero, lie_zero]
    have hEH : δ sl2E sl2H = 0 := by rw [hv₀_apply sl2E, hv₀_zero, lie_zero]
    have hHE : δ sl2H sl2E = 0 := by rw [hsymm sl2H sl2E, hEH]
    have hFH : δ sl2F sl2H = 0 := by rw [hv₀_apply sl2F, hv₀_zero, lie_zero]
    have hHF : δ sl2H sl2F = 0 := by rw [hsymm sl2H sl2F, hFH]
    have hEF : δ sl2E sl2F = 0 := by
      have h4 := hEF_rel
      rw [hv₀_zero, lie_zero, neg_zero] at h4
      exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
    have hFE : δ sl2F sl2E = 0 := by rw [hsymm sl2F sl2E, hEF]
    have hEE : δ sl2E sl2E = 0 := by
      refine eq_zero_of_sl2H_two_of_sl2F ?_ ?_
      · have h := hbidL sl2H sl2E sl2E
        rw [bracket_sl2H_sl2E, map_smul, LinearMap.smul_apply, hHE, lie_zero, sub_zero] at h
        exact h.symm
      · have h := hbidL sl2E sl2F sl2E
        rw [bracket_sl2E_sl2F, hHE, hFE, lie_zero, zero_sub] at h
        exact neg_eq_zero.mp h.symm
    have hFF : δ sl2F sl2F = 0 := by
      refine eq_zero_of_sl2H_neg_two_of_sl2E ?_ ?_
      · have h := hbidL sl2H sl2F sl2F
        rw [bracket_sl2H_sl2F, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
          hHF, lie_zero, sub_zero] at h
        exact h.symm
      · have h := hbidL sl2F sl2E sl2F
        rw [bracket_sl2F_sl2E, map_neg, LinearMap.neg_apply, hHF, hEF, lie_zero, zero_sub,
          neg_zero] at h
        exact neg_eq_zero.mp h.symm
    have hbasis (i j : Fin 3) : δ (TauCeti.slFinTwoBasis ℂ i) (TauCeti.slFinTwoBasis ℂ j) = 0 := by
      fin_cases i <;> fin_cases j <;>
        first | exact hEE | exact hEF | exact hEH | exact hFE | exact hFF | exact hFH |
          exact hHE | exact hHF | exact hHH
    ext x y
    rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr x, ← (TauCeti.slFinTwoBasis ℂ).sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hbasis, smul_zero,
      Finset.sum_const_zero, LinearMap.zero_apply]

/-- **Repaired Corollary 2.4**: every symmetric biderivation from `sl₂(ℂ)`
(`LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`) into a finite-dimensional `sl₂(ℂ)`-module `V` is
trivial. -/
theorem symmetric_biderivation_sl2_eq_zero
    {δ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] V}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  have _instKilling : LieAlgebra.IsKilling ℂ Sl2C := isKilling_sl2C
  have _instSemi : LieAlgebra.IsSemisimple ℂ Sl2C := inferInstance
  obtain ⟨k, N, hN, hIrr⟩ := weyl_exists_isInternal_isIrreducible (K := ℂ) (L := Sl2C) (V := V)
  refine eq_zero_of_forall_proj_comp_eq_zero hN fun i ↦ ?_
  have _inst_irr : LieModule.IsIrreducible ℂ Sl2C (N i) := hIrr i
  let πᵢ : V →ₗ⁅ℂ, Sl2C⁆ ↥(N i) :=
    { toFun := fun v ↦ ⟨hN.lieModuleProjection i v, by
        rw [← DirectSum.IsInternal.lieModuleProjection_range hN i]
        exact ⟨v, rfl⟩⟩
      map_add' := fun u v ↦ by ext; simp
      map_smul' := fun c v ↦ by ext; simp
      map_lie' := fun {x v} ↦ by ext; simp }
  let δᵢ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] ↥(N i) :=
    δ.compr₂ πᵢ.toLinearMap
  have hδᵢ : IsSymmetricBiderivation δᵢ := hδ.comp_lieModuleHom πᵢ
  have hzero := symmetric_biderivation_sl2_eq_zero_of_isIrreducible (V := ↥(N i)) hδᵢ
  ext x y
  have hxy := congrArg (fun u : ↥(N i) ↦ (u : V))
    (LinearMap.congr_fun (LinearMap.congr_fun hzero x) y)
  simpa [δᵢ, πᵢ] using hxy

end Sl2Chains

/-! ### Vanishing on any `sl₂` triple in a complex Lie algebra -/

section Sl2TripleVanishing

/-- If `(h, e, f)` is an `sl₂` triple (`IsSl2Triple h e f`) in a complex Lie algebra `L`,
`V` is a finite-dimensional `L`-module, and `δ : L →ₗ[ℂ] L →ₗ[ℂ] V` is a symmetric biderivation,
then `δ x y = 0` for all `x, y` in the `sl₂`-subalgebra `t.toLieSubalgebra ℂ`. -/
theorem symmetric_biderivation_eq_zero_on_isSl2Triple {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V]
    {h e f : L} (t : IsSl2Triple h e f) {δ : L →ₗ[ℂ] L →ₗ[ℂ] V}
    (hδ : IsSymmetricBiderivation δ) {x y : L}
    (hx : x ∈ t.toLieSubalgebra ℂ) (hy : y ∈ t.toLieSubalgebra ℂ) :
    δ x y = 0 := by
  let φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ L := t.toLieHom ℂ
  let _inst1 : LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V :=
    LieRingModule.compLieHom V φ
  let _inst2 : LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V :=
    LieModule.compLieHom V φ
  let δ' : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
      LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] V :=
    LinearMap.mk₂ ℂ (fun a b ↦ δ (φ a) (φ b))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hδ' : IsSymmetricBiderivation δ' := by
    rw [isSymmetricBiderivation_iff, isBiderivation_iff] at hδ ⊢
    refine ⟨⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b ↦ ?_⟩
    · simp only [δ', LinearMap.mk₂_apply, LieHom.map_lie]
      exact hδ.1.1 (φ a) (φ b) (φ c)
    · simp only [δ', LinearMap.mk₂_apply, LieHom.map_lie]
      exact hδ.1.2 (φ a) (φ b) (φ c)
    · simp only [δ', LinearMap.mk₂_apply]
      exact hδ.2 (φ a) (φ b)
  have hzero : δ' = 0 := symmetric_biderivation_sl2_eq_zero hδ'
  rw [← IsSl2Triple.range_toLieHom (K := ℂ) t] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hab := LinearMap.congr_fun (LinearMap.congr_fun hzero a) b
  simpa [δ'] using hab

end Sl2TripleVanishing

end Papers.arxiv_2407_05581
