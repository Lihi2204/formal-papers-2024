module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2406_19026.Defs
public import Papers.arxiv_2406_19026.HyperplaneConstructions
public import Papers.arxiv_2406_19026.WeightDistribution

import all Papers.arxiv_2406_19026.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Papers.arxiv_2406_19026.DualSubspaces
import Papers.arxiv_2406_19026.RankCodesGeometry
import Papers.arxiv_2406_19026.SubspaceProduct

/-!
# Classification of Extremal Decomposable Codes in Non-Prime Extensions

Formalization of `th:charminimumweightnotprime` (`mainnew2.tex` L1069–1118) and
`cor:charmaximumminimnotprime` (`L1122–1144`) of Paolo Santonastaso, *"Completely decomposable
rank-metric codes"* (`arXiv:2406.19026`).

## Source correspondence

* `mainnew2.tex`:
  * Subsection 4.2, `th:charminimumweightnotprime` (L1069–1118):
    `char_max_minWeight_not_prime`.
  * Subsection 4.2, `cor:charmaximumminimnotprime` (L1122–1144):
    `char_max_minWeight_equal_blocks`.

## Formalization Notes

* `cor:charmaximumminimnotprime` (L1122–1132) requires `2 ≤ k` and uses `k` instead of `\ell + 1`
  in the numerator exponent (for `k = 1`, `A_{n_1}(C) = q^m - 1` holds regardless of whether
  `m = r * e`, `1 < r`, `n_1 = (r - 1) * e`).
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Polynomial Submodule TauCeti
open scoped IntermediateField

section ClassificationNotPrime

private lemma finrank_subspaceMul_eq_of_attain_upper {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {k : ℕ} (hk : 1 ≤ k) {ns : Fin k → ℕ}
    (hant : Antitone ns) (hge : ∀ i, 1 ≤ ns i) (hlt : ∀ i, ns i < Module.finrank F E)
    {us : ∀ i : Fin k, Fin (ns i) → E} (hus : ∀ i, rankWeight F (us i) = ns i)
    {l : ℕ} (hl1 : 1 ≤ l) (hl : l < k)
    (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i)
    (heq : codeWeightCount F (blockDiagMatrix us).generatedBy (ns ⟨k - 1, by omega⟩) =
      (Nat.card F ^ Module.finrank F E - 1) *
        ((Nat.card F ^ ((l + 1) * (Module.finrank F E - ns ⟨k - 1, by omega⟩)) - 1) /
          (Nat.card F ^ (Module.finrank F E - ns ⟨k - 1, by omega⟩) - 1))) :
    ∀ i h : Fin k, k - 1 - l ≤ i.1 → i < h →
      Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
        (Submodule.span F (Set.range (us h)))) = ns ⟨k - 1, by omega⟩ := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let q := Nat.card F
  let m := Module.finrank F E
  let nk := ns ⟨k - 1, by omega⟩
  have hq : 2 ≤ q := Finite.one_lt_card
  have hnk_lt : nk < m := hlt ⟨k - 1, by omega⟩
  have hqpow : 2 ≤ q ^ (m - nk) := hq.trans (Nat.le_self_pow (by omega) q)
  have hgeom : ∀ n : ℕ, (q ^ (m - nk) - 1) * ∑ r ∈ Finset.range n, (q ^ (m - nk)) ^ r =
      (q ^ (m - nk)) ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ (q ^ (m - nk)) ^ n := Nat.one_le_pow n _ (by omega)
      have h2 : 1 ≤ (q ^ (m - nk)) ^ (n + 1) := Nat.one_le_pow (n + 1) _ (by omega)
      zify [show 1 ≤ q ^ (m - nk) by omega, h1, h2]
      rw [pow_succ']
      ring
  have hdiv : (q ^ ((l + 1) * (m - nk)) - 1) / (q ^ (m - nk) - 1) =
      ∑ r ∈ Finset.range (l + 1), (q ^ (m - nk)) ^ r := by
    rw [mul_comm (l + 1), pow_mul, ← hgeom (l + 1), Nat.mul_div_cancel_left _ (by omega)]
  have hcount := codeWeightCount_min_of_blockDiagMatrix F hk hant hge hus hl hconst hprev
  have hE : Nat.card E = q ^ m := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hl0 : l ≠ 0 := by omega
  rw [hcount] at heq
  split_ifs at heq with h_eq
  · exact absurd h_eq hl0
  rw [hE] at heq
  rw [hdiv] at heq
  have hqm : 0 < q ^ m - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) Module.finrank_pos.ne')
  have hsum_eq := Nat.eq_of_mul_eq_mul_left hqm heq
  have hhtr := trace_ne_zero_of_finite (F := F) (E := E)
  have hj_bound : ∀ (i h : Fin k), k - 1 - l ≤ i.1 → k - 1 - l ≤ h.1 →
      nk ≤ Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
        (Submodule.span F (Set.range (us h)))) := by
    intro i h hi hh
    have hdual_pos :
        1 ≤ Module.finrank F (traceDualOne F (Submodule.span F (Set.range (us i)))) := by
      have hcod := finrank_traceDualOne_add_finrank hhtr (Submodule.span F (Set.range (us i)))
      have hUi : Module.finrank F (Submodule.span F (Set.range (us i))) = nk := by
        rw [← rankWeight_def, hus i, hconst i hi]
      rw [hUi] at hcod
      omega
    obtain ⟨a, _, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := traceDualOne F (Submodule.span F (Set.range (us i))))
      (fun h0 ↦ by rw [h0, finrank_bot] at hdual_pos; omega)
    have hle_mul : leftMulSubspace a (Submodule.span F (Set.range (us h))) ≤
        subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
          (Submodule.span F (Set.range (us h))) := by
      intro _ hx
      rcases mem_leftMulSubspace_iff.mp hx with ⟨b, hb, rfl⟩
      exact mul_mem_subspaceMul (by assumption) hb
    have hmono := Submodule.finrank_mono hle_mul
    have hUh : Module.finrank F (Submodule.span F (Set.range (us h))) = nk := by
      rw [← rankWeight_def, hus h, hconst h hh]
    rw [finrank_leftMulSubspace ha0, hUh] at hmono
    exact hmono
  have hj_le : ∀ (i h : Fin k), k - 1 - l ≤ i.1 → k - 1 - l ≤ h.1 →
      m - Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
        (Submodule.span F (Set.range (us h)))) ≤ m - nk := fun i h hi hh ↦ by
    have := hj_bound i h hi hh
    omega
  let fac : ℕ → ℕ → ℕ := fun i h ↦
    if hi : i < k then if hh : h < k then
      q ^ (m - Module.finrank F (subspaceMul
        (traceDualOne F (Submodule.span F (Set.range (us ⟨i, hi⟩))))
        (Submodule.span F (Set.range (us ⟨h, hh⟩)))))
    else 1 else 1
  have hsum_rew :
      (∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
          ∏ h ∈ (Finset.Ioo i.1 k).attach,
            Nat.card F ^ (Module.finrank F E -
              Module.finrank F (subspaceMul
                (traceDualOne F (Submodule.span F (Set.range (us ⟨i.1,
                  by have := (Finset.mem_Ico.mp i.2).2; omega⟩))))
                (Submodule.span F (Set.range (us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))))) =
        ∑ i ∈ Finset.Ico (k - 1 - l) (k - 1), ∏ h ∈ Finset.Ioo i k, fac i h := by
    rw [← Finset.sum_attach (Finset.Ico (k - 1 - l) (k - 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_attach (Finset.Ioo i.1 k)]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    have hi_k : i.1 < k := by have := (Finset.mem_Ico.mp i.2).2; omega
    have hh_k : h.1 < k := (Finset.mem_Ioo.mp h.2).2
    simp [fac, hi_k, hh_k, q, m]
  rw [hsum_rew] at hsum_eq
  have hfac_le : ∀ i h : ℕ, k - 1 - l ≤ i → i < k → k - 1 - l ≤ h → h < k →
      fac i h ≤ q ^ (m - nk) := by
    intro i h hi hik hh hhk
    dsimp only [fac]
    rw [dite_eq_left hik, dite_eq_left hhk]
    exact Nat.pow_le_pow_right (by omega) (hj_le ⟨i, hik⟩ ⟨h, hhk⟩ hi hh)
  have hfac_pos : ∀ i h : ℕ, 1 ≤ fac i h := fun i h ↦ by
    dsimp only [fac]
    split_ifs
    · exact Nat.one_le_pow _ q (by omega)
    · exact le_rfl
    · exact le_rfl
  have hterm_le : ∀ i ∈ Finset.Ico (k - 1 - l) (k - 1),
      (∏ h ∈ Finset.Ioo i k, fac i h) ≤ (q ^ (m - nk)) ^ (k - 1 - i) := fun i hi ↦ by
    have hi_ico := Finset.mem_Ico.mp hi
    calc ∏ h ∈ Finset.Ioo i k, fac i h
        ≤ ∏ _ ∈ Finset.Ioo i k, q ^ (m - nk) :=
          Finset.prod_le_prod fun h hh ↦
            hfac_le i h hi_ico.1 (by omega) (by have := (Finset.mem_Ioo.mp hh).1; omega)
              (Finset.mem_Ioo.mp hh).2
      _ = (q ^ (m - nk)) ^ (k - 1 - i) := by
          rw [Finset.prod_const, Nat.card_Ioo, Nat.sub_right_comm]
  have hsum_rhs : ∑ i ∈ Finset.Ico (k - 1 - l) (k - 1), (q ^ (m - nk)) ^ (k - 1 - i) =
      ∑ r ∈ Finset.Ico 1 (l + 1), (q ^ (m - nk)) ^ r := by
    refine Finset.sum_bij (fun i _ ↦ k - 1 - i)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).2; omega,
        by have := (Finset.mem_Ico.mp hi).1; omega⟩)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_Ico.mp hi₁).2; have h2 := (Finset.mem_Ico.mp hi₂).2; omega)
      (fun r hr ↦ ⟨k - 1 - r, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hr).2; omega,
        by have := (Finset.mem_Ico.mp hr).1; omega⟩, by
        have := (Finset.mem_Ico.mp hr).2; omega⟩)
      (fun _ _ ↦ rfl)
  have hsum_range : ∑ r ∈ Finset.range (l + 1), (q ^ (m - nk)) ^ r =
      (∑ r ∈ Finset.Ico 1 (l + 1), (q ^ (m - nk)) ^ r) + 1 := by
    rw [show Finset.range (l + 1) = insert 0 (Finset.Ico 1 (l + 1)) by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), pow_zero, add_comm]
  rw [hsum_range, ← hsum_rhs] at hsum_eq
  have hsum_att : (∑ i ∈ Finset.Ico (k - 1 - l) (k - 1), ∏ h ∈ Finset.Ioo i k, fac i h) =
      ∑ i ∈ Finset.Ico (k - 1 - l) (k - 1), (q ^ (m - nk)) ^ (k - 1 - i) := by
    omega
  have hterm_eq : ∀ i ∈ Finset.Ico (k - 1 - l) (k - 1),
      (∏ h ∈ Finset.Ioo i k, fac i h) = (q ^ (m - nk)) ^ (k - 1 - i) := by
    intro i hi
    by_contra hlt_i
    have hstrict : (∏ h ∈ Finset.Ioo i k, fac i h) < (q ^ (m - nk)) ^ (k - 1 - i) :=
      lt_of_le_of_ne (hterm_le i hi) hlt_i
    have hlt_sum := Finset.sum_lt_sum (fun j hj ↦ hterm_le j hj) ⟨i, hi, hstrict⟩
    omega
  intro i h hi hih
  have hi_mem : i.1 ∈ Finset.Ico (k - 1 - l) (k - 1) := by
    refine Finset.mem_Ico.mpr ⟨hi, ?_⟩
    have : i.1 < h.1 := hih
    omega
  have hh_mem : h.1 ∈ Finset.Ioo i.1 k := Finset.mem_Ioo.mpr ⟨hih, h.2⟩
  have hti := hterm_eq i.1 hi_mem
  rw [show (q ^ (m - nk)) ^ (k - 1 - i.1) =
      ∏ _ ∈ Finset.Ioo i.1 k, q ^ (m - nk) by
    rw [Finset.prod_const, Nat.card_Ioo, Nat.sub_right_comm]] at hti
  have hfac_eq : ∀ b ∈ Finset.Ioo i.1 k, fac i.1 b = q ^ (m - nk) := by
    intro b hb
    by_contra hne_b
    have hb_ico := Finset.mem_Ioo.mp hb
    have hle_b : fac i.1 b ≤ q ^ (m - nk) :=
      hfac_le i.1 b hi i.2 (by omega) hb_ico.2
    have hstrict_b : fac i.1 b < q ^ (m - nk) := lt_of_le_of_ne hle_b hne_b
    have hrem_le : (∏ b' ∈ (Finset.Ioo i.1 k).erase b, fac i.1 b') ≤
        ∏ _ ∈ (Finset.Ioo i.1 k).erase b, q ^ (m - nk) :=
      Finset.prod_le_prod fun b' hb' ↦
        have hb'_mem := Finset.mem_of_mem_erase hb'
        hfac_le i.1 b' hi i.2 (by have := (Finset.mem_Ioo.mp hb'_mem).1; omega)
          (Finset.mem_Ioo.mp hb'_mem).2
    have hrem_pos : 1 ≤ ∏ b' ∈ (Finset.Ioo i.1 k).erase b, fac i.1 b' :=
      Finset.one_le_prod fun b' _ ↦ hfac_pos i.1 b'
    have hlhs : ∏ b' ∈ Finset.Ioo i.1 k, fac i.1 b' =
        fac i.1 b * ∏ b' ∈ (Finset.Ioo i.1 k).erase b, fac i.1 b' :=
      (Finset.mul_prod_erase (Finset.Ioo i.1 k) (fac i.1) hb).symm
    have hrhs : (∏ _ ∈ Finset.Ioo i.1 k, q ^ (m - nk)) =
        q ^ (m - nk) * ∏ _ ∈ (Finset.Ioo i.1 k).erase b, q ^ (m - nk) :=
      (Finset.mul_prod_erase (Finset.Ioo i.1 k) (fun _ ↦ q ^ (m - nk)) hb).symm
    nlinarith
  have heq_pow := hfac_eq h.1 hh_mem
  dsimp only [fac] at heq_pow
  rw [dite_eq_left i.2, dite_eq_left h.2] at heq_pow
  have heq_exp := Nat.pow_right_injective hq heq_pow
  simp only [Fin.eta] at heq_exp
  have hge_d := hj_bound i h hi (by have : i.1 < h.1 := hih; omega)
  omega

private lemma finrank_intermediateField_toSubmodule {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) :
    Module.finrank F K.toSubmodule = Module.finrank F K :=
  (show K.toSubmodule ≃ₗ[F] K from
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }).finrank_eq

private lemma stabilizer_finrank_eq_sub {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k : ℕ} {ns : Fin k → ℕ} (hlt : ∀ i, ns i < Module.finrank F E)
    {us₀ : ∀ i : Fin k, Fin (ns i) → E} (hus₀ : ∀ i, rankWeight F (us₀ i) = ns i)
    {l : ℕ} (hl1 : 1 ≤ l) (hl : l < k)
    (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (heq_mul : ∀ i h : Fin k, k - 1 - l ≤ i.1 → i < h →
      Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us₀ i))))
        (Submodule.span F (Set.range (us₀ h)))) = ns ⟨k - 1, by omega⟩) :
    Module.finrank F
        (subspaceStabIntermediateField F (Submodule.span F (Set.range (us₀ ⟨k - 1, by omega⟩)))) =
      Module.finrank F E - ns ⟨k - 1, by omega⟩ := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have htr : Algebra.trace F E ≠ 0 := trace_ne_zero_of_finite
  let m := Module.finrank F E
  let nk := ns ⟨k - 1, by omega⟩
  let U₀ : Fin k → Submodule F E := fun i ↦ Submodule.span F (Set.range (us₀ i))
  have hU₀_dim : ∀ i, Module.finrank F (U₀ i) = ns i :=
    fun i ↦ (rankWeight_def F (us₀ i)).symm.trans (hus₀ i)
  let i₀ : Fin k := ⟨k - 2, by omega⟩
  let h₀ : Fin k := ⟨k - 1, by omega⟩
  let K := subspaceStabIntermediateField F (U₀ h₀)
  let W := traceDualOne F (U₀ i₀)
  have hW_dim : Module.finrank F W = m - nk := by
    have hcod := finrank_traceDualOne_add_finrank htr (U₀ i₀)
    have hi₀_dim : Module.finrank F (U₀ i₀) = nk := by
      rw [hU₀_dim i₀, hconst i₀ (by dsimp [i₀]; omega)]
    change Module.finrank F W + Module.finrank F (U₀ i₀) = m at hcod
    rw [hi₀_dim] at hcod
    omega
  have hW_pos : 0 < m - nk := Nat.sub_pos_of_lt (hlt h₀)
  obtain ⟨a₀, ha₀W, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W)
    (fun h0 ↦ by rw [h0, finrank_bot] at hW_dim; omega)
  have hmul_sub : ∀ x ∈ W, x ≠ 0 → leftMulSubspace x (U₀ h₀) = subspaceMul W (U₀ h₀) := by
    intro x hxW hx0
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · intro y hy
      rcases mem_leftMulSubspace_iff.mp hy with ⟨u, hu, rfl⟩
      exact mul_mem_subspaceMul hxW hu
    · rw [finrank_leftMulSubspace hx0, hU₀_dim h₀]
      exact (heq_mul i₀ h₀ (by dsimp [i₀]; omega) (Fin.lt_def.mpr (by dsimp [i₀, h₀]; omega))).symm
  have hW_le_K : leftMulSubspace a₀⁻¹ W ≤ K.toSubmodule := by
    intro x hx
    rcases mem_leftMulSubspace_iff.mp hx with ⟨w, hw, rfl⟩
    by_cases hw0 : w = 0
    · subst hw0; simp
    · change a₀⁻¹ * w ∈ K
      rw [mem_subspaceStabIntermediateField_iff]
      intro u hu
      have hmem : a₀⁻¹ * w * u ∈ leftMulSubspace (a₀⁻¹ * w) (U₀ h₀) :=
        mem_leftMulSubspace_iff.mpr ⟨u, hu, rfl⟩
      rw [leftMulSubspace_mul, hmul_sub w hw hw0, ← hmul_sub a₀ ha₀W ha₀0,
        leftMulSubspace_inv_leftMulSubspace ha₀0] at hmem
      exact hmem
  have hm_nk_le : m - nk ≤ Module.finrank F K := by
    calc m - nk = Module.finrank F (leftMulSubspace a₀⁻¹ W) := by
          rw [finrank_leftMulSubspace (inv_ne_zero ha₀0), hW_dim]
      _ ≤ Module.finrank F K.toSubmodule := Submodule.finrank_mono hW_le_K
      _ = Module.finrank F K := finrank_intermediateField_toSubmodule K
  have hK_dvd_m : Module.finrank F K ∣ m :=
    ⟨Module.finrank K E, (Module.finrank_mul_finrank F K E).symm⟩
  have hK_dvd_nk : Module.finrank F K ∣ nk := by
    let S' : Submodule K E :=
      { carrier := U₀ h₀
        zero_mem' := (U₀ h₀).zero_mem
        add_mem' := (U₀ h₀).add_mem
        smul_mem' := fun c _ hu ↦ (mem_subspaceStabIntermediateField_iff F).mp c.2 _ hu }
    let eS : S' ≃ₗ[F] U₀ h₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine ⟨Module.finrank K S', ?_⟩
    have hmul := Module.finrank_mul_finrank F K S'
    rw [hmul, eS.finrank_eq, hU₀_dim h₀]
  have hK_dvd_sub : Module.finrank F K ∣ (m - nk) := Nat.dvd_sub hK_dvd_m hK_dvd_nk
  have hK_le_sub : Module.finrank F K ≤ m - nk := Nat.le_of_dvd hW_pos hK_dvd_sub
  exact le_antisymm hK_le_sub hm_nk_le

private lemma traceDualOne_subspace_stabilizer_decomp {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k : ℕ} {ns : Fin k → ℕ}
    (hge : ∀ i, 1 ≤ ns i) (hlt : ∀ i, ns i < Module.finrank F E)
    {us₀ : ∀ i : Fin k, Fin (ns i) → E} (hus₀ : ∀ i, rankWeight F (us₀ i) = ns i)
    {l : ℕ} (hl1 : 1 ≤ l) (hl : l < k)
    (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (heq_mul : ∀ i h : Fin k, k - 1 - l ≤ i.1 → i < h →
      Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us₀ i))))
        (Submodule.span F (Set.range (us₀ h)))) = ns ⟨k - 1, by omega⟩) :
    let m := Module.finrank F E
    let nk := ns ⟨k - 1, by omega⟩
    let K := subspaceStabIntermediateField F (Submodule.span F (Set.range (us₀ ⟨k - 1, by omega⟩)))
    ∃ e r : ℕ, 1 ≤ e ∧ 1 < r ∧ m = r * e ∧ nk = (r - 1) * e ∧
      Module.finrank F K = e ∧
      ∀ (i : Fin k), k - 1 - l ≤ i.1 → ∃ c : E, c ≠ 0 ∧
        Submodule.span F (Set.range (us₀ i)) =
          leftMulSubspace c (traceDualOne F K.toSubmodule) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have htr : Algebra.trace F E ≠ 0 := trace_ne_zero_of_finite
  let m := Module.finrank F E
  let nk := ns ⟨k - 1, by omega⟩
  let U₀ : Fin k → Submodule F E := fun i ↦ Submodule.span F (Set.range (us₀ i))
  have hU₀_dim : ∀ i, Module.finrank F (U₀ i) = ns i :=
    fun i ↦ (rankWeight_def F (us₀ i)).symm.trans (hus₀ i)
  let h₀ : Fin k := ⟨k - 1, by omega⟩
  let K := subspaceStabIntermediateField F (U₀ h₀)
  have hK_dim : Module.finrank F K = m - nk :=
    stabilizer_finrank_eq_sub hlt hus₀ hl1 hl hconst heq_mul
  have hK_dvd_m : Module.finrank F K ∣ m :=
    ⟨Module.finrank K E, (Module.finrank_mul_finrank F K E).symm⟩
  let e := m - nk
  have hlt_h₀ : nk < m := hlt h₀
  have he1 : 1 ≤ e := by dsimp only [e]; omega
  obtain ⟨r, hr_eq⟩ := hK_dvd_m
  have hr_eq' : m = r * e := by rw [hr_eq, hK_dim, mul_comm]
  have hr1 : 1 < r := by
    have hnk1 : 1 ≤ nk := hge h₀
    have hem : e < m := by dsimp only [e]; omega
    nlinarith
  have hnk_eq : nk = (r - 1) * e := by
    calc nk = m - e := by dsimp only [e]; omega
      _ = r * e - e := by rw [hr_eq']
      _ = (r - 1) * e := by rw [Nat.sub_mul, one_mul]
  refine ⟨e, r, he1, hr1, hr_eq', hnk_eq, hK_dim, fun i hi ↦ ?_⟩
  by_cases hih₀ : i < h₀
  · have hdual_pos : 1 ≤ Module.finrank F (traceDualOne F (U₀ i)) := by
      have hcod := finrank_traceDualOne_add_finrank htr (U₀ i)
      have hUi : Module.finrank F (U₀ i) = nk := by rw [hU₀_dim i, hconst i hi]
      change Module.finrank F (traceDualOne F (U₀ i)) + Module.finrank F (U₀ i) = m at hcod
      rw [hUi] at hcod
      omega
    obtain ⟨b, hbW, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := traceDualOne F (U₀ i))
      (fun h0 ↦ by rw [h0, finrank_bot] at hdual_pos; omega)
    have hmul_b : leftMulSubspace b (U₀ h₀) = subspaceMul (traceDualOne F (U₀ i)) (U₀ h₀) := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · intro y hy
        rcases mem_leftMulSubspace_iff.mp hy with ⟨u, hu, rfl⟩
        exact mul_mem_subspaceMul hbW hu
      · rw [finrank_leftMulSubspace hb0, hU₀_dim h₀]
        exact (heq_mul i h₀ hi hih₀).symm
    have hle_K : leftMulSubspace b⁻¹ (traceDualOne F (U₀ i)) ≤ K.toSubmodule := by
      intro x hx
      rcases mem_leftMulSubspace_iff.mp hx with ⟨y, hyW, rfl⟩
      change b⁻¹ * y ∈ K
      rw [mem_subspaceStabIntermediateField_iff]
      intro u hu
      have hprod : y * u ∈ leftMulSubspace b (U₀ h₀) := by
        rw [hmul_b]
        exact mul_mem_subspaceMul hyW hu
      rcases mem_leftMulSubspace_iff.mp hprod with ⟨u', hu', hu_eq⟩
      have heq_u : b⁻¹ * y * u = u' := by
        calc b⁻¹ * y * u = b⁻¹ * (y * u) := mul_assoc _ _ _
          _ = b⁻¹ * (b * u') := by rw [hu_eq]
          _ = u' := inv_mul_cancel_left₀ hb0 u'
      rwa [heq_u]
    have hdim_dual : Module.finrank F (leftMulSubspace b⁻¹ (traceDualOne F (U₀ i))) =
        Module.finrank F K.toSubmodule := by
      have hcod := finrank_traceDualOne_add_finrank htr (U₀ i)
      have hUi : Module.finrank F (U₀ i) = nk := by rw [hU₀_dim i, hconst i hi]
      change Module.finrank F (traceDualOne F (U₀ i)) + Module.finrank F (U₀ i) = m at hcod
      rw [hUi] at hcod
      rw [finrank_leftMulSubspace (inv_ne_zero hb0), finrank_intermediateField_toSubmodule K]
      omega
    have heq_dual : leftMulSubspace b⁻¹ (traceDualOne F (U₀ i)) = K.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hle_K hdim_dual
    have heq_dual' : traceDualOne F (U₀ i) = leftMulSubspace b K.toSubmodule := by
      rw [← heq_dual, leftMulSubspace_leftMulSubspace_inv hb0]
    refine ⟨b⁻¹, inv_ne_zero hb0, ?_⟩
    change U₀ i = leftMulSubspace b⁻¹ (traceDualOne F K.toSubmodule)
    rw [← traceDualOne_traceDualOne htr (U₀ i), heq_dual', traceDualOne_leftMulSubspace hb0]
  · have hi_eq : i = h₀ := le_antisymm (Fin.le_def.mpr (by dsimp [h₀]; omega)) (not_lt.mp hih₀)
    subst hi_eq
    have hdual_pos : 1 ≤ Module.finrank F (traceDualOne F (U₀ h₀)) := by
      have hcod := finrank_traceDualOne_add_finrank htr (U₀ h₀)
      change Module.finrank F (traceDualOne F (U₀ h₀)) + Module.finrank F (U₀ h₀) = m at hcod
      rw [hU₀_dim h₀] at hcod
      change _ + nk = m at hcod
      omega
    obtain ⟨b, hbW, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := traceDualOne F (U₀ h₀))
      (fun h0 ↦ by rw [h0, finrank_bot] at hdual_pos; omega)
    have hle_dual : leftMulSubspace b K.toSubmodule ≤ traceDualOne F (U₀ h₀) := by
      intro x hx
      rcases mem_leftMulSubspace_iff.mp hx with ⟨y, hyK, rfl⟩
      rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra] at hyK
      rw [mem_traceDualOne_iff]
      intro a ha
      rw [show a * (b * y) = (y * a) * b by ring]
      exact (mem_traceDualOne_iff F).mp hbW (y * a)
        ((mem_subspaceStabIntermediateField_iff F).mp hyK a ha)
    have hdim_dual : Module.finrank F (leftMulSubspace b K.toSubmodule) =
        Module.finrank F (traceDualOne F (U₀ h₀)) := by
      have hcod := finrank_traceDualOne_add_finrank htr (U₀ h₀)
      change Module.finrank F (traceDualOne F (U₀ h₀)) + Module.finrank F (U₀ h₀) = m at hcod
      rw [hU₀_dim h₀] at hcod
      change _ + nk = m at hcod
      rw [finrank_leftMulSubspace hb0, finrank_intermediateField_toSubmodule K]
      omega
    have heq_dual : leftMulSubspace b K.toSubmodule = traceDualOne F (U₀ h₀) :=
      Submodule.eq_of_le_of_finrank_eq hle_dual hdim_dual
    refine ⟨b⁻¹, inv_ne_zero hb0, ?_⟩
    change U₀ h₀ = leftMulSubspace b⁻¹ (traceDualOne F K.toSubmodule)
    rw [← traceDualOne_traceDualOne htr (U₀ h₀), ← heq_dual, traceDualOne_leftMulSubspace hb0]

private lemma map_funCongrLeft_comp {E : Type*} [Field E] {A B C : ℕ}
    (h1 : A = B) (h2 : B = C) (D : TauCeti.LinearCode E (Fin A)) :
    D.map (LinearEquiv.funCongrLeft E E (finCongr (h1.trans h2)).symm).toLinearMap =
      (D.map (LinearEquiv.funCongrLeft E E (finCongr h1).symm).toLinearMap).map
        (LinearEquiv.funCongrLeft E E (finCongr h2).symm).toLinearMap := by
  ext y
  rw [Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d ∘ (finCongr h1).symm, ⟨d, hd, rfl⟩, funext fun j ↦ rfl⟩
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨d, hd, funext fun j ↦ rfl⟩

/-- **Theorem 4.5 (`th:charminimumweightnotprime`, L1069–1118)**: if a completely decomposable
`[n, k]` code `C` of type `ns` (`1 ≤ l < k`, `n_k = ... = n_{k-l} ≠ n_{k-l-1}`) attains the
general upper bound `A_{n_k}(C) = (q^m - 1) * (q^{(l+1)(m-n_k)} - 1) / (q^{m-n_k} - 1)`, then
`m = r * e`, `n_k = (r - 1) * e` for some `r > 1, e ≥ 1`, and up to equivalence the last `l + 1`
blocks (and hence `Π(C, k - l)`, and `C` itself when `l = k - 1`) are all identical copies of
`⟨u⟩_E` for an `F`-basis `u` of an `F_{q^e}`-hyperplane `H` of `E`. -/
theorem char_max_minWeight_not_prime {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) {l : ℕ} (hl1 : 1 ≤ l) (hl : l < k)
    (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i)
    (heq : codeWeightCount F C (ns ⟨k - 1, by omega⟩) =
      (Nat.card F ^ Module.finrank F E - 1) *
        ((Nat.card F ^ ((l + 1) * (Module.finrank F E - ns ⟨k - 1, by omega⟩)) - 1) /
          (Nat.card F ^ (Module.finrank F E - ns ⟨k - 1, by omega⟩) - 1))) :
    let m := Module.finrank F E
    let nk := ns ⟨k - 1, by omega⟩
    ∃ (e r : ℕ) (K : IntermediateField F E) (H : Submodule K E) (u : Fin nk → E)
      (hn : n = ∑ i : Fin k, ns i) (us : ∀ i : Fin k, Fin (ns i) → E),
      1 ≤ e ∧ 1 < r ∧ m = r * e ∧ nk = (r - 1) * e ∧
      Module.finrank F K = e ∧ Module.finrank K H = r - 1 ∧
      H.restrictScalars F = Submodule.span F (Set.range u) ∧
      (∀ i : Fin k, rankWeight F (us i) = ns i) ∧
      AreRankCodeEquiv F
        (C.map (LinearEquiv.funCongrLeft E E (finCongr hn).symm).toLinearMap)
        (piDirectSum fun i : Fin k ↦ Submodule.span E {us i}) ∧
      (∀ (i : Fin k) (hi : k - 1 - l ≤ i.1), us i = u ∘ finCongr (hconst i hi)) ∧
      (∃ hn_p : (∑ j : Fin (k - (k - 1 - l)), ns (puncturedBlockIdx k (k - 1 - l) j)) =
          ∑ _ : Fin (l + 1), nk,
        AreRankCodeEquiv F
          ((puncturedBlockCode us (k - 1 - l)).map
            (LinearEquiv.funCongrLeft E E (finCongr hn_p).symm).toLinearMap)
          (piDirectSum fun _ : Fin (l + 1) ↦ Submodule.span E {u})) ∧
      (l = k - 1 → ∃ hn' : n = ∑ _ : Fin k, nk,
        AreRankCodeEquiv F
          (C.map (LinearEquiv.funCongrLeft E E (finCongr hn').symm).toLinearMap)
          (piDirectSum fun _ : Fin k ↦ Submodule.span E {u})) := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hk : 1 ≤ k := by omega
  obtain ⟨hant, hge, hlt, hn, us₀, hus₀, heqC⟩ := hC
  have hcount_eq : codeWeightCount F (blockDiagMatrix us₀).generatedBy (ns ⟨k - 1, by omega⟩) =
      codeWeightCount F C (ns ⟨k - 1, by omega⟩) := by
    rw [generatedBy_blockDiagMatrix, codeWeightCount_eq_of_areRankCodeEquiv F heqC,
      codeWeightCount_map_funCongrLeft]
  have heq_mul := finrank_subspaceMul_eq_of_attain_upper hk hant hge hlt hus₀ hl1 hl hconst hprev
    (hcount_eq.trans heq)
  obtain ⟨e, r, he1, hr1, hm_eq, hnk_eq, hK_dim, hus₀_eq⟩ :=
    traceDualOne_subspace_stabilizer_decomp hge hlt hus₀ hl1 hl hconst heq_mul
  let U₀ : Fin k → Submodule F E := fun i ↦ Submodule.span F (Set.range (us₀ i))
  let h₀ : Fin k := ⟨k - 1, by omega⟩
  let K := subspaceStabIntermediateField F (U₀ h₀)
  let H_F := traceDualOne F K.toSubmodule
  have hH_K : ∀ (c : K) (x : E), x ∈ H_F → (c : E) * x ∈ H_F := by
    intro c x hx
    rw [mem_traceDualOne_iff] at hx ⊢
    intro a ha
    rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra] at ha
    rw [show a * ((c : E) * x) = ((⟨a, ha⟩ * c : K) : E) * x by simp [mul_assoc]]
    exact hx ((⟨a, ha⟩ * c : K) : E) (K.mul_mem ha c.2)
  let H : Submodule K E :=
    { carrier := H_F
      zero_mem' := H_F.zero_mem
      add_mem' := H_F.add_mem
      smul_mem' := fun c x hx ↦ hH_K c x hx }
  have hres_H : H.restrictScalars F = H_F := rfl
  have hH_F_dim : Module.finrank F H_F = ns h₀ := by
    have hcod := finrank_traceDualOne_add_finrank (trace_ne_zero_of_finite (F := F) (E := E))
      K.toSubmodule
    have hK_dim' : Module.finrank F K = e := hK_dim
    have hm_eq' : Module.finrank F E = r * e := hm_eq
    have hnk_eq' : ns h₀ = (r - 1) * e := hnk_eq
    change Module.finrank F H_F + Module.finrank F K = Module.finrank F E at hcod
    have hmul_sub : r * e = (r - 1) * e + e := by
      zify [show 1 ≤ r by omega]; ring
    omega
  have hH_K_dim : Module.finrank K H = r - 1 := by
    have hmul := Module.finrank_mul_finrank F K H
    rw [hK_dim, show Module.finrank F H = Module.finrank F H_F from rfl, hH_F_dim, hnk_eq] at hmul
    nlinarith
  let bu := (Module.finBasis F H_F).reindex (finCongr hH_F_dim)
  let u : Fin (ns h₀) → E := fun j ↦ (bu j).1
  have hu_sp : H.restrictScalars F = Submodule.span F (Set.range u) := by
    rw [hres_H]
    exact ((span_range_subtype_eq_top_iff H_F fun j ↦ (bu j).2).mp bu.span_eq).symm
  have hu_wt : rankWeight F u = ns h₀ := by
    rw [rankWeight_def, ← hu_sp, hres_H, hH_F_dim]
  let us : ∀ i : Fin k, Fin (ns i) → E := fun i ↦
    if hi : k - 1 - l ≤ i.1 then u ∘ finCongr (hconst i hi) else us₀ i
  have hus_wt : ∀ i : Fin k, rankWeight F (us i) = ns i := fun i ↦ by
    dsimp only [us]
    split_ifs with hi
    · rw [rankWeight_comp_equiv, hu_wt, hconst i hi]
    · exact hus₀ i
  have hus_sp : ∀ (i : Fin k) (hi : k - 1 - l ≤ i.1),
      Submodule.span F (Set.range (us i)) = H_F := fun i hi ↦ by
    dsimp only [us]
    rw [dite_eq_left hi, Set.range_comp, (finCongr (hconst i hi)).range_eq_univ, Set.image_univ,
      ← hu_sp, hres_H]
  choose c_fn hc0_fn hc_eq_fn using fun i : {i : Fin k // k - 1 - l ≤ i.1} ↦ hus₀_eq i.1 i.2
  let d : Fin k → E := fun i ↦ if hi : k - 1 - l ≤ i.1 then c_fn ⟨i, hi⟩ else 1
  have hd0 : ∀ i, d i ≠ 0 := fun i ↦ by
    dsimp only [d]
    split_ifs with hi
    · exact hc0_fn ⟨i, hi⟩
    · exact one_ne_zero
  have hu₀_ne : ∀ i, us₀ i ≠ 0 := fun i h0 ↦ by
    have := hus₀ i; simp [h0] at this; have := hge i; omega
  have hspan_rel : ∀ i, Submodule.span F (Set.range (us₀ i)) =
      leftMulSubspace (d i) (Submodule.span F (Set.range (us i))) := fun i ↦ by
    dsimp only [d]
    split_ifs with hi
    · rw [hus_sp i hi]
      exact hc_eq_fn ⟨i, hi⟩
    · have hus_i : us i = us₀ i := dite_eq_right hi
      rw [hus_i, leftMulSubspace_one]
  have heq_C_us : AreRankCodeEquiv F
      (C.map (LinearEquiv.funCongrLeft E E (finCongr hn).symm).toLinearMap)
      (piDirectSum fun i : Fin k ↦ Submodule.span E {us i}) :=
    areRankCodeEquiv_trans F heqC
      (areRankCodeEquiv_diag_leftMulSubspace F hu₀_ne hd0 hspan_rel)
  have hus_last : ∀ (i : Fin k) (hi : k - 1 - l ≤ i.1), us i = u ∘ finCongr (hconst i hi) :=
    fun i hi ↦ dite_eq_left hi
  have hk_p : k - (k - 1 - l) = l + 1 := by omega
  have hns_p : ∀ j : Fin (k - (k - 1 - l)),
      ns (puncturedBlockIdx k (k - 1 - l) j) = ns h₀ := fun j ↦
    hconst (puncturedBlockIdx k (k - 1 - l) j) (by simp)
  have hus_p : ∀ j : Fin (k - (k - 1 - l)),
      us (puncturedBlockIdx k (k - 1 - l) j) = u ∘ finCongr (hns_p j) := fun j ↦
    hus_last (puncturedBlockIdx k (k - 1 - l) j) (by simp)
  obtain ⟨hn_p, e_p, heq_p⟩ := piDirectSum_block_equiv_of_eq hk_p
    (fun j ↦ us (puncturedBlockIdx k (k - 1 - l) j)) (fun _ ↦ u) hns_p hus_p
  refine ⟨e, r, K, H, u, hn, us, he1, hr1, hm_eq, hnk_eq, hK_dim, hH_K_dim, hu_sp, hus_wt,
    heq_C_us, hus_last, ⟨hn_p, ?_⟩, fun hl_max ↦ ?_⟩
  · rw [puncturedBlockCode_def, ← heq_p]
    exact areRankCodeEquiv_perm_finCongr F e_p hn_p _
  · have hns_all : ∀ i : Fin k, ns i = ns h₀ := fun i ↦ hconst i (by omega)
    have hus_all : ∀ i : Fin k, us i = u ∘ finCongr (hns_all i) :=
      fun i ↦ hus_last i (by omega)
    obtain ⟨hn_all, e_all, heq_all⟩ :=
      piDirectSum_block_equiv_of_eq rfl us (fun _ ↦ u) hns_all hus_all
    refine ⟨hn.trans hn_all, ?_⟩
    rw [map_funCongrLeft_comp hn hn_all C]
    refine areRankCodeEquiv_trans F
      (areRankCodeEquiv_map_funCongrLeft F (finCongr hn_all).symm heq_C_us) ?_
    rw [← heq_all]
    exact areRankCodeEquiv_perm_finCongr F e_all hn_all _

/-- **Corollary 4.6 (`cor:charmaximumminimnotprime`, L1122–1144, repaired `2 ≤ k` and exponent
`k`)**: if a completely decomposable `[n, k]` code `C` (`2 ≤ k`) with all block lengths equal
`n_1 = ... = n_k` attains the general upper bound
`A_{n_k}(C) = (q^m - 1) * (q^{k(m-n_k)} - 1) / (q^{m-n_k} - 1)`, then `m = r * e`,
`n_k = (r - 1) * e` for `r > 1, e ≥ 1`, and `C` is `GL(n, F)`-equivalent to
`⨁_{i=1}^k ⟨v⟩_E` where `v` is an `F`-basis of `⟨1, ξ, ..., ξ^{r-2}⟩_K` for `K = frobeniusPow F E e`
and a primitive element `ξ` of `E / K`. -/
theorem char_max_minWeight_equal_blocks {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {n k : ℕ} (hk2 : 2 ≤ k) {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) (hequal : ∀ i j : Fin k, ns i = ns j)
    (heq : codeWeightCount F C (ns ⟨k - 1, by omega⟩) =
      (Nat.card F ^ Module.finrank F E - 1) *
        ((Nat.card F ^ (k * (Module.finrank F E - ns ⟨k - 1, by omega⟩)) - 1) /
          (Nat.card F ^ (Module.finrank F E - ns ⟨k - 1, by omega⟩) - 1))) :
    let m := Module.finrank F E
    let nk := ns ⟨k - 1, by omega⟩
    ∃ (e r : ℕ) (ξ : E) (v : Fin nk → E) (hn' : n = ∑ _ : Fin k, nk),
      1 ≤ e ∧ 1 < r ∧ m = r * e ∧ nk = (r - 1) * e ∧
      (IntermediateField.frobeniusPow F E e)⟮ξ⟯ = ⊤ ∧
      (geomProgSubspace (IntermediateField.frobeniusPow F E e) ξ (r - 1)).restrictScalars F =
        Submodule.span F (Set.range v) ∧
      rankWeight F v = nk ∧
      AreRankCodeEquiv F
        (C.map (LinearEquiv.funCongrLeft E E (finCongr hn').symm).toLinearMap)
        (piDirectSum fun _ : Fin k ↦ Submodule.span E {v}) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have heq' : codeWeightCount F C (ns ⟨k - 1, by omega⟩) =
      (Nat.card F ^ Module.finrank F E - 1) *
        ((Nat.card F ^ (((k - 1) + 1) * (Module.finrank F E - ns ⟨k - 1, by omega⟩)) - 1) /
          (Nat.card F ^ (Module.finrank F E - ns ⟨k - 1, by omega⟩) - 1)) := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  obtain ⟨e, r, K, H, u, _, _, he1, hr1, hm_eq, hnk_eq, hK_dim, hH_dim, hu_sp, _, _, _, _,
      hl_branch⟩ :=
    char_max_minWeight_not_prime hC (l := k - 1) (by omega) (by omega)
      (fun i _ ↦ hequal i ⟨k - 1, by omega⟩) (fun i hi ↦ by omega) heq'
  obtain ⟨hn', heq_u⟩ := hl_branch rfl
  have _ : FiniteDimensional F K := FiniteDimensional.left F K E
  have _ : FiniteDimensional K E := FiniteDimensional.right F K E
  have hK_eq : K = IntermediateField.frobeniusPow F E e := by
    rw [← hK_dim]
    exact (IntermediateField.frobeniusPow_finrank K).symm
  have hr_eq : Module.finrank K E = r := by
    have hmul := Module.finrank_mul_finrank F K E
    rw [hK_dim, hm_eq] at hmul
    nlinarith
  obtain ⟨ξ, hξ⟩ := Field.exists_primitive_element K E
  have htrKE : Algebra.trace K E ≠ 0 := trace_ne_zero_of_finite
  have hdual_dim : Module.finrank K (traceDualOne K H) = 1 := by
    have hcod := finrank_traceDualOne_add_finrank htrKE H
    rw [hH_dim, hr_eq] at hcod
    omega
  obtain ⟨a, haH, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := traceDualOne K H)
    (fun h0 ↦ by rw [h0, finrank_bot] at hdual_dim; omega)
  have hdual_H : traceDualOne K H = Submodule.span K {a} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haH))
      (by rw [finrank_span_singleton ha0, hdual_dim])).symm
  let δ : E := aeval ξ (derivative (minpoly K ξ))
  have hδ0 : δ ≠ 0 := aeval_derivative_minpoly_ne_zero ξ
  have hdual_geom : traceDualOne K (geomProgSubspace K ξ (r - 1)) =
      leftMulSubspace δ⁻¹ (Submodule.span K {1}) := by
    rw [traceDualOne_geomProgSubspace (F := K) (E := E) hξ (hr_eq ▸ Nat.sub_le r 1), hr_eq,
      Nat.sub_sub_self (by omega : 1 ≤ r), geomProgSubspace_one]
  have hdual_mul : traceDualOne K H =
      leftMulSubspace (a * δ) (traceDualOne K (geomProgSubspace K ξ (r - 1))) := by
    rw [hdual_H, hdual_geom]
    ext x
    rw [mem_leftMulSubspace_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨δ⁻¹ * ((s : K) • (1 : E)), mem_leftMulSubspace_iff.mpr
        ⟨(s : K) • (1 : E), Submodule.smul_mem _ s (Submodule.subset_span rfl), rfl⟩, ?_⟩
      rw [← mul_assoc, mul_assoc a δ δ⁻¹, mul_inv_cancel₀ hδ0, mul_one, Algebra.smul_def, mul_one,
        mul_comm]
      exact Algebra.smul_def s a
    · rintro ⟨y, hy, rfl⟩
      rcases mem_leftMulSubspace_iff.mp hy with ⟨z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨s, rfl⟩
      refine ⟨s, ?_⟩
      simp only [Algebra.smul_def, mul_one]
      rw [← mul_assoc, mul_assoc a δ δ⁻¹, mul_inv_cancel₀ hδ0, mul_one, mul_comm]
  have hH_eq : H = leftMulSubspace (a * δ)⁻¹ (geomProgSubspace K ξ (r - 1)) := by
    rw [← traceDualOne_traceDualOne htrKE H, hdual_mul,
      traceDualOne_leftMulSubspace (mul_ne_zero ha0 hδ0),
      traceDualOne_traceDualOne htrKE (geomProgSubspace K ξ (r - 1))]
  let V : Submodule F E := (geomProgSubspace K ξ (r - 1)).restrictScalars F
  have hV_dim : Module.finrank F V = ns ⟨k - 1, by omega⟩ := by
    have hmul := Module.finrank_mul_finrank F K (geomProgSubspace K ξ (r - 1))
    have hg := finrank_geomProgSubspace_of_adjoin_eq_top hξ (hr_eq ▸ Nat.sub_le r 1)
    rw [hr_eq] at hg
    change Module.finrank F K * Module.finrank K (geomProgSubspace K ξ (r - 1)) =
      Module.finrank F V at hmul
    rw [hK_dim, hg, mul_comm] at hmul
    rw [← hmul, hnk_eq]
  let bv := (Module.finBasis F V).reindex (finCongr hV_dim)
  let v : Fin (ns ⟨k - 1, by omega⟩) → E := fun j ↦ (bv j).1
  have hv_sp : V = Submodule.span F (Set.range v) :=
    ((span_range_subtype_eq_top_iff V fun j ↦ (bv j).2).mp bv.span_eq).symm
  have hv_wt : rankWeight F v = ns ⟨k - 1, by omega⟩ := by
    rw [rankWeight_def, ← hv_sp, hV_dim]
  have hspan_uv : Submodule.span F (Set.range u) =
      leftMulSubspace (a * δ)⁻¹ (Submodule.span F (Set.range v)) := by
    rw [← hu_sp, hH_eq, restrictScalars_leftMulSubspace, ← hv_sp]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hwt : rankWeight F u = 0 := by rw [h0, rankWeight_zero]
    rw [rankWeight_def, ← hu_sp] at hwt
    have hmul := Module.finrank_mul_finrank F K H
    rw [hK_dim, hH_dim] at hmul
    have hwt' : Module.finrank F (H.restrictScalars F) = Module.finrank F H := rfl
    rw [hwt', ← hmul] at hwt
    have hr1' : 1 ≤ r - 1 := by omega
    nlinarith
  have heq_uv := areRankCodeEquiv_diag_leftMulSubspace F (k := k)
    (ns := fun _ ↦ ns ⟨k - 1, by omega⟩) (us₁ := fun _ ↦ u) (us₂ := fun _ ↦ v)
    (fun _ ↦ hu_ne) (fun _ ↦ inv_ne_zero (mul_ne_zero ha0 hδ0))
    (fun _ ↦ hspan_uv)
  refine ⟨e, r, ξ, v, hn', he1, hr1, hm_eq, hnk_eq, hK_eq ▸ hξ, hK_eq ▸ hv_sp, hv_wt,
    areRankCodeEquiv_trans F heq_u heq_uv⟩

end ClassificationNotPrime

end Papers.arxiv_2406_19026
