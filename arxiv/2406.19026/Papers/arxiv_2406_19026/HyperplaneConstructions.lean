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
public import Papers.arxiv_2406_19026.DirectSumDecomp
public import Papers.arxiv_2406_19026.ExtremalConstructions
public import Papers.arxiv_2406_19026.RankCodesGeometry
public import Papers.arxiv_2406_19026.SubspaceProduct
public import Papers.arxiv_2406_19026.WeightDistribution

import all Papers.arxiv_2406_19026.Defs
import Mathlib.FieldTheory.Finite.Basic

/-!
# Hyperplane Constructions, Stabilizer Criterion, and Block Equivalences

Formalization of `prop:constrlowernotprime` (`mainnew2.tex` L1022–1047), `lem:powergeneralized`
(`L1053–1055`), and block-equivalence transport lemmas for Paolo Santonastaso, *"Completely
decomposable rank-metric codes"* (`arXiv:2406.19026`).

## Source correspondence

* `mainnew2.tex`:
  * Subsection 4.2, `prop:constrlowernotprime` (L1022–1047):
    `upperBoundTightness_subfieldHyperplane`.
  * Subsection 4.2, `lem:powergeneralized` (L1053–1055):
    `intermediateField_adjoin_le_subspaceStab`,
    `exists_submodule_restrictScalars_of_leftMulSubspace_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Polynomial Submodule TauCeti
open scoped IntermediateField

/-! ### 1. Upper-Bound Tightness (`prop:constrlowernotprime`, `L1022–1047`) -/

section UpperBoundTightness

private lemma traceDualOne_geomProgSubspace_hyperplane {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] {K : IntermediateField F E} {ξ : E} (hξ : K⟮ξ⟯ = ⊤)
    {r e : ℕ} (hr : 1 < r) (hK_dim : Module.finrank F K = e)
    (hr_eq : Module.finrank K E = r) :
    let ζ : E := (aeval ξ (derivative (minpoly K ξ)))⁻¹
    ζ ≠ 0 ∧
      Module.finrank F ((geomProgSubspace K ξ (r - 1)).restrictScalars F) = (r - 1) * e ∧
      traceDualOne F ((geomProgSubspace K ξ (r - 1)).restrictScalars F) =
        leftMulSubspace ζ K.toSubmodule ∧
      subspaceMul K.toSubmodule ((geomProgSubspace K ξ (r - 1)).restrictScalars F) =
        (geomProgSubspace K ξ (r - 1)).restrictScalars F := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F K := FiniteDimensional.left F K E
  have _ : FiniteDimensional K E := FiniteDimensional.right F K E
  let ζ : E := (aeval ξ (derivative (minpoly K ξ)))⁻¹
  have hζ0 : ζ ≠ 0 := inv_ne_zero (aeval_derivative_minpoly_ne_zero ξ)
  have hH_dim :
      Module.finrank F ((geomProgSubspace K ξ (r - 1)).restrictScalars F) = (r - 1) * e := by
    have hmul := Module.finrank_mul_finrank F K (geomProgSubspace K ξ (r - 1))
    have hg : Module.finrank K (geomProgSubspace K ξ (r - 1)) = r - 1 :=
      finrank_geomProgSubspace_of_adjoin_eq_top hξ (hr_eq ▸ Nat.sub_le r 1)
    rw [hK_dim, hg, mul_comm] at hmul
    exact hmul.symm
  have hH_dual : traceDualOne F ((geomProgSubspace K ξ (r - 1)).restrictScalars F) =
      leftMulSubspace ζ K.toSubmodule := by
    have htrFE : Algebra.trace F E ≠ 0 := trace_ne_zero_of_finite
    have htrKE : Algebra.trace K E ≠ 0 := trace_ne_zero_of_finite
    rw [traceDualOne_restrictScalars htrFE K htrKE (geomProgSubspace K ξ (r - 1)),
      traceDualOne_geomProgSubspace (F := K) (E := E) hξ (hr_eq ▸ Nat.sub_le r 1), hr_eq,
      Nat.sub_sub_self (by omega : 1 ≤ r), geomProgSubspace_one,
      restrictScalars_leftMulSubspace]
    congr 1
    ext x
    rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton,
      Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra]
    exact ⟨fun ⟨a, ha⟩ ↦ by simp [← ha, Algebra.smul_def],
      fun hx ↦ ⟨⟨x, hx⟩, by simp [Algebra.smul_def]⟩⟩
  have hK_H : subspaceMul K.toSubmodule ((geomProgSubspace K ξ (r - 1)).restrictScalars F) =
      (geomProgSubspace K ξ (r - 1)).restrictScalars F := by
    refine le_antisymm ?_ fun x hx ↦ ?_
    · rw [Submodule.subspaceMul_le]
      intro a ha b hb
      rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra] at ha
      exact (geomProgSubspace K ξ (r - 1)).smul_mem ⟨a, ha⟩ hb
    · simpa only [one_mul] using
        mul_mem_subspaceMul (show (1 : E) ∈ K.toSubmodule from K.one_mem) hx
  exact ⟨hζ0, hH_dim, hH_dual, hK_H⟩

private lemma upperBoundTightness_two_weights {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] {r e k : ℕ} (hm : Module.finrank F E = r * e)
    (K : IntermediateField F E) (hK_dim : Module.finrank F K = e) {ζ : E} (hζ0 : ζ ≠ 0)
    {n : ℕ} {us : Fin k → Fin n → E}
    (hU_dual : ∀ i : Fin k,
      traceDualOne F (Submodule.span F (Set.range (us i))) = leftMulSubspace ζ K.toSubmodule)
    {c : Fin (∑ _ : Fin k, n) → E}
    (hc : c ∈ piDirectSum fun i : Fin k ↦ Submodule.span E {us i}) (hc0 : c ≠ 0) :
    rankWeight F c = (r - 1) * e ∨ rankWeight F c = r * e := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [← generatedBy_blockDiagMatrix, Matrix.mem_generatedBy_iff] at hc
  obtain ⟨x, rfl⟩ := hc
  have hx0 : x ≠ 0 := fun h0 ↦ hc0 (by rw [h0, zero_vecMul])
  have hdual_wt := finrank_traceDual_inf_span_add_rankWeight F trace_ne_zero_of_finite
    (blockDiagMatrix us) hx0
  have hUdual : traceDual F (systemOfMatrix F (blockDiagMatrix us)) =
      piProdSubmodule fun _ : Fin k ↦ leftMulSubspace ζ K.toSubmodule := by
    rw [systemOfMatrix_blockDiagMatrix, ← piProdSubmodule_def, traceDual_piProdSubmodule]
    exact congrArg piProdSubmodule (funext hU_dual)
  let I := traceDual F (systemOfMatrix F (blockDiagMatrix us)) ⊓
    (Submodule.span E {x}).restrictScalars F
  by_cases hbot : I = ⊥
  · have hdual_wt' : Module.finrank F I + rankWeight F (x ᵥ* blockDiagMatrix us) =
        Module.finrank F E := hdual_wt
    rw [hbot, finrank_bot, zero_add, hm] at hdual_wt'
    exact Or.inr hdual_wt'
  · obtain ⟨v₀, hv₀I, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv₀_U : ∀ i : Fin k, v₀ i ∈ leftMulSubspace ζ K.toSubmodule := by
      have hv₀_mem : v₀ ∈ traceDual F (systemOfMatrix F (blockDiagMatrix us)) := hv₀I.1
      rw [hUdual] at hv₀_mem
      exact mem_piProdSubmodule_iff.mp hv₀_mem
    obtain ⟨α₀, hα₀0, hv₀_eq⟩ : ∃ α₀ : E, α₀ ≠ 0 ∧ α₀ • x = v₀ := by
      obtain ⟨α₀, hα₀⟩ := Submodule.mem_span_singleton.mp hv₀I.2
      exact ⟨α₀, fun h0 ↦ hv₀_ne (by rw [← hα₀, h0, zero_smul]), hα₀⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, v₀ i₀ ≠ 0 := by
      by_contra! hall
      exact hv₀_ne (funext hall)
    obtain ⟨a₀, ha₀K, ha₀_eq⟩ := mem_leftMulSubspace_iff.mp (hv₀_U i₀)
    have ha₀0 : a₀ ≠ 0 := fun h0 ↦ hi₀ (by rw [← ha₀_eq, h0, mul_zero])
    let φ : K →ₗ[F] I :=
      { toFun := fun s ↦ ⟨(s : E) • v₀, ⟨by
          rw [hUdual]
          refine mem_piProdSubmodule_iff.mpr fun i ↦ ?_
          obtain ⟨a, haK, ha_eq⟩ := mem_leftMulSubspace_iff.mp (hv₀_U i)
          rw [mem_leftMulSubspace_iff]
          refine ⟨(s : E) * a, K.mul_mem s.2 haK, ?_⟩
          change _ = (s : E) * v₀ i
          rw [← ha_eq]
          ring, by
          change (s : E) • v₀ ∈ Submodule.span E {x}
          rw [← hv₀_eq, smul_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩⟩
        map_add' := fun s₁ s₂ ↦ Subtype.ext (by simp [add_smul])
        map_smul' := fun c s ↦ Subtype.ext (funext fun _ ↦ by
          simp [Algebra.smul_def]
          ring) }
    have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun s hs ↦ by
      have h0 : (s : E) • v₀ = 0 := congrArg Subtype.val hs
      exact Subtype.ext ((smul_eq_zero.mp h0).resolve_right hv₀_ne)
    have hφ_surj : Function.Surjective φ := fun ⟨v, hv⟩ ↦ by
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hv.2
      have hU_v : ∀ i : Fin k, v i ∈ leftMulSubspace ζ K.toSubmodule := by
        have hv1 : v ∈ traceDual F (systemOfMatrix F (blockDiagMatrix us)) := hv.1
        rw [hUdual] at hv1
        exact mem_piProdSubmodule_iff.mp hv1
      obtain ⟨ai, haiK, hai_eq⟩ := mem_leftMulSubspace_iff.mp (hU_v i₀)
      have hratio_eq : α * α₀⁻¹ = ai * a₀⁻¹ := by
        have hvi₀ : v i₀ = (α * α₀⁻¹) * v₀ i₀ := by
          rw [← hα, ← hv₀_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
            inv_mul_cancel_left₀ hα₀0]
        rw [← hai_eq, ← ha₀_eq] at hvi₀
        have hmul_cancel : α * α₀⁻¹ * (ζ * a₀) = (ai * a₀⁻¹) * (ζ * a₀) := by
          rw [← hvi₀]
          field_simp [hζ0, ha₀0]
        exact mul_right_cancel₀ hi₀ (ha₀_eq.symm ▸ hmul_cancel)
      refine ⟨⟨ai * a₀⁻¹, K.mul_mem haiK (K.inv_mem ha₀K)⟩, Subtype.ext ?_⟩
      change (ai * a₀⁻¹) • v₀ = v
      rw [← hratio_eq, ← hv₀_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hα₀0, mul_one, hα]
    have hI_dim : Module.finrank F I = e := by
      rw [← (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).finrank_eq, hK_dim]
    have hdual_wt' : Module.finrank F I + rankWeight F (x ᵥ* blockDiagMatrix us) =
        Module.finrank F E := hdual_wt
    rw [hI_dim, hm] at hdual_wt'
    left
    rw [Nat.sub_mul, one_mul]
    omega

/-- **Proposition 4.3 (`prop:constrlowernotprime`, L1022–1047)**: for `m = r * e` (`1 < r`,
`1 ≤ e`, `1 ≤ k`), `K = frobeniusPow F E e`, and `K⟮ξ⟯ = ⊤`, if each `u_i` spans the
`K`-hyperplane `⟨1, ξ, ..., ξ^{r-2}⟩_K`, then `C = ⨁_i ⟨u_i⟩_E` is a completely decomposable
`[k(r-1)e, k, (r-1)e]_{E/F}` code of type `((r-1)e, ..., (r-1)e)` with
`A_{(r-1)e}(C) = (q^m - 1) * (q^{k*e} - 1) / (q^e - 1)` and every other nonzero codeword having
weight `m`. -/
theorem upperBoundTightness_subfieldHyperplane {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] {r e k : ℕ} (hr : 1 < r) (he : 1 ≤ e) (hk : 1 ≤ k)
    (hm : Module.finrank F E = r * e)
    {K : IntermediateField F E} (hK : K = IntermediateField.frobeniusPow F E e)
    {ξ : E} (hξ : K⟮ξ⟯ = ⊤) {us : Fin k → Fin ((r - 1) * e) → E}
    (hus_span : ∀ i : Fin k, Submodule.span F (Set.range (us i)) =
      (geomProgSubspace K ξ (r - 1)).restrictScalars F) :
    let q := Nat.card F
    let C := piDirectSum fun i : Fin k ↦ Submodule.span E {us i}
    IsCompletelyDecomposableType F C (fun _ : Fin k ↦ (r - 1) * e) ∧
      Module.finrank E C = k ∧ rankMinDist F C = (r - 1) * e ∧
      codeWeightCount F C ((r - 1) * e) =
        (q ^ (r * e) - 1) * ((q ^ (k * e) - 1) / (q ^ e - 1)) ∧
      (q ^ e - 1) ∣ (q ^ (k * e) - 1) ∧
      (∀ c ∈ C, c ≠ 0 → rankWeight F c = (r - 1) * e ∨ rankWeight F c = r * e) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F K := FiniteDimensional.left F K E
  have _ : FiniteDimensional K E := FiniteDimensional.right F K E
  have hK_dim : Module.finrank F K = e := by
    rw [hK]
    exact IntermediateField.finrank_frobeniusPow_of_dvd ⟨r, hm.trans (mul_comm r e)⟩
  have hr_eq : Module.finrank K E = r := by
    have hmul := Module.finrank_mul_finrank F K E
    rw [hK_dim, hm] at hmul
    nlinarith
  obtain ⟨hζ0, hH_dim, hH_dual, hK_H⟩ :=
    traceDualOne_geomProgSubspace_hyperplane hξ hr hK_dim hr_eq
  let ζ : E := (aeval ξ (derivative (minpoly K ξ)))⁻¹
  have hus_wt : ∀ i : Fin k, rankWeight F (us i) = (r - 1) * e := fun i ↦ by
    rw [rankWeight_def, hus_span i, hH_dim]
  let C := piDirectSum fun i : Fin k ↦ Submodule.span E {us i}
  have hmap : C.map (LinearEquiv.funCongrLeft E E (finCongr rfl).symm).toLinearMap = C := by
    ext
    simp
  have hC : IsCompletelyDecomposableType F C (fun _ : Fin k ↦ (r - 1) * e) := by
    refine ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by dsimp only; exact Nat.mul_pos (by omega) he,
      fun _ ↦ ?_, rfl, us, hus_wt, ?_⟩
    · dsimp only
      rw [hm, Nat.sub_mul, one_mul]
      have : e ≤ r * e := Nat.le_mul_of_pos_left e (by omega)
      omega
    · rw [hmap]
      exact areRankCodeEquiv_refl F C
  obtain ⟨hdim, hd⟩ := rankMinDist_eq_last_of_isCompletelyDecomposableType F hk hC
  have hmul_dim : ∀ i h : Fin k,
      Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
        (Submodule.span F (Set.range (us h)))) = (r - 1) * e := fun i h ↦ by
    rw [hus_span i, hus_span h, hH_dual, subspaceMul_leftMulSubspace_left,
      finrank_leftMulSubspace hζ0, hK_H, hH_dim]
  let q := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  have hqe : 2 ≤ q ^ e := hq.trans (Nat.le_self_pow (by omega) q)
  have hgeom : ∀ n : ℕ, (q ^ e - 1) * ∑ j ∈ Finset.range n, (q ^ e) ^ j = (q ^ e) ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ (q ^ e) ^ n := Nat.one_le_pow n _ (by omega)
      have h2 : 1 ≤ (q ^ e) ^ (n + 1) := Nat.one_le_pow (n + 1) _ (by omega)
      zify [show 1 ≤ q ^ e by omega, h1, h2]
      rw [pow_succ']
      ring
  have hdvd : (q ^ e - 1) ∣ (q ^ (k * e) - 1) := by
    refine ⟨∑ j ∈ Finset.range k, (q ^ e) ^ j, ?_⟩
    rw [hgeom k, ← pow_mul, mul_comm k e]
  have hcount_eq : codeWeightCount F C ((r - 1) * e) =
      (q ^ (r * e) - 1) * ((q ^ (k * e) - 1) / (q ^ e - 1)) := by
    have hcount := codeWeightCount_min_of_blockDiagMatrix F hk hC.1 hC.2.1 hus_wt (l := k - 1)
      (by omega) (fun _ _ ↦ rfl) (fun _ hi ↦ by omega)
    rw [generatedBy_blockDiagMatrix] at hcount
    rw [hcount]
    have hE : Nat.card E = q ^ (r * e) := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hm]
    have hdiv : (q ^ (k * e) - 1) / (q ^ e - 1) = ∑ j ∈ Finset.range k, (q ^ e) ^ j := by
      rw [mul_comm k e, pow_mul, ← hgeom k, Nat.mul_div_cancel_left _ (by omega)]
    rw [hE, hdiv]
    split_ifs with hk1
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp
    · have hterm : ∀ i ∈ (Finset.Ico (k - 1 - (k - 1)) (k - 1)).attach,
          (∏ h ∈ (Finset.Ioo i.1 k).attach,
            q ^ (Module.finrank F E - Module.finrank F (subspaceMul
              (traceDualOne F (Submodule.span F (Set.range (us ⟨i.1,
                by have := (Finset.mem_Ico.mp i.2).2; omega⟩))))
              (Submodule.span F (Set.range (us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))))) =
            (q ^ e) ^ (k - 1 - i.1) := by
        intro i _
        calc _ = ∏ _ ∈ (Finset.Ioo i.1 k).attach, q ^ e := Finset.prod_congr rfl fun h _ ↦ by
              rw [hmul_dim, hm, Nat.sub_mul, one_mul,
                Nat.sub_sub_self (Nat.le_mul_of_pos_left e (by omega))]
          _ = (q ^ e) ^ (k - 1 - i.1) := by
              rw [Finset.prod_const, Finset.card_attach, Nat.card_Ioo, Nat.sub_right_comm]
      rw [Finset.sum_congr rfl hterm]
      have hsum : (∑ i ∈ (Finset.Ico (k - 1 - (k - 1)) (k - 1)).attach,
            (q ^ e) ^ (k - 1 - i.1)) + 1 = ∑ j ∈ Finset.range k, (q ^ e) ^ j := by
        have hbij : ∑ i ∈ (Finset.Ico (k - 1 - (k - 1)) (k - 1)).attach, (q ^ e) ^ (k - 1 - i.1) =
            ∑ j ∈ Finset.Ico 1 k, (q ^ e) ^ j := by
          refine Finset.sum_bij (fun i _ ↦ k - 1 - i.1)
            (fun i _ ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp i.2).2; omega,
              by have := (Finset.mem_Ico.mp i.2).1; omega⟩)
            (fun i₁ _ i₂ _ h ↦ Subtype.ext (by
              have h1 := (Finset.mem_Ico.mp i₁.2).2
              have h2 := (Finset.mem_Ico.mp i₂.2).2; omega))
            (fun j hj ↦ ⟨⟨k - 1 - j, Finset.mem_Ico.mpr ⟨by
                have := (Finset.mem_Ico.mp hj).2; omega,
              by have := (Finset.mem_Ico.mp hj).1; omega⟩⟩, Finset.mem_univ _, by
              have := (Finset.mem_Ico.mp hj).2; dsimp only; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hbij, show Finset.range k = insert 0 (Finset.Ico 1 k) by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp), pow_zero, add_comm]
      rw [hsum]
  have htwo : ∀ c ∈ C, c ≠ 0 → rankWeight F c = (r - 1) * e ∨ rankWeight F c = r * e :=
    fun _ hc hc0 ↦ upperBoundTightness_two_weights hm K hK_dim hζ0
      (fun i ↦ by rw [hus_span i, hH_dual]) hc hc0
  exact ⟨hC, hdim, hd, hcount_eq, hdvd, htwo⟩

end UpperBoundTightness

/-! ### 2. Stabilizer Subfield Criterion (`lem:powergeneralized`, `L1053–1055`) -/

section PowerGeneralized

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Lemma 4.4 (`lem:powergeneralized`, L1053–1055)**: if `leftMulSubspace (a i) S = S` for
every `i : ι`, then the intermediate field `F(a_i | i)` stabilizes `S` (so `S` is an
`F(a_i)`-subspace). -/
theorem intermediateField_adjoin_le_subspaceStab [FiniteDimensional F E] {ι : Type*}
    {S : Submodule F E} {a : ι → E} (hS : ∀ i : ι, leftMulSubspace (a i) S = S) :
    IntermediateField.adjoin F (Set.range a) ≤ subspaceStabIntermediateField F S := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  change a i ∈ subspaceStabIntermediateField F S
  rw [mem_subspaceStabIntermediateField_iff]
  intro s hs
  rw [← hS i, mem_leftMulSubspace_iff]
  exact ⟨s, hs, rfl⟩

/-- **Lemma 4.4 (`lem:powergeneralized`) — `Submodule` restriction form**: under the hypotheses of
`intermediateField_adjoin_le_subspaceStab`, `S` descends to a `K`-submodule of `E` for
`K = F(a_i | i)`, and `[K : F] ∣ dim_F S`. -/
theorem exists_submodule_restrictScalars_of_leftMulSubspace_eq [FiniteDimensional F E]
    {ι : Type*} {S : Submodule F E} {a : ι → E}
    (hS : ∀ i : ι, leftMulSubspace (a i) S = S) :
    let K := IntermediateField.adjoin F (Set.range a)
    (∃ S' : Submodule K E, S'.restrictScalars F = S) ∧
      Module.finrank F K ∣ Module.finrank F S := by
  let K := IntermediateField.adjoin F (Set.range a)
  have hle := intermediateField_adjoin_le_subspaceStab hS
  let S' : Submodule K E :=
    { carrier := S
      zero_mem' := S.zero_mem
      add_mem' := S.add_mem
      smul_mem' := fun c _ hx ↦ (mem_subspaceStabIntermediateField_iff F).mp (hle c.2) _ hx }
  have hres : S'.restrictScalars F = S := rfl
  refine ⟨⟨S', hres⟩, ?_⟩
  rw [← hres]
  exact ⟨Module.finrank K S', (Module.finrank_mul_finrank F K S').symm⟩

end PowerGeneralized

/-! ### 3. Block-Equivalence Transport Helpers -/

section BlockEquivHelpers

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- Transport of `AreRankCodeEquiv` along `LinearEquiv.funCongrLeft E E e`. -/
theorem areRankCodeEquiv_map_funCongrLeft {N M : ℕ} (e : Fin M ≃ Fin N)
    {C₁ C₂ : TauCeti.LinearCode E (Fin N)} (h : AreRankCodeEquiv F C₁ C₂) :
    AreRankCodeEquiv F
      (C₁.map (LinearEquiv.funCongrLeft E E e).toLinearMap)
      (C₂.map (LinearEquiv.funCongrLeft E E e).toLinearMap) := by
  obtain ⟨A, rfl⟩ := h
  let B : Matrix (Fin M) (Fin M) F := A.1.submatrix e e
  let Binv : Matrix (Fin M) (Fin M) F := A⁻¹.1.submatrix e e
  have hB1 : B * Binv = 1 := by
    ext i j
    simp only [B, Binv, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e fun r ↦ A.1 (e i) r * A⁻¹.1 r (e j)]
    have hmul := congrFun (congrFun A.mul_inv (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hmul
  have hB2 : Binv * B = 1 := by
    ext i j
    simp only [B, Binv, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e fun r ↦ A⁻¹.1 (e i) r * A.1 r (e j)]
    have hmul := congrFun (congrFun A.inv_mul (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hmul
  refine ⟨⟨B, Binv, hB1, hB2⟩, ?_⟩
  ext y
  rw [Submodule.mem_map, mem_codeMulMatrix_iff]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨c ∘ e, Submodule.mem_map.mpr ⟨c, hc, rfl⟩, funext fun j ↦ ?_⟩
    change ∑ r : Fin M, c (e r) * algebraMap F E (B r j) =
      (c ᵥ* A.1.map (algebraMap F E)) (e j)
    simp only [vecMul, dotProduct, Matrix.map_apply, B, Matrix.submatrix_apply]
    exact Equiv.sum_comp e fun r ↦ c r * (algebraMap F E) (A.1 r (e j))
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨c ᵥ* A.1.map (algebraMap F E), (mem_codeMulMatrix_iff F).mpr ⟨c, hc, rfl⟩,
      funext fun j ↦ ?_⟩
    change (c ᵥ* A.1.map (algebraMap F E)) (e j) =
      ∑ r : Fin M, c (e r) * algebraMap F E (B r j)
    simp only [vecMul, dotProduct, Matrix.map_apply, B, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e fun r ↦ c r * (algebraMap F E) (A.1 r (e j))).symm

/-- Permuting coordinates between `(finCongr hn).symm` and `e.symm` yields equivalent codes. -/
theorem areRankCodeEquiv_perm_finCongr {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂) (hn : N₁ = N₂)
    (C : TauCeti.LinearCode E (Fin N₁)) :
    AreRankCodeEquiv F (C.map (LinearEquiv.funCongrLeft E E (finCongr hn).symm).toLinearMap)
      (C.map (LinearEquiv.funCongrLeft E E e.symm).toLinearMap) := by
  let τ : Fin N₂ ≃ Fin N₂ := e.symm.trans (finCongr hn)
  let A : Matrix (Fin N₂) (Fin N₂) F := Matrix.of fun i j ↦ if τ j = i then 1 else 0
  let B : Matrix (Fin N₂) (Fin N₂) F := Matrix.of fun i j ↦ if τ i = j then 1 else 0
  have hAB : A * B = 1 := by
    ext i j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (τ.symm i)
      (fun r _ hri ↦ by
        by_cases h : τ r = i
        · exact absurd (h ▸ Equiv.symm_apply_apply τ r).symm hri
        · simp [h])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
  have hBA : B * A = 1 := by
    ext i j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (τ i)
      (fun r _ hri ↦ by
        by_cases h : τ i = r
        · exact absurd h.symm hri
        · simp [h])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [τ.injective.eq_iff, eq_comm]
  refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
  have hmul : ∀ c : Fin N₁ → E,
      (c ∘ (finCongr hn).symm) ᵥ* A.map (algebraMap F E) = c ∘ e.symm := fun c ↦ funext fun j ↦ by
    simp only [vecMul, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Function.comp_apply]
    rw [Finset.sum_eq_single (τ j)
      (fun r _ hr ↦ by
        by_cases h : τ j = r
        · exact absurd h.symm hr
        · simp [h])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [τ]
  ext y
  rw [Submodule.mem_map, mem_codeMulMatrix_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c ∘ (finCongr hn).symm, Submodule.mem_map.mpr ⟨c, hc, rfl⟩, hmul c⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, (hmul c).symm⟩

/-- Coordinate bijection between `piDirectSum` codes when block lengths and vectors match under
`finCongr`. -/
theorem piDirectSum_block_equiv_of_eq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {ns₁ : Fin k₁ → ℕ}
    {ns₂ : Fin k₂ → ℕ} (us₁ : ∀ i : Fin k₁, Fin (ns₁ i) → E)
    (us₂ : ∀ i : Fin k₂, Fin (ns₂ i) → E)
    (hns : ∀ i : Fin k₁, ns₁ i = ns₂ (finCongr hk i))
    (hus : ∀ i : Fin k₁, us₁ i = us₂ (finCongr hk i) ∘ finCongr (hns i)) :
    ∃ (_ : (∑ i : Fin k₁, ns₁ i) = (∑ i : Fin k₂, ns₂ i))
      (e : Fin (∑ i : Fin k₁, ns₁ i) ≃ Fin (∑ i : Fin k₂, ns₂ i)),
      (piDirectSum fun i : Fin k₁ ↦ Submodule.span E {us₁ i}).map
        (LinearEquiv.funCongrLeft E E e.symm).toLinearMap =
      piDirectSum fun i : Fin k₂ ↦ Submodule.span E {us₂ i} := by
  have hn : (∑ i : Fin k₁, ns₁ i) = (∑ i : Fin k₂, ns₂ i) := by
    rw [← Equiv.sum_comp (finCongr hk)]
    exact Finset.sum_congr rfl fun i _ ↦ hns i
  let eSigma : (Σ i : Fin k₁, Fin (ns₁ i)) ≃ (Σ i : Fin k₂, Fin (ns₂ i)) :=
    { toFun := fun p ↦ ⟨finCongr hk p.1, Fin.cast (hns p.1) p.2⟩
      invFun := fun q ↦
        ⟨(finCongr hk).symm q.1,
          Fin.cast ((congrArg ns₂ (Equiv.apply_symm_apply (finCongr hk) q.1)).trans
            (hns ((finCongr hk).symm q.1)).symm) q.2⟩
      left_inv := fun ⟨i, j⟩ ↦ Sigma.ext (by simp) (by rw [Fin.heq_ext_iff (by simp)]; rfl)
      right_inv := fun ⟨i, j⟩ ↦ Sigma.ext (by simp) (by rw [Fin.heq_ext_iff (by simp)]; rfl) }
  let e : Fin (∑ i : Fin k₁, ns₁ i) ≃ Fin (∑ i : Fin k₂, ns₂ i) :=
    finSigmaFinEquiv.symm.trans (eSigma.trans finSigmaFinEquiv)
  refine ⟨hn, e, ?_⟩
  ext y
  rw [Submodule.mem_map, mem_piDirectSum_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    rw [mem_piDirectSum_iff] at hc
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hc ((finCongr hk).symm i))
    refine Submodule.mem_span_singleton.mpr ⟨α, funext fun j ↦ ?_⟩
    have hval := congrFun hα
      (Fin.cast ((congrArg ns₂ (Equiv.apply_symm_apply (finCongr hk) i)).trans
        (hns ((finCongr hk).symm i)).symm) j)
    dsimp only [Pi.smul_apply, smul_eq_mul] at hval ⊢
    rw [hus ((finCongr hk).symm i)] at hval
    have heq : e.symm (finSigmaFinEquiv ⟨i, j⟩) =
        finSigmaFinEquiv ⟨(finCongr hk).symm i,
          Fin.cast ((congrArg ns₂ (Equiv.apply_symm_apply (finCongr hk) i)).trans
            (hns ((finCongr hk).symm i)).symm) j⟩ := by
      dsimp only [e]
      rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      rfl
    change α * us₂ i j = c (e.symm (finSigmaFinEquiv ⟨i, j⟩))
    rw [heq, ← hval]
    congr 1
  · intro hy
    refine ⟨y ∘ e, mem_piDirectSum_iff.mpr fun i ↦ ?_, funext fun idx ↦ by simp⟩
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hy (finCongr hk i))
    refine Submodule.mem_span_singleton.mpr ⟨α, funext fun j ↦ ?_⟩
    have hval := congrFun hα (finCongr (hns i) j)
    dsimp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hval ⊢
    rw [hus i]
    have heq : e (finSigmaFinEquiv ⟨i, j⟩) =
        finSigmaFinEquiv ⟨finCongr hk i, finCongr (hns i) j⟩ := by
      dsimp only [e]
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    rw [heq, ← hval]
    rfl

/-- If each block span of `us₁` is a nonzero `E`-scalar multiple `d i * span_F (us₂ i)`, then the
associated block-diagonal codes `piDirectSum` are `GL(n, F)`-equivalent. -/
theorem areRankCodeEquiv_diag_leftMulSubspace {k : ℕ} {ns : Fin k → ℕ}
    {us₁ us₂ : ∀ i : Fin k, Fin (ns i) → E} (hu₁ : ∀ i, us₁ i ≠ 0)
    {d : Fin k → E} (hd0 : ∀ i, d i ≠ 0)
    (hspan : ∀ i, Submodule.span F (Set.range (us₁ i)) =
      leftMulSubspace (d i) (Submodule.span F (Set.range (us₂ i)))) :
    AreRankCodeEquiv F
      (piDirectSum fun i : Fin k ↦ Submodule.span E {us₁ i})
      (piDirectSum fun i : Fin k ↦ Submodule.span E {us₂ i}) := by
  let B : Matrix.GeneralLinearGroup (Fin k) E :=
    ⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹),
      by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hd0 i)),
      by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hd0 i))⟩
  have hsys : systemOfMatrix F (blockDiagMatrix us₁) =
      systemMulMatrix E (systemOfMatrix F (blockDiagMatrix us₂)) B.1 := by
    rw [systemOfMatrix_blockDiagMatrix, systemOfMatrix_blockDiagMatrix, systemMulMatrix_def]
    ext y
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, Matrix.vecMulLinear_apply,
      Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hy
      refine ⟨fun i ↦ (d i)⁻¹ * y i, fun i ↦ ?_, funext fun i ↦ ?_⟩
      · have hyi := hy i
        rw [hspan i, mem_leftMulSubspace_iff] at hyi
        obtain ⟨u, hu, hu_eq⟩ := hyi
        change (d i)⁻¹ * y i ∈ Submodule.span F (Set.range (us₂ i))
        rw [← hu_eq, ← mul_assoc, inv_mul_cancel₀ (hd0 i), one_mul]
        exact hu
      · simp only [B, Matrix.vecMul_diagonal]
        field_simp [hd0 i]
    · rintro ⟨x, hx, rfl⟩ i
      rw [hspan i, mem_leftMulSubspace_iff]
      exact ⟨x i, hx i, by simp [B, Matrix.vecMul_diagonal, mul_comm (x i) (d i)]⟩
  have hB_eq : systemOfMatrix F (blockDiagMatrix us₂) =
      systemMulMatrix E (systemOfMatrix F (blockDiagMatrix us₁)) B⁻¹.1 := by
    rw [hsys, systemMulMatrix_def, systemMulMatrix_def]
    ext y
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, Matrix.vecMulLinear_apply]
    constructor
    · intro hy
      refine ⟨y ᵥ* B.1, ⟨y, hy, rfl⟩, ?_⟩
      rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      exact hx
  have hli₁ : LinearIndependent E (blockDiagMatrix us₁).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨r, hr⟩ : ∃ r : Fin (ns i), us₁ i r ≠ 0 := Function.ne_iff.mp (hu₁ i)
    have hval := congrFun hg (finSigmaFinEquiv ⟨i, r⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply',
      blockDiagMatrix_apply, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [blockEmbed_apply_of_ne ns hji.symm, mul_zero])
      (fun h ↦ False.elim (h (Finset.mem_univ _))), blockEmbed_apply_self] at hval
    exact (mul_eq_zero.mp hval).resolve_right hr
  have hk₁ : Module.finrank E (blockDiagMatrix us₁).generatedBy = k := by
    rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli₁, Fintype.card_fin]
  have hG₁ : (blockDiagMatrix us₁).generatedBy.IsGeneratorMatrix (blockDiagMatrix us₁) :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr rfl
  have hG₂ : (blockDiagMatrix us₂).generatedBy.IsGeneratorMatrix (blockDiagMatrix us₂) :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr rfl
  rw [← generatedBy_blockDiagMatrix us₁, ← generatedBy_blockDiagMatrix us₂]
  exact (areRankCodeEquiv_iff_areSystemEquiv F hk₁ hG₁ hG₂).mpr ⟨B⁻¹, hB_eq⟩

end BlockEquivHelpers

end Papers.arxiv_2406_19026
