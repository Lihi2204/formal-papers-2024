module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.LenstraLatticeLLL
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness and Width Bounds for Babai Rounding and `latticeReduceAndRound`

Proves `babaiRound_spec` and `latticeReduceAndRound_spec`: either Babai's integer candidate `z`
lies in `(1 / (4 p)) E(Q, c)`, or every integer point `y ∈ E(Q, c)` satisfies
`kLo ≤ v_{p-1} · y ≤ kHi` with `kHi - kLo = 4 p · 2^p + 1`, and all output entries have magnitude
at most `2 ^ latticeEntryExp p B_Q B_c`.
-/

public section

namespace Papers.arxiv_2410_14272

open Matrix Cslib Cslib.LinearAlgebra InnerProductSpace
open Cslib.Algorithms.LatticeReduction Mathlib.Tactic.Matrix
open scoped MatrixOrder

/-! ### Explicit linear-in-`(B_Q, B_c)` entry exponent bound -/

/-- Explicit entry-magnitude exponent bound for `U`, `V`, `kLo`, and `kHi` returned by
`latticeReduceAndRound`, linear in `B_Q` and `B_c` for fixed dimension `p`. -/
@[expose] def latticeEntryExp (p B_Q B_c : ℕ) : ℕ :=
  5 * (p + 2) ^ 7 * (B_Q + 5) + B_c + 2 * p + 140

theorem latticeEntryExp_eq (p B_Q B_c : ℕ) :
    latticeEntryExp p B_Q B_c = 5 * (p + 2) ^ 7 * (B_Q + 5) + B_c + 2 * p + 140 := rfl

/-! ### Babai nearest-plane rounding and complete `latticeReduceAndRound_spec` -/

private theorem orthogonal_expansion {p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ b) (w : EuclideanSpace ℝ (Fin p)) :
    w = ∑ l : Fin p,
      (inner ℝ w (gramSchmidt ℝ b l) / ‖gramSchmidt ℝ b l‖ ^ 2) • gramSchmidt ℝ b l := by
  have hgs_li : LinearIndependent ℝ (gramSchmidt ℝ b) := gramSchmidt_linearIndependent hli
  have hspan : Submodule.span ℝ (Set.range (gramSchmidt ℝ b)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hgs_li, Fintype.card_fin, finrank_euclideanSpace_fin])
  have hw_mem : w ∈ Submodule.span ℝ (Set.range (gramSchmidt ℝ b)) := hspan.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_mem
  rw [← hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [sum_inner, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero l hli)) 2).ne']
  · intro m _ hml
    rw [inner_smul_left, conj_trivial, gramSchmidt_orthogonal ℝ b hml, mul_zero]

private theorem babaiRound_spec {p S : ℕ} (hp : 2 ≤ p) (hS : 0 < S)
    {Qint G0 U : List (List ℤ)} {cint : List ℤ} {SG : Matrix (Fin p) (Fin p) ℝ}
    (hG0_pd : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).PosDef)
    (hST : SGᵀ = SG) (hSS : SG * SG = (toIntMat p G0).map (Int.cast : ℤ → ℝ))
    (hcoord : ∀ u : Fin p → ℝ, ∀ c : Fin p,
      (u c) ^ 2 ≤ (diagAbsSum p Qint : ℝ) * (u ⬝ᵥ (((toIntMat p G0).map (Int.cast : ℤ → ℝ)) *ᵥ u)))
    (hU : IsUnimodular p U) (hred : IsReduced (3 / 4) (basisVec SG U))
    (hgs_bd : ∀ i : Fin p, ‖gramSchmidt ℝ (basisVec SG U) i‖ ^ 2 ≤ (diagAbsSum p G0 : ℝ)) :
    let bPar : BabaiParams := {
      dim := p, scale := S, gram := G0, basisU := U, gs := gramSchmidtG0 p G0 U,
      center := cint, maxEntry := 2 ^ babaiBoundExp p S Qint G0 cint
    }
    let z := ((babaiStep bPar)^[p] { rem := p, ok := true, z := List.replicate p 0 }).z
    z.length = p ∧
    ‖embedG SG (toRealVec p S cint - fun i => (z.getD i.val 0 : ℝ))‖ ^ 2 ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ p * ‖gramSchmidt ℝ (basisVec SG U) ⟨p - 1, by omega⟩‖ ^ 2 := by
  intro bPar z
  set B₀ : ℝ := (diagAbsSum p G0 : ℝ)
  set cSumN : ℕ := 1 + natListSum ((List.range p).map fun i => (cint.getD i 0).natAbs)
  set cSum : ℝ := (cSumN : ℝ)
  have hB₀1 : 1 ≤ B₀ := by dsimp only [B₀]; exact_mod_cast diagAbsSum_ge_one p G0
  have hB₀_pos : 0 < B₀ := by linarith
  have hcSum1 : 1 ≤ cSum := by
    dsimp only [cSum, cSumN]; exact_mod_cast Nat.le_add_right 1 _
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hSG_det : SG.det ≠ 0 := by
    intro h0
    have hdet : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [← hSS, Matrix.det_mul, h0, mul_zero]
    exact hG0_pd.det_pos.ne' hdet
  set b := basisVec SG U
  have hli : LinearIndependent ℝ b := linearIndependent_basisVec hSG_det hU
  have hint : HasIntegralGram b := hasIntegralGram_basisVec hST hSS U
  set cR : Fin p → ℝ := toRealVec p S cint
  let α (zv : List ℤ) (l : Fin p) : ℝ :=
    inner ℝ (embedG SG (cR - fun i => (zv.getD i.val 0 : ℝ))) (gramSchmidt ℝ b l) /
      ‖gramSchmidt ℝ b l‖ ^ 2
  have hcR_norm : ‖embedG SG cR‖ ^ 2 ≤ cSum ^ 2 * B₀ := by
    rw [norm_sq_embedG hST hSS]
    have htr : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).trace ≤ B₀ := by
      dsimp only [B₀, diagAbsSum]; rw [natListSum_map_range, Matrix.trace]; push_cast
      have hsum : ∑ i : Fin p, (rowEntry G0 i.val i.val : ℝ) ≤
          ∑ i : Fin p, |(rowEntry G0 i.val i.val : ℝ)| :=
        Finset.sum_le_sum fun i _ => le_abs_self _
      simpa [toIntMat_apply] using hsum.trans (by linarith)
    have hcc : cR ⬝ᵥ cR ≤ cSum ^ 2 := by
      have h1 : ∑ i : Fin p, |cR i| ≤ cSum := by
        dsimp only [cSum, cSumN]; rw [natListSum_map_range]; push_cast
        have hsum : ∑ i : Fin p, |cR i| ≤ ∑ i : Fin p, ((cint.getD i.val 0).natAbs : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [cR, toRealVec_apply]
          rw [abs_div, abs_of_pos hSR, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hS)
        linarith
      have h2 : cR ⬝ᵥ cR ≤ (∑ i : Fin p, |cR i|) ^ 2 := by
        calc cR ⬝ᵥ cR = ∑ i : Fin p, |cR i| ^ 2 := by simp [dotProduct, sq]
          _ ≤ (∑ i : Fin p, |cR i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
      exact h2.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) h1 2)
    have hq := posDef_quadForm_le_trace hG0_pd cR
    have hcc_nn : 0 ≤ cR ⬝ᵥ cR := Finset.sum_nonneg fun i _ => mul_self_nonneg (cR i)
    calc cR ⬝ᵥ (((toIntMat p G0).map (Int.cast : ℤ → ℝ)) *ᵥ cR)
        ≤ ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).trace * (cR ⬝ᵥ cR) := hq
      _ ≤ B₀ * cSum ^ 2 := mul_le_mul htr hcc hcc_nn hB₀_pos.le
      _ = cSum ^ 2 * B₀ := mul_comm _ _
  have hα0 : ∀ l : Fin p, |α (List.replicate p 0) l| ≤ cSum * B₀ ^ (p + 1) := fun l => by
    have hzero : (fun i : Fin p => ((List.replicate p (0 : ℤ)).getD i.val 0 : ℝ)) = 0 := by
      funext i; simp [List.getD_eq_getElem?_getD, i.isLt]
    dsimp only [α]
    rw [hzero, sub_zero]
    have hgl_pos : 0 < ‖gramSchmidt ℝ b l‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero l hli)
    have hcs := abs_real_inner_le_norm (embedG SG cR) (gramSchmidt ℝ b l)
    have hge := gramSchmidt_norm_sq_ge_inv_pow hli hint hB₀1 hgs_bd l
    have hinv_le : (‖gramSchmidt ℝ b l‖)⁻¹ ≤ B₀ ^ p := by
      have hBp_pos : 0 < B₀ ^ p := pow_pos hB₀_pos p
      have h1 : 1 ≤ B₀ ^ p * ‖gramSchmidt ℝ b l‖ ^ 2 := by
        rw [div_le_iff₀ hBp_pos, mul_comm] at hge; exact hge
      have hsq : 1 ≤ (B₀ ^ p * ‖gramSchmidt ℝ b l‖) ^ 2 := by
        calc (1 : ℝ) ≤ B₀ ^ p * ‖gramSchmidt ℝ b l‖ ^ 2 := h1
          _ ≤ B₀ ^ p * (B₀ ^ p * ‖gramSchmidt ℝ b l‖ ^ 2) :=
              le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB₀1)
          _ = (B₀ ^ p * ‖gramSchmidt ℝ b l‖) ^ 2 := by ring
      have h2 : 1 ≤ B₀ ^ p * ‖gramSchmidt ℝ b l‖ := by
        nlinarith only [hsq, mul_nonneg (by positivity : (0 : ℝ) ≤ B₀ ^ p) hgl_pos.le]
      rw [inv_le_comm₀ hgl_pos hBp_pos]
      rwa [← div_le_iff₀' hBp_pos, one_div] at h2
    have hcnorm : ‖embedG SG cR‖ ≤ cSum * B₀ := by
      have hsq : ‖embedG SG cR‖ ^ 2 ≤ (cSum * B₀) ^ 2 := by
        calc ‖embedG SG cR‖ ^ 2 ≤ cSum ^ 2 * B₀ := hcR_norm
          _ ≤ cSum ^ 2 * B₀ ^ 2 := by
              gcongr; simpa only [pow_one] using pow_le_pow_right₀ hB₀1 (show 1 ≤ 2 by omega)
          _ = (cSum * B₀) ^ 2 := by ring
      have := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at this
    rw [abs_div, abs_of_pos (sq_pos_of_pos hgl_pos)]
    calc |inner ℝ (embedG SG cR) (gramSchmidt ℝ b l)| / ‖gramSchmidt ℝ b l‖ ^ 2
        ≤ (‖embedG SG cR‖ * ‖gramSchmidt ℝ b l‖) / ‖gramSchmidt ℝ b l‖ ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = ‖embedG SG cR‖ * (‖gramSchmidt ℝ b l‖)⁻¹ := by field_simp [hgl_pos.ne']
      _ ≤ (cSum * B₀) * B₀ ^ p :=
          mul_le_mul hcnorm hinv_le (inv_nonneg.mpr hgl_pos.le) (by positivity)
      _ = cSum * B₀ ^ (p + 1) := by rw [pow_succ]; ring
  have hLoop : ∀ m ≤ p,
      let st := (babaiStep bPar)^[m] { rem := p, ok := true, z := List.replicate p 0 }
      st.ok = true ∧ st.rem = p - m ∧ st.z.length = p ∧
      (∀ l : Fin p, p - m ≤ l.val → |α st.z l| ≤ 1 / 2) ∧
      (∀ l : Fin p, l.val < p - m → |α st.z l| + 1 ≤ 2 ^ m * (cSum * B₀ ^ (p + 1) + 1)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.sub_zero, pow_zero, one_mul,
        List.length_replicate]
      refine ⟨trivial, trivial, trivial, fun l hl => by omega, fun l _ => by linarith only [hα0 l]⟩
    | succ m ih =>
      obtain ⟨hok, hrem, hlen, hdone, hgrow⟩ := ih (Nat.le_of_succ_le hm)
      rw [Function.iterate_succ_apply']
      set st := (babaiStep bPar)^[m] { rem := p, ok := true, z := List.replicate p 0 }
      set j : Fin p := ⟨st.rem - 1, by omega⟩
      have hgj_eq : (ratQuadFormInt p G0 (bPar.gs.getD j.val []) (bPar.gs.getD j.val []) : ℝ) =
          ‖gramSchmidt ℝ b j‖ ^ 2 := ratQuadFormInt_gramSchmidtG0_self hG0_pd hST hSS hU j
      have hden_ne : (S : ℚ) * ratQuadFormInt p G0 (bPar.gs.getD j.val [])
          (bPar.gs.getD j.val []) ≠ 0 := by
        intro h0
        have hR : (S : ℝ) * ‖gramSchmidt ℝ b j‖ ^ 2 = 0 := by
          have h' := congrArg (Rat.cast : ℚ → ℝ) h0
          push_cast at h'
          rw [hgj_eq] at h'
          exact h'
        exact (mul_pos hSR (pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero j hli)) 2)).ne' hR
      let rInt : List ℚ := (List.range p).map fun i =>
        ((cint.getD i 0 - (S : ℤ) * st.z.getD i 0 : ℤ) : ℚ)
      have hrInt_eq : embedG SG (fun i => (rInt.getD i.val 0 : ℝ)) =
          (S : ℝ) • embedG SG (cR - fun i => (st.z.getD i.val 0 : ℝ)) := by
        rw [← embedG_smul]; congr 1; funext i
        simp only [rInt, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cR, toRealVec_apply]
        push_cast
        field_simp [hSR.ne']
      set qα : ℚ := ratQuadFormInt p G0 rInt (bPar.gs.getD j.val []) /
        ((S : ℚ) * ratQuadFormInt p G0 (bPar.gs.getD j.val []) (bPar.gs.getD j.val []))
      have hqα_eq : (qα : ℝ) = α st.z j := by
        rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
          ratQuadFormInt_gramSchmidtG0_eq hG0_pd hST hSS hU rInt j, hrInt_eq, inner_smul_left,
          conj_trivial, hgj_eq, mul_div_mul_left _ _ hSR.ne']
      set ej : ℤ := ratRound qα
      set zNew : List ℤ := (List.range p).map fun i => st.z.getD i 0 + ej * rowEntry U j.val i
      have hzNew_sub : embedG SG (cR - fun i => (zNew.getD i.val 0 : ℝ)) =
          embedG SG (cR - fun i => (st.z.getD i.val 0 : ℝ)) - (ej : ℝ) • b j := by
        simp only [b, basisVec_apply]
        rw [← embedG_smul, ← embedG_sub]; congr 1; funext i
        simp only [zNew, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range i.isLt, Option.map_some, Option.getD_some, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
        ring
      have hα_new : ∀ l : Fin p,
          α zNew l = α st.z l - (ej : ℝ) * gramSchmidtCoeff ℝ b j l := fun l => by
        dsimp only [α]
        rw [hzNew_sub, inner_sub_left, inner_smul_left, conj_trivial, sub_div, mul_div_assoc,
          real_inner_comm (gramSchmidt ℝ b l) (b j), gramSchmidtCoeff]
        simp
      have hdone_new : ∀ l : Fin p, p - (m + 1) ≤ l.val → |α zNew l| ≤ 1 / 2 := by
        intro l hl
        rw [hα_new l]
        rcases Nat.eq_or_lt_of_le hl with hEq | hGt
        · have hlj : l = j := Fin.ext (by dsimp only [j]; omega)
          subst hlj
          rw [gramSchmidtCoeff_self ℝ (gramSchmidt_ne_zero j hli), mul_one, ← hqα_eq]
          exact abs_sub_ratRound_le qα
        · have hjl : j < l := Fin.lt_def.mpr (by dsimp only [j]; omega)
          rw [gramSchmidtCoeff_eq_zero_of_lt ℝ _ hjl, mul_zero, sub_zero]
          exact hdone l (by omega)
      have hgrow_new : ∀ l : Fin p, l.val < p - (m + 1) →
          |α zNew l| + 1 ≤ 2 ^ (m + 1) * (cSum * B₀ ^ (p + 1) + 1) := by
        intro l hl
        have hlj : l < j := Fin.lt_def.mpr (by dsimp only [j]; omega)
        have hμjl : |gramSchmidtCoeff ℝ b j l| ≤ 1 / 2 := hred.sizeReduced j l hlj
        have hej_abs : |(ej : ℝ)| ≤ |α st.z j| + 1 / 2 := by
          have hrr := abs_sub_ratRound_le qα
          rw [hqα_eq] at hrr
          linarith [abs_sub_abs_le_abs_sub (ej : ℝ) (α st.z j), abs_sub_comm (α st.z j) (ej : ℝ)]
        have hj_bd := hgrow j (by dsimp only [j]; omega)
        have hl_bd := hgrow l (by omega)
        have htri : |α zNew l| ≤ |α st.z l| + |(ej : ℝ)| * |gramSchmidtCoeff ℝ b j l| := by
          rw [hα_new l]
          calc _ ≤ |α st.z l| + |(ej : ℝ) * gramSchmidtCoeff ℝ b j l| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have hprod : |(ej : ℝ)| * |gramSchmidtCoeff ℝ b j l| ≤ (|α st.z j| + 1 / 2) * (1 / 2) :=
          mul_le_mul hej_abs hμjl (abs_nonneg _) (by positivity)
        have hpow_succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ m * (cSum * B₀ ^ (p + 1) + 1) := by positivity
        rw [hpow_succ]
        nlinarith only [htri, hprod, hj_bd, hl_bd, hnn]
      -- Verify `zNew.all (fun val => decide (val.natAbs ≤ 2 ^ babaiBoundExp ...)) = true`
      have hbd_z : (zNew.all fun val => decide (val.natAbs ≤ bPar.maxEntry)) = true := by
        rw [List.all_eq_true]; intro val hval; rw [decide_eq_true_eq]
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hval
        rw [List.mem_range] at hi
        set C : ℝ := 2 ^ (m + 1) * (cSum * B₀ ^ (p + 1) + 1)
        have hC_nn : 0 ≤ C := by positivity
        have hα_all : ∀ l : Fin p, |α zNew l| ≤ C := fun l => by
          by_cases hge : p - (m + 1) ≤ l.val
          · have h1 := hdone_new l hge
            have h2 : (1 : ℝ) ≤ C := by
              dsimp only [C]
              have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
              nlinarith only [h1p, show (0 : ℝ) ≤ cSum * B₀ ^ (p + 1) by positivity]
            linarith only [h1, h2]
          · linarith only [hgrow_new l (by omega)]
        have hdiff_norm : ‖embedG SG (cR - fun k => (zNew.getD k.val 0 : ℝ))‖ ^ 2 ≤
            (p : ℝ) * (C ^ 2 * B₀) := by
          have hexp := orthogonal_expansion hli
            (embedG SG (cR - fun k => (zNew.getD k.val 0 : ℝ)))
          rw [hexp, norm_sq_sum_orthogonal]
          calc _ ≤ ∑ _l : Fin p, C ^ 2 * B₀ := by
                refine Finset.sum_le_sum fun l _ => ?_
                refine mul_le_mul ?_ (hgs_bd l) (sq_nonneg _) (sq_nonneg C)
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hα_all l) 2
            _ = (p : ℝ) * (C ^ 2 * B₀) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hz_norm : ‖embedG SG (fun k => (zNew.getD k.val 0 : ℝ))‖ ^ 2 ≤
            2 * (cSum ^ 2 * B₀) + 2 * ((p : ℝ) * (C ^ 2 * B₀)) := by
          have htri : ‖embedG SG (fun k => (zNew.getD k.val 0 : ℝ))‖ ≤
              ‖embedG SG cR‖ + ‖embedG SG (cR - fun k => (zNew.getD k.val 0 : ℝ))‖ := by
            have heq : embedG SG (fun k => (zNew.getD k.val 0 : ℝ)) =
                embedG SG cR - embedG SG (cR - fun k => (zNew.getD k.val 0 : ℝ)) := by
              rw [embedG_sub]; abel
            rw [heq]; exact norm_sub_le _ _
          have hsq : ‖embedG SG (fun k => (zNew.getD k.val 0 : ℝ))‖ ^ 2 ≤
              2 * ‖embedG SG cR‖ ^ 2 +
              2 * ‖embedG SG (cR - fun k => (zNew.getD k.val 0 : ℝ))‖ ^ 2 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith only [h1, sq_nonneg (‖embedG SG cR‖ -
              ‖embedG SG (cR - fun k => (zNew.getD k.val 0 : ℝ))‖)]
          linarith only [hsq, hcR_norm, hdiff_norm]
        have hC_le : C ≤ (2 : ℝ) ^ (p + 1) * cSum * B₀ ^ (p + 1) := by
          have h2m : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ p :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h1c : (1 : ℝ) ≤ cSum * B₀ ^ (p + 1) := by
            have h1B : (1 : ℝ) ≤ B₀ ^ (p + 1) := one_le_pow₀ hB₀1
            nlinarith only [hcSum1, h1B]
          calc C = (2 : ℝ) ^ (m + 1) * (cSum * B₀ ^ (p + 1) + 1) := rfl
            _ ≤ (2 : ℝ) ^ p * (2 * (cSum * B₀ ^ (p + 1))) :=
                mul_le_mul h2m (by linarith) (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (p + 1) * cSum * B₀ ^ (p + 1) := by rw [pow_succ]; ring
        have hz_le2 : ‖embedG SG (fun k => (zNew.getD k.val 0 : ℝ))‖ ^ 2 ≤
            (2 : ℝ) ^ (3 * p + 4) * cSum ^ 2 * B₀ ^ (2 * p + 3) := by
          have hp2p : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
          have hC2 : C ^ 2 ≤ (2 : ℝ) ^ (2 * p + 2) * cSum ^ 2 * B₀ ^ (2 * p + 2) := by
            have hp1 : ((2 : ℝ) ^ (p + 1)) ^ 2 = (2 : ℝ) ^ (2 * p + 2) := by
              rw [← pow_mul]; congr 1; ring
            have hp2 : (B₀ ^ (p + 1)) ^ 2 = B₀ ^ (2 * p + 2) := by
              rw [← pow_mul]; congr 1; ring
            calc C ^ 2 ≤ ((2 : ℝ) ^ (p + 1) * cSum * B₀ ^ (p + 1)) ^ 2 :=
                  pow_le_pow_left₀ hC_nn hC_le 2
              _ = (2 : ℝ) ^ (2 * p + 2) * cSum ^ 2 * B₀ ^ (2 * p + 2) := by
                  rw [mul_pow, mul_pow, hp1, hp2]
          have hB1 : B₀ ≤ B₀ ^ (2 * p + 3) := by
            simpa only [pow_one] using pow_le_pow_right₀ hB₀1 (show 1 ≤ 2 * p + 3 by omega)
          have hpow1 : (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * p + 2) = (2 : ℝ) ^ (3 * p + 2) := by
            rw [← pow_add]; congr 1; omega
          have hpow2 : B₀ ^ (2 * p + 2) * B₀ = B₀ ^ (2 * p + 3) := (pow_succ _ _).symm
          have hterm2 : 2 * ((p : ℝ) * (C ^ 2 * B₀)) ≤
              2 * (2 : ℝ) ^ (3 * p + 2) * cSum ^ 2 * B₀ ^ (2 * p + 3) := by
            calc 2 * ((p : ℝ) * (C ^ 2 * B₀))
                ≤ 2 * ((2 : ℝ) ^ p *
                    (((2 : ℝ) ^ (2 * p + 2) * cSum ^ 2 * B₀ ^ (2 * p + 2)) * B₀)) := by
                  gcongr
              _ = 2 * ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 * p + 2)) * cSum ^ 2 *
                    (B₀ ^ (2 * p + 2) * B₀) := by ring
              _ = 2 * (2 : ℝ) ^ (3 * p + 2) * cSum ^ 2 * B₀ ^ (2 * p + 3) := by rw [hpow1, hpow2]
          have hterm1 : 2 * (cSum ^ 2 * B₀) ≤ 2 * cSum ^ 2 * B₀ ^ (2 * p + 3) := by
            nlinarith only [hB1, show (0 : ℝ) ≤ cSum ^ 2 by positivity]
          have hcoeff : (2 : ℝ) + 2 * (2 : ℝ) ^ (3 * p + 2) ≤ (2 : ℝ) ^ (3 * p + 4) := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * p + 2) := one_le_pow₀ (by norm_num)
            have h4 : (2 : ℝ) ^ (3 * p + 4) = 4 * (2 : ℝ) ^ (3 * p + 2) := by
              rw [show 3 * p + 4 = (3 * p + 2) + 2 by omega, pow_add]; ring
            linarith only [h1, h4]
          calc ‖embedG SG (fun k => (zNew.getD k.val 0 : ℝ))‖ ^ 2
              ≤ 2 * cSum ^ 2 * B₀ ^ (2 * p + 3) +
                  2 * (2 : ℝ) ^ (3 * p + 2) * cSum ^ 2 * B₀ ^ (2 * p + 3) :=
                hz_norm.trans (add_le_add hterm1 hterm2)
            _ = (2 + 2 * (2 : ℝ) ^ (3 * p + 2)) * (cSum ^ 2 * B₀ ^ (2 * p + 3)) := by ring
            _ ≤ (2 : ℝ) ^ (3 * p + 4) * (cSum ^ 2 * B₀ ^ (2 * p + 3)) := by gcongr
            _ = (2 : ℝ) ^ (3 * p + 4) * cSum ^ 2 * B₀ ^ (2 * p + 3) := by ring
        have hval_eq : (st.z.getD i 0 + ej * rowEntry U j.val i) = zNew.getD i 0 := by
          simp [zNew, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
        have hc := hcoord (fun k => (zNew.getD k.val 0 : ℝ)) ⟨i, hi⟩
        rw [← norm_sq_embedG hST hSS] at hc
        have hdQ_le : (diagAbsSum p Qint : ℝ) ≤ (2 : ℝ) ^ (diagAbsSum p Qint).size := by
          exact_mod_cast nat_le_two_pow_size (diagAbsSum p Qint)
        have hdG_le : B₀ ≤ (2 : ℝ) ^ (diagAbsSum p G0).size := by
          dsimp only [B₀]; exact_mod_cast nat_le_two_pow_size (diagAbsSum p G0)
        have hcS_le : cSum ≤ (2 : ℝ) ^ cSumN.size := by
          dsimp only [cSum]; exact_mod_cast nat_le_two_pow_size cSumN
        have hsq_le : ((zNew.getD i 0).natAbs : ℝ) ^ 2 ≤ (bPar.maxEntry : ℝ) ^ 2 := by
          have hcast : ((zNew.getD i 0).natAbs : ℝ) ^ 2 = (zNew.getD i 0 : ℝ) ^ 2 := by
            rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
          rw [hcast]
          calc (zNew.getD i 0 : ℝ) ^ 2
              ≤ (diagAbsSum p Qint : ℝ) * ‖embedG SG (fun k => (zNew.getD k.val 0 : ℝ))‖ ^ 2 := hc
            _ ≤ (2 : ℝ) ^ (diagAbsSum p Qint).size *
                  ((2 : ℝ) ^ (3 * p + 4) * ((2 : ℝ) ^ cSumN.size) ^ 2 *
                    ((2 : ℝ) ^ (diagAbsSum p G0).size) ^ (2 * p + 3)) := by
                have h1 := mul_le_mul_of_nonneg_left hz_le2 (Nat.cast_nonneg (diagAbsSum p Qint))
                refine h1.trans (mul_le_mul hdQ_le ?_ (by positivity) (by positivity))
                gcongr
            _ = (2 : ℝ) ^ ((diagAbsSum p Qint).size + (3 * p + 4) + 2 * cSumN.size +
                  (diagAbsSum p G0).size * (2 * p + 3)) := by
                rw [← pow_mul, ← pow_mul, mul_comm cSumN.size 2, ← pow_add, ← pow_add, ← pow_add]
                congr 1; ring
            _ ≤ (2 : ℝ) ^ (2 * babaiBoundExp p S Qint G0 cint) := by
                apply pow_le_pow_right₀ (by norm_num)
                rw [babaiBoundExp_eq]; dsimp only [cSumN]
                have h23 : (diagAbsSum p G0).size * (2 * p + 3) ≤
                    2 * ((diagAbsSum p G0).size * (p + 2)) := by
                  have : 2 * p + 3 ≤ 2 * (p + 2) := by omega
                  calc (diagAbsSum p G0).size * (2 * p + 3)
                      ≤ (diagAbsSum p G0).size * (2 * (p + 2)) := Nat.mul_le_mul_left _ this
                    _ = 2 * ((diagAbsSum p G0).size * (p + 2)) := by ring
                omega
            _ = (bPar.maxEntry : ℝ) ^ 2 := by
                dsimp only [bPar]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm 2]
        rw [hval_eq]
        have hle : ((zNew.getD i 0).natAbs : ℝ) ≤ (bPar.maxEntry : ℝ) := by
          have := sq_le_sq.mp hsq_le
          rwa [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at this
        exact_mod_cast hle
      have hnext : babaiStep bPar st = BabaiState.mk j.val true zNew := by
        rw [babaiStep_eq]
        have hstop : (!st.ok || decide (st.rem = 0)) = false := by
          simp [hok, show st.rem ≠ 0 by omega]
        simp only [hstop, Bool.false_eq_true, ↓reduceIte]
        change (if (S : ℚ) * ratQuadFormInt p G0 (bPar.gs.getD j.val [])
            (bPar.gs.getD j.val []) = 0 then _
          else if (zNew.all fun val => decide (val.natAbs ≤ bPar.maxEntry)) = true then
            BabaiState.mk j.val true zNew else _) = _
        simp only [hden_ne, hbd_z, ↓reduceIte]
      rw [hnext]
      exact ⟨rfl, by dsimp only [j]; omega, by simp [zNew], hdone_new, hgrow_new⟩
  obtain ⟨_, _, hlen, hdone, _⟩ := hLoop p le_rfl
  refine ⟨hlen, ?_⟩
  have hexpZ := orthogonal_expansion hli (embedG SG (cR - fun i => (z.getD i.val 0 : ℝ)))
  rw [hexpZ, norm_sq_sum_orthogonal]
  have hsum_le : ∑ l : Fin p, (α z l) ^ 2 * ‖gramSchmidt ℝ b l‖ ^ 2 ≤
      (1 / 4 : ℝ) * ∑ l : Fin p, 2 ^ (p - 1 - l.val) *
        ‖gramSchmidt ℝ b ⟨p - 1, by omega⟩‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hα := hdone l (by omega)
    have hα2 : (α z l) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith only [hα, abs_nonneg (α z l)]
    have hch := hred.norm_sq_gramSchmidt_chain (by norm_num) l (p - 1 - l.val)
      (by have := l.isLt; omega)
    have hidx : (⟨l.val + (p - 1 - l.val), by have := l.isLt; omega⟩ : Fin p) =
        ⟨p - 1, by omega⟩ :=
      Fin.ext (by simp only; have := l.isLt; omega)
    rw [hidx, show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at hch
    exact mul_le_mul hα2 hch (sq_nonneg _) (by norm_num)
  have hgeom : (∑ l : Fin p, (2 : ℝ) ^ (p - 1 - l.val)) ≤ (2 : ℝ) ^ p := by
    have hpow_sum : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hnat : ∑ l : Fin p, 2 ^ (p - 1 - l.val) < 2 ^ p := by
      have hbij : ∑ l : Fin p, 2 ^ (p - 1 - l.val) = ∑ k ∈ Finset.range p, 2 ^ k := by
        refine Finset.sum_bij (fun l _ => p - 1 - l.val)
          (fun l _ => Finset.mem_range.mpr (by have := l.isLt; omega))
          (fun a _ b _ h => Fin.ext (by have := a.isLt; have := b.isLt; omega))
          (fun k hk => ⟨⟨p - 1 - k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_univ _, by simp only; have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      exact hpow_sum p
    exact_mod_cast hnat.le
  have hstep2 : (1 / 4 : ℝ) * ∑ l : Fin p, (2 : ℝ) ^ (p - 1 - l.val) *
      ‖gramSchmidt ℝ b ⟨p - 1, by omega⟩‖ ^ 2 ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ p * ‖gramSchmidt ℝ b ⟨p - 1, by omega⟩‖ ^ 2 := by
    rw [← Finset.sum_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hgeom (sq_nonneg _)) (by norm_num)
  exact hsum_le.trans hstep2

private theorem intDivPos_natAbs_le (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (intDivPos a d).natAbs ≤ a.natAbs + 1 := by
  have h := intDivPos_real_bounds a hd
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have haR : |(a : ℝ) / (d : ℝ)| ≤ (a.natAbs : ℝ) := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < (d : ℝ) by linarith), ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
    exact div_le_self (Nat.cast_nonneg _) hdR
  have hle : ((intDivPos a d).natAbs : ℝ) ≤ (a.natAbs : ℝ) + 1 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, abs_le]
    have ha' := abs_le.mp haR
    constructor <;> linarith only [h.1, h.2, ha'.1, ha'.2]
  exact_mod_cast hle

/-- Complete specification of `latticeReduceAndRound`: unimodular primal/dual bases `U, V`,
exact Babai-or-flatness trichotomy, width `kHi - kLo = 4 p 2^p + 1`, and linear-in-`(B_Q, B_c)`
entry-magnitude bounds `2 ^ latticeEntryExp p B_Q B_c`. -/
theorem latticeReduceAndRound_spec (inp : LatticeInput) (hp : 2 ≤ inp.dim) (hS : 0 < inp.scale)
    (hpd : (toRealMat inp.dim inp.scale inp.shape).PosDef)
    {B_Q B_c : ℕ}
    (hQbd : ∀ i j, i < inp.dim → j < inp.dim → (rowEntry inp.shape i j).natAbs ≤ 2 ^ B_Q)
    (hcbd : ∀ i, i < inp.dim → (inp.center.getD i 0).natAbs ≤ 2 ^ B_c) :
    let p := inp.dim
    let Q := toRealMat p inp.scale inp.shape
    let c := toRealVec p inp.scale inp.center
    let out := latticeReduceAndRound inp
    let zR : Fin p → ℝ := fun i => (out.candidate.getD i.val 0 : ℝ)
    out.candidate.length = p ∧
    IsUnimodular p out.basisU ∧
    IsTableShape p p out.dualV ∧
    toIntMat p out.basisU * (toIntMat p out.dualV)ᵀ = 1 ∧
    (toIntMat p out.basisU)ᵀ * toIntMat p out.dualV = 1 ∧
    out.kHi - out.kLo = ((4 * p * 2 ^ p + 1 : ℕ) : ℤ) ∧
    (zR ∈ ellipsoid ((1 / (4 * (p : ℝ))) ^ 2 • Q) c ∨
      ∀ y : Fin p → ℤ, (fun i => (y i : ℝ)) ∈ ellipsoid Q c →
        out.kLo ≤ toIntMat p out.dualV ⟨p - 1, by omega⟩ ⬝ᵥ y ∧
          toIntMat p out.dualV ⟨p - 1, by omega⟩ ⬝ᵥ y ≤ out.kHi) ∧
    (∀ i j, i < p → j < p → (rowEntry out.basisU i j).natAbs ≤ 2 ^ latticeEntryExp p B_Q B_c) ∧
    (∀ i j, i < p → j < p → (rowEntry out.dualV i j).natAbs ≤ 2 ^ latticeEntryExp p B_Q B_c) ∧
    out.kLo.natAbs ≤ 2 ^ latticeEntryExp p B_Q B_c ∧
    out.kHi.natAbs ≤ 2 ^ latticeEntryExp p B_Q B_c := by
  intro p Q c out zR
  have hSR : (0 : ℝ) < (inp.scale : ℝ) := Nat.cast_pos.mpr hS
  obtain ⟨hMH_pos, _, hG0R_eq, hG0R_pd, hcoord⟩ := clearRatMatDenoms_spec hS hpd
  set Qinv := invertIntMatRat p inp.shape
  set M_H := (clearRatMatDenoms p Qinv).1
  set G0 := (clearRatMatDenoms p Qinv).2
  set G0R : Matrix (Fin p) (Fin p) ℝ := (toIntMat p G0).map (Int.cast : ℤ → ℝ)
  set SG := CFC.sqrt G0R
  have hSn : 0 ≤ SG := CFC.sqrt_nonneg G0R
  have hSherm : SG.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hSn).isHermitian
  have hSS : SG * SG = G0R := CFC.sqrt_mul_sqrt_self G0R hG0R_pd.posSemidef.nonneg
  have hST : SGᵀ = SG := hSherm.isSymm.eq
  obtain ⟨hU_uni, hU_red, hU_gs_bd, hU_ent⟩ := gramLLL_spec hp hG0R_pd hST hSS hcoord
  set U := gramLLL p inp.shape G0
  obtain ⟨hV_sh, hUVT, hUTV⟩ := invertIntMatRat_unimodular_dual hU_uni
  set Uinv := invertIntMatRat p U
  set V := tabulateTable p p fun i j => ((Uinv.getD j []).getD i 0).num
  obtain ⟨hz_len, hz_norm⟩ := babaiRound_spec hp hS hG0R_pd hST hSS hcoord hU_uni hU_red hU_gs_bd
  have hout_U : out.basisU = U := rfl
  have hout_V : out.dualV = V := rfl
  have hk_diff : out.kHi - out.kLo = ((4 * p * 2 ^ p + 1 : ℕ) : ℤ) := by
    simp only [out, latticeReduceAndRound_eq]; push_cast; ring
  -- Trichotomy: either `zR ∈ (1/(4p)) E(Q, c)`, or every integer `y ∈ E(Q, c)` lies in `[kLo, kHi]`
  have htri : zR ∈ ellipsoid ((1 / (4 * (p : ℝ))) ^ 2 • Q) c ∨
      ∀ y : Fin p → ℤ, (fun i => (y i : ℝ)) ∈ ellipsoid Q c →
        out.kLo ≤ toIntMat p V ⟨p - 1, by omega⟩ ⬝ᵥ y ∧
          toIntMat p V ⟨p - 1, by omega⟩ ⬝ᵥ y ≤ out.kHi := by
    by_cases hz_in : zR ∈ ellipsoid ((1 / (4 * (p : ℝ))) ^ 2 • Q) c
    · exact Or.inl hz_in
    · right
      intro y hy
      have hMHR : (0 : ℝ) < (M_H : ℝ) := Nat.cast_pos.mpr hMH_pos
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hz_gt : 1 / (16 * (p : ℝ) ^ 2) < (zR - c) ⬝ᵥ (Q⁻¹ *ᵥ (zR - c)) := by
        rw [mem_ellipsoid] at hz_in
        have hinv_s : ((1 / (4 * (p : ℝ))) ^ 2 • Q)⁻¹ = (16 * (p : ℝ) ^ 2) • Q⁻¹ := by
          refine inv_eq_left_inv ?_
          rw [smul_mul_smul_comm,
            Matrix.nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp hpd.isUnit)]
          have h1 : (16 * (p : ℝ) ^ 2) * (1 / (4 * (p : ℝ))) ^ 2 = 1 := by
            field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
          rw [h1, one_smul]
        rw [hinv_s, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hz_in
        push Not at hz_in
        rw [div_lt_iff₀ (by positivity)]
        linarith only [hz_in]
      have hcz_gt : (M_H : ℝ) / (inp.scale : ℝ) / (16 * (p : ℝ) ^ 2) <
          ‖embedG SG (c - zR)‖ ^ 2 := by
        rw [norm_sq_embedG hST hSS, hG0R_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hneg : (c - zR) ⬝ᵥ (Q⁻¹ *ᵥ (c - zR)) = (zR - c) ⬝ᵥ (Q⁻¹ *ᵥ (zR - c)) := by
          rw [show c - zR = -(zR - c) by abel, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
        rw [hneg]
        have := mul_lt_mul_of_pos_left hz_gt (div_pos hMHR hSR)
        linarith only [this,
          show (M_H : ℝ) / (inp.scale : ℝ) * (1 / (16 * (p : ℝ) ^ 2)) =
            (M_H : ℝ) / (inp.scale : ℝ) / (16 * (p : ℝ) ^ 2) by ring]
      set bLast := gramSchmidt ℝ (basisVec SG U) ⟨p - 1, by omega⟩
      have hbLast_gt : (M_H : ℝ) / (inp.scale : ℝ) / (4 * (p : ℝ) ^ 2 * (2 : ℝ) ^ p) <
          ‖bLast‖ ^ 2 := by
        have h1 : (M_H : ℝ) / (inp.scale : ℝ) / (16 * (p : ℝ) ^ 2) <
            (1 / 4 : ℝ) * (2 : ℝ) ^ p * ‖bLast‖ ^ 2 := hcz_gt.trans_le hz_norm
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ (show (0 : ℝ) < 16 * (p : ℝ) ^ 2 by positivity)).mp h1
        linarith only [h2,
          show (1 / 4 : ℝ) * (2 : ℝ) ^ p * ‖bLast‖ ^ 2 * (16 * (p : ℝ) ^ 2) =
            ‖bLast‖ ^ 2 * (4 * (p : ℝ) ^ 2 * (2 : ℝ) ^ p) by ring]
      -- Identify `G0R *ᵥ gLast = ‖bLast‖² • vLast`
      set gLast : Fin p → ℝ :=
        fun coord => (((gramSchmidtG0 p G0 U).getD (p - 1) []).getD coord.val 0 : ℝ)
      have hgLast : embedG SG gLast = bLast :=
        gramSchmidtG0_spec hG0R_pd hST hSS hU_uni ⟨p - 1, by omega⟩
      set vLastR : Fin p → ℝ := fun coord => (toIntMat p V ⟨p - 1, by omega⟩ coord : ℝ)
      have hG0_gLast : G0R *ᵥ gLast = (‖bLast‖ ^ 2) • vLastR := by
        have hUR_mul : ((toIntMat p U).map (Int.cast : ℤ → ℝ)) *ᵥ (G0R *ᵥ gLast) =
            ((toIntMat p U).map (Int.cast : ℤ → ℝ)) *ᵥ ((‖bLast‖ ^ 2) • vLastR) := by
          ext j
          have hL : (((toIntMat p U).map (Int.cast : ℤ → ℝ)) *ᵥ (G0R *ᵥ gLast)) j =
              inner ℝ (basisVec SG U j) bLast := by
            simp only [basisVec_apply]
            rw [← hgLast, inner_embedG hST hSS]; rfl
          have hR : (((toIntMat p U).map (Int.cast : ℤ → ℝ)) *ᵥ ((‖bLast‖ ^ 2) • vLastR)) j =
              if j = ⟨p - 1, by omega⟩ then ‖bLast‖ ^ 2 else 0 := by
            rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
            have huv : (((toIntMat p U).map (Int.cast : ℤ → ℝ)) *ᵥ vLastR) j =
                if j = ⟨p - 1, by omega⟩ then 1 else 0 := by
              have h1 := congrFun (congrFun hUVT j) ⟨p - 1, by omega⟩
              have h1R := congrArg (Int.cast : ℤ → ℝ) h1
              simpa [Matrix.mul_apply, Matrix.one_apply, mulVec, dotProduct, vLastR] using h1R
            rw [huv]; split_ifs <;> ring
          rw [hL, hR]
          by_cases hj : j = ⟨p - 1, by omega⟩
          · subst hj; simp only [↓reduceIte]; rw [real_inner_comm]
            exact inner_gramSchmidt_self_right ℝ _ _
          · simp only [hj, ↓reduceIte]; rw [real_inner_comm]
            have hj_lt : j.val < p - 1 := by
              have hne : j.val ≠ p - 1 := fun h => hj (Fin.ext h)
              have hjp : j.val < p := j.isLt
              omega
            exact gramSchmidt_inv_triangular ℝ _ (Fin.lt_def.mpr hj_lt)
        have hUR_det : IsUnit ((toIntMat p U).map (Int.cast : ℤ → ℝ)).det := by
          have hdet : ((toIntMat p U).map (Int.cast : ℤ → ℝ)).det = ((toIntMat p U).det : ℝ) := by
            simpa using (RingHom.map_det (Int.castRingHom ℝ) (toIntMat p U)).symm
          rw [hdet]; exact hU_uni.2.map (Int.castRingHom ℝ)
        have hmul := congrArg (((toIntMat p U).map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ ·) hUR_mul
        rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hUR_det, one_mulVec,
          mulVec_mulVec, Matrix.nonsing_inv_mul _ hUR_det, one_mulVec] at hmul
      -- Cauchy–Schwarz on `inner ℝ bLast (embedG SG (yR - c))`
      set yR : Fin p → ℝ := fun i => (y i : ℝ)
      have hinner_yc : inner ℝ bLast (embedG SG (yR - c)) =
          ‖bLast‖ ^ 2 * (vLastR ⬝ᵥ (yR - c)) := by
        rw [show inner ℝ bLast (embedG SG (yR - c)) =
            inner ℝ (embedG SG gLast) (embedG SG (yR - c)) by rw [hgLast],
          inner_embedG hST hSS, dotProduct_mulVec, ← mulVec_transpose,
          show G0Rᵀ = G0R by rw [← hSS, Matrix.transpose_mul, hST], hG0_gLast, smul_dotProduct,
          smul_eq_mul]
      have hy_norm : ‖embedG SG (yR - c)‖ ^ 2 ≤ (M_H : ℝ) / (inp.scale : ℝ) := by
        rw [norm_sq_embedG hST hSS, hG0R_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [mem_ellipsoid] at hy
        calc _ ≤ (M_H : ℝ) / (inp.scale : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hy (div_pos hMHR hSR).le
          _ = (M_H : ℝ) / (inp.scale : ℝ) := mul_one _
      have hbLast_pos : 0 < ‖bLast‖ ^ 2 :=
        lt_trans (by positivity) hbLast_gt
      have hvy_sq : (vLastR ⬝ᵥ (yR - c)) ^ 2 ≤ (2 * (p : ℝ) * (2 : ℝ) ^ p) ^ 2 := by
        have hcs := abs_real_inner_le_norm bLast (embedG SG (yR - c))
        have hcs2 : (inner ℝ bLast (embedG SG (yR - c))) ^ 2 ≤
            ‖bLast‖ ^ 2 * ‖embedG SG (yR - c)‖ ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rw [hinner_yc, mul_pow] at hcs2
        have hcancel : ‖bLast‖ ^ 2 * (vLastR ⬝ᵥ (yR - c)) ^ 2 ≤ ‖embedG SG (yR - c)‖ ^ 2 := by
          have : ‖bLast‖ ^ 2 * (‖bLast‖ ^ 2 * (vLastR ⬝ᵥ (yR - c)) ^ 2) ≤
              ‖bLast‖ ^ 2 * ‖embedG SG (yR - c)‖ ^ 2 := by
            linarith only [hcs2, show (‖bLast‖ ^ 2) ^ 2 * (vLastR ⬝ᵥ (yR - c)) ^ 2 =
              ‖bLast‖ ^ 2 * (‖bLast‖ ^ 2 * (vLastR ⬝ᵥ (yR - c)) ^ 2) by ring]
          exact le_of_mul_le_mul_left this hbLast_pos
        have hle1 : (vLastR ⬝ᵥ (yR - c)) ^ 2 ≤ 4 * (p : ℝ) ^ 2 * (2 : ℝ) ^ p := by
          have h1 : (M_H : ℝ) / (inp.scale : ℝ) / (4 * (p : ℝ) ^ 2 * (2 : ℝ) ^ p) *
              (vLastR ⬝ᵥ (yR - c)) ^ 2 ≤ (M_H : ℝ) / (inp.scale : ℝ) := by
            calc _ ≤ ‖bLast‖ ^ 2 * (vLastR ⬝ᵥ (yR - c)) ^ 2 :=
                  mul_le_mul_of_nonneg_right hbLast_gt.le (sq_nonneg _)
              _ ≤ ‖embedG SG (yR - c)‖ ^ 2 := hcancel
              _ ≤ (M_H : ℝ) / (inp.scale : ℝ) := hy_norm
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
          have h2 : (M_H : ℝ) / (inp.scale : ℝ) * (vLastR ⬝ᵥ (yR - c)) ^ 2 ≤
              (M_H : ℝ) / (inp.scale : ℝ) * (4 * (p : ℝ) ^ 2 * (2 : ℝ) ^ p) := by
            linarith only [h1]
          exact le_of_mul_le_mul_left h2 (div_pos hMHR hSR)
        have h2p_ge : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
        calc (vLastR ⬝ᵥ (yR - c)) ^ 2 ≤ 4 * (p : ℝ) ^ 2 * (2 : ℝ) ^ p := hle1
          _ ≤ 4 * (p : ℝ) ^ 2 * ((2 : ℝ) ^ p * (2 : ℝ) ^ p) := by
              gcongr; exact le_mul_of_one_le_right (by positivity) h2p_ge
          _ = (2 * (p : ℝ) * (2 : ℝ) ^ p) ^ 2 := by ring
      have hvy_abs : |vLastR ⬝ᵥ (yR - c)| ≤ 2 * (p : ℝ) * (2 : ℝ) ^ p := by
        have h1 := sq_le_sq.mp hvy_sq
        rwa [abs_of_nonneg (a := 2 * (p : ℝ) * (2 : ℝ) ^ p) (by positivity)] at h1
      -- Relate `vLastR ⬝ᵥ c` to `wcFloor = intDivPos (dotProduct p w inp.center) inp.scale`
      have hwc_eq : ((ListMatrix.dotProduct p (V.getD (p - 1) []) inp.center : ℤ) : ℝ) /
          (inp.scale : ℝ) = vLastR ⬝ᵥ c := by
        rw [intDotProduct_eq]
        simp only [dotProduct, toIntVec_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, vLastR,
          toIntMat_apply, c, toRealVec_apply, rowEntry]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_div_assoc]
      have hdiv := intDivPos_real_bounds
        (ListMatrix.dotProduct p (V.getD (p - 1) []) inp.center) hS
      rw [hwc_eq] at hdiv
      have hvy_cast : ((toIntMat p V ⟨p - 1, by omega⟩ ⬝ᵥ y : ℤ) : ℝ) = vLastR ⬝ᵥ yR := by
        simp [dotProduct, vLastR, yR]
      have hvy_sub : vLastR ⬝ᵥ (yR - c) = vLastR ⬝ᵥ yR - vLastR ⬝ᵥ c := dotProduct_sub _ _ _
      rw [hvy_sub, abs_le] at hvy_abs
      have hloR : (out.kLo : ℝ) ≤ ((toIntMat p V ⟨p - 1, by omega⟩ ⬝ᵥ y : ℤ) : ℝ) := by
        simp only [out, latticeReduceAndRound_eq]
        push_cast
        rw [hvy_cast]
        linarith only [hdiv.2, hvy_abs.1]
      have hhiR : ((toIntMat p V ⟨p - 1, by omega⟩ ⬝ᵥ y : ℤ) : ℝ) ≤ (out.kHi : ℝ) := by
        simp only [out, latticeReduceAndRound_eq]
        push_cast
        rw [hvy_cast]
        linarith only [hdiv.1, hvy_abs.2]
      exact ⟨by exact_mod_cast hloR, by exact_mod_cast hhiR⟩
  -- Explicit linear-in-`(B_Q, B_c)` entry bounds for `U`, `V`, `kLo`, `kHi`
  have hQint_det : IsUnit ((toIntMat p inp.shape).map (Int.cast : ℤ → ℚ)).det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hQintR : ((toIntMat p inp.shape).map (Int.cast : ℤ → ℝ)) = (inp.scale : ℝ) • Q := by
      ext i j; simp [toIntMat_apply, Q, toRealMat_apply, mul_div_cancel₀ _ hSR.ne']
    have hpd' : ((toIntMat p inp.shape).map (Int.cast : ℤ → ℝ)).PosDef := by
      rw [hQintR]; exact hpd.smul hSR
    have hmap : ((toIntMat p inp.shape).map (Int.cast : ℤ → ℝ)) =
        (Rat.castHom ℝ).mapMatrix ((toIntMat p inp.shape).map (Int.cast : ℤ → ℚ)) := by
      ext i j; simp
    have hR0 : ((toIntMat p inp.shape).map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [hmap, ← RingHom.map_det (Rat.castHom ℝ), h0, map_zero]
    exact hpd'.det_pos.ne' hR0
  set B_inv := stageEntryBound p (p + 1) (2 ^ ((p + 2) * B_Q))
  have hQinv_bd := invertIntMatRat_entry_bounds p B_Q inp.shape hQint_det hQbd
  have hBinv_size : B_inv.size ≤ (p + 2) ^ 2 * (B_Q + 2) + 2 := by
    have h1 := size_stageEntryBound_le p (p + 1) (2 ^ ((p + 2) * B_Q))
    have hmin : min p (p + 1) = p := Nat.min_eq_left (Nat.le_succ p)
    rw [hmin] at h1
    have h2 : (p + 1).size ≤ p + 1 := Nat.size_le_self _
    have h3 : (2 ^ ((p + 2) * B_Q) + 1).size ≤ (p + 2) * B_Q + 2 := by
      have ha := Nat.size_add_le_max (2 ^ ((p + 2) * B_Q)) 1
      rw [Nat.size_pow, Nat.size_one] at ha; omega
    have h4 : (p + 1) * ((p + 1) + ((p + 2) * B_Q + 2)) ≤ (p + 2) ^ 2 * (B_Q + 2) := by
      have : (p + 2) ^ 2 * (B_Q + 2) =
          (p + 1) * ((p + 1) + ((p + 2) * B_Q + 2)) +
          ((p + 2) * B_Q + p * p + 4 * p + 5) := by ring
      omega
    have h5 : (p + 1) * ((p + 1).size + (2 ^ ((p + 2) * B_Q) + 1).size) ≤
        (p + 1) * ((p + 1) + ((p + 2) * B_Q + 2)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add h2 h3)
    dsimp only [B_inv]; omega
  have hMH_le : M_H ≤ B_inv ^ (p * p) := by
    have hprod_bound : ∀ (K : ℕ) (l : List ℕ), (∀ x ∈ l, x ≤ K) → natListProd l ≤ K ^ l.length := by
      intro K l hl
      rw [natListProd_eq]
      suffices ∀ (a : ℕ) (xs : List ℕ), (∀ x ∈ xs, x ≤ K) →
          xs.foldl (· * ·) a ≤ a * K ^ xs.length by
        simpa using this 1 l hl
      intro a xs hxs
      induction xs generalizing a with
      | nil => simp
      | cons x xs ih =>
        rw [List.foldl_cons, List.length_cons, pow_succ']
        refine (ih (a * x) fun y hy => hxs y (List.mem_cons_of_mem _ hy)).trans ?_
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a (hxs x List.mem_cons_self))
    have hrow_prod : ∀ i < p,
        natListProd ((List.range p).map fun j => ((Qinv.getD i []).getD j 0).den) ≤ B_inv ^ p := by
      intro i hi
      have h2 := hprod_bound B_inv
        ((List.range p).map fun j => ((Qinv.getD i []).getD j 0).den) fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
          exact (hQinv_bd i j hi (List.mem_range.mp hj)).2
      simpa using h2
    have h2 := hprod_bound (B_inv ^ p) ((List.range p).map fun i =>
      natListProd ((List.range p).map fun j => ((Qinv.getD i []).getD j 0).den)) fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact hrow_prod i (List.mem_range.mp hi)
    simpa [M_H, clearRatMatDenoms_eq, ← pow_mul] using h2
  have hdG_size : (diagAbsSum p G0).size ≤ (p + 2) ^ 4 * (B_Q + 3) + 10 := by
    have hG_ent : ∀ i < p, (rowEntry G0 i i).natAbs ≤ B_inv ^ (p * p + 1) := fun i hi => by
      simp only [G0, clearRatMatDenoms_eq]
      rw [rowEntry_tabulateTable_of_lt _ hi hi, Int.natAbs_mul, Int.natAbs_natCast]
      rw [pow_succ']
      exact Nat.mul_le_mul (hQinv_bd i i hi hi).1 ((Nat.div_le_self _ _).trans hMH_le)
    have hdiag_le : diagAbsSum p G0 ≤ (p + 1) * B_inv ^ (p * p + 1) := by
      rw [diagAbsSum_eq]; rw [natListSum_map_range]
      have hsum : ∑ i : Fin p, (rowEntry G0 i.val i.val).natAbs ≤ p * B_inv ^ (p * p + 1) := by
        calc _ ≤ ∑ _i : Fin p, B_inv ^ (p * p + 1) :=
              Finset.sum_le_sum fun i _ => hG_ent i.val i.isLt
          _ = p * B_inv ^ (p * p + 1) := by simp
      have h1B : 1 ≤ B_inv ^ (p * p + 1) := Nat.pow_pos (one_le_stageEntryBound _ _ _)
      have : (p + 1) * B_inv ^ (p * p + 1) =
          p * B_inv ^ (p * p + 1) + B_inv ^ (p * p + 1) := by ring
      omega
    have hs1 := (Nat.size_le_size hdiag_le).trans (Nat.size_mul_le _ _)
    have hs2 := Nat.size_pow_le B_inv (p * p + 1)
    rw [Nat.mul_comm] at hs2
    have hs3 : (p + 1).size ≤ p + 1 := Nat.size_le_self _
    have hmul_le : (p * p + 1) * B_inv.size ≤ (p + 2) ^ 2 * ((p + 2) ^ 2 * (B_Q + 2) + 2) :=
      Nat.mul_le_mul (by nlinarith) hBinv_size
    have halg : (p + 1) + (p + 2) ^ 2 * ((p + 2) ^ 2 * (B_Q + 2) + 2) + 2 ≤
        (p + 2) ^ 4 * (B_Q + 3) + 10 := by
      have h1 : (p + 2) ^ 2 * ((p + 2) ^ 2 * (B_Q + 2) + 2) =
          (p + 2) ^ 4 * (B_Q + 2) + 2 * (p + 2) ^ 2 := by ring
      have h2 : (p + 2) ^ 4 * (B_Q + 3) = (p + 2) ^ 4 * (B_Q + 2) + (p + 2) ^ 4 := by ring
      have h3 : (p + 1) + 2 * (p + 2) ^ 2 + 2 ≤ (p + 2) ^ 4 := by nlinarith
      omega
    omega
  have hdQ_size : (diagAbsSum p inp.shape).size ≤ p + B_Q + 3 := by
    have hdiag_le : diagAbsSum p inp.shape ≤ (p + 1) * 2 ^ B_Q := by
      rw [diagAbsSum_eq]; rw [natListSum_map_range]
      have hsum : ∑ i : Fin p, (rowEntry inp.shape i.val i.val).natAbs ≤ p * 2 ^ B_Q := by
        calc _ ≤ ∑ _i : Fin p, 2 ^ B_Q :=
              Finset.sum_le_sum fun i _ => hQbd i.val i.val i.isLt i.isLt
          _ = p * 2 ^ B_Q := by simp
      have h1 : 1 ≤ 2 ^ B_Q := Nat.one_le_two_pow
      have : (p + 1) * 2 ^ B_Q = p * 2 ^ B_Q + 2 ^ B_Q := by ring
      omega
    have hs1 := (Nat.size_le_size hdiag_le).trans (Nat.size_mul_le _ _)
    rw [Nat.size_pow] at hs1
    have hs2 : (p + 1).size ≤ p + 1 := Nat.size_le_self _
    omega
  set E_U := 4 * (p + 2) ^ 5 * (B_Q + 4) + 50
  have hlll_le : lllBoundExp p inp.shape G0 ≤ E_U := by
    rw [lllBoundExp_eq]
    have h1 : 3 * p * (diagAbsSum p G0).size ≤ 3 * p * ((p + 2) ^ 4 * (B_Q + 3) + 10) :=
      Nat.mul_le_mul_left _ hdG_size
    have h3p : 3 * p * ((p + 2) ^ 4 * (B_Q + 3)) ≤ 3 * (p + 2) ^ 5 * (B_Q + 3) := by
      have : 3 * (p + 2) ^ 5 * (B_Q + 3) = 3 * (p + 2) * ((p + 2) ^ 4 * (B_Q + 3)) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    have hp5_ge : 36 * p ≤ 4 * (p + 2) ^ 5 := by
      have hpow : (p + 2) ^ 5 = p ^ 5 + 10 * p ^ 4 + 40 * p ^ 3 + 80 * p ^ 2 + 80 * p + 32 := by
        ring
      omega
    have hBQ_le : B_Q ≤ (p + 2) ^ 5 * (B_Q + 3) := by
      have h1le : 1 ≤ (p + 2) ^ 5 := Nat.pow_pos (by omega)
      nlinarith only [h1le]
    have hdecomp : 4 * (p + 2) ^ 5 * (B_Q + 4) =
        3 * (p + 2) ^ 5 * (B_Q + 3) + (p + 2) ^ 5 * (B_Q + 3) + 4 * (p + 2) ^ 5 := by ring
    have hexp : 3 * p * ((p + 2) ^ 4 * (B_Q + 3) + 10) =
        3 * p * ((p + 2) ^ 4 * (B_Q + 3)) + 30 * p := by ring
    dsimp only [E_U]; omega
  have hU_entE : ∀ i j, i < p → j < p → (rowEntry U i j).natAbs ≤ 2 ^ E_U := fun i j hi hj =>
    (hU_ent i j hi hj).trans (Nat.pow_le_pow_right (by omega) hlll_le)
  have hU_detQ : IsUnit ((toIntMat p U).map (Int.cast : ℤ → ℚ)).det := by
    have hdet : ((toIntMat p U).map (Int.cast : ℤ → ℚ)).det = ((toIntMat p U).det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) (toIntMat p U)).symm
    rw [hdet]; exact hU_uni.2.map (Int.castRingHom ℚ)
  set B_V := stageEntryBound p (p + 1) (2 ^ ((p + 2) * E_U))
  have hUinv_bd := invertIntMatRat_entry_bounds p E_U U hU_detQ hU_entE
  set E_V := 5 * (p + 2) ^ 7 * (B_Q + 5) + 120
  have hBV_size : B_V.size ≤ E_V := by
    have h1 := size_stageEntryBound_le p (p + 1) (2 ^ ((p + 2) * E_U))
    have hmin : min p (p + 1) = p := Nat.min_eq_left (Nat.le_succ p)
    rw [hmin] at h1
    have h2 : (p + 1).size ≤ p + 1 := Nat.size_le_self _
    have h3 : (2 ^ ((p + 2) * E_U) + 1).size ≤ (p + 2) * E_U + 2 := by
      have ha := Nat.size_add_le_max (2 ^ ((p + 2) * E_U)) 1
      rw [Nat.size_pow, Nat.size_one] at ha; omega
    have h4 : (p + 1) * ((p + 1).size + (2 ^ ((p + 2) * E_U) + 1).size) ≤
        (p + 2) ^ 2 * (E_U + 2) := by
      have hm := Nat.mul_le_mul_left (p + 1) (Nat.add_le_add h2 h3)
      have hring : (p + 2) ^ 2 * (E_U + 2) =
          (p + 1) * ((p + 1) + ((p + 2) * E_U + 2)) +
          ((p + 2) * E_U + p * p + 4 * p + 5) := by ring
      omega
    have h5 : (p + 2) ^ 2 * (E_U + 2) + 2 ≤ E_V := by
      dsimp only [E_U, E_V]
      have hring1 : (p + 2) ^ 2 * (4 * (p + 2) ^ 5 * (B_Q + 4) + 50 + 2) =
          4 * (p + 2) ^ 7 * (B_Q + 4) + 52 * (p + 2) ^ 2 := by ring
      have hring2 : 5 * (p + 2) ^ 7 * (B_Q + 5) =
          4 * (p + 2) ^ 7 * (B_Q + 4) + (p + 2) ^ 7 * (B_Q + 4) + 5 * (p + 2) ^ 7 := by ring
      have h52 : 52 * (p + 2) ^ 2 ≤ 5 * (p + 2) ^ 7 := by
        have h32 : 32 ≤ (p + 2) ^ 5 := by
          have : 2 ^ 5 ≤ (p + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          omega
        have hfac : 5 * (p + 2) ^ 7 = (5 * (p + 2) ^ 5) * (p + 2) ^ 2 := by ring
        rw [hfac]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    dsimp only [B_V]; omega
  have hV_entE : ∀ i j, i < p → j < p → (rowEntry V i j).natAbs ≤ 2 ^ E_V := fun i j hi hj => by
    dsimp only [V]
    rw [rowEntry_tabulateTable_of_lt _ hi hj]
    exact (hUinv_bd j i hj hi).1.trans
      ((nat_le_two_pow_size B_V).trans (Nat.pow_le_pow_right (by omega) hBV_size))
  have hEU_le : E_U ≤ latticeEntryExp p B_Q B_c := by
    dsimp only [E_U, latticeEntryExp]
    have h1 : (p + 2) ^ 5 ≤ (p + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * (p + 2) ^ 5 * (B_Q + 4) ≤ 5 * (p + 2) ^ 7 * (B_Q + 5) := by
      calc 4 * (p + 2) ^ 5 * (B_Q + 4)
          ≤ 5 * (p + 2) ^ 7 * (B_Q + 4) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1)
        _ ≤ 5 * (p + 2) ^ 7 * (B_Q + 5) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hEV_le : E_V ≤ latticeEntryExp p B_Q B_c := by
    dsimp only [E_V, latticeEntryExp]; omega
  have hdot_le : (ListMatrix.dotProduct p (V.getD (p - 1) []) inp.center).natAbs ≤
      2 ^ (E_V + B_c + p) := by
    rw [intDotProduct_eq, dotProduct]
    have hsum : (∑ i : Fin p, toIntVec p (V.getD (p - 1) []) i * toIntVec p inp.center i).natAbs ≤
        ∑ i : Fin p, (toIntVec p (V.getD (p - 1) []) i * toIntVec p inp.center i).natAbs := by
      have hR : ((∑ i : Fin p,
          toIntVec p (V.getD (p - 1) []) i * toIntVec p inp.center i).natAbs : ℤ) ≤
          ∑ i : Fin p,
            ((toIntVec p (V.getD (p - 1) []) i * toIntVec p inp.center i).natAbs : ℤ) := by
        simp only [← Int.abs_eq_natAbs]
        exact Finset.abs_sum_le_sum_abs _ _
      exact_mod_cast hR
    have hterm : ∑ i : Fin p, (toIntVec p (V.getD (p - 1) []) i * toIntVec p inp.center i).natAbs ≤
        p * 2 ^ (E_V + B_c) := by
      calc _ ≤ ∑ _i : Fin p, 2 ^ (E_V + B_c) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Int.natAbs_mul, pow_add]
            exact Nat.mul_le_mul (hV_entE (p - 1) i.val (by omega) i.isLt) (hcbd i.val i.isLt)
        _ = p * 2 ^ (E_V + B_c) := by simp
    have hp2p : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
    calc _ ≤ p * 2 ^ (E_V + B_c) := hsum.trans hterm
      _ ≤ 2 ^ p * 2 ^ (E_V + B_c) := Nat.mul_le_mul_right _ hp2p
      _ = 2 ^ (E_V + B_c + p) := by rw [← pow_add, add_comm]
  have hwc_le : (intDivPos (ListMatrix.dotProduct p (V.getD (p - 1) []) inp.center)
      inp.scale).natAbs ≤ 2 ^ (E_V + B_c + p) + 1 :=
    (intDivPos_natAbs_le _ hS).trans (Nat.add_le_add_right hdot_le 1)
  have hrad_le : (((2 * p * 2 ^ p : ℕ) : ℤ)).natAbs ≤ 2 ^ (2 * p + 1) := by
    rw [Int.natAbs_natCast]
    have hp2p : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
    calc 2 * p * 2 ^ p ≤ 2 * 2 ^ p * 2 ^ p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hp2p)
      _ = 2 ^ (2 * p + 1) := by rw [mul_assoc, ← pow_add, ← two_mul, ← pow_succ']
  have hcomb : (2 ^ (E_V + B_c + p) + 1) + 2 ^ (2 * p + 1) + 1 ≤
      2 ^ latticeEntryExp p B_Q B_c := by
    set E := latticeEntryExp p B_Q B_c
    have h1 : E_V + B_c + p + 2 ≤ E := by dsimp only [E, E_V, latticeEntryExp]; omega
    have h2 : 2 * p + 1 + 2 ≤ E := by dsimp only [E, latticeEntryExp]; omega
    have ha : 2 ^ (E_V + B_c + p) ≤ 2 ^ (E - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hb : 2 ^ (2 * p + 1) ≤ 2 ^ (E - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hc : 2 ≤ 2 ^ (E - 2) := by
      have : 1 ≤ E - 2 := by omega
      exact (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) this)
    have h4 : 2 ^ E = 4 * 2 ^ (E - 2) := by
      conv_lhs => rw [show E = (E - 2) + 2 by omega]
      rw [pow_add]; ring
    omega
  have hkLo_bd : out.kLo.natAbs ≤ 2 ^ latticeEntryExp p B_Q B_c := by
    change (intDivPos (ListMatrix.dotProduct p (V.getD (p - 1) []) inp.center) inp.scale -
      ((2 * p * 2 ^ p : ℕ) : ℤ)).natAbs ≤ 2 ^ latticeEntryExp p B_Q B_c
    have htri := Int.natAbs_sub_le
      (intDivPos (ListMatrix.dotProduct p (V.getD (p - 1) []) inp.center) inp.scale)
      ((2 * p * 2 ^ p : ℕ) : ℤ)
    omega
  have hkHi_bd : out.kHi.natAbs ≤ 2 ^ latticeEntryExp p B_Q B_c := by
    change (intDivPos (ListMatrix.dotProduct p (V.getD (p - 1) []) inp.center) inp.scale +
      ((2 * p * 2 ^ p : ℕ) : ℤ) + 1).natAbs ≤ 2 ^ latticeEntryExp p B_Q B_c
    have h1 := Int.natAbs_add_le
      (intDivPos (ListMatrix.dotProduct p (V.getD (p - 1) []) inp.center) inp.scale +
        ((2 * p * 2 ^ p : ℕ) : ℤ)) 1
    have h2 := Int.natAbs_add_le
      (intDivPos (ListMatrix.dotProduct p (V.getD (p - 1) []) inp.center) inp.scale)
      ((2 * p * 2 ^ p : ℕ) : ℤ)
    omega
  exact ⟨hz_len, hU_uni, hV_sh, hUVT, hUTV, hk_diff, htri,
    fun i j hi hj => (hU_entE i j hi hj).trans (Nat.pow_le_pow_right (by omega) hEU_le),
    fun i j hi hj => (hV_entE i j hi hj).trans (Nat.pow_le_pow_right (by omega) hEV_le),
    hkLo_bd, hkHi_bd⟩

end Papers.arxiv_2410_14272
