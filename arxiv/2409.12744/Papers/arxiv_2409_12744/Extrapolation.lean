module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2409_12744.SeqExtrapolation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.ClosedForm


/-!
# Conditional Sampling Extrapolation (`t:extrapolation`, `sec_preliminaries.tex:71`)
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
  Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

private lemma swapD_polySamplable {D : ℕ → PMF (List Bool × List Bool)}
    (hD : PolySamplablePair D) :
    PolySamplable (fun n => (D n).map fun xy => xy.2 ++ xy.1) (fun n => 2 * n) := by
  refine ⟨by fun_prop, fun n z hz => ?_, ?_⟩
  · rw [PMF.mem_support_map_iff] at hz
    rcases hz with ⟨xy, hxy, rfl⟩
    have := hD.support_len n xy hxy
    simp [this.1, this.2]; omega
  · obtain ⟨sample, hs_ppt, hs_eval⟩ := hD.exists_sampler
    refine ⟨fun n => (fun xy => xy.2 ++ xy.1) <$> sample n, ?_, fun n => by
      simp [ProbComp.eval_map, hs_eval n]⟩
    exact hs_ppt.map (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.snd encBits encBits) (ComputableInPolyTime.fst encBits encBits))

private lemma markov_nextBit_to_pairCond {D : ℕ → PMF (List Bool × List Bool)} {n : ℕ}
    (hD_len : ∀ xy ∈ (D n).support, xy.1.length = n ∧ xy.2.length = n)
    (ExtBit : List Bool × ℕ → ProbComp Bool) (M : ℕ)
    {η δ₀ δ η' : ℝ} (hη_nn : 0 ≤ η) (hδ₀_nn : 0 ≤ δ₀) (hδ_pos : 0 < δ)
    (hgood : 1 - δ₀ ≤
      (((D n).map fun xy =>
        decide (∀ i < 2 * n,
          dist (ProbComp.eval (ExtBit ((xy.2 ++ xy.1).take i, M)))
            (nextBitDist ((D n).map fun ab => ab.2 ++ ab.1)
              ((xy.2 ++ xy.1).take i)) ≤ η)) true).toReal)
    (hε_bd : ∀ errProb ≤ δ₀ / δ, (n : ℝ) * (η + errProb) ≤ η') :
    1 - δ ≤
      ((((D n).map Prod.snd).map fun y =>
        decide (tvDistList n (ProbComp.eval (seqExt ExtBit y M n []))
          (pairCondDist (D n) y n) ≤ η')) true).toReal := by
  let swapD : PMF (List Bool) := (D n).map fun ab => ab.2 ++ ab.1
  let margY : PMF (List Bool) := (D n).map Prod.snd
  let goodXY : List Bool × List Bool → Bool := fun xy =>
    decide (∀ i < 2 * n,
      dist (ProbComp.eval (ExtBit ((xy.2 ++ xy.1).take i, M)))
        (nextBitDist swapD ((xy.2 ++ xy.1).take i)) ≤ η)
  let badXY : List Bool × List Bool → Bool := fun xy => !goodXY xy
  have hbad_le : (((D n).map badXY) true).toReal ≤ δ₀ := by
    have hcomp := Probability.PMF.map_not_true (D n) goodXY
    have hcomp_real : (((D n).map badXY) true).toReal = 1 - (((D n).map goodXY) true).toReal := by
      change (((D n).map fun xy => !goodXY xy) true).toReal = _
      rw [hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
        ENNReal.toReal_one]
    linarith
  let condFail : List Bool → ℝ := fun y =>
    ∑' x : List Bool, (pairCondDist (D n) y n x).toReal * if badXY (x, y) = true then 1 else 0
  have hbadXY_tsum :
      (((D n).map badXY) true).toReal =
        ∑' xy : List Bool × List Bool,
          (D n xy).toReal * if badXY xy = true then 1 else 0 := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun _ => by
      split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
    refine tsum_congr fun xy => ?_
    by_cases hb : badXY xy = true <;> simp [hb]
  let suppY : Finset (List Bool) :=
    (Finset.univ : Finset (BitString n)).image fun y => List.ofFn y
  have hsuppY : margY.support ⊆ (suppY : Set (List Bool)) := by
    intro y hy
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨xy, hxy, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨BitString.ofList n xy.2, Finset.mem_univ _,
      BitString.ofFn_ofList (hD_len xy hxy).2⟩)
  have hsuppD : (D n).support ⊆
      ((Finset.univ : Finset (BitString n × BitString n)).image fun ab =>
        (List.ofFn ab.1, List.ofFn ab.2) : Finset (List Bool × List Bool)) := by
    intro xy hxy
    have hl := hD_len xy hxy
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(BitString.ofList n xy.1, BitString.ofList n xy.2), Finset.mem_univ _,
        Prod.ext (BitString.ofFn_ofList hl.1) (BitString.ofFn_ofList hl.2)⟩)
  let allXY : Finset (List Bool × List Bool) :=
    (Finset.univ : Finset (BitString n × BitString n)).image fun ab =>
      (List.ofFn ab.1, List.ofFn ab.2)
  have hsum_condFail : ∑ y ∈ suppY, (margY y).toReal * condFail y =
      (((D n).map badXY) true).toReal := by
    rw [hbadXY_tsum]
    have hper_y : ∀ y ∈ suppY,
        (margY y).toReal * condFail y =
          ∑' x : List Bool, (D n (x, y)).toReal * if badXY (x, y) = true then 1 else 0 := by
      intro y _
      dsimp only [condFail]
      rw [← tsum_mul_left]
      refine tsum_congr fun x => ?_
      by_cases hy : y ∈ margY.support
      · have heq := pairCondDist_apply_toReal (n := n) hy x
        have hm_pos : 0 < (margY y).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hy) (PMF.apply_ne_top _ _)
        rw [heq]
        rw [pairCondProb_eq]
        change (margY y).toReal * ((D n (x, y)).toReal / (margY y).toReal * _) = _
        have hmul : (margY y).toReal * ((D n (x, y)).toReal / (margY y).toReal) =
            (D n (x, y)).toReal := mul_div_cancel₀ _ hm_pos.ne'
        calc (margY y).toReal * ((D n (x, y)).toReal / (margY y).toReal *
                if badXY (x, y) = true then 1 else 0)
            = ((margY y).toReal * ((D n (x, y)).toReal / (margY y).toReal)) *
                if badXY (x, y) = true then 1 else 0 := by ring
          _ = (D n (x, y)).toReal * if badXY (x, y) = true then 1 else 0 := by rw [hmul]
      · have hm0 : (margY y).toReal = 0 := by
          rw [(PMF.apply_eq_zero_iff _ _).mpr hy, ENNReal.toReal_zero]
        have hd0 : (D n (x, y)).toReal = 0 := by
          have hnot : (x, y) ∉ (D n).support := fun h =>
            hy ((PMF.mem_support_map_iff _ _ _).mpr ⟨(x, y), h, rfl⟩)
          rw [(PMF.apply_eq_zero_iff _ _).mpr hnot, ENNReal.toReal_zero]
        simp [hm0, hd0]
    rw [Finset.sum_congr rfl hper_y]
    have hsupp_allXY : ∀ xy ∉ allXY, (D n xy).toReal * (if badXY xy = true then 1 else 0) = 0 := by
      intro xy hxy
      have hnot : xy ∉ (D n).support := fun h => hxy (hsuppD h)
      rw [(PMF.apply_eq_zero_iff _ _).mpr hnot, ENNReal.toReal_zero, zero_mul]
    rw [tsum_eq_sum (fun xy hxy => hsupp_allXY xy hxy)]
    have hper_y_fin : ∀ y ∈ suppY,
        (∑' x : List Bool, (D n (x, y)).toReal * if badXY (x, y) = true then 1 else 0) =
        ∑ x ∈ ((Finset.univ : Finset (BitString n)).image fun x => List.ofFn x),
          (D n (x, y)).toReal * if badXY (x, y) = true then 1 else 0 := by
      intro y _
      refine tsum_eq_sum fun x hx => ?_
      have hnot : (x, y) ∉ (D n).support := fun h => by
        apply hx
        exact Finset.mem_image.mpr ⟨BitString.ofList n x, Finset.mem_univ _,
          BitString.ofFn_ofList (hD_len _ h).1⟩
      rw [(PMF.apply_eq_zero_iff _ _).mpr hnot, ENNReal.toReal_zero, zero_mul]
    rw [Finset.sum_congr rfl hper_y_fin]
    have hbij : ∑ y ∈ suppY,
        ∑ x ∈ ((Finset.univ : Finset (BitString n)).image fun x => List.ofFn x),
          (D n (x, y)).toReal * (if badXY (x, y) = true then 1 else 0) =
        ∑ xy ∈ allXY, (D n xy).toReal * if badXY xy = true then 1 else 0 := by
      have himg_xy : allXY = (Finset.univ : Finset (BitString n × BitString n)).map
          ⟨fun ab => (List.ofFn ab.1, List.ofFn ab.2),
            fun _ _ h => Prod.ext (List.ofFn_injective (congrArg Prod.fst h))
              (List.ofFn_injective (congrArg Prod.snd h))⟩ := by
        ext p
        simp only [allXY, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
        rfl
      rw [himg_xy, Finset.sum_map, Fintype.sum_prod_type]
      simp only [suppY]
      rw [Finset.sum_image (fun a _ b _ h => List.ofFn_injective h)]
      simp_rw [Finset.sum_image (fun a _ b _ h => List.ofFn_injective h)]
      exact Finset.sum_comm
    exact hbij
  let thresh := δ₀ / δ
  let badY : Finset (List Bool) := suppY.filter fun y => thresh < condFail y
  have hbadY_weight : ∑ y ∈ badY, (margY y).toReal ≤ δ := by
    by_cases hδ₀ : δ₀ = 0
    · have hbad_empty : ∀ y ∈ badY, (margY y).toReal = 0 := by
        intro y hy
        have hgt := (Finset.mem_filter.mp hy).2
        have hsum_zero : ∑ y' ∈ suppY, (margY y').toReal * condFail y' = 0 := by
          have := hsum_condFail
          have hnn : 0 ≤ ∑ y' ∈ suppY, (margY y').toReal * condFail y' :=
            Finset.sum_nonneg fun y' _ => mul_nonneg ENNReal.toReal_nonneg
              (tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
          linarith
        by_contra hnz
        have hpos_my : 0 < (margY y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hnz)
        have hterm_pos : 0 < (margY y).toReal * condFail y := by
          have : 0 < condFail y := by
            dsimp only [thresh] at hgt
            rw [hδ₀, zero_div] at hgt
            exact hgt
          exact mul_pos hpos_my this
        have hle_sum : (margY y).toReal * condFail y ≤
            ∑ y' ∈ suppY, (margY y').toReal * condFail y' :=
          Finset.single_le_sum (f := fun y' => (margY y').toReal * condFail y')
            (fun y' _ => mul_nonneg ENNReal.toReal_nonneg
              (tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)))
            (Finset.filter_subset _ _ hy)
        linarith
      calc ∑ y ∈ badY, (margY y).toReal = 0 := Finset.sum_eq_zero hbad_empty
        _ ≤ δ := hδ_pos.le
    · have hδ₀_pos : 0 < δ₀ := lt_of_le_of_ne hδ₀_nn (Ne.symm hδ₀)
      have hthresh_pos : 0 < thresh := div_pos hδ₀_pos hδ_pos
      have h1 : thresh * ∑ y ∈ badY, (margY y).toReal ≤
        ∑ y ∈ suppY, (margY y).toReal * condFail y := by
        rw [Finset.mul_sum]
        calc ∑ y ∈ badY, thresh * (margY y).toReal
            ≤ ∑ y ∈ badY, (margY y).toReal * condFail y := by
              refine Finset.sum_le_sum fun y hy => ?_
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hy).2.le ENNReal.toReal_nonneg
          _ ≤ ∑ y ∈ suppY, (margY y).toReal * condFail y :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                mul_nonneg ENNReal.toReal_nonneg
                  (tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
                    (by split_ifs <;> norm_num))
      have h2 : thresh * ∑ y ∈ badY, (margY y).toReal ≤ δ₀ := h1.trans (hsum_condFail ▸ hbad_le)
      calc ∑ y ∈ badY, (margY y).toReal ≤ δ₀ / thresh := (le_div_iff₀' hthresh_pos).mpr h2
        _ = δ := by dsimp [thresh]; field_simp [hδ₀_pos.ne', hδ_pos.ne']
  have hgood_on_compl : ∀ y ∈ suppY, y ∈ margY.support → y ∉ badY →
      tvDistList n (ProbComp.eval (seqExt ExtBit y M n [])) (pairCondDist (D n) y n) ≤ η' := by
    intro y _ hy_supp hy_not
    have hy_len : y.length = n := by
      rw [PMF.mem_support_map_iff] at hy_supp
      rcases hy_supp with ⟨xy, hxy, rfl⟩
      exact (hD_len xy hxy).2
    have herr_le : condFail y ≤ δ₀ / δ := by
      by_contra hlt
      exact hy_not (Finset.mem_filter.mpr ⟨by exact hsuppY hy_supp, not_le.mp hlt⟩)
    have hseq := tvDistList_seqExt_cond_expect_le hD_len ExtBit M hy_supp
    have hsumm_ind : Summable fun x : List Bool =>
        (pairCondDist (D n) y n x).toReal * if badXY (x, y) = true then 1 else 0 :=
      Summable.of_nonneg_of_le
        (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        (fun x => (mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num :
            (if badXY (x, y) = true then (1 : ℝ) else 0) ≤ 1)
          ENNReal.toReal_nonneg).trans_eq (mul_one _))
        (Cslib.Probability.PMF.summable_toReal (pairCondDist (D n) y n))
    have hper_k : ∀ k : Fin n,
        (∑' x : List Bool, (pairCondDist (D n) y n x).toReal *
          dist (ProbComp.eval (ExtBit (y ++ x.take k.1, M)))
            (nextBitDist swapD (y ++ x.take k.1))) ≤ η + condFail y := by
      intro k
      have hsum_bd :
          ∑' x : List Bool, (pairCondDist (D n) y n x).toReal *
            dist (ProbComp.eval (ExtBit (y ++ x.take k.1, M)))
              (nextBitDist swapD (y ++ x.take k.1)) ≤
          ∑' x : List Bool,
            ((pairCondDist (D n) y n x).toReal * η +
              (pairCondDist (D n) y n x).toReal * if badXY (x, y) = true then 1 else 0) := by
        refine Summable.tsum_le_tsum ?_ ?_ ?_
        · intro x
          by_cases hx : x ∈ (pairCondDist (D n) y n).support
          · have hx_len : x.length = n := by
              obtain ⟨ab, hab_supp, _, rfl⟩ :=
                mem_support_pairCondDist_of_mem_snd hy_supp hx
              exact (hD_len ab hab_supp).1
            by_cases hb : badXY (x, y) = true
            · simp only [hb, ↓reduceIte, mul_one]
              have hd1 : dist (ProbComp.eval (ExtBit (y ++ x.take k.1, M)))
                  (nextBitDist swapD (y ++ x.take k.1)) ≤ 1 := PMF.dist_le_one _ _
              have hle1 : (pairCondDist (D n) y n x).toReal *
                  dist (ProbComp.eval (ExtBit (y ++ x.take k.1, M)))
                    (nextBitDist swapD (y ++ x.take k.1)) ≤
                  (pairCondDist (D n) y n x).toReal * 1 :=
                mul_le_mul_of_nonneg_left hd1 ENNReal.toReal_nonneg
              have hnn : 0 ≤ (pairCondDist (D n) y n x).toReal * η :=
                mul_nonneg ENNReal.toReal_nonneg hη_nn
              linarith
            · have hg : goodXY (x, y) = true := by
                dsimp only [badXY] at hb
                cases hc : goodXY (x, y) <;> simp_all
              have hall := of_decide_eq_true hg
              have hnk := hall (n + k.1) (by omega)
              have htake_eq : (y ++ x).take (n + k.1) = y ++ x.take k.1 := by
                rw [List.take_append, List.take_of_length_le (by omega : y.length ≤ n + k.1),
                  hy_len, Nat.add_sub_cancel_left]
              rw [htake_eq] at hnk
              have hb_f : (if badXY (x, y) = true then (1 : ℝ) else 0) = 0 := by simp [hb]
              rw [hb_f, mul_zero, add_zero]
              exact mul_le_mul_of_nonneg_left hnk ENNReal.toReal_nonneg
          · have hzero : (pairCondDist (D n) y n x).toReal = 0 := by
              rw [(PMF.apply_eq_zero_iff _ _).mpr hx, ENNReal.toReal_zero]
            simp [hzero]
        · refine Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg dist_nonneg)
            (fun x => (mul_le_mul_of_nonneg_left (PMF.dist_le_one _ _)
              ENNReal.toReal_nonneg).trans_eq (mul_one _))
            (Cslib.Probability.PMF.summable_toReal (pairCondDist (D n) y n))
        · exact ((Cslib.Probability.PMF.summable_toReal (pairCondDist (D n) y n)).mul_right η).add
            hsumm_ind
      rw [Summable.tsum_add ((Cslib.Probability.PMF.summable_toReal _).mul_right η)
        hsumm_ind] at hsum_bd
      have htsum_one : ∑' x : List Bool, (pairCondDist (D n) y n x).toReal = 1 :=
        Cslib.Probability.PMF.tsum_toReal (pairCondDist (D n) y n)
      have htsum1 : ∑' x : List Bool, (pairCondDist (D n) y n x).toReal * η = η := by
        rw [tsum_mul_right, htsum_one, one_mul]
      rw [htsum1] at hsum_bd
      exact hsum_bd
    calc tvDistList n (ProbComp.eval (seqExt ExtBit y M n [])) (pairCondDist (D n) y n)
        ≤ ∑ _k : Fin n, (η + condFail y) := hseq.trans (Finset.sum_le_sum fun k _ => hper_k k)
      _ = (n : ℝ) * (η + condFail y) := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      _ ≤ η' := hε_bd (condFail y) herr_le
  let goodPred : List Bool → Bool := fun y =>
    decide (tvDistList n (ProbComp.eval (seqExt ExtBit y M n [])) (pairCondDist (D n) y n) ≤ η')
  have hcomp := Probability.PMF.map_not_true margY goodPred
  have hfalse_le : (((margY.map fun y => !goodPred y) true).toReal) ≤ δ := by
    rw [PMF.map_apply,
      ENNReal.tsum_toReal_eq (fun _ => by
        split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
    have hsupp_bad : ∀ y ∉ badY,
        ((if true = !goodPred y then margY y else 0).toReal) = 0 := by
      intro y hy
      by_cases hm : y ∈ margY.support
      · have hgood := hgood_on_compl y (hsuppY hm) hm hy
        have hg : goodPred y = true := decide_eq_true hgood
        simp [hg]
      · have h0 : margY y = 0 := (PMF.apply_eq_zero_iff _ _).mpr hm
        simp [h0]
    rw [tsum_eq_sum (s := badY) fun y hy => by convert hsupp_bad y hy]
    exact (Finset.sum_le_sum fun y _ => by
      split_ifs <;> simp [ENNReal.toReal_nonneg]).trans hbadY_weight
  have hcomp_real :
      (((margY.map fun y => !goodPred y) true).toReal) =
        1 - ((margY.map goodPred) true).toReal := by
    rw [hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  rw [hcomp_real] at hfalse_le
  change _ ≤ ((margY.map goodPred) true).toReal
  linarith

/-- **Theorem (`t:extrapolation`, `sec_preliminaries.tex:71`, IO OWF non-existence)**:
if standard (a.e.) one-way functions do not exist, then for every `PolySamplablePair D` and all
`(εInv, δInv : ℕ)`, there exists a uniform PPT conditional sampler `Ext` that samples within
statistical distance `≤ 1 / (εInv + 1)` of `D_n(· | y)` for at least `1 - 1 / (δInv + 1)` fraction
of `y ~ D_n^{(2)}` infinitely often. -/
theorem thm_extrapolation_io
    (hnoOWF : ¬ ∃ F : List Bool → List Bool, OneWay F)
    {D : ℕ → PMF (List Bool × List Bool)} (hD : PolySamplablePair D)
    (εInv δInv : ℕ) :
    ∃ Ext : (List Bool × ℕ) × ℕ → ProbComp (List Bool),
      IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits Ext ∧
      ∃ᶠ n in atTop,
        1 - 1 / ((δInv + 1 : ℕ) : ℝ) ≤
          ((((D n).map Prod.snd).map fun y =>
            decide (tvDistList n (ProbComp.eval (Ext ((y, εInv), δInv)))
              (pairCondDist (D n) y n) ≤ 1 / ((εInv + 1 : ℕ) : ℝ))) true).toReal := by
  let swapD : ℕ → PMF (List Bool) := fun n => (D n).map fun xy => xy.2 ++ xy.1
  let pErr : Polynomial ℕ :=
    Polynomial.C (4 * (εInv + 1) ^ 2 * (δInv + 1) ^ 2) * (Polynomial.X + 1) ^ 2
  have hpErr : ∀ n, 0 < pErr.eval n := fun n => by simp [pErr]
  obtain ⟨ExtBit, hExtBit_ppt, hfreq⟩ :=
    thm_nextBitExtrapolation_io hnoOWF (swapD_polySamplable hD) hpErr
  let Ext : (List Bool × ℕ) × ℕ → ProbComp (List Bool) := fun p =>
    seqExt ExtBit p.1.1 p.1.1.length p.1.1.length []
  have hExt_ppt : IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits Ext := by
    let EIn := encPair (encPair encBits encUnary) encUnary
    have hy : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.1) EIn encBits := by fun_prop
    have hk : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.1.length) EIn encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp hy
    exact isPPTOn_seqExt hExtBit_ppt hy hk hk fun p => by
      simp [encBits_apply]
  refine ⟨Ext, hExt_ppt, ?_⟩
  refine hfreq.mono fun n hn => ?_
  have hgood' : 1 - 1 / ((pErr.eval n : ℕ) : ℝ) ≤
      (((D n).map fun xy =>
        decide (∀ i < 2 * n,
          dist (ProbComp.eval (ExtBit ((xy.2 ++ xy.1).take i, n)))
            (nextBitDist ((D n).map fun ab => ab.2 ++ ab.1) ((xy.2 ++ xy.1).take i)) ≤
              1 / ((pErr.eval n : ℕ) : ℝ))) true).toReal := by
    simpa [swapD, PMF.map_comp, Function.comp_def] using hn
  have hm := markov_nextBit_to_pairCond (hD.support_len n) ExtBit n
    (η := 1 / ((pErr.eval n : ℕ) : ℝ)) (δ₀ := 1 / ((pErr.eval n : ℕ) : ℝ))
    (δ := 1 / ((δInv + 1 : ℕ) : ℝ)) (η' := 1 / ((εInv + 1 : ℕ) : ℝ))
    (by positivity) (by positivity) (by positivity) hgood'
    (fun err herr => by
      have hp_eq : ((pErr.eval n : ℕ) : ℝ) =
          4 * ((εInv + 1 : ℕ) : ℝ) ^ 2 * ((δInv + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        simp only [pErr, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        push_cast; ring
      have hdiv_le : (1 / ((pErr.eval n : ℕ) : ℝ)) / (1 / ((δInv + 1 : ℕ) : ℝ)) ≤
          1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        rw [hp_eq]
        have hpos1 : (0 : ℝ) < (εInv + 1 : ℕ) := by positivity
        have hpos2 : (0 : ℝ) < (δInv + 1 : ℕ) := by positivity
        have hpos3 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hrhs : (1 : ℝ) / (4 * ((εInv + 1 : ℕ) : ℝ) ^ 2 * ((δInv + 1 : ℕ) : ℝ) ^ 2 *
              ((n + 1 : ℕ) : ℝ) ^ 2) / (1 / ((δInv + 1 : ℕ) : ℝ)) =
            ((δInv + 1 : ℕ) : ℝ) /
              (4 * ((εInv + 1 : ℕ) : ℝ) ^ 2 * ((δInv + 1 : ℕ) : ℝ) ^ 2 *
                ((n + 1 : ℕ) : ℝ) ^ 2) := by
          field_simp
        rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast (show (δInv + 1) * (2 * (εInv + 1) * (n + 1)) ≤
            1 * (4 * (εInv + 1) ^ 2 * (δInv + 1) ^ 2 * (n + 1) ^ 2) by
          have hsq1 : εInv + 1 ≤ (εInv + 1) ^ 2 := Nat.le_self_pow (by omega) _
          have hsq2 : δInv + 1 ≤ (δInv + 1) ^ 2 := Nat.le_self_pow (by omega) _
          have hsq3 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by omega) _
          nlinarith [mul_le_mul hsq1 (mul_le_mul hsq2 hsq3 (by omega) (by omega))
            (by omega) (by omega)])
      have hη_le : 1 / ((pErr.eval n : ℕ) : ℝ) ≤
          1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        rw [hp_eq]
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (show 2 * (εInv + 1) * (n + 1) ≤
            4 * (εInv + 1) ^ 2 * (δInv + 1) ^ 2 * (n + 1) ^ 2 by
          have hsq1 : εInv + 1 ≤ (εInv + 1) ^ 2 := Nat.le_self_pow (by omega) _
          have h1d : 1 ≤ (δInv + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
          have hsq3 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by omega) _
          nlinarith [mul_le_mul hsq1 (mul_le_mul h1d hsq3 (by omega) (by omega))
            (by omega) (by omega)])
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      calc (n : ℝ) * (1 / ((pErr.eval n : ℕ) : ℝ) + err)
          ≤ (n : ℝ) *
              (1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) +
                1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add hη_le (herr.trans hdiv_le)) (Nat.cast_nonneg n)
        _ ≤ ((n + 1 : ℕ) : ℝ) *
              (1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) +
                1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hn_le (by positivity)
        _ = 1 / ((εInv + 1 : ℕ) : ℝ) := by
            have hpos3 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hpos1 : ((εInv + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hpos1, hpos3]; ring)
  have heq :
      ((D n).map Prod.snd).map (fun y =>
        decide (tvDistList n (ProbComp.eval (seqExt ExtBit y n n []))
          (pairCondDist (D n) y n) ≤ 1 / ((εInv + 1 : ℕ) : ℝ))) =
      ((D n).map Prod.snd).map (fun y =>
        decide (tvDistList n (ProbComp.eval (Ext ((y, εInv), δInv)))
          (pairCondDist (D n) y n) ≤ 1 / ((εInv + 1 : ℕ) : ℝ))) := by
    refine Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
    have hy_len : y.length = n := by
      rw [PMF.mem_support_map_iff] at hy
      rcases hy with ⟨xy, hxy, rfl⟩
      exact (hD.support_len n xy hxy).2
    simp [Ext, hy_len]
  simpa only [heq] using hm

/-- **Theorem (`t:extrapolation`, `sec_preliminaries.tex:71`, a.e. OWF non-existence)**:
if infinitely-often one-way functions do not exist, then for every `PolySamplablePair D`, there
exists a single uniform PPT conditional sampler `Ext` such that for all `εInv, δInv, n ∈ ℕ`, `Ext`
samples within `1 / (εInv + 1)` statistical distance of `D_n(· | y)` for at least
`1 - 1 / (δInv + 1)` fraction of `y ~ D_n^{(2)}`. -/
theorem thm_extrapolation_ae
    (hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F)
    {D : ℕ → PMF (List Bool × List Bool)} (hD : PolySamplablePair D) :
    ∃ Ext : (List Bool × ℕ) × ℕ → ProbComp (List Bool),
      IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits Ext ∧
      ∀ εInv δInv n : ℕ,
        1 - 1 / ((δInv + 1 : ℕ) : ℝ) ≤
          ((((D n).map Prod.snd).map fun y =>
            decide (tvDistList n (ProbComp.eval (Ext ((y, εInv), δInv)))
              (pairCondDist (D n) y n) ≤ 1 / ((εInv + 1 : ℕ) : ℝ))) true).toReal := by
  let D' : ℕ → PMF (List Bool) := fun M => (D M.unpair.1).map fun xy => xy.2 ++ xy.1
  let ℓ' : ℕ → ℕ := fun M => 2 * M.unpair.1
  have hD' : PolySamplable D' ℓ' := by
    obtain ⟨sample, hs_ppt, hs_eval⟩ := hD.exists_sampler
    refine ⟨by fun_prop, fun M z hz => ?_, ?_⟩
    · rw [PMF.mem_support_map_iff] at hz
      rcases hz with ⟨xy, hxy, rfl⟩
      have := hD.support_len M.unpair.1 xy hxy
      simp [ℓ', this.1, this.2]; omega
    · refine ⟨fun M => (fun xy => xy.2 ++ xy.1) <$> sample M.unpair.1, ?_, fun M => by
        simp [D', ProbComp.eval_map, hs_eval M.unpair.1]⟩
      exact (hs_ppt.preprocess
        ((ComputableInPolyTime.fst encUnary encUnary).comp ComputableInPolyTime.unary_unpair)).map
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.snd encBits encBits) (ComputableInPolyTime.fst encBits encBits))
  let pErr : Polynomial ℕ := Polynomial.C 4 * (Polynomial.X + 1) ^ 6
  have hpErr : ∀ M, 0 < pErr.eval M := fun M => by simp [pErr]
  obtain ⟨ExtBit, hExtBit_ppt, hall⟩ := thm_nextBitExtrapolation_ae hnoIO hD' hpErr
  let Ext : (List Bool × ℕ) × ℕ → ProbComp (List Bool) := fun p =>
    seqExt ExtBit p.1.1 (Nat.pair p.1.1.length (Nat.pair p.1.2 p.2)) p.1.1.length []
  have hExt_ppt : IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits Ext := by
    let EIn := encPair (encPair encBits encUnary) encUnary
    have hy : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.1) EIn encBits := by fun_prop
    have hk : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.1.length) EIn encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp hy
    have he : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.2) EIn encUnary := by
      fun_prop
    have hd : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.2) EIn encUnary := by fun_prop
    have hm : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ => Nat.pair p.1.1.length (Nat.pair p.1.2 p.2))
        EIn encUnary := by
      have hpair_cpt : ∀ {f g : ((List Bool × ℕ) × ℕ) → ℕ},
          ComputableInPolyTime f EIn encUnary → ComputableInPolyTime g EIn encUnary →
          ComputableInPolyTime (fun p => Nat.pair (f p) (g p)) EIn encUnary := by
        intro f g hf hg
        unfold Nat.pair
        exact (ComputableInPolyTime.unary_lt' hf hg).ite_decide
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hg hg) hf)
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hf hf) hf) hg)
      exact hpair_cpt hk (hpair_cpt he hd)
    exact isPPTOn_seqExt hExtBit_ppt hy hk hm fun p => by simp [encBits_apply]
  refine ⟨Ext, hExt_ppt, fun εInv δInv n => ?_⟩
  let M := Nat.pair n (Nat.pair εInv δInv)
  have hM_unpair : M.unpair.1 = n := by simp [M, Nat.unpair_pair]
  have hD'_eq : D' M = (D n).map fun xy => xy.2 ++ xy.1 := by simp [D', hM_unpair]
  have hℓ'_eq : ℓ' M = 2 * n := by simp [ℓ', hM_unpair]
  have hn_le_M : n ≤ M := Nat.left_le_pair n (Nat.pair εInv δInv)
  have hED_le_M : (Nat.pair εInv δInv) ≤ M := Nat.right_le_pair n (Nat.pair εInv δInv)
  have hε_le_M : εInv ≤ M := (Nat.left_le_pair εInv δInv).trans hED_le_M
  have hδ_le_M : δInv ≤ M := (Nat.right_le_pair εInv δInv).trans hED_le_M
  have hgood' : 1 - 1 / ((pErr.eval M : ℕ) : ℝ) ≤
      (((D n).map fun xy =>
        decide (∀ i < 2 * n,
          dist (ProbComp.eval (ExtBit ((xy.2 ++ xy.1).take i, M)))
            (nextBitDist ((D n).map fun ab => ab.2 ++ ab.1)
              ((xy.2 ++ xy.1).take i)) ≤ 1 / ((pErr.eval M : ℕ) : ℝ))) true).toReal := by
    have hM := hall M
    rw [hD'_eq, hℓ'_eq, PMF.map_comp] at hM
    exact hM
  have hm := markov_nextBit_to_pairCond (hD.support_len n) ExtBit M
    (η := 1 / ((pErr.eval M : ℕ) : ℝ)) (δ₀ := 1 / ((pErr.eval M : ℕ) : ℝ))
    (δ := 1 / ((δInv + 1 : ℕ) : ℝ)) (η' := 1 / ((εInv + 1 : ℕ) : ℝ))
    (by positivity) (by positivity) (by positivity) hgood'
    (fun err herr => by
      have hp_eq : ((pErr.eval M : ℕ) : ℝ) = 4 * ((M + 1 : ℕ) : ℝ) ^ 6 := by
        simp only [pErr, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        push_cast; ring
      have hdiv_le : (1 / ((pErr.eval M : ℕ) : ℝ)) / (1 / ((δInv + 1 : ℕ) : ℝ)) ≤
          1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        rw [hp_eq]
        have hrhs : (1 : ℝ) / (4 * ((M + 1 : ℕ) : ℝ) ^ 6) / (1 / ((δInv + 1 : ℕ) : ℝ)) =
            ((δInv + 1 : ℕ) : ℝ) / (4 * ((M + 1 : ℕ) : ℝ) ^ 6) := by
          field_simp
        rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
        have hM1 : n + 1 ≤ M + 1 := Nat.succ_le_succ hn_le_M
        have hM2 : εInv + 1 ≤ M + 1 := Nat.succ_le_succ hε_le_M
        have hM3 : δInv + 1 ≤ M + 1 := Nat.succ_le_succ hδ_le_M
        have hprod : (δInv + 1) * (εInv + 1) * (n + 1) ≤ (M + 1) ^ 3 := by
          calc (δInv + 1) * (εInv + 1) * (n + 1)
              ≤ (M + 1) * (M + 1) * (M + 1) := Nat.mul_le_mul (Nat.mul_le_mul hM3 hM2) hM1
            _ = (M + 1) ^ 3 := by ring
        have hpow6 : (M + 1) ^ 3 ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast (by nlinarith :
          (δInv + 1) * (2 * (εInv + 1) * (n + 1)) ≤ 1 * (4 * (M + 1) ^ 6))
      have hη_le : 1 / ((pErr.eval M : ℕ) : ℝ) ≤
          1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        rw [hp_eq]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hM1 : n + 1 ≤ M + 1 := Nat.succ_le_succ hn_le_M
        have hM2 : εInv + 1 ≤ M + 1 := Nat.succ_le_succ hε_le_M
        have h2sq : (εInv + 1) * (n + 1) ≤ (M + 1) ^ 2 := by
          calc (εInv + 1) * (n + 1) ≤ (M + 1) * (M + 1) := Nat.mul_le_mul hM2 hM1
            _ = (M + 1) ^ 2 := by ring
        have hpow6 : (M + 1) ^ 2 ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast (by nlinarith : 2 * (εInv + 1) * (n + 1) ≤ 4 * (M + 1) ^ 6)
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      calc (n : ℝ) * (1 / ((pErr.eval M : ℕ) : ℝ) + err)
          ≤ (n : ℝ) *
              (1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) +
                1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add hη_le (herr.trans hdiv_le)) (Nat.cast_nonneg n)
        _ ≤ ((n + 1 : ℕ) : ℝ) *
              (1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) +
                1 / (2 * ((εInv + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hn_le (by positivity)
        _ = 1 / ((εInv + 1 : ℕ) : ℝ) := by
            have hpos3 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hpos1 : ((εInv + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hpos1, hpos3]; ring)
  have heq :
      ((D n).map Prod.snd).map (fun y =>
        decide (tvDistList n (ProbComp.eval (seqExt ExtBit y M n []))
          (pairCondDist (D n) y n) ≤ 1 / ((εInv + 1 : ℕ) : ℝ))) =
      ((D n).map Prod.snd).map (fun y =>
        decide (tvDistList n (ProbComp.eval (Ext ((y, εInv), δInv)))
          (pairCondDist (D n) y n) ≤ 1 / ((εInv + 1 : ℕ) : ℝ))) := by
    refine Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
    have hy_len : y.length = n := by
      rw [PMF.mem_support_map_iff] at hy
      rcases hy with ⟨xy, hxy, rfl⟩
      exact (hD.support_len n xy hxy).2
    simp [Ext, M, hy_len]
  simpa only [heq] using hm

end Papers.arxiv_2409_12744
