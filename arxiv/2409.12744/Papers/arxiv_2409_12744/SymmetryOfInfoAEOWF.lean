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

public import Papers.arxiv_2409_12744.SymmetryOfInfoAELemmas
import CslibFrontier.Computability.Kolmogorov.Uncomputability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Section 4.3 (Part 2): Almost-Everywhere SoI → No `IOOneWay`

* `lemma_avgSoIToNoOWF_ae`: `AEAvgSoI → ¬ ∃ f, IOOneWay f`.
* `lemma_worstSoICDToNoOWF_ae`: `AEWorstSoICD → ¬ ∃ f, IOOneWay f`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

private lemma two_pow_clog_add_two_le (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (Nat.clog 2 (n + 2) + 1) ≤ 12 * n := by
  have hcl1 : 1 ≤ Nat.clog 2 (n + 2) := by
    by_contra h0
    have hcz : Nat.clog 2 (n + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) (n + 2)
    rw [hcz, pow_zero] at hle
    omega
  have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := Nat.lt_of_not_le fun h => by
    have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h
    omega
  have h4 : 2 ^ (Nat.clog 2 (n + 2) + 1) = 4 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
    rw [show Nat.clog 2 (n + 2) + 1 = (Nat.clog 2 (n + 2) - 1) + 2 by omega, pow_add]
    ring
  omega

private lemma eval_ae_inverter_lower_bound
    (P tPoly : Polynomial ℕ) (sMaxFn : ℕ → ℕ) (n : ℕ) (y p_v x : List Bool)
    (hxlen : x.length = n) :
    let M := P.eval n
    let y' := padBits M (y ++ [true])
    let tRun := tPoly.eval M
    ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length *
      BitString.uniformList p_v.length p_v *
      ((BitString.uniformList tRun).map fun coins =>
        decide (condRandRunFor p_v y' coins tRun = some (padBits M x))) true ≤
    ProbComp.eval (do
      let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
      let prog ← BitString.sampleList s
      let coins ← BitString.sampleList tRun
      match condRandRunFor prog y' coins tRun with
      | none => pure []
      | some x' => pure (x'.take n)) x := by
  intro M y' tRun
  let tailCoins : List Bool → PMF (List Bool) := fun coins =>
    match condRandRunFor p_v y' coins tRun with
    | none => PMF.pure []
    | some z => PMF.pure (z.take n)
  have hstep2 :
      ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length *
        ProbComp.eval (do
          let prog ← BitString.sampleList p_v.length
          let coins ← BitString.sampleList tRun
          match condRandRunFor prog y' coins tRun with
          | none => pure []
          | some x' => pure (x'.take n)) x ≤
      ProbComp.eval (do
        let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
        let prog ← BitString.sampleList s
        let coins ← BitString.sampleList tRun
        match condRandRunFor prog y' coins tRun with
        | none => pure []
        | some x' => pure (x'.take n)) x := by
    let G2 : ℕ → PMF (List Bool) := fun s => ProbComp.eval do
      let prog ← BitString.sampleList s
      let coins ← BitString.sampleList tRun
      match condRandRunFor prog y' coins tRun with
      | none => pure []
      | some x' => pure (x'.take n)
    have h2_eq :
        ProbComp.eval (do
          let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
          let prog ← BitString.sampleList s
          let coins ← BitString.sampleList tRun
          match condRandRunFor prog y' coins tRun with
          | none => pure []
          | some x' => pure (x'.take n)) x =
        ∑' s, ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) s * (G2 s x) := by
      dsimp only [G2]
      rw [ProbComp.eval_bind, PMF.bind_apply]
    change ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length *
      (G2 p_v.length x) ≤ _
    rw [h2_eq]
    exact le_tsum (fun s =>
      ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) s * (G2 s x)) p_v.length
  have hstep3 :
      BitString.uniformList p_v.length p_v * ((BitString.uniformList tRun).bind tailCoins) x ≤
      ProbComp.eval (do
        let prog ← BitString.sampleList p_v.length
        let coins ← BitString.sampleList tRun
        match condRandRunFor prog y' coins tRun with
        | none => pure []
        | some x' => pure (x'.take n)) x := by
    let G3 : List Bool → PMF (List Bool) := fun prog => ProbComp.eval do
      let coins ← BitString.sampleList tRun
      match condRandRunFor prog y' coins tRun with
      | none => pure []
      | some x' => pure (x'.take n)
    have h3_eq :
        ProbComp.eval (do
          let prog ← BitString.sampleList p_v.length
          let coins ← BitString.sampleList tRun
          match condRandRunFor prog y' coins tRun with
          | none => pure []
          | some x' => pure (x'.take n)) x =
        ∑' prog, BitString.uniformList p_v.length prog * (G3 prog x) := by
      dsimp only [G3]
      rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_apply]
    rw [h3_eq]
    refine le_trans ?_ (le_tsum (fun prog =>
      BitString.uniformList p_v.length prog * (G3 prog x)) p_v)
    refine mul_le_mul' le_rfl (le_of_eq ?_)
    dsimp only [G3, tailCoins]
    rw [ProbComp.eval_bind, BitString.eval_sampleList]
    congr 2; funext coins
    cases condRandRunFor p_v y' coins tRun <;> simp
  have hstep4 :
      ((BitString.uniformList tRun).map fun coins =>
        decide (condRandRunFor p_v y' coins tRun = some (padBits M x))) true ≤
      ((BitString.uniformList tRun).bind tailCoins) x := by
    rw [PMF.map_apply, PMF.bind_apply]
    refine tsum_le_tsum (fun coins => ?_)
    by_cases hc : condRandRunFor p_v y' coins tRun = some (padBits M x)
    · simp only [hc, tailCoins, decide_true, ↓reduceIte, mul_one, PMF.pure_apply,
        ← hxlen, take_padBits, le_rfl]
    · simp [hc]
  refine le_trans ?_ hstep2
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (le_trans (mul_le_mul' le_rfl hstep4) hstep3)

private lemma goodSet_of_unif_prob (n : ℕ) (goodPred : BitString n → Prop) [DecidablePred goodPred]
    (P_ev : List Bool → Prop) [DecidablePred P_ev]
    (hProb : (1 / 2 : ℝ) ≤ (((BitString.uniformList n).map fun x => decide (P_ev x)) true).toReal)
    (hImp : ∀ u : BitString n, P_ev (List.ofFn u) → goodPred u) :
    2 ^ n ≤ 2 * (Finset.univ.filter goodPred).card := by
  classical
  let goodSet := Finset.univ.filter goodPred
  have hmap_le :
      (((BitString.uniformList n).map fun x => decide (P_ev x)) true).toReal ≤
      (goodSet.card : ℝ) / (2 : ℝ) ^ n := by
    have henn :
        ((BitString.uniformList n).map fun x => decide (P_ev x)) true ≤
        ((BitString.uniformList n).map fun x =>
          decide (∃ u : BitString n, List.ofFn u = x ∧ goodPred u)) true := by
      refine PMF.map_true_mono _ fun x hx hP => ?_
      simp only [decide_eq_true_eq] at hP ⊢
      have hxlen := BitString.length_of_mem_support_uniformList hx
      refine ⟨BitString.ofList n x, BitString.ofFn_ofList hxlen, hImp _ ?_⟩
      rwa [BitString.ofFn_ofList hxlen]
    have hto := ENNReal.toReal_mono (PMF.apply_ne_top _ _) henn
    have hcard_eq :
        (((BitString.uniformList n).map fun x =>
          decide (∃ u : BitString n, List.ofFn u = x ∧ goodPred u)) true).toReal =
        (goodSet.card : ℝ) / (2 : ℝ) ^ n := by
      have hcomp :
          ((BitString.uniformList n).map fun x =>
            decide (∃ u : BitString n, List.ofFn u = x ∧ goodPred u)) =
          (PMF.uniformOfFintype (BitString n)).map fun u => decide (goodPred u) := by
        rw [BitString.uniformList, PMF.map_comp]
        congr 1; funext u
        simp only [Function.comp_def, decide_eq_decide]
        exact ⟨fun ⟨v, hv, hgv⟩ => List.ofFn_injective hv ▸ hgv, fun hgu => ⟨u, rfl, hgu⟩⟩
      rw [hcomp, PMF.map_apply,
        ENNReal.tsum_toReal_eq (fun _ => by split_ifs <;> simp),
        tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      trans ∑ u : BitString n, if u ∈ goodSet then (1 / (2 : ℝ) ^ n) else 0
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : goodPred u
        · simp [hu, goodSet, ENNReal.toReal_inv, one_div]
        · simp [hu, goodSet]
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact hto.trans_eq hcard_eq
  have hdiv : (1 / 2 : ℝ) ≤ (goodSet.card : ℝ) / (2 : ℝ) ^ n := hProb.trans hmap_le
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul : (2 : ℝ) ^ n ≤ 2 * (goodSet.card : ℝ) := by
    have := (div_le_div_iff₀ (by norm_num) hpow_pos).mp hdiv
    linarith
  exact_mod_cast hmul

private lemma refute_ioOneWay_of_aeGoodSet {f : List Bool → List Bool} (hf : IOOneWay f)
    (P tPoly : Polynomial ℕ) (C_P d_f C_extra : ℕ)
    (hP_le : ∀ n, P.eval n ≤ C_P * (n + 2) ^ (d_f + 1))
    (hP_gt : ∀ n, n < P.eval n)
    (hgood : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∃ goodSet : Finset (BitString n),
      2 ^ n ≤ 2 * goodSet.card ∧
      ∀ v ∈ goodSet,
        let x := List.ofFn v
        let M := P.eval n
        let tRun := tPoly.eval M
        condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
        ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
          Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
            f (List.ofFn z) = f x).card : ℕ) : ℝ) +
            (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)) :
    False := by
  classical
  have hpad_poly := computableInPolyTime_padBits
  let sMaxFn : ℕ → ℕ := fun n => (C_extra + 2) * (P.eval n + 2)
  let A : Inverter := fun n y => do
    let M := P.eval n
    let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
    let prog ← BitString.sampleList s
    let tRun := tPoly.eval M
    let coins ← BitString.sampleList tRun
    let y' := padBits M (y ++ [true])
    match condRandRunFor prog y' coins tRun with
    | none => pure []
    | some x' => pure (x'.take n)
  have hA_ppt : IsPPT encBits A := by
    let EIn := encPair encUnary encBits
    have hM_in : ComputableInPolyTime (fun p : ℕ × List Bool => P.eval p.1) EIn encUnary :=
      (ComputableInPolyTime.unary_eval P).comp (ComputableInPolyTime.fst encUnary encBits)
    have hsMax : ComputableInPolyTime (fun p : ℕ × List Bool => sMaxFn p.1 + 1) EIn encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (C_extra + 2)) (ComputableInPolyTime.unary_add'
          hM_in (ComputableInPolyTime.const 2))) (ComputableInPolyTime.const 1)
    refine IsPPTOn.isPPT ?_
    refine IsPPTOn.bind_with (isPPTOn_sampleBoundedIndex hsMax) ?_
    have hs_in : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.2)
        (encPair EIn encUnary) encUnary := ComputableInPolyTime.snd EIn encUnary
    refine IsPPTOn.bind_with hs_in.sampleList ?_
    have htRun : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × ℕ) × List Bool => tPoly.eval (P.eval q.1.1.1))
        (encPair (encPair EIn encUnary) encBits) encUnary :=
      (ComputableInPolyTime.unary_eval tPoly).comp
        (hM_in.comp ((ComputableInPolyTime.fst EIn encUnary).comp
          (ComputableInPolyTime.fst _ encBits)))
    refine IsPPTOn.bind_with htRun.sampleList ?_
    have heq_pure :
        (fun pair : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
          let M := P.eval pair.1.1.1.1
          let y' := padBits M (pair.1.1.1.2 ++ [true])
          match condRandRunFor pair.1.2 y' pair.2 (tPoly.eval M) with
          | none => (pure [] : ProbComp (List Bool))
          | some x' => pure (x'.take pair.1.1.1.1)) =
        (fun pair : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
          let M := P.eval pair.1.1.1.1
          let y' := padBits M (pair.1.1.1.2 ++ [true])
          pure (Option.elim (condRandRunFor pair.1.2 y' pair.2 (tPoly.eval M))
            [] (fun x' => x'.take pair.1.1.1.1))) := by
      funext pair; dsimp only
      cases condRandRunFor pair.1.2 (padBits (P.eval pair.1.1.1.1) (pair.1.1.1.2 ++ [true]))
        pair.2 (tPoly.eval (P.eval pair.1.1.1.1)) <;> simp
    rw [heq_pure]
    refine ComputableInPolyTime.isPPTOn ?_
    let EF := encPair (encPair (encPair EIn encUnary) encBits) encBits
    have hEIn : ComputableInPolyTime (fun q : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
        q.1.1.1) EF EIn :=
      (ComputableInPolyTime.fst EIn encUnary).comp
        ((ComputableInPolyTime.fst _ encBits).comp (ComputableInPolyTime.fst _ encBits))
    have hn : ComputableInPolyTime (fun q : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
        q.1.1.1.1) EF encUnary := (ComputableInPolyTime.fst encUnary encBits).comp hEIn
    have hy : ComputableInPolyTime (fun q : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
        q.1.1.1.2) EF encBits := (ComputableInPolyTime.snd encUnary encBits).comp hEIn
    have hM : ComputableInPolyTime (fun q : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
        P.eval q.1.1.1.1) EF encUnary := (ComputableInPolyTime.unary_eval P).comp hn
    have hprog : ComputableInPolyTime (fun q : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
        q.1.2) EF encBits :=
          (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.fst _ encBits)
    have hcoins : ComputableInPolyTime (fun q : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
        q.2) EF encBits := ComputableInPolyTime.snd _ encBits
    have ht := (ComputableInPolyTime.unary_eval tPoly).comp hM
    have hy' := hpad_poly.comp
      (hM.prod (ComputableInPolyTime.bitsAppend hy (ComputableInPolyTime.const [true])))
    have hrun := computableInPolyTime_condRandRunFor.comp
      (((hprog.prod hy').prod hcoins).prod ht)
    exact ComputableInPolyTime.optionElimWithInput hrun (ComputableInPolyTime.const [])
      (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ encBits)
        (hn.comp (ComputableInPolyTime.fst _ encBits)))
  rcases hf.infinite_secure with ⟨I, hI_inf, hI_sec⟩
  obtain ⟨N₁, hN₁⟩ := hgood
  let polyDeg : ℕ := (d_f + 1) + C_extra + 1
  let C_s : ℕ := 2 * ((C_extra + 2) * (C_P * 2 ^ (d_f + 1) + 2) + 2)
  let C_tot : ℕ := 3 * C_s * 12 ^ C_extra
  have hsec := hI_sec A hA_ppt polyDeg
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hsec
  let N_thresh : ℕ := max (max N₀ N₁) (max 2 (C_tot + 1))
  obtain ⟨n, hnI, hn_ge⟩ := hI_inf.exists_gt N_thresh
  have hnN0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge.le
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge.le
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge.le
  have hnC : C_tot + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge.le
  have hn1 : 1 ≤ n := by omega
  obtain ⟨goodSet, hGoodCard, hGoodSpec⟩ := hN₁ n hnN1
  let M := P.eval n
  let tRun := tPoly.eval M
  let imgF : BitString n → List Bool := fun z => f (List.ofFn z)
  let F_y : List Bool → Finset (BitString n) := fun y => Finset.univ.filter fun z => imgF z = y
  let S_y : List Bool → Finset (BitString n) := fun y => goodSet.filter fun z => imgF z = y
  have hpoint_lb : ∀ y : List Bool, ∀ v ∈ S_y y,
      (1 : ℝ) / ((C_tot : ℝ) / 2 * (n : ℝ) ^ ((d_f + 1) + C_extra) * ((F_y y).card : ℝ)) ≤
        (ProbComp.eval (A n y) (List.ofFn v)).toReal := by
    intro y v hv
    simp only [S_y, Finset.mem_filter, imgF] at hv
    obtain ⟨hv_good, hfy⟩ := hv
    obtain ⟨hcond_ne, hcond_le⟩ := hGoodSpec v hv_good
    let x := List.ofFn v
    have hxlen : x.length = n := List.length_ofFn
    let y' := padBits M (y ++ [true])
    have hy' : y' = padBits M (f x ++ [true]) := by simp [y', x, hfy]
    let k_v := (condRK tRun (padBits M x) y').toNat
    have hk_ne' : condRK tRun (padBits M x) y' ≠ ⊤ := by simpa [hy'] using hcond_ne
    have hcond_self : condRKAt (2 / 3) tRun (padBits M x) y' ≤ (k_v : ℕ∞) := by
      change condRK tRun (padBits M x) y' ≤ _; rw [ENat.natCast_toNat hk_ne']
    obtain ⟨p_v, hp_len, hp_prob⟩ := condRKAt_le_natCast_iff.mp hcond_self
    have hFy_pos : 1 ≤ (F_y y).card := Finset.card_pos.mpr ⟨v, by simp [F_y, imgF, hfy]⟩
    have hFy_le : (F_y y).card ≤ 2 ^ n := (Finset.card_le_univ _).trans_eq (by simp)
    have hk_le_s : k_v ≤ sMaxFn n := by
      have hlog_F : Real.logb 2 (((F_y y).card : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hle : (((F_y y).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hFy_le
        have hpos : (0 : ℝ) < (F_y y).card := by exact_mod_cast hFy_pos
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have hclog_n : Nat.clog 2 (n + 2) + 1 ≤ n + 2 := by
        have h1 : n + 2 ≤ 2 ^ (n + 1) := by
          clear * -
          induction n with
          | zero => norm_num
          | succ k ih => rw [pow_succ']; omega
        have h2 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h1
        omega
      have hk_r : (k_v : ℝ) ≤ Real.logb 2 (((F_y y).card : ℕ) : ℝ) +
          (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
        simpa [k_v, y', M, tRun, x, F_y, imgF, hfy] using hcond_le
      have hk_r2 : (k_v : ℝ) ≤ ((n + C_extra * (n + 2) : ℕ) : ℝ) := by
        have h3 : ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hclog_n
        have hmul := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg C_extra)
        calc (k_v : ℝ) ≤ _ := hk_r
          _ ≤ (n : ℝ) + (C_extra : ℝ) * ((n + 2 : ℕ) : ℝ) := add_le_add hlog_F hmul
          _ = ((n + C_extra * (n + 2) : ℕ) : ℝ) := by push_cast; ring
      have hk_nat : k_v ≤ n + C_extra * (n + 2) := Nat.cast_le.mp hk_r2
      have h1 : n + C_extra * (n + 2) ≤ (C_extra + 2) * (n + 2) := by
        calc n + C_extra * (n + 2) ≤ 2 * (n + 2) + C_extra * (n + 2) := by omega
          _ = (C_extra + 2) * (n + 2) := by ring
      have h2 : (C_extra + 2) * (n + 2) ≤ sMaxFn n :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (hP_gt n).le 2)
      exact hk_nat.trans (h1.trans h2)
    have hs_lt : p_v.length < sMaxFn n + 1 := Nat.lt_succ_of_le (hp_len.trans hk_le_s)
    have hA_enn :
        ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length *
          BitString.uniformList p_v.length p_v *
          ((BitString.uniformList tRun).map fun coins =>
            decide (condRandRunFor p_v y' coins tRun = some (padBits M x))) true ≤
        ProbComp.eval (A n y) x :=
      eval_ae_inverter_lower_bound P tPoly sMaxFn n y p_v x hxlen
    have hA_real := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hA_enn
    repeat rw [ENNReal.toReal_mul] at hA_real
    have hs_prob := le_eval_sampleBoundedIndex hs_lt
    have hp_prob_unif : ((BitString.uniformList p_v.length p_v).toReal) =
        1 / ((2 : ℝ) ^ p_v.length) := by
      have h1 : BitString.uniformList p_v.length p_v = 1 / ((2 : ℝ≥0∞) ^ p_v.length) := by
        let u0 := BitString.ofList p_v.length p_v
        have hu0 : p_v = List.ofFn u0 := (BitString.ofFn_ofList rfl).symm
        rw [BitString.uniformList, PMF.map_apply, tsum_eq_single u0]
        · simp only [← hu0, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div]
        · intro u hu
          have hne : p_v ≠ List.ofFn u := fun heq =>
            hu (List.ofFn_injective (hu0.symm.trans heq)).symm
          simp only [hne, ↓reduceIte]
      rw [h1, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    have hrand_ge : (2 / 3 : ℝ) ≤
        (((BitString.uniformList tRun).map fun coins =>
          decide (condRandRunFor p_v y' coins tRun = some (padBits M x))) true).toReal := by
      simpa [randProb_eq] using hp_prob
    have h2pv_le : (2 : ℝ) ^ p_v.length ≤
        ((F_y y).card : ℝ) * (2 : ℝ) ^ (C_extra * (Nat.clog 2 (n + 2) + 1)) := by
      have hp_r : (p_v.length : ℝ) ≤ Real.logb 2 (((F_y y).card : ℕ) : ℝ) +
          ((C_extra * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) := by
        have h1 : (p_v.length : ℝ) ≤ (k_v : ℝ) := Nat.cast_le.mpr hp_len
        have h2 : (k_v : ℝ) ≤ Real.logb 2 (((F_y y).card : ℕ) : ℝ) +
            (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
          simpa [k_v, y', M, tRun, x, F_y, imgF, hfy] using hcond_le
        push_cast at h2 ⊢; exact h1.trans h2
      have hrp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp_r
      rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_natCast,
        Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hFy_pos)] at hrp
      exact hrp
    have hC_s_bd : 2 * ((sMaxFn n + 1 + 1 : ℕ) : ℝ) ≤ (C_s : ℝ) * (n : ℝ) ^ (d_f + 1) := by
      have h_a : M + 2 ≤ C_P * (n + 2) ^ (d_f + 1) + 2 :=
        Nat.add_le_add_right (hP_le n) 2
      have h_b : (n + 2) ^ (d_f + 1) ≤ 2 ^ (d_f + 1) * n ^ (d_f + 1) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      have h_c : 1 ≤ n ^ (d_f + 1) := Nat.one_le_pow _ _ hn1
      have h1 : M + 2 ≤ (C_P * 2 ^ (d_f + 1) + 2) * n ^ (d_f + 1) := calc
        M + 2 ≤ C_P * (n + 2) ^ (d_f + 1) + 2 := h_a
        _ ≤ C_P * (2 ^ (d_f + 1) * n ^ (d_f + 1)) + 2 * n ^ (d_f + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left C_P h_b) (Nat.mul_le_mul_left 2 h_c)
        _ = (C_P * 2 ^ (d_f + 1) + 2) * n ^ (d_f + 1) := by ring
      have hnat : 2 * (sMaxFn n + 1 + 1) ≤ C_s * n ^ (d_f + 1) := calc
        2 * (sMaxFn n + 1 + 1) = 2 * ((C_extra + 2) * (M + 2) + 2) := by
            dsimp [sMaxFn, M]
        _ ≤ 2 * ((C_extra + 2) * ((C_P * 2 ^ (d_f + 1) + 2) * n ^ (d_f + 1)) +
              2 * n ^ (d_f + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul_left _ h1)
              (Nat.mul_le_mul_left 2 h_c))
        _ = C_s * n ^ (d_f + 1) := by dsimp [C_s]; ring
      have hcast : ((2 * (sMaxFn n + 1 + 1) : ℕ) : ℝ) ≤ ((C_s * n ^ (d_f + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have h12_bd : (2 : ℝ) ^ (C_extra * (Nat.clog 2 (n + 2) + 1)) ≤
        ((12 : ℝ) ^ C_extra) * (n : ℝ) ^ C_extra := by
      have hnat : 2 ^ (C_extra * (Nat.clog 2 (n + 2) + 1)) ≤ (12 * n) ^ C_extra := by
        rw [mul_comm C_extra _, pow_mul]
        exact Nat.pow_le_pow_left (two_pow_clog_add_two_le n hn2) C_extra
      rw [Nat.mul_pow] at hnat
      have hcast : ((2 ^ (C_extra * (Nat.clog 2 (n + 2) + 1)) : ℕ) : ℝ) ≤
          ((12 ^ C_extra * n ^ C_extra : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hsMax_pos : (0 : ℝ) < 2 * ((sMaxFn n + 1 + 1 : ℕ) : ℝ) := by
      have : 1 ≤ sMaxFn n + 1 + 1 := Nat.le_add_left 1 _
      have : (1 : ℝ) ≤ (sMaxFn n + 1 + 1 : ℕ) := Nat.one_le_cast.mpr this
      linarith
    have hFy_pos_r : (0 : ℝ) < ((F_y y).card : ℝ) := Nat.cast_pos.mpr hFy_pos
    have h2pv_pos : (0 : ℝ) < (2 : ℝ) ^ p_v.length := by positivity
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hs_inv : 1 / ((C_s : ℝ) * (n : ℝ) ^ (d_f + 1)) ≤
        (ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length).toReal :=
      le_trans (one_div_le_one_div_of_le hsMax_pos hC_s_bd) hs_prob
    have hp_inv : 1 / (((F_y y).card : ℝ) * ((12 : ℝ) ^ C_extra * (n : ℝ) ^ C_extra)) ≤
        (BitString.uniformList p_v.length p_v).toReal := by
      rw [hp_prob_unif]
      refine one_div_le_one_div_of_le h2pv_pos ?_
      exact h2pv_le.trans (mul_le_mul_of_nonneg_left h12_bd (Nat.cast_nonneg _))
    have hp_nn : (0 : ℝ) ≤ 1 / (((F_y y).card : ℝ) * ((12 : ℝ) ^ C_extra * (n : ℝ) ^ C_extra)) :=
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _)))
    have hprod_le :
        (1 / ((C_s : ℝ) * (n : ℝ) ^ (d_f + 1))) *
          (1 / (((F_y y).card : ℝ) * ((12 : ℝ) ^ C_extra * (n : ℝ) ^ C_extra))) *
          (2 / 3 : ℝ) ≤ (ProbComp.eval (A n y) x).toReal := by
      refine le_trans ?_ hA_real
      refine mul_le_mul
        (mul_le_mul hs_inv hp_inv hp_nn ENNReal.toReal_nonneg)
        hrand_ge (by norm_num)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    refine le_trans (le_of_eq ?_) hprod_le
    have hCs_ne : (C_s : ℝ) ≠ 0 := by
      have : 1 ≤ C_s := by dsimp [C_s]; omega
      exact_mod_cast (by omega : C_s ≠ 0)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos_r.ne'
    have hFy_ne : ((F_y y).card : ℝ) ≠ 0 := hFy_pos_r.ne'
    have hCtot_eq : (C_tot : ℝ) / 2 = (3 / 2 : ℝ) * (C_s : ℝ) * (12 : ℝ) ^ C_extra := by
      dsimp [C_tot]; push_cast; ring
    rw [hCtot_eq, pow_add]
    field_simp [hCs_ne, hn_ne, hFy_ne]
  have hdenom_pos : (0 : ℝ) < (C_tot : ℝ) * (n : ℝ) ^ ((d_f + 1) + C_extra) := by
    dsimp [C_tot, C_s]; positivity
  have hsucc_lb : (1 : ℝ) / ((C_tot : ℝ) * (n : ℝ) ^ ((d_f + 1) + C_extra)) ≤
      (Game.succProbability (ProbComp.eval (inversionGame f A n)) : ℝ) :=
    succProbability_ge_of_goodSet f A n goodSet
      ((C_tot : ℝ) * (n : ℝ) ^ ((d_f + 1) + C_extra)) hdenom_pos hGoodCard
      (fun y v hv => by simpa only [div_mul_eq_mul_div] using hpoint_lb y v hv)
  have hsucc_ub : (Game.succProbability (ProbComp.eval (inversionGame f A n)) : ℝ) ≤
      1 / ((n + 1 : ℕ) : ℝ) ^ polyDeg := hN₀ n hnN0 hnI
  have hden_lt : (C_tot : ℝ) * (n : ℝ) ^ ((d_f + 1) + C_extra) < ((n + 1 : ℕ) : ℝ) ^ polyDeg := by
    have h1 : C_tot * n ^ ((d_f + 1) + C_extra) < n ^ polyDeg := by
      have hC_lt : C_tot < n := by omega
      have hpow_pos : 0 < n ^ ((d_f + 1) + C_extra) := Nat.pow_pos hn1
      calc C_tot * n ^ ((d_f + 1) + C_extra)
          < n * n ^ ((d_f + 1) + C_extra) := Nat.mul_lt_mul_of_pos_right hC_lt hpow_pos
        _ = n ^ polyDeg := by dsimp [polyDeg]; rw [pow_succ']
    have h2 : n ^ polyDeg ≤ (n + 1) ^ polyDeg := Nat.pow_le_pow_left (by omega) polyDeg
    exact_mod_cast h1.trans_le h2
  have hinv_lt : 1 / ((n + 1 : ℕ) : ℝ) ^ polyDeg <
      1 / ((C_tot : ℝ) * (n : ℝ) ^ ((d_f + 1) + C_extra)) :=
    one_div_lt_one_div_of_lt hdenom_pos hden_lt
  linarith

private lemma clog_tRun_le_K_log (tPoly : Polynomial ℕ) (M n C_P d_f cTP dTP : ℕ)
    (hM_le_bd : M ≤ C_P * (n + 2) ^ (d_f + 1))
    (htPoly_bd : ∀ M, tPoly.eval M ≤ cTP * (M + 1) ^ dTP) :
    let K_log : ℕ :=
      Nat.clog 2 (cTP + 2) + (dTP + 1) * Nat.clog 2 (C_P + 2) + (dTP + 1) * (d_f + 1) + 1
    Nat.clog 2 (tPoly.eval M + M + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) := by
  intro K_log
  let B := (C_P + 2) * (n + 2) ^ (d_f + 1)
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
    dsimp [B]; nlinarith
  have hM_B : M + 2 ≤ B := by
    have h1 : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
    dsimp [B]; nlinarith
  have hBd1 : B ^ dTP ≤ B ^ (dTP + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ _)
  have hBd2 : M + 2 ≤ B ^ (dTP + 1) := hM_B.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have ht1 : tPoly.eval M ≤ cTP * B ^ dTP := by
    have h1 := htPoly_bd M
    have h2 : M + 1 ≤ B := by omega
    exact h1.trans (Nat.mul_le_mul_left cTP (Nat.pow_le_pow_left h2 dTP))
  have hsum : tPoly.eval M + M + 2 ≤ (cTP + 2) * B ^ (dTP + 1) := by nlinarith
  have hpow_B : (cTP + 2) * B ^ (dTP + 1) ≤
      2 ^ (Nat.clog 2 (cTP + 2) + (dTP + 1) * Nat.clog 2 (C_P + 2) +
        (dTP + 1) * (d_f + 1) * Nat.clog 2 (n + 2)) := by
    have h1 : cTP + 2 ≤ 2 ^ Nat.clog 2 (cTP + 2) := Nat.le_pow_clog (by omega) _
    have h2 : (C_P + 2) ^ (dTP + 1) ≤ (2 ^ Nat.clog 2 (C_P + 2)) ^ (dTP + 1) :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) _) _
    have hB_pow : B ^ (dTP + 1) ≤
        2 ^ ((dTP + 1) * Nat.clog 2 (C_P + 2)) *
          2 ^ ((dTP + 1) * (d_f + 1) * Nat.clog 2 (n + 2)) := by
      dsimp [B]; rw [Nat.mul_pow]
      refine Nat.mul_le_mul ?_ ?_
      · calc
          (C_P + 2) ^ (dTP + 1) ≤ (2 ^ Nat.clog 2 (C_P + 2)) ^ (dTP + 1) := h2
          _ = 2 ^ ((dTP + 1) * Nat.clog 2 (C_P + 2)) := by rw [← pow_mul, mul_comm (dTP + 1)]
      · calc
          ((n + 2) ^ (d_f + 1)) ^ (dTP + 1)
            ≤ ((2 ^ Nat.clog 2 (n + 2)) ^ (d_f + 1)) ^ (dTP + 1) :=
              Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) _) _) _
          _ = 2 ^ ((dTP + 1) * (d_f + 1) * Nat.clog 2 (n + 2)) := by
              rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [add_assoc, pow_add 2, pow_add 2]; exact Nat.mul_le_mul h1 hB_pow
  have hclog := (Nat.clog_mono_right 2 (hsum.trans hpow_B)).trans
    ((Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr le_rfl)
  have hclog_n1 : 1 ≤ Nat.clog 2 (n + 2) + 1 := Nat.succ_pos _
  have hc1 : Nat.clog 2 (cTP + 2) + (dTP + 1) * Nat.clog 2 (C_P + 2) ≤
      (Nat.clog 2 (cTP + 2) + (dTP + 1) * Nat.clog 2 (C_P + 2)) *
        (Nat.clog 2 (n + 2) + 1) := Nat.le_mul_of_pos_right _ hclog_n1
  dsimp [K_log]; nlinarith

private lemma real_logb_add_two_le_clog_succ (n : ℕ) :
    Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
  have h1 : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 2) : ℕ) := by
    exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (n + 2)
  have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  exact h2.trans (by exact_mod_cast Nat.le_succ (Nat.clog 2 (n + 2)))

theorem lemma_avgSoIToNoOWF_ae (hSoI : AEAvgSoI) : ¬ ∃ f : List Bool → List Bool, IOOneWay f := by
  rintro ⟨f, hf⟩
  have hpad_poly := computableInPolyTime_padBits
  obtain ⟨c_f, d_f, hf_len⟩ := hf.polyTime.polyBounded_length.exists_le
  have hf_len' : ∀ (n : ℕ) (x : List Bool), x.length = n → (f x).length ≤ c_f * (n + 1) ^ d_f :=
    fun n x hx => by simpa [encBits_apply, hx] using hf_len x
  let P : Polynomial ℕ := Polynomial.C (c_f + 1) * (Polynomial.X + Polynomial.C 2) ^ (d_f + 1) +
    Polynomial.C 1
  have hP_strict : StrictMono P.eval := by
    intro a b hab
    have hpow : (a + 2) ^ (d_f + 1) < (b + 2) ^ (d_f + 1) :=
      Nat.pow_lt_pow_left (by omega) (Nat.succ_ne_zero _)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hP_len : ∀ (n : ℕ) (x : List Bool), x.length = n → (f x).length + 1 ≤ P.eval n :=
    fun n x hx => by
    have h1 := hf_len' n x hx
    have h2 : (n + 1) ^ d_f ≤ (n + 2) ^ (d_f + 1) :=
      (Nat.pow_le_pow_left (by omega) d_f).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d_f))
    have h3 := Nat.mul_le_mul_left c_f h2
    have h4 : c_f * (n + 2) ^ (d_f + 1) ≤ (c_f + 1) * (n + 2) ^ (d_f + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  let C_P : ℕ := (c_f + 1) * 2 ^ (d_f + 1) + 1
  have hP_le : ∀ n, P.eval n ≤ C_P * (n + 2) ^ (d_f + 1) := fun n => by
    have hpow1 : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : (c_f + 1) * (n + 2) ^ (d_f + 1) ≤ (c_f + 1) * 2 ^ (d_f + 1) * (n + 2) ^ (d_f + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    simp only [P, C_P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hP_gt : ∀ n, n < P.eval n := fun n => by
    have h1 : n + 2 ≤ (n + 2) ^ (d_f + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (n + 2)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hfindLe_poly := computableInPolyTime_findLe P
  let D_f : ℕ → PMF (List Bool × List Bool) := fun M =>
    if _h : P.eval 0 ≤ M then
      (BitString.sampleList (findLe P M)).eval.map fun x =>
        (padBits M x, padBits M (f x ++ [true]))
    else PMF.pure (List.replicate M false, List.replicate M false)
  have hD_f : PolySamplablePair D_f := by
    refine ⟨fun M xy hxy => ?_, ?_⟩
    · dsimp only [D_f] at hxy
      split_ifs at hxy with hM
      · rw [PMF.mem_support_map_iff] at hxy
        rcases hxy with ⟨x, hx, rfl⟩
        rw [BitString.eval_sampleList] at hx
        have hlen := BitString.length_of_mem_support_uniformList hx
        have hn_le_M : findLe P M ≤ M := findLe_le_self P M
        have hf_M : (f x ++ [true]).length ≤ M := by
          have := (hP_len (findLe P M) x hlen).trans (findLe_spec hP_strict hM).1
          simpa using this
        exact ⟨length_padBits (by omega), length_padBits hf_M⟩
      · rw [PMF.mem_support_pure_iff] at hxy; rw [hxy]; simp
    · let sample : ℕ → ProbComp (List Bool × List Bool) := fun M =>
        if _h : P.eval 0 ≤ M then do
          let x ← BitString.sampleList (findLe P M)
          pure (padBits M x, padBits M (f x ++ [true]))
        else pure (List.replicate M false, List.replicate M false)
      refine ⟨sample, ?_, fun M => by
        dsimp only [sample, D_f]; split_ifs with hM <;> simp [ProbComp.eval_pure]⟩
      have hcond : ComputableInPolyTime (fun M : ℕ => decide (P.eval 0 ≤ M)) encUnary encBool := by
        have hmin := ComputableInPolyTime.unary_min'
          (ComputableInPolyTime.const (P.eval 0)) ComputableInPolyTime.id'
        have hbeq := ComputableInPolyTime.unary_beq hmin
          (ComputableInPolyTime.const (P.eval 0))
        exact hbeq.of_enc_eq fun M => congrArg encBool <| Bool.eq_iff_iff.mpr <| by
          by_cases h : P.eval 0 ≤ M <;> simp [h, beq_iff_eq]
      have hf1 : ComputableInPolyTime (fun x : List Bool => f x ++ [true]) encBits encBits :=
        ComputableInPolyTime.bitsAppend hf.polyTime (ComputableInPolyTime.const [true])
      have hbody : IsPPTOn encUnary (encPair encBits encBits) (fun M => do
          let x ← BitString.sampleList (findLe P M)
          pure (padBits M x, padBits M (f x ++ [true]))) := by
        refine IsPPTOn.bind_with hfindLe_poly.sampleList ?_
        refine ComputableInPolyTime.isPPTOn ?_
        have hM := ComputableInPolyTime.fst encUnary encBits
        have hx := ComputableInPolyTime.snd encUnary encBits
        exact (hpad_poly.comp (hM.prod hx)).prod
          (hpad_poly.comp (hM.prod (hf1.comp hx)))
      have helse : IsPPTOn encUnary (encPair encBits encBits) (fun M =>
          pure (List.replicate M false, List.replicate M false)) := by
        refine ComputableInPolyTime.isPPTOn ?_
        have hrep := ComputableInPolyTime.bitsReplicate false
        exact hrep.prod hrep
      exact (IsPPTOn.ite hcond hbody helse).congr fun M => by
        dsimp only [sample]; split_ifs <;> rfl
  obtain ⟨pSoI, hpSoI_ge, hAE⟩ := hSoI hD_f
  have hf1_poly : ComputableInPolyTime (fun x : List Bool => f x ++ [true]) encBits encBits :=
    ComputableInPolyTime.bitsAppend hf.polyTime (ComputableInPolyTime.const [true])
  obtain ⟨pPair, cPair, hpPair_ge, hpPair_mono, hpair_fn⟩ := exists_rk_pair_fn_le_rk hf1_poly
  obtain ⟨pPadPair, cPadPair, hpPadPair_ge, hpPadPair_mono, hpadPair_bd⟩ := exists_rk_pair_padBits
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen_rk⟩ := exists_condRKAt_le_length_add
  obtain ⟨c_rk, hc_rk⟩ := exists_kPlain_le_rk_add
  have hcomp_unp : Computable (fun m : ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) m)
        (Encodable.encode ([] : List Bool)) (fun w => Encodable.encode (unpadTrue w))) :=
    Computable.option_casesOn Primrec.decode.to_comp
      (Computable.const (Encodable.encode ([] : List Bool)))
      ((Primrec.encode.to_comp.comp (computable_unpadTrue.comp Computable.snd)).to₂)
  obtain ⟨c_unp, hc_unp⟩ := exists_complexity_universal_comp_le hcomp_unp
  obtain ⟨c_chain, hc_chain⟩ := exists_kPlain_le_condKPlain_add_kPlain
  obtain ⟨c_pre, hc_pre⟩ :=
    exists_condKPlain_le_log_preimage hf.polyTime.isComputable.computable_bits
  obtain ⟨b_unif, hb_unif⟩ := incompressible_kPlain_uniform
  let pSoI_3 : Polynomial ℕ := pSoI.comp (Polynomial.X + Polynomial.C 3)
  let pT1 : Polynomial ℕ := pPair.comp (pL + Polynomial.X)
  let pT2 : Polynomial ℕ := pPadPair.comp (pT1 + Polynomial.X)
  let tPoly : Polynomial ℕ := pSoI_3 + pL + pT2 + Polynomial.C 2
  have htPoly_ge : ∀ M, pSoI.eval (M + 3) ≤ tPoly.eval M := fun M => by
    simp only [tPoly, pSoI_3, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_C]; omega
  obtain ⟨cTP, dTP, htPoly_bd⟩ := (ComputableInPolyTime.unary_eval tPoly).polyBounded.exists_le
  let K_log : ℕ :=
    Nat.clog 2 (cTP + 2) + (dTP + 1) * Nat.clog 2 (C_P + 2) + (dTP + 1) * (d_f + 1) + 1
  let C_extra : ℕ :=
    (cPadPair + cPair + c_chain + 1) * K_log + cL + c_rk + c_unp + c_pre + b_unif + 10
  refine refute_ioOneWay_of_aeGoodSet hf P tPoly C_P d_f C_extra hP_le hP_gt ⟨0, fun n _ => ?_⟩
  let M : ℕ := P.eval n
  have hM0 : P.eval 0 ≤ M := hP_strict.monotone (Nat.zero_le n)
  have hfind_M : findLe P M = n := by
    obtain ⟨hle, hgt⟩ := findLe_spec hP_strict hM0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · exact absurd (hP_strict.monotone (Nat.succ_le_of_lt hlt) |>.trans_lt hgt) (lt_irrefl _)
    · exact absurd (hP_strict hgt') (not_lt.mpr hle)
  let tRun := tPoly.eval M
  have htSoI := hAE M 3 tRun (htPoly_ge M)
  have hDf_eq : D_f M =
      (BitString.sampleList n).eval.map fun x => (padBits M x, padBits M (f x ++ [true])) := by
    dsimp only [D_f]
    simp only [hM0, ↓reduceDIte, hfind_M]
  have hSoI_unif : 1 - 1 / (4 : ℝ) ≤
      (((BitString.uniformList n).map fun x =>
        decide (condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
          rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))) ≠ ⊤ ∧
          rk tRun (padBits M (f x ++ [true])) ≠ ⊤ ∧
          ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
            ((rk tRun (encPair encBits encBits
              (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) -
              ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) +
              Real.logb 2 (tRun : ℝ))) true).toReal := by
    rw [hDf_eq, BitString.eval_sampleList, PMF.map_comp] at htSoI
    simpa [Function.comp_def, show ((3 + 1 : ℕ) : ℝ) = (4 : ℝ) by norm_num] using htSoI
  let α_unif : ℝ := (b_unif : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) + 2
  have h2α : (2 : ℝ) ^ α_unif = 4 * ((n + 2 : ℕ) : ℝ) ^ b_unif := by
    rw [show α_unif = (b_unif : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) + 2 from rfl,
      Real.rpow_add (by norm_num), mul_comm (b_unif : ℝ) _, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
    norm_num; ring
  have hUnif_good : 1 - 1 / (4 : ℝ) ≤
      (((BitString.uniformList n).map fun x =>
        decide ((n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))) true).toReal := by
    have hinc := hb_unif n α_unif
    have hcomp := Probability.PMF.map_not_true (BitString.uniformList n) fun x =>
      decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif)
    have hle : (((BitString.uniformList n).map fun x =>
        decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif)) true).toReal ≤ 1 / (4 : ℝ) := by
      refine hinc.trans (le_of_eq ?_)
      rw [h2α]
      have hn2 : ((n + 2 : ℕ) : ℝ) ^ b_unif ≠ 0 := by positivity
      field_simp [hn2]
    have hmap_eq :
        ((BitString.uniformList n).map fun x =>
          decide ((n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))) =
        ((BitString.uniformList n).map fun x =>
          !decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif)) := by
      congr 1; funext x
      by_cases h : ((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [hmap_eq, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  have hGoodProb := prob_union_bad_le (BitString.uniformList n)
    (fun x => x.length = n ∧
      condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
      rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))) ≠ ⊤ ∧
      rk tRun (padBits M (f x ++ [true])) ≠ ⊤ ∧
      ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
        ((rk tRun (encPair encBits encBits
          (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) -
          ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) + Real.logb 2 (tRun : ℝ))
    (fun x => (n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))
    (by
      refine hSoI_unif.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ (BitString.uniformList n).support
      · have hl := BitString.length_of_mem_support_uniformList hx
        simp only [eq_comm (a := true), decide_eq_true_eq]
        simp only [hl, true_and]; exact le_rfl
      · have h0 : BitString.uniformList n x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hx
        simp [h0])
    hUnif_good
  have hlog_tRun : Nat.clog 2 (tRun + M + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
    clog_tRun_le_K_log tPoly M n C_P d_f cTP dTP (hP_le n)
      (fun m => by simpa [encUnary_apply] using htPoly_bd m)
  let goodPred : BitString n → Prop := fun u =>
    let x := List.ofFn u
    condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
    ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
      Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
        f (List.ofFn z) = f x).card : ℕ) : ℝ) +
        (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)
  have hGood_of_both : ∀ u : BitString n,
      ((List.ofFn u).length = n ∧
        condRK tRun (padBits M (List.ofFn u)) (padBits M (f (List.ofFn u) ++ [true])) ≠ ⊤ ∧
        rk tRun (encPair encBits encBits
          (padBits M (List.ofFn u), padBits M (f (List.ofFn u) ++ [true]))) ≠ ⊤ ∧
        rk tRun (padBits M (f (List.ofFn u) ++ [true])) ≠ ⊤ ∧
        ((condRK tRun (padBits M (List.ofFn u))
          (padBits M (f (List.ofFn u) ++ [true]))).toNat : ℝ) ≤
          ((rk tRun (encPair encBits encBits
            (padBits M (List.ofFn u), padBits M (f (List.ofFn u) ++ [true])))).toNat : ℝ) -
            ((rk tRun (padBits M (f (List.ofFn u) ++ [true]))).toNat : ℝ) +
            Real.logb 2 (tRun : ℝ)) ∧
        (n : ℝ) - α_unif ≤ ((kPlain (List.ofFn u)).toNat : ℝ) →
      goodPred u := by
    intro u ⟨⟨hxlen, hcond_ne, _, _, hsoi⟩, hk_lb⟩
    let x := List.ofFn u
    refine ⟨hcond_ne, ?_⟩
    let T₀ := pL.eval (x.length + ([] : List Bool).length)
    let T₁ := pPair.eval (T₀ + x.length)
    have hxlen0 : x.length + ([] : List Bool).length = n := by dsimp [x]; simp [hxlen]
    have hT₀_le : T₀ ≤ pL.eval n := hpL_mono (by rw [hxlen0])
    have hT₁_le : T₁ ≤ pT1.eval M := by
      have hM_ge_n : n ≤ M := (hP_gt n).le
      have hx0 : x.length + ([] : List Bool).length ≤ M := hxlen0.le.trans hM_ge_n
      have hxM : x.length ≤ M := by dsimp [x]; rw [hxlen]; exact hM_ge_n
      have h1 : T₀ + x.length ≤ pL.eval M + M := add_le_add (hpL_mono hx0) hxM
      simpa [pT1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hpPair_mono h1
    have hT₂_le : pPadPair.eval (T₁ + M) ≤ tRun := by
      have h1 := hpPadPair_mono (by omega : T₁ + M ≤ pT1.eval M + M)
      have h2 : pT2.eval M ≤ tPoly.eval M := by simp [tPoly, Polynomial.eval_add]; omega
      exact h1.trans (by simpa [pT2, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        using h2)
    have hrk_T₀ : rk T₀ x ≤ (x.length + cL : ℕ) :=
      (condRKAt_mono_lam (by norm_num) T₀ x []).trans (hlen_rk x [] T₀ le_rfl)
    have hpair1 := hpair_fn T₀ x T₁ le_rfl
    have hfx1_len : (f x ++ [true]).length ≤ M := by
      have := hP_len n x hxlen; simpa [M] using this
    have hpair2 := hpadPair_bd T₁ tRun M x (f x ++ [true]) (hxlen ▸ (hP_gt n).le) hfx1_len hT₂_le
    have hrk_pair_ub :
        rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))) ≤
        ((n + cL + cPair * (Nat.clog 2 (T₀ + n + 2) + 1) +
          cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) : ℕ) : ℕ∞) := by
      calc rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true])))
          ≤ rk T₁ (encPair encBits encBits (x, f x ++ [true])) +
              (cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) : ℕ) := hpair2
        _ ≤ rk T₀ x + (cPair * (Nat.clog 2 (T₀ + x.length + 2) + 1) : ℕ) +
              (cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) : ℕ) :=
            add_le_add hpair1 le_rfl
        _ ≤ (n + cL : ℕ) + (cPair * (Nat.clog 2 (T₀ + n + 2) + 1) : ℕ) +
              (cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) : ℕ) := by
            rw [hxlen] at hrk_T₀ ⊢
            exact add_le_add (add_le_add hrk_T₀ le_rfl) le_rfl
        _ = _ := by push_cast; ring
    have hrk_pair_nat :
        (rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true])))).toNat ≤
        n + cL + cPair * (Nat.clog 2 (T₀ + n + 2) + 1) +
          cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) :=
      ENat.toNat_le_of_le_natCast hrk_pair_ub
    have hk_y'_rk := hc_rk (padBits M (f x ++ [true])) tRun
    have hk_y'_ne : kPlain (padBits M (f x ++ [true])) ≠ ⊤ := kPlain_ne_top _
    have hk_y'_nat : (kPlain (padBits M (f x ++ [true]))).toNat ≤
        (rk tRun (padBits M (f x ++ [true]))).toNat + c_rk := by
      have hrk_y_ne : rk tRun (padBits M (f x ++ [true])) ≠ ⊤ := by
        have hlen_y : pL.eval ((padBits M (f x ++ [true])).length + ([] : List Bool).length) ≤
            tRun := by
          have h1 : (padBits M (f x ++ [true])).length + ([] : List Bool).length = M := by
            simp [length_padBits hfx1_len]
          have h3 : pL.eval M ≤ tPoly.eval M := by simp only [tPoly, Polynomial.eval_add]; omega
          exact (hpL_mono (by rw [h1])).trans h3
        exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
          ((condRKAt_mono_lam (by norm_num) tRun _ []).trans (hlen_rk _ [] tRun hlen_y))
      rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hk_y'_ne,
        ENat.natCast_toNat hrk_y_ne]
      exact hk_y'_rk
    have hk_fx_unp : (kPlain (f x)).toNat ≤
        (kPlain (padBits M (f x ++ [true]))).toNat + c_unp := by
      have h1 := hc_unp (Encodable.encode (padBits M (f x ++ [true])))
      simpa [kPlain_toNat_eq_universal, Encodable.encodek,
        unpadTrue_padBits_append_true (f x) M (by simpa using hfx1_len)] using h1
    have hchain := hc_chain x (f x)
    have hpre := hc_pre n x hxlen
    have hfx_len : (f x).length ≤ M := by
      simp only [List.length_append, List.length_singleton] at hfx1_len; omega
    have hT₀_tRun : T₀ + n + 2 ≤ tRun + M + 2 := by
      have h2 : pL.eval M ≤ tPoly.eval M := by simp only [tPoly, Polynomial.eval_add]; omega
      have h3 : T₀ ≤ pL.eval M := hT₀_le.trans (hpL_mono (hP_gt n).le)
      have h4 : n ≤ M := (hP_gt n).le
      dsimp [tRun]; omega
    have hT₁_tRun : T₁ + M + 2 ≤ tRun + M + 2 := by
      have h1 : T₁ ≤ pT2.eval M := hT₁_le.trans (by
        have := hpPadPair_ge (pT1.eval M + M)
        simpa [pT2, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using
          (by omega : pT1.eval M ≤ pPadPair.eval (pT1.eval M + M)))
      have h2 : pT2.eval M ≤ tPoly.eval M := by simp only [tPoly, Polynomial.eval_add]; omega
      dsimp [tRun]; omega
    have hclog_T₀ : Nat.clog 2 (T₀ + n + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
      (Nat.add_le_add_right (Nat.clog_mono_right 2 hT₀_tRun) 1).trans hlog_tRun
    have hclog_T₁ : Nat.clog 2 (T₁ + M + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
      (Nat.add_le_add_right (Nat.clog_mono_right 2 hT₁_tRun) 1).trans hlog_tRun
    have hclog_fx : Nat.clog 2 ((f x).length + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) := by
      have h1 : (f x).length + 2 ≤ tRun + M + 2 := by omega
      exact (Nat.add_le_add_right (Nat.clog_mono_right 2 h1) 1).trans hlog_tRun
    have hlog_tRun_r : Real.logb 2 (tRun : ℝ) ≤
        ((K_log * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) := by
      have ht_pos : (0 : ℝ) < tRun := by
        have : 2 ≤ tRun := by simp [tRun, tPoly, Polynomial.eval_add]
        exact_mod_cast (by omega : 0 < tRun)
      have hle : (tRun : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (tRun + M + 2) : ℕ) := by
        exact_mod_cast (by omega : tRun ≤ tRun + M + 2).trans
          (Nat.le_pow_clog (by omega : 1 < 2) (tRun + M + 2))
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) ht_pos hle
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      have h2 : ((Nat.clog 2 (tRun + M + 2) : ℕ) : ℝ) ≤
          ((K_log * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans hlog_tRun
      exact h1.trans h2
    have hα_r : α_unif ≤ ((b_unif + 2 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
      have hclog_pos : (1 : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos (Nat.clog 2 (n + 2))
      have hmul := mul_le_mul_of_nonneg_left (real_logb_add_two_le_clog_succ n)
        (Nat.cast_nonneg b_unif)
      have heq : ((b_unif + 2 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) =
          (b_unif : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
            2 * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by push_cast; ring
      dsimp [α_unif]; rw [heq]; linarith
    have hc_consts :
        ((cL + c_rk + c_unp : ℕ) : ℝ) ≤
          ((cL + c_rk + c_unp : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.succ_pos (Nat.clog 2 (n + 2)))
    have hc_sum_eq : (cL : ℝ) + (c_rk : ℝ) + (c_unp : ℝ) = ((cL + c_rk + c_unp : ℕ) : ℝ) := by
      push_cast; ring
    have h_rkPair_r : ((rk tRun (encPair encBits encBits
        (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) ≤
        (n : ℝ) + (cL : ℝ) + (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) +
          (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hrk_pair_nat
    have h_ky_r : ((kPlain (padBits M (f x ++ [true]))).toNat : ℝ) ≤
        ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) + (c_rk : ℝ) := by
      exact_mod_cast hk_y'_nat
    have h_kfx_r : ((kPlain (f x)).toNat : ℝ) ≤
        ((kPlain (padBits M (f x ++ [true]))).toNat : ℝ) + (c_unp : ℝ) := by
      exact_mod_cast hk_fx_unp
    have h_chain_r : ((kPlain x).toNat : ℝ) ≤
        ((condKPlain x (f x)).toNat : ℝ) + ((kPlain (f x)).toNat : ℝ) +
          (c_chain : ℝ) * ((Nat.clog 2 ((f x).length + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hchain
    have h_clog0_r : (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) ≤
        ((cPair * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
      push_cast; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hclog_T₀) (Nat.cast_nonneg _)
    have h_clog1_r : (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) ≤
        ((cPadPair * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
      push_cast; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hclog_T₁) (Nat.cast_nonneg _)
    have h_clog2_r : (c_chain : ℝ) * ((Nat.clog 2 ((f x).length + 2) + 1 : ℕ) : ℝ) ≤
        ((c_chain * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
      push_cast; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hclog_fx) (Nat.cast_nonneg _)
    have h_extra_eq :
        ((cPadPair * K_log : ℕ) : ℝ) + ((cPair * K_log : ℕ) : ℝ) + ((c_chain * K_log : ℕ) : ℝ) +
          (K_log : ℝ) + ((cL + c_rk + c_unp : ℕ) : ℝ) + (c_pre : ℝ) + ((b_unif + 2 : ℕ) : ℝ) ≤
        (C_extra : ℝ) := by
      dsimp [C_extra]; push_cast; linarith
    have h_extra_mul := mul_le_mul_of_nonneg_right h_extra_eq
      (show (0 : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) by positivity)
    have hfactor :
        (c_pre : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((b_unif + 2 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((cL + c_rk + c_unp : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((cPair * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((cPadPair * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((c_chain * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((K_log * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) ≤
        (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
      have heq : (c_pre : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((b_unif + 2 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((cL + c_rk + c_unp : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((cPair * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((cPadPair * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((c_chain * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
          ((K_log * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) =
        (((cPadPair * K_log : ℕ) : ℝ) + ((cPair * K_log : ℕ) : ℝ) +
          ((c_chain * K_log : ℕ) : ℝ) + (K_log : ℝ) +
          ((cL + c_rk + c_unp : ℕ) : ℝ) + (c_pre : ℝ) + ((b_unif + 2 : ℕ) : ℝ)) *
          ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; exact h_extra_mul
    calc ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ)
        ≤ ((rk tRun (encPair encBits encBits
            (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) -
            ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) + Real.logb 2 (tRun : ℝ) := hsoi
      _ ≤ (n : ℝ) + (cL : ℝ) + (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) +
            (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) -
            ((kPlain (padBits M (f x ++ [true]))).toNat : ℝ) + (c_rk : ℝ) +
            Real.logb 2 (tRun : ℝ) := by linarith [h_rkPair_r, h_ky_r]
      _ ≤ ((kPlain x).toNat : ℝ) + α_unif + (cL : ℝ) + (c_rk : ℝ) + (c_unp : ℝ) +
            (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) +
            (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) -
            ((kPlain (f x)).toNat : ℝ) + Real.logb 2 (tRun : ℝ) := by
          linarith [show (n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ) from hk_lb, h_kfx_r]
      _ ≤ ((condKPlain x (f x)).toNat : ℝ) + α_unif + ((cL + c_rk + c_unp : ℕ) : ℝ) +
            (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) +
            (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) +
            (c_chain : ℝ) * ((Nat.clog 2 ((f x).length + 2) + 1 : ℕ) : ℝ) +
            Real.logb 2 (tRun : ℝ) := by linarith [h_chain_r, hc_sum_eq]
      _ ≤ Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
              f (List.ofFn z) = f x).card : ℕ) : ℝ) +
            (c_pre : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
            ((b_unif + 2 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
            ((cL + c_rk + c_unp : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
            ((cPair * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
            ((cPadPair * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
            ((c_chain * K_log : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) +
            ((K_log * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) := by
          linarith [hpre, hα_r, hc_consts, h_clog0_r, h_clog1_r, h_clog2_r, hlog_tRun_r]
      _ ≤ Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
              f (List.ofFn z) = f x).card : ℕ) : ℝ) +
            (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
          linarith [hfactor]
  classical
  refine ⟨Finset.univ.filter goodPred, goodSet_of_unif_prob n goodPred _
    (by calc (1 / 2 : ℝ) = 1 - (1 / 4 + 1 / 4) := by norm_num
      _ ≤ _ := hGoodProb) hGood_of_both, fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv⟩

theorem lemma_worstSoICDToNoOWF_ae (hSoI : AEWorstSoICD) :
    ¬ ∃ f : List Bool → List Bool, IOOneWay f := by
  rintro ⟨f, hf⟩
  have hpad_poly := computableInPolyTime_padBits
  obtain ⟨c_f, d_f, hf_len⟩ := hf.polyTime.polyBounded_length.exists_le
  have hf_len' : ∀ (n : ℕ) (x : List Bool), x.length = n → (f x).length ≤ c_f * (n + 1) ^ d_f :=
    fun n x hx => by simpa [encBits_apply, hx] using hf_len x
  let P : Polynomial ℕ := Polynomial.C (c_f + 1) * (Polynomial.X + Polynomial.C 2) ^ (d_f + 1) +
    Polynomial.C 1
  have hP_len : ∀ (n : ℕ) (x : List Bool), x.length = n → (f x).length + 1 ≤ P.eval n :=
    fun n x hx => by
    have h1 := hf_len' n x hx
    have h2 : (n + 1) ^ d_f ≤ (n + 2) ^ (d_f + 1) :=
      (Nat.pow_le_pow_left (by omega) d_f).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d_f))
    have h3 := Nat.mul_le_mul_left c_f h2
    have h4 : c_f * (n + 2) ^ (d_f + 1) ≤ (c_f + 1) * (n + 2) ^ (d_f + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  let C_P : ℕ := (c_f + 1) * 2 ^ (d_f + 1) + 1
  have hP_le : ∀ n, P.eval n ≤ C_P * (n + 2) ^ (d_f + 1) := fun n => by
    have hpow1 : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : (c_f + 1) * (n + 2) ^ (d_f + 1) ≤ (c_f + 1) * 2 ^ (d_f + 1) * (n + 2) ^ (d_f + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    simp only [P, C_P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hP_gt : ∀ n, n < P.eval n := fun n => by
    have h1 : n + 2 ≤ (n + 2) ^ (d_f + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (n + 2)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  obtain ⟨c_soi, hc_soi_pos, hAE_cd⟩ := hSoI
  let E_f : ℕ → PMF (List Bool) := fun n =>
    (BitString.sampleList n).eval.map fun x =>
      encPair encBits encBits (padBits (P.eval n) x, padBits (P.eval n) (f x ++ [true]))
  have hE_f : PolySamplable E_f (fun n => 3 * P.eval n + 1) := by
    refine ⟨?_, fun n w hw => ?_, ?_⟩
    · exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
          (ComputableInPolyTime.unary_eval P))
        (ComputableInPolyTime.const 1)
    · dsimp only [E_f] at hw
      rw [PMF.mem_support_map_iff] at hw
      rcases hw with ⟨x, hx, rfl⟩
      rw [BitString.eval_sampleList] at hx
      have hlen := BitString.length_of_mem_support_uniformList hx
      have hPn := hP_gt n
      have hfx : (f x ++ [true]).length ≤ P.eval n := by
        have := hP_len n x hlen; simpa using this
      rw [encPair_apply]; dsimp only
      rw [List.length_append, length_frame, encBits_apply, encBits_apply,
        length_padBits (by omega), length_padBits hfx]
      omega
    · let sample : ℕ → ProbComp (List Bool) := fun n => do
        let x ← BitString.sampleList n
        pure (encPair encBits encBits (padBits (P.eval n) x, padBits (P.eval n) (f x ++ [true])))
      refine ⟨sample, ?_, fun n => by
        simp only [sample, E_f, ProbComp.eval_bind, ProbComp.eval_pure]; rfl⟩
      refine IsPPTOn.bind_with ComputableInPolyTime.id'.sampleList ?_
      refine ComputableInPolyTime.isPPTOn ?_
      have hn := ComputableInPolyTime.fst encUnary encBits
      have hx := ComputableInPolyTime.snd encUnary encBits
      have hM := (ComputableInPolyTime.unary_eval P).comp hn
      have hf1 := ComputableInPolyTime.bitsAppend (hf.polyTime.comp hx)
        (ComputableInPolyTime.const [true])
      have hp1 := hpad_poly.comp (hM.prod hx)
      have hp2 := hpad_poly.comp (hM.prod hf1)
      exact ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hp1) hp2)
        (fun _ => by simp [encPair_apply])
  obtain ⟨ρ_cd, c_cd, hShallow⟩ := random_string_computationally_shallow hE_f
  have hf1_poly : ComputableInPolyTime (fun x : List Bool => f x ++ [true]) encBits encBits :=
    ComputableInPolyTime.bitsAppend hf.polyTime (ComputableInPolyTime.const [true])
  obtain ⟨pPair, cPair, hpPair_ge, hpPair_mono, hpair_fn⟩ := exists_rk_pair_fn_le_rk hf1_poly
  obtain ⟨pPadPair, cPadPair, hpPadPair_ge, hpPadPair_mono, hpadPair_bd⟩ := exists_rk_pair_padBits
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen_rk⟩ := exists_condRKAt_le_length_add
  obtain ⟨c_rk, hc_rk⟩ := exists_kPlain_le_rk_add
  have hcomp_unp : Computable (fun m : ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) m)
        (Encodable.encode ([] : List Bool)) (fun w => Encodable.encode (unpadTrue w))) :=
    Computable.option_casesOn Primrec.decode.to_comp
      (Computable.const (Encodable.encode ([] : List Bool)))
      ((Primrec.encode.to_comp.comp (computable_unpadTrue.comp Computable.snd)).to₂)
  obtain ⟨c_unp, hc_unp⟩ := exists_complexity_universal_comp_le hcomp_unp
  obtain ⟨c_chain, hc_chain⟩ := exists_kPlain_le_condKPlain_add_kPlain
  obtain ⟨c_pre, hc_pre⟩ :=
    exists_condKPlain_le_log_preimage hf.polyTime.isComputable.computable_bits
  obtain ⟨b_unif, hb_unif⟩ := incompressible_kPlain_uniform
  let pT1 : Polynomial ℕ := pPair.comp (pL + Polynomial.X)
  let pT2 : Polynomial ℕ := pPadPair.comp (pT1 + Polynomial.X)
  let pLen3 : Polynomial ℕ := pL.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 1)
  let t₀Poly : Polynomial ℕ := ρ_cd + pT2 + pLen3 + Polynomial.X + Polynomial.C 2
  let tPoly : Polynomial ℕ :=
    (Polynomial.C 4 * (Polynomial.C 4 * (Polynomial.X + Polynomial.C 2)) ^ c_cd *
      (t₀Poly + Polynomial.C 2)) ^ c_soi + Polynomial.C 2
  obtain ⟨cTP, dTP, htPoly_bd⟩ := (ComputableInPolyTime.unary_eval tPoly).polyBounded.exists_le
  let K_log : ℕ :=
    Nat.clog 2 (cTP + 2) + (dTP + 1) * Nat.clog 2 (C_P + 2) + (dTP + 1) * (d_f + 1) + 1
  let C_extra : ℕ :=
    (cPadPair + cPair + c_chain + c_soi * (c_cd + 3)) * K_log +
      cL + c_rk + c_unp + c_pre + b_unif + 2 * c_soi + 10
  refine refute_ioOneWay_of_aeGoodSet hf P tPoly C_P d_f C_extra hP_le hP_gt ⟨0, fun n _ => ?_⟩
  let M : ℕ := P.eval n
  let t₀ : ℕ := t₀Poly.eval M
  let tRun : ℕ := tPoly.eval M
  let α_cd : ℕ := c_cd * (Nat.clog 2 (n + 2) + 1) + 2
  have ht₀_ge_M : M ≤ t₀ := by simp [t₀, t₀Poly, Polynomial.eval_add, Polynomial.eval_X]; omega
  have ht₀_ge_ρ : ρ_cd.eval n ≤ t₀ := by
    have h1 := ρ_cd.monotone_eval (hP_gt n).le
    have h2 : ρ_cd.eval M ≤ t₀ := by simp [t₀, t₀Poly, Polynomial.eval_add]; omega
    exact h1.trans h2
  have hT_le_tRun : (2 ^ α_cd * (t₀ + 2)) ^ c_soi ≤ tRun := by
    have hclog_2 : 2 ^ (Nat.clog 2 (n + 2) + 1) ≤ 4 * (M + 2) := by
      have h1 : Nat.clog 2 (n + 2) ≤ Nat.clog 2 (M + 2) := Nat.clog_mono_right 2 (by
        have := (hP_gt n).le; omega)
      have hcl_pos : 1 ≤ Nat.clog 2 (M + 2) := by
        by_contra h0
        have hcz : Nat.clog 2 (M + 2) = 0 := by omega
        have hle := Nat.le_pow_clog (by omega : 1 < 2) (M + 2)
        rw [hcz, pow_zero] at hle
        omega
      have hlt : 2 ^ (Nat.clog 2 (M + 2) - 1) < M + 2 := Nat.lt_of_not_le fun h => by
        have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h
        omega
      have h4 : 2 ^ (Nat.clog 2 (M + 2) + 1) = 4 * 2 ^ (Nat.clog 2 (M + 2) - 1) := by
        rw [show Nat.clog 2 (M + 2) + 1 = (Nat.clog 2 (M + 2) - 1) + 2 by omega, pow_add]
        ring
      calc 2 ^ (Nat.clog 2 (n + 2) + 1) ≤ 2 ^ (Nat.clog 2 (M + 2) + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 4 * (M + 2) := by omega
    have h2α : 2 ^ α_cd ≤ 4 * (4 * (M + 2)) ^ c_cd := by
      dsimp [α_cd]
      rw [add_comm _ 2, pow_add, mul_comm c_cd _, pow_mul]
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hclog_2 c_cd)
    have hpow := Nat.pow_le_pow_left (Nat.mul_le_mul_right (t₀ + 2) h2α) c_soi
    have ht_eq : tPoly.eval M =
        (4 * (4 * (M + 2)) ^ c_cd * (t₀ + 2)) ^ c_soi + 2 := by
      simp [tPoly, t₀, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X]
    dsimp [tRun]
    omega
  have ht₀_le_tRun : t₀ ≤ tRun := by
    have h1 : 1 ≤ 2 ^ α_cd := Nat.one_le_pow _ _ (by omega)
    have h2 : t₀ + 2 ≤ 2 ^ α_cd * (t₀ + 2) := Nat.le_mul_of_pos_left _ h1
    have h3 : t₀ + 2 ≤ (2 ^ α_cd * (t₀ + 2)) ^ c_soi :=
      h2.trans (Nat.le_self_pow hc_soi_pos.ne' _)
    omega
  have hShallow_good : 1 - 1 / (4 : ℝ) ≤
      (((BitString.uniformList n).map fun x =>
        decide (compDepth t₀ (encPair encBits encBits
          (padBits M x, padBits M (f x ++ [true]))) ≤ (α_cd : ℕ∞))) true).toReal := by
    have hsh := hShallow n t₀ ht₀_ge_ρ α_cd
    have hexp : -(α_cd : ℝ) + ((c_cd * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) = -2 := by
      dsimp [α_cd]; push_cast; ring
    rw [hexp] at hsh
    have h2neg2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / (4 : ℝ) := by norm_num
    rw [h2neg2] at hsh
    have hE_eq : E_f n = (BitString.uniformList n).map fun x =>
        encPair encBits encBits (padBits M x, padBits M (f x ++ [true])) := by
      dsimp [E_f, M]; rw [BitString.eval_sampleList]
    have hsh' : (((BitString.uniformList n).map fun x =>
        decide ((α_cd : ℕ∞) < compDepth t₀
          (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))))) true).toReal ≤
        1 / (4 : ℝ) := by
      rw [hE_eq, PMF.map_comp] at hsh
      exact hsh
    have hcomp := Probability.PMF.map_not_true (BitString.uniformList n) fun x =>
      decide ((α_cd : ℕ∞) < compDepth t₀
        (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))))
    have hmap_eq :
        ((BitString.uniformList n).map fun x =>
          decide (compDepth t₀ (encPair encBits encBits
            (padBits M x, padBits M (f x ++ [true]))) ≤ (α_cd : ℕ∞))) =
        ((BitString.uniformList n).map fun x =>
          !decide ((α_cd : ℕ∞) < compDepth t₀ (encPair encBits encBits
            (padBits M x, padBits M (f x ++ [true]))))) := by
      congr 1; funext x
      by_cases h : (α_cd : ℕ∞) < compDepth t₀
          (encPair encBits encBits (padBits M x, padBits M (f x ++ [true])))
      · rw [decide_eq_false (not_le.mpr h), decide_eq_true h, Bool.not_true]
      · rw [decide_eq_true (not_lt.mp h), decide_eq_false h, Bool.not_false]
    rw [hmap_eq, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  let α_unif : ℝ := (b_unif : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) + 2
  have h2α : (2 : ℝ) ^ α_unif = 4 * ((n + 2 : ℕ) : ℝ) ^ b_unif := by
    rw [show α_unif = (b_unif : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) + 2 from rfl,
      Real.rpow_add (by norm_num), mul_comm (b_unif : ℝ) _, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
    norm_num; ring
  have hUnif_good : 1 - 1 / (4 : ℝ) ≤
      (((BitString.uniformList n).map fun x =>
        decide ((n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))) true).toReal := by
    have hinc := hb_unif n α_unif
    have hcomp := Probability.PMF.map_not_true (BitString.uniformList n) fun x =>
      decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif)
    have hle : (((BitString.uniformList n).map fun x =>
        decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif)) true).toReal ≤ 1 / (4 : ℝ) := by
      refine hinc.trans (le_of_eq ?_)
      rw [h2α]
      have hn2 : ((n + 2 : ℕ) : ℝ) ^ b_unif ≠ 0 := by positivity
      field_simp [hn2]
    have hmap_eq :
        ((BitString.uniformList n).map fun x =>
          decide ((n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))) =
        ((BitString.uniformList n).map fun x =>
          !decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif)) := by
      congr 1; funext x
      by_cases h : ((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif
      · rw [decide_eq_false (not_le.mpr h), decide_eq_true h, Bool.not_true]
      · rw [decide_eq_true (not_lt.mp h), decide_eq_false h, Bool.not_false]
    rw [hmap_eq, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  have hGoodProb := prob_union_bad_le (BitString.uniformList n)
    (fun x => x.length = n ∧
      compDepth t₀ (encPair encBits encBits
        (padBits M x, padBits M (f x ++ [true]))) ≤ (α_cd : ℕ∞))
    (fun x => (n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))
    (by
      refine hShallow_good.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ (BitString.uniformList n).support
      · have hl := BitString.length_of_mem_support_uniformList hx
        simp only [eq_comm (a := true), decide_eq_true_eq]
        simp only [hl, true_and]; exact le_rfl
      · have h0 : BitString.uniformList n x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hx
        simp [h0])
    hUnif_good
  have hlog_tRun : Nat.clog 2 (tRun + M + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
    clog_tRun_le_K_log tPoly M n C_P d_f cTP dTP (hP_le n)
      (fun m => by simpa [encUnary_apply] using htPoly_bd m)
  let goodPred : BitString n → Prop := fun u =>
    let x := List.ofFn u
    condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
    ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
      Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
        f (List.ofFn z) = f x).card : ℕ) : ℝ) +
        (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)
  have hGood_of_both : ∀ u : BitString n,
      ((List.ofFn u).length = n ∧
        compDepth t₀ (encPair encBits encBits
          (padBits M (List.ofFn u), padBits M (f (List.ofFn u) ++ [true]))) ≤ (α_cd : ℕ∞)) ∧
        (n : ℝ) - α_unif ≤ ((kPlain (List.ofFn u)).toNat : ℝ) →
      goodPred u := by
    intro u ⟨⟨hxlen, hcd_le⟩, hk_lb⟩
    let x := List.ofFn u
    let x' := padBits M x
    let y' := padBits M (f x ++ [true])
    have hx'len : x'.length = M := length_padBits (hxlen ▸ (hP_gt n).le)
    have hfx1_len : (f x ++ [true]).length ≤ M := by
      have := hP_len n x hxlen; simpa [M] using this
    have hy'len : y'.length = M := length_padBits hfx1_len
    have hpair_len : (encPair encBits encBits (x', y')).length = 3 * M + 1 := by
      simp [encPair_apply, length_frame, hx'len, hy'len]; omega
    have hrk_t0_ne : rk t₀ (encPair encBits encBits (x', y')) ≠ ⊤ := by
      have hlen_t0 : pL.eval ((encPair encBits encBits (x', y')).length + ([] : List Bool).length) ≤
          t₀ := by
        rw [hpair_len]
        have h1 : pLen3.eval M ≤ t₀Poly.eval M := by
          simp [t₀Poly, Polynomial.eval_add]; omega
        simpa [pLen3, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X] using h1
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        ((condRKAt_mono_lam (by norm_num) t₀ _ []).trans (hlen_rk _ [] t₀ hlen_t0))
    let T := (2 ^ α_cd * (t₀ + 2)) ^ c_soi
    obtain ⟨hcond_T_ne, hrk_y'_ne, hSoI_T⟩ :=
      hAE_cd M t₀ α_cd x' y' ht₀_ge_M hx'len hy'len hcd_le hrk_t0_ne
    have hcond_anti : condRK tRun x' y' ≤ condRK T x' y' :=
      condRKAt_anti_time (2 / 3) x' y' hT_le_tRun
    have hcond_ne : condRK tRun x' y' ≠ ⊤ := ne_top_of_le_ne_top hcond_T_ne hcond_anti
    refine ⟨hcond_ne, ?_⟩
    have hcond_toNat : ((condRK tRun x' y').toNat : ℝ) ≤ ((condRK T x' y').toNat : ℝ) := by
      have : (condRK tRun x' y').toNat ≤ (condRK T x' y').toNat := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hcond_ne, ENat.natCast_toNat hcond_T_ne]
        exact hcond_anti
      exact_mod_cast this
    let T₀ := pL.eval (x.length + ([] : List Bool).length)
    let T₁ := pPair.eval (T₀ + x.length)
    have hxlen0 : x.length + ([] : List Bool).length = n := by dsimp [x]; simp [hxlen]
    have hT₀_le : T₀ ≤ pL.eval n := hpL_mono (by rw [hxlen0])
    have hT₁_le : T₁ ≤ pT1.eval M := by
      have hM_ge_n : n ≤ M := (hP_gt n).le
      have hx0 : x.length + ([] : List Bool).length ≤ M := hxlen0.le.trans hM_ge_n
      have hxM : x.length ≤ M := by dsimp [x]; rw [hxlen]; exact hM_ge_n
      have h1 : T₀ + x.length ≤ pL.eval M + M := add_le_add (hpL_mono hx0) hxM
      simpa [pT1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hpPair_mono h1
    have hT₂_le : pPadPair.eval (T₁ + M) ≤ t₀ := by
      have h1 := hpPadPair_mono (by omega : T₁ + M ≤ pT1.eval M + M)
      have h2 : pT2.eval M ≤ t₀Poly.eval M := by simp [t₀Poly, Polynomial.eval_add]; omega
      exact h1.trans (by simpa [pT2, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        using h2)
    have hrk_T₀ : rk T₀ x ≤ (x.length + cL : ℕ) :=
      (condRKAt_mono_lam (by norm_num) T₀ x []).trans (hlen_rk x [] T₀ le_rfl)
    have hpair1 := hpair_fn T₀ x T₁ le_rfl
    have hpair2 := hpadPair_bd T₁ t₀ M x (f x ++ [true]) (hxlen ▸ (hP_gt n).le) hfx1_len hT₂_le
    have hrk_pair_ub :
        rk t₀ (encPair encBits encBits (x', y')) ≤
        ((n + cL + cPair * (Nat.clog 2 (T₀ + n + 2) + 1) +
          cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) : ℕ) : ℕ∞) := by
      calc rk t₀ (encPair encBits encBits (x', y'))
          ≤ rk T₁ (encPair encBits encBits (x, f x ++ [true])) +
              (cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) : ℕ) := hpair2
        _ ≤ rk T₀ x + (cPair * (Nat.clog 2 (T₀ + x.length + 2) + 1) : ℕ) +
              (cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) : ℕ) :=
            add_le_add hpair1 le_rfl
        _ ≤ (n + cL : ℕ) + (cPair * (Nat.clog 2 (T₀ + n + 2) + 1) : ℕ) +
              (cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) : ℕ) := by
            rw [hxlen] at hrk_T₀ ⊢
            exact add_le_add (add_le_add hrk_T₀ le_rfl) le_rfl
        _ = _ := by push_cast; ring
    have hrk_pair_nat :
        (rk t₀ (encPair encBits encBits (x', y'))).toNat ≤
        n + cL + cPair * (Nat.clog 2 (T₀ + n + 2) + 1) +
          cPadPair * (Nat.clog 2 (T₁ + M + 2) + 1) :=
      ENat.toNat_le_of_le_natCast hrk_pair_ub
    have hk_y'_rk := hc_rk y' T
    have hk_y'_ne : kPlain y' ≠ ⊤ := kPlain_ne_top _
    have hk_y'_nat : (kPlain y').toNat ≤ (rk T y').toNat + c_rk := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hk_y'_ne,
        ENat.natCast_toNat hrk_y'_ne]
      exact hk_y'_rk
    have hk_fx_unp : (kPlain (f x)).toNat ≤ (kPlain y').toNat + c_unp := by
      have h1 := hc_unp (Encodable.encode y')
      simpa [y', kPlain_toNat_eq_universal, Encodable.encodek,
        unpadTrue_padBits_append_true (f x) M (by simpa using hfx1_len)] using h1
    have hchain := hc_chain x (f x)
    have hpre := hc_pre n x hxlen
    have hfx_len : (f x).length ≤ M := by
      simp only [List.length_append, List.length_singleton] at hfx1_len; omega
    have hT₀_tRun : T₀ + n + 2 ≤ tRun + M + 2 := by
      have h1 : pL.eval M ≤ pLen3.eval M := by
        simpa [pLen3, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X] using hpL_mono (by omega : M ≤ 3 * M + 1)
      have h2 : pLen3.eval M ≤ t₀Poly.eval M := by simp only [t₀Poly, Polynomial.eval_add]; omega
      have h3 : T₀ ≤ pL.eval M := hT₀_le.trans (hpL_mono (hP_gt n).le)
      have h4 : n ≤ M := (hP_gt n).le
      have h5 : t₀Poly.eval M ≤ tRun := ht₀_le_tRun
      omega
    have hT₁_tRun : T₁ + M + 2 ≤ tRun + M + 2 := by
      have h1 : T₁ ≤ pT2.eval M := hT₁_le.trans (by
        have := hpPadPair_ge (pT1.eval M + M)
        simpa [pT2, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using
          (by omega : pT1.eval M ≤ pPadPair.eval (pT1.eval M + M)))
      have h2 : pT2.eval M ≤ t₀Poly.eval M := by simp only [t₀Poly, Polynomial.eval_add]; omega
      have h5 : t₀Poly.eval M ≤ tRun := ht₀_le_tRun
      omega
    have hclog_T₀ : Nat.clog 2 (T₀ + n + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
      (Nat.add_le_add_right (Nat.clog_mono_right 2 hT₀_tRun) 1).trans hlog_tRun
    have hclog_T₁ : Nat.clog 2 (T₁ + M + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
      (Nat.add_le_add_right (Nat.clog_mono_right 2 hT₁_tRun) 1).trans hlog_tRun
    have hclog_fx : Nat.clog 2 ((f x).length + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) := by
      have h1 : (f x).length + 2 ≤ tRun + M + 2 := by omega
      exact (Nat.add_le_add_right (Nat.clog_mono_right 2 h1) 1).trans hlog_tRun
    let cl : ℝ := ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)
    have hcl_pos : (1 : ℝ) ≤ cl := by dsimp [cl]; exact_mod_cast Nat.succ_pos (Nat.clog 2 (n + 2))
    have hlog_t0_r : Real.logb 2 ((t₀ + 2 : ℕ) : ℝ) ≤ (K_log : ℝ) * cl := by
      have ht_le : t₀ + 2 ≤ tRun + M + 2 := by have := ht₀_le_tRun; omega
      have hle : ((t₀ + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (tRun + M + 2) : ℕ) := by
        exact_mod_cast ht_le.trans (Nat.le_pow_clog (by omega : 1 < 2) (tRun + M + 2))
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      dsimp [cl]; exact h1.trans (by exact_mod_cast (Nat.le_succ _).trans hlog_tRun)
    have hα_cd_r : (α_cd : ℝ) ≤ ((c_cd + 2 : ℕ) : ℝ) * ((K_log : ℝ) * cl) := by
      have hK1 : 1 ≤ K_log := by dsimp [K_log]; omega
      have h1 : Nat.clog 2 (n + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
        Nat.le_mul_of_pos_left _ hK1
      have h2 : 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) := Nat.mul_pos hK1 (Nat.succ_pos _)
      have hnat : α_cd ≤ (c_cd + 2) * (K_log * (Nat.clog 2 (n + 2) + 1)) := by
        have hmul := Nat.mul_le_mul_left c_cd h1
        have heq : (c_cd + 2) * (K_log * (Nat.clog 2 (n + 2) + 1)) =
            c_cd * (K_log * (Nat.clog 2 (n + 2) + 1)) +
              2 * (K_log * (Nat.clog 2 (n + 2) + 1)) := by ring
        dsimp [α_cd]; omega
      dsimp [cl]; exact_mod_cast hnat
    have hα_r : α_unif ≤ ((b_unif + 2 : ℕ) : ℝ) * cl := by
      have hmul := mul_le_mul_of_nonneg_left (real_logb_add_two_le_clog_succ n)
        (Nat.cast_nonneg b_unif)
      have heq : ((b_unif + 2 : ℕ) : ℝ) * cl = (b_unif : ℝ) * cl + 2 * cl := by push_cast; ring
      dsimp [α_unif]; rw [heq]; linarith
    have hc_consts : ((cL + c_rk + c_unp : ℕ) : ℝ) ≤ ((cL + c_rk + c_unp : ℕ) : ℝ) * cl :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hcl_pos
    have hc_sum_eq : (cL : ℝ) + (c_rk : ℝ) + (c_unp : ℝ) = ((cL + c_rk + c_unp : ℕ) : ℝ) := by
      push_cast; ring
    have h_rkPair_r : ((rk t₀ (encPair encBits encBits (x', y'))).toNat : ℝ) ≤
        (n : ℝ) + (cL : ℝ) + (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) +
          (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hrk_pair_nat
    have h_ky_r : ((kPlain y').toNat : ℝ) ≤ ((rk T y').toNat : ℝ) + (c_rk : ℝ) := by
      exact_mod_cast hk_y'_nat
    have h_kfx_r : ((kPlain (f x)).toNat : ℝ) ≤ ((kPlain y').toNat : ℝ) + (c_unp : ℝ) := by
      exact_mod_cast hk_fx_unp
    have h_chain_r : ((kPlain x).toNat : ℝ) ≤
        ((condKPlain x (f x)).toNat : ℝ) + ((kPlain (f x)).toNat : ℝ) +
          (c_chain : ℝ) * ((Nat.clog 2 ((f x).length + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hchain
    have h_clog0_r : (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) ≤
        ((cPair * K_log : ℕ) : ℝ) * cl := by
      dsimp [cl]; push_cast; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hclog_T₀) (Nat.cast_nonneg _)
    have h_clog1_r : (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) ≤
        ((cPadPair * K_log : ℕ) : ℝ) * cl := by
      dsimp [cl]; push_cast; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hclog_T₁) (Nat.cast_nonneg _)
    have h_clog2_r : (c_chain : ℝ) * ((Nat.clog 2 ((f x).length + 2) + 1 : ℕ) : ℝ) ≤
        ((c_chain * K_log : ℕ) : ℝ) * cl := by
      dsimp [cl]; push_cast; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hclog_fx) (Nat.cast_nonneg _)
    have hc_soi_bd : (c_soi : ℝ) * (Real.logb 2 ((t₀ + 2 : ℕ) : ℝ) + (α_cd : ℝ) + 1) ≤
        ((c_soi * (c_cd + 3) * K_log + 2 * c_soi : ℕ) : ℝ) * cl := by
      have h1 : Real.logb 2 ((t₀ + 2 : ℕ) : ℝ) + (α_cd : ℝ) + 1 ≤
          (((c_cd + 3) * K_log + 2 : ℕ) : ℝ) * cl := by
        have hrhs : (((c_cd + 3) * K_log + 2 : ℕ) : ℝ) * cl =
            (K_log : ℝ) * cl + ((c_cd + 2 : ℕ) : ℝ) * ((K_log : ℝ) * cl) + 2 * cl := by
          push_cast; ring
        rw [hrhs]; linarith
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg c_soi)).trans_eq (by push_cast; ring)
    have h_extra_eq :
        ((cPadPair * K_log : ℕ) : ℝ) + ((cPair * K_log : ℕ) : ℝ) + ((c_chain * K_log : ℕ) : ℝ) +
          ((c_soi * (c_cd + 3) * K_log + 2 * c_soi : ℕ) : ℝ) +
          ((cL + c_rk + c_unp : ℕ) : ℝ) + (c_pre : ℝ) + ((b_unif + 2 : ℕ) : ℝ) ≤
        (C_extra : ℝ) := by dsimp [C_extra]; push_cast; linarith
    have h_extra_mul := mul_le_mul_of_nonneg_right h_extra_eq (show (0 : ℝ) ≤ cl by positivity)
    have hfactor :
        (c_pre : ℝ) * cl + ((b_unif + 2 : ℕ) : ℝ) * cl +
          ((cL + c_rk + c_unp : ℕ) : ℝ) * cl + ((cPair * K_log : ℕ) : ℝ) * cl +
          ((cPadPair * K_log : ℕ) : ℝ) * cl + ((c_chain * K_log : ℕ) : ℝ) * cl +
          ((c_soi * (c_cd + 3) * K_log + 2 * c_soi : ℕ) : ℝ) * cl ≤
        (C_extra : ℝ) * cl := by
      have heq : (c_pre : ℝ) * cl + ((b_unif + 2 : ℕ) : ℝ) * cl +
          ((cL + c_rk + c_unp : ℕ) : ℝ) * cl + ((cPair * K_log : ℕ) : ℝ) * cl +
          ((cPadPair * K_log : ℕ) : ℝ) * cl + ((c_chain * K_log : ℕ) : ℝ) * cl +
          ((c_soi * (c_cd + 3) * K_log + 2 * c_soi : ℕ) : ℝ) * cl =
        (((cPadPair * K_log : ℕ) : ℝ) + ((cPair * K_log : ℕ) : ℝ) +
          ((c_chain * K_log : ℕ) : ℝ) + ((c_soi * (c_cd + 3) * K_log + 2 * c_soi : ℕ) : ℝ) +
          ((cL + c_rk + c_unp : ℕ) : ℝ) + (c_pre : ℝ) + ((b_unif + 2 : ℕ) : ℝ)) * cl := by ring
      rw [heq]; exact h_extra_mul
    calc ((condRK tRun x' y').toNat : ℝ)
        ≤ ((condRK T x' y').toNat : ℝ) := hcond_toNat
      _ ≤ ((rk t₀ (encPair encBits encBits (x', y'))).toNat : ℝ) - ((rk T y').toNat : ℝ) +
            (c_soi : ℝ) * (Real.logb 2 ((t₀ + 2 : ℕ) : ℝ) + (α_cd : ℝ) + 1) := hSoI_T
      _ ≤ (n : ℝ) + (cL : ℝ) + (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) +
            (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) -
            ((kPlain y').toNat : ℝ) + (c_rk : ℝ) +
            (c_soi : ℝ) * (Real.logb 2 ((t₀ + 2 : ℕ) : ℝ) + (α_cd : ℝ) + 1) := by
          linarith [h_rkPair_r, h_ky_r]
      _ ≤ ((kPlain x).toNat : ℝ) + α_unif + (cL : ℝ) + (c_rk : ℝ) + (c_unp : ℝ) +
            (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) +
            (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) -
            ((kPlain (f x)).toNat : ℝ) +
            (c_soi : ℝ) * (Real.logb 2 ((t₀ + 2 : ℕ) : ℝ) + (α_cd : ℝ) + 1) := by
          linarith [show (n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ) from hk_lb, h_kfx_r]
      _ ≤ ((condKPlain x (f x)).toNat : ℝ) + α_unif + ((cL + c_rk + c_unp : ℕ) : ℝ) +
            (cPair : ℝ) * ((Nat.clog 2 (T₀ + n + 2) + 1 : ℕ) : ℝ) +
            (cPadPair : ℝ) * ((Nat.clog 2 (T₁ + M + 2) + 1 : ℕ) : ℝ) +
            (c_chain : ℝ) * ((Nat.clog 2 ((f x).length + 2) + 1 : ℕ) : ℝ) +
            (c_soi : ℝ) * (Real.logb 2 ((t₀ + 2 : ℕ) : ℝ) + (α_cd : ℝ) + 1) := by
          linarith [h_chain_r, hc_sum_eq]
      _ ≤ Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
              f (List.ofFn z) = f x).card : ℕ) : ℝ) +
            (c_pre : ℝ) * cl + ((b_unif + 2 : ℕ) : ℝ) * cl +
            ((cL + c_rk + c_unp : ℕ) : ℝ) * cl + ((cPair * K_log : ℕ) : ℝ) * cl +
            ((cPadPair * K_log : ℕ) : ℝ) * cl + ((c_chain * K_log : ℕ) : ℝ) * cl +
            ((c_soi * (c_cd + 3) * K_log + 2 * c_soi : ℕ) : ℝ) * cl := by
          linarith [hpre, hα_r, hc_consts, h_clog0_r, h_clog1_r, h_clog2_r, hc_soi_bd]
      _ ≤ Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
              f (List.ofFn z) = f x).card : ℕ) : ℝ) + (C_extra : ℝ) * cl := by
          linarith [hfactor]
  classical
  refine ⟨Finset.univ.filter goodPred, goodSet_of_unif_prob n goodPred _
    (by calc (1 / 2 : ℝ) = 1 - (1 / 4 + 1 / 4) := by norm_num
      _ ≤ _ := hGoodProb) hGood_of_both, fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv⟩

end Papers.arxiv_2409_12744
