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

public import Papers.arxiv_2409_12744.BinaryParamBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Randomized Time-Bounded Kolmogorov Complexity Simulation Toolkit (Section 4)

Master `rK^t` simulation theorem (`exists_condRKAt_map_of_binaryParam`) via
`BinaryParamBridge.exists_condRandRunFor_of_binaryParam_boundedPrefix`, together with
specialized simulation corollaries for dropping `0^n`, pairing `(x, f(x))`, and
padding/unpadding bit strings and pairs.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Master `rK^t` Simulation Theorem (`BinaryParamBridge`) -/

/-- **Master `rK^t` simulation theorem**: if condition `FCond(M, y')` and postprocessing
`FOut((M, z), y')` are computable in polynomial time (with `M` in unary), then any `rK^T_λ`
program for `a` given `FCond(M, y')` lifts to an `rK^{t'}_λ` program for `FOut((M, a), y')`
given `y'`, with overhead `O(log(T + M + 2))` bits and polynomial time blowup in `T + M + k +
  |y'|`. -/
theorem exists_condRKAt_map_of_binaryParam
    {FCond : ℕ × List Bool → List Bool}
    {FOut : (ℕ × List Bool) × List Bool → List Bool}
    (hFCond : ComputableInPolyTime FCond (encPair encUnary encBits) encBits)
    (hFOut : ComputableInPolyTime FOut (encPair (encPair encUnary encBits) encBits) encBits) :
    ∃ (pSim : Polynomial ℕ) (cSim : ℕ),
      (∀ m, m + 1 ≤ pSim.eval m) ∧ Monotone pSim.eval ∧
      ∀ {lam : ℝ} {M T k t' : ℕ} {a y' : List Bool},
        condRKAt lam T a (FCond (M, y')) ≤ k →
        pSim.eval (T + M + k + y'.length) ≤ t' →
        condRKAt lam t' (FOut ((M, a), y')) y' ≤
          k + cSim * (Nat.clog 2 (T + M + 2) + 1) := by
  let encUn := encPair (encPair encUnary encBits) encBits
  let getM : (ℕ × List Bool) × List Bool → ℕ :=
    fun a => Cslib.BitString.boundedBinaryValue a.1.1 (unframe a.1.2).reverse
  let getT : (ℕ × List Bool) × List Bool → ℕ := fun a => a.1.1 - getM a
  let getP : (ℕ × List Bool) × List Bool → List Bool := fun a => dropFrame a.1.2
  have hgetM : ComputableInPolyTime getM encUn encUnary := by
    have hbound : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.1)
        encUn encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hw : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2)
        encUn encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hrev : ComputableInPolyTime
        (fun a : (ℕ × List Bool) × List Bool => (unframe a.1.2).reverse)
        encUn encBits :=
      ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.unframe.comp hw)
    exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hbound hrev
  have hgetT : ComputableInPolyTime getT encUn encUnary := by
    have h1 : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.1)
        encUn encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    exact ComputableInPolyTime.unary_sub' h1 hgetM
  have hgetP : ComputableInPolyTime getP encUn encBits := by
    have hw : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2)
        encUn encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    exact ComputableInPolyTime.dropFrame.comp hw
  let cap : (ℕ × List Bool) × List Bool → ℕ := fun a => getT a
  have hcap : ComputableInPolyTime cap encUn encUnary := hgetT
  let F : ((ℕ × List Bool) × List Bool) × List Bool → List Bool := fun ar =>
    let a := ar.1
    let r := ar.2
    let M := getM a
    let T := getT a
    let p := getP a
    let y' := a.2
    let b := FCond (M, y')
    (condRandRunFor p b (r.take T) T).elim [] (fun z => FOut ((M, z), y'))
  have hF : ComputableInPolyTime F (encPair encUn encBits) encBits := by
    have ha : ComputableInPolyTime (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.1)
        (encPair encUn encBits) encUn := ComputableInPolyTime.fst encUn encBits
    have hr : ComputableInPolyTime (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.2)
        (encPair encUn encBits) encBits := ComputableInPolyTime.snd encUn encBits
    have hy' : ComputableInPolyTime (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.1.2)
        (encPair encUn encBits) encBits :=
      (ComputableInPolyTime.snd (encPair encUnary encBits) encBits).comp ha
    have hM := hgetM.comp ha
    have hT := hgetT.comp ha
    have hP := hgetP.comp ha
    have hB : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => FCond (getM ar.1, ar.1.2))
        (encPair encUn encBits) encBits :=
      hFCond.comp (hM.prod hy')
    have htake : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.2.take (getT ar.1))
        (encPair encUn encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hr hT
    have hrun : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool =>
          condRandRunFor (getP ar.1) (FCond (getM ar.1, ar.1.2)) (ar.2.take (getT ar.1))
            (getT ar.1))
        (encPair encUn encBits) (encOption encBits) :=
      ComputableInPolyTime.of_enc_eq
        (computableInPolyTime_condRandRunFor.comp
          (ComputableInPolyTime.prod (ComputableInPolyTime.prod (ComputableInPolyTime.prod hP hB)
            htake) hT))
        (fun _ => rfl)
    have hsome : ComputableInPolyTime
        (fun pz : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          FOut ((getM pz.1.1, pz.2), pz.1.1.2))
        (encPair (encPair encUn encBits) encBits) encBits := by
      have hpz1 := ComputableInPolyTime.fst (encPair encUn encBits) encBits
      have hpz2 := ComputableInPolyTime.snd (encPair encUn encBits) encBits
      exact hFOut.comp (((hM.comp hpz1).prod hpz2).prod (hy'.comp hpz1))
    exact ComputableInPolyTime.optionElimWithInput hrun (ComputableInPolyTime.const []) hsome
  have hagree : ∀ a (r : List Bool), F (a, r) = F (a, r.take (cap a + 1)) := by
    intro a r
    dsimp only [F, cap]
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
  obtain ⟨pF, hdr, hpF_ge, hpF_mono, hpF_run⟩ :=
    exists_condRandRunFor_of_binaryParam_boundedPrefix hcap hF hagree
  let pIn : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 20
  let pSim : Polynomial ℕ := pF.comp pIn + Polynomial.X + Polynomial.C 1
  let cSim : ℕ := hdr.length + 10
  refine ⟨pSim, cSim, fun m => ?_, fun a b hab => pSim.monotone_eval hab, ?_⟩
  · simp [pSim, Polynomial.eval_add, Polynomial.eval_X]
  · intro lam M T k t' a y' hcond ht'
    rw [condRKAt_le_natCast_iff] at hcond
    rcases hcond with ⟨p, hp_len, hp_prob⟩
    let w : List Bool := encPair encNat encBits (M, p)
    let prog : List Bool := hdr ++ encPair encNat encBits (T + M, w)
    have hgetM_eq : getM ((T + M, w), y') = M := by
      simp only [getM, w, unframe_encPair, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
        Cslib.BitString.binaryValue_reverse_bits]
      omega
    have hgetT_eq : getT ((T + M, w), y') = T := by
      simp only [getT, hgetM_eq]; omega
    have hgetP_eq : getP ((T + M, w), y') = p := by simp [getP, w]
    have hw_len : w.length ≤ k + 2 * Nat.clog 2 (M + 2) + 1 := by
      have h1 := length_encPair_encNat_bits M p
      dsimp only [w]
      omega
    have hclogM_le : Nat.clog 2 (M + 2) ≤ Nat.clog 2 (T + M + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hclog_le_val : Nat.clog 2 (M + 2) ≤ M + 2 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr Nat.lt_two_pow_self.le
    have harg_le : (T + M) + w.length + y'.length ≤ pIn.eval (T + M + k + y'.length) := by
      simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
    have ht'_ge_pF : pF.eval ((T + M) + w.length + y'.length) ≤ t' := by
      have h1 := hpF_mono harg_le
      have h2 : pF.eval (pIn.eval (T + M + k + y'.length)) ≤ pSim.eval (T + M + k + y'.length) := by
        simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        omega
      exact h1.trans (h2.trans ht')
    have hT_le_t' : T ≤ t' := by
      have h1 : T ≤ T + M + k + y'.length := by omega
      have h2 : T + M + k + y'.length + 1 ≤ pSim.eval (T + M + k + y'.length) := by
        simp [pSim, Polynomial.eval_add, Polynomial.eval_X]
      omega
    have hprog_len : prog.length ≤ k + cSim * (Nat.clog 2 (T + M + 2) + 1) := by
      have h1 := length_encPair_encNat_bits (T + M) w
      have h2 : prog.length = hdr.length + (encPair encNat encBits (T + M, w)).length :=
        List.length_append
      have hc1 : 4 * Nat.clog 2 (T + M + 2) ≤ cSim * Nat.clog 2 (T + M + 2) :=
        Nat.mul_le_mul_right _ (by dsimp only [cSim]; omega)
      have hc2 : hdr.length + 2 ≤ cSim := by dsimp only [cSim]; omega
      nlinarith
    have hprob_ge : lam ≤ randProb prog y' t' (FOut ((M, a), y')) := by
      refine hp_prob.trans ?_
      rw [randProb_eq]
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      have hLHS : ((BitString.uniformList T).map fun r =>
          decide (condRandRunFor p (FCond (M, y')) r T = some a)) =
          ((BitString.uniformList t').map fun r =>
            decide (condRandRunFor p (FCond (M, y')) (r.take T) T = some a)) := by
        rw [← BitString.uniformList_take hT_le_t', PMF.map_comp]
        rfl
      rw [hLHS]
      refine Cslib.Probability.PMF.map_true_mono _ fun r _ hr => ?_
      simp only [decide_eq_true_eq] at hr ⊢
      rw [hpF_run (T + M) w y' r t' ht'_ge_pF]
      dsimp only [F]
      rw [hgetM_eq, hgetT_eq, hgetP_eq, hr]
      rfl
    exact (condRKAt_le_length hprob_ge).trans (Nat.cast_le.mpr hprog_len)

/-- Unconditional form of dropping `0^n` condition:
`rK^{t'}(y) ≤ rK^T(y | 0^n) + c * (⌈log₂(T + n + 2)⌉ + 1)` whenever `t' ≥ p(T + n + |y|)`. -/
theorem exists_rk_le_condRK_zeroes :
    ∃ (pSim : Polynomial ℕ) (c : ℕ),
      (∀ m, m + 1 ≤ pSim.eval m) ∧ Monotone pSim.eval ∧
      ∀ (n T : ℕ) (y : List Bool) (t' : ℕ),
        pSim.eval (T + n + y.length) ≤ t' →
        rk t' y ≤ condRK T y (List.replicate n false) +
          (c * (Nat.clog 2 (T + n + 2) + 1) : ℕ) := by
  let FCond : ℕ × List Bool → List Bool := fun a => List.replicate a.1 false
  let FOut : (ℕ × List Bool) × List Bool → List Bool := fun a => a.1.2
  have hFCond : ComputableInPolyTime FCond (encPair encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.fst encUnary encBits)
  have hFOut : ComputableInPolyTime FOut (encPair (encPair encUnary encBits) encBits) encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
  obtain ⟨p0, c0, hp0_ge, hp0_mono, hsim⟩ := exists_condRKAt_map_of_binaryParam hFCond hFOut
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen⟩ := exists_condRKAt_le_length_add
  let pSim : Polynomial ℕ :=
    p0.comp (Polynomial.X + Polynomial.C cL) + pL.comp (Polynomial.X + Polynomial.C cL)
  refine ⟨pSim, c0, fun m => ?_, fun a b hab => pSim.monotone_eval hab, fun n T y t' ht' => ?_⟩
  · have h1 := hpL_ge (m + cL)
    simp only [pSim, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C,
      Polynomial.eval_X] at h1 ⊢
    omega
  · by_cases hbig : (y.length + cL : ℕ∞) < condRK T y (List.replicate n false)
    · have htL : pL.eval (y.length + ([] : List Bool).length) ≤ t' := by
        have h1 : pL.eval (y.length + ([] : List Bool).length) ≤
            pL.eval (T + n + y.length + cL) :=
          hpL_mono (by simp; omega)
        have h2 : pL.eval (T + n + y.length + cL) ≤ pSim.eval (T + n + y.length) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X]
        exact h1.trans (h2.trans ht')
      have hrk : rk t' y ≤ (y.length + cL : ℕ) := by
        calc rk t' y = condRKAt (2 / 3) t' y [] := rfl
          _ ≤ condRKAt 1 t' y [] := condRKAt_mono_lam (by norm_num) t' y []
          _ ≤ (y.length + cL : ℕ) := hlen y [] t' htL
      exact hrk.trans (hbig.le.trans le_self_add)
    · push Not at hbig
      have hne : condRK T y (List.replicate n false) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbig
      set k := (condRK T y (List.replicate n false)).toNat
      have hk_eq : condRK T y (List.replicate n false) = (k : ℕ∞) :=
        (ENat.natCast_toNat hne).symm
      have hk_le : k ≤ y.length + cL := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hbig
      have ht0 : p0.eval (T + n + k + ([] : List Bool).length) ≤ t' := by
        have h1 : p0.eval (T + n + k + ([] : List Bool).length) ≤
            p0.eval (T + n + y.length + cL) := hp0_mono (by simp; omega)
        have h2 : p0.eval (T + n + y.length + cL) ≤ pSim.eval (T + n + y.length) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X]
        exact h1.trans (h2.trans ht')
      have hcond_le : condRKAt (2 / 3) T y (FCond (n, [])) ≤ (k : ℕ∞) := by
        change condRK T y (List.replicate n false) ≤ (k : ℕ∞)
        rw [hk_eq]
      have hsim_res := hsim (lam := 2 / 3) (M := n) (T := T) (k := k) (t' := t')
        (a := y) (y' := []) hcond_le ht0
      rw [rk_eq, rkAt_eq]
      rw [hk_eq]
      simpa [FOut] using hsim_res

private lemma poly_out_snd :
    ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2)
      (encPair (encPair encUnary encBits) encBits) encBits :=
  (ComputableInPolyTime.snd encUnary encBits).comp
    (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)

/-- Pairing a polynomial-time computable function:
`rK^{t'}(encPair encBits encBits (x, f(x))) ≤ rK^T(x) + c * (⌈log₂(T + |x| + 2)⌉ + 1)`. -/
theorem exists_rk_pair_fn_le_rk {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ∃ (pSim : Polynomial ℕ) (c : ℕ),
      (∀ m, m + 1 ≤ pSim.eval m) ∧ Monotone pSim.eval ∧
      ∀ (T : ℕ) (x : List Bool) (t' : ℕ),
        pSim.eval (T + x.length) ≤ t' →
        rk t' (encPair encBits encBits (x, f x)) ≤ rk T x +
          (c * (Nat.clog 2 (T + x.length + 2) + 1) : ℕ) := by
  let FCond : ℕ × List Bool → List Bool := fun _ => []
  let FOut : (ℕ × List Bool) × List Bool → List Bool :=
    fun a => encPair encBits encBits (a.1.2, f a.1.2)
  have hFCond : ComputableInPolyTime FCond (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.const []
  have hFOut : ComputableInPolyTime FOut (encPair (encPair encUnary encBits) encBits) encBits := by
    have hz := poly_out_snd
    have hfr := ComputableInPolyTime.frame.comp hz
    exact ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.bitsAppend hfr (hf.comp hz))
      (fun a => by simp [FOut, encPair_apply])
  obtain ⟨p0, c0, hp0_ge, hp0_mono, hsim⟩ := exists_condRKAt_map_of_binaryParam hFCond hFOut
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen⟩ := exists_condRKAt_le_length_add
  obtain ⟨cPL, dPL, hPL_bd⟩ := (ComputableInPolyTime.unary_eval pL).polyBounded.exists_le
  let pIn : Polynomial ℕ :=
    Polynomial.C cPL * (Polynomial.X + Polynomial.C 2) ^ dPL + Polynomial.X + Polynomial.C cL
  let pSim : Polynomial ℕ := p0.comp pIn + Polynomial.X + Polynomial.C 1
  let C : ℕ := c0 * (Nat.clog 2 (cPL + 4) + dPL + 2)
  refine ⟨pSim, C, fun m => ?_, fun a b hab => pSim.monotone_eval hab, fun T x t' ht' => ?_⟩
  · simp [pSim, Polynomial.eval_add, Polynomial.eval_X]
  · by_cases hbig : (x.length + cL : ℕ∞) < rk T x
    · have htL_le : pL.eval (x.length + ([] : List Bool).length) ≤
          cPL * (x.length + 2) ^ dPL := by
        have h1 := hPL_bd x.length
        have h2 : (encUnary x.length).length + 1 = x.length + 1 := by
          simp [encUnary_apply]
        have hpow : (x.length + 1) ^ dPL ≤ (x.length + 2) ^ dPL :=
          Nat.pow_le_pow_left (by omega) dPL
        rw [h2] at h1
        simpa using h1.trans (Nat.mul_le_mul_left cPL hpow)
      let T' := pL.eval (x.length + ([] : List Bool).length)
      have hrk_T' : rk T' x ≤ (x.length + cL : ℕ) :=
        (condRKAt_mono_lam (by norm_num) T' x []).trans (hlen x [] T' le_rfl)
      have harg_le : T' + 0 + (x.length + cL) + ([] : List Bool).length ≤
          pIn.eval (T + x.length) := by
        have hpow : (x.length + 2) ^ dPL ≤ (T + x.length + 2) ^ dPL :=
          Nat.pow_le_pow_left (by omega) dPL
        have hmul : cPL * (x.length + 2) ^ dPL ≤ cPL * (T + x.length + 2) ^ dPL :=
          Nat.mul_le_mul_left cPL hpow
        simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, List.length_nil]
        omega
      have ht0 : p0.eval (T' + 0 + (x.length + cL) + ([] : List Bool).length) ≤ t' := by
        have h1 := hp0_mono harg_le
        have h2 : p0.eval (pIn.eval (T + x.length)) ≤ pSim.eval (T + x.length) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
          omega
        exact h1.trans (h2.trans ht')
      have hcond_le : condRKAt (2 / 3) T' x (FCond (0, [])) ≤ (x.length + cL : ℕ) := hrk_T'
      have hsim_res := hsim (lam := 2 / 3) (M := 0) (T := T') (k := x.length + cL) (t' := t')
        (a := x) (y' := []) hcond_le ht0
      have hclog_le : Nat.clog 2 (T' + 2) ≤
          (Nat.clog 2 (cPL + 4) + dPL + 2) * (Nat.clog 2 (T + x.length + 2) + 1) - 1 := by
        have hT'_le : T' + 2 ≤ (cPL + 4) * (T + x.length + 2) ^ (dPL + 1) := by
          have hpow1 : 1 ≤ (T + x.length + 2) ^ (dPL + 1) := Nat.one_le_pow _ _ (by omega)
          have hpow2 : (x.length + 2) ^ dPL ≤ (T + x.length + 2) ^ (dPL + 1) :=
            (Nat.pow_le_pow_left (by omega) dPL).trans
              (Nat.pow_le_pow_right (by omega) (Nat.le_succ dPL))
          nlinarith
        have hc1 : Nat.clog 2 (T' + 2) ≤
            Nat.clog 2 ((cPL + 4) * (T + x.length + 2) ^ (dPL + 1)) :=
          Nat.clog_mono_right 2 hT'_le
        have hc2 : Nat.clog 2 ((cPL + 4) * (T + x.length + 2) ^ (dPL + 1)) ≤
            Nat.clog 2 (cPL + 4) + (dPL + 1) * Nat.clog 2 (T + x.length + 2) := by
          refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
          rw [pow_add 2, mul_comm (dPL + 1), pow_mul 2]
          exact Nat.mul_le_mul (Nat.le_pow_clog (by omega) _)
            (Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) _) (dPL + 1))
        have hc3 : 1 ≤ Nat.clog 2 (T + x.length + 2) + 1 := by omega
        have hmul_le : Nat.clog 2 (cPL + 4) + (dPL + 1) * Nat.clog 2 (T + x.length + 2) + 1 ≤
            (Nat.clog 2 (cPL + 4) + dPL + 2) * (Nat.clog 2 (T + x.length + 2) + 1) := by
          nlinarith
        omega
      have hC_le : c0 * (Nat.clog 2 (T' + 2) + 1) ≤
          C * (Nat.clog 2 (T + x.length + 2) + 1) := by
        dsimp only [C]
        have h1 : Nat.clog 2 (T' + 2) + 1 ≤
            (Nat.clog 2 (cPL + 4) + dPL + 2) * (Nat.clog 2 (T + x.length + 2) + 1) := by
          have := Nat.mul_pos (by omega : 0 < Nat.clog 2 (cPL + 4) + dPL + 2)
            (by omega : 0 < Nat.clog 2 (T + x.length + 2) + 1)
          omega
        calc c0 * (Nat.clog 2 (T' + 2) + 1)
            ≤ c0 * ((Nat.clog 2 (cPL + 4) + dPL + 2) * (Nat.clog 2 (T + x.length + 2) + 1)) :=
              Nat.mul_le_mul_left c0 h1
          _ = C * (Nat.clog 2 (T + x.length + 2) + 1) := by ring
      have hfinal : ((x.length + cL : ℕ) : ℕ∞) +
          (c0 * (Nat.clog 2 (T' + 2) + 1) : ℕ) ≤
          rk T x + (C * (Nat.clog 2 (T + x.length + 2) + 1) : ℕ) :=
        add_le_add hbig.le (Nat.cast_le.mpr hC_le)
      simp only [rk_eq, rkAt_eq] at hfinal ⊢
      simpa [FOut] using hsim_res.trans hfinal
    · push Not at hbig
      have hne : rk T x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbig
      set k := (rk T x).toNat
      have hk_eq : rk T x = (k : ℕ∞) := (ENat.natCast_toNat hne).symm
      have hk_le : k ≤ x.length + cL := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hbig
      have harg_le : T + 0 + k + ([] : List Bool).length ≤ pIn.eval (T + x.length) := by
        simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, List.length_nil]
        omega
      have ht0 : p0.eval (T + 0 + k + ([] : List Bool).length) ≤ t' := by
        have h1 := hp0_mono harg_le
        have h2 : p0.eval (pIn.eval (T + x.length)) ≤ pSim.eval (T + x.length) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
          omega
        exact h1.trans (h2.trans ht')
      have hcond_le : condRKAt (2 / 3) T x (FCond (0, [])) ≤ (k : ℕ∞) := by
        change rk T x ≤ (k : ℕ∞)
        rw [hk_eq]
      have hsim_res := hsim (lam := 2 / 3) (M := 0) (T := T) (k := k) (t' := t')
        (a := x) (y' := []) hcond_le ht0
      have hC_le : c0 * (Nat.clog 2 (T + 2) + 1) ≤ C * (Nat.clog 2 (T + x.length + 2) + 1) := by
        dsimp only [C]
        have h1 : Nat.clog 2 (T + 2) + 1 ≤ Nat.clog 2 (T + x.length + 2) + 1 :=
          Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        have h2 : 1 ≤ Nat.clog 2 (cPL + 4) + dPL + 2 := by omega
        calc c0 * (Nat.clog 2 (T + 2) + 1)
            ≤ c0 * (1 * (Nat.clog 2 (T + x.length + 2) + 1)) := by
              rw [one_mul]; exact Nat.mul_le_mul_left c0 h1
          _ ≤ c0 * ((Nat.clog 2 (cPL + 4) + dPL + 2) * (Nat.clog 2 (T + x.length + 2) + 1)) :=
              Nat.mul_le_mul_left c0 (Nat.mul_le_mul_right _ h2)
          _ = C * (Nat.clog 2 (T + x.length + 2) + 1) := by ring
      have hfinal : (k : ℕ∞) + (c0 * (Nat.clog 2 (T + 2) + 1) : ℕ) ≤
          (k : ℕ∞) + (C * (Nat.clog 2 (T + x.length + 2) + 1) : ℕ) :=
        add_le_add le_rfl (Nat.cast_le.mpr hC_le)
      rw [rk_eq, rkAt_eq]
      change condRKAt (2 / 3) t' (encPair encBits encBits (x, f x)) [] ≤
        condRKAt (2 / 3) T x [] + (C * (Nat.clog 2 (T + x.length + 2) + 1) : ℕ)
      have hk_eq' : condRKAt (2 / 3) T x [] = (k : ℕ∞) := hk_eq
      rw [hk_eq']
      simpa [FOut] using hsim_res.trans hfinal

/-- Right-padding a bitstring to target length `N`. -/
@[expose] def padBits (N : ℕ) (x : List Bool) : List Bool :=
  x ++ List.replicate (N - x.length) false

theorem padBits_eq (N : ℕ) (x : List Bool) :
    padBits N x = x ++ List.replicate (N - x.length) false := rfl

theorem length_padBits {N : ℕ} {x : List Bool} (hx : x.length ≤ N) :
    (padBits N x).length = N := by
  simp [padBits, hx]

theorem take_padBits {N : ℕ} {x : List Bool} :
    (padBits N x).take x.length = x := by
  simp [padBits]

theorem computableInPolyTime_padBits :
    ComputableInPolyTime (fun p : ℕ × List Bool => padBits p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hn := ComputableInPolyTime.fst encUnary encBits
  have hx := ComputableInPolyTime.snd encUnary encBits
  have hlen := ComputableInPolyTime.length_bits.comp hx
  exact ComputableInPolyTime.bitsAppend hx
    ((ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.unary_sub' hn hlen))

/-- Padding invariance for `condRKAt`:
given `|x| ≤ N` and `|y| = n₂ ≤ N`,
`condRKAt lam t' (padBits N x) (padBits N y) ≤ condRKAt lam T x y + c * (⌈log₂(T + N + 2)⌉ + 1)`
whenever `t' ≥ p(T + N)`. -/
theorem exists_condRKAt_padBits :
    ∃ (pSim : Polynomial ℕ) (c : ℕ),
      (∀ m, m + 1 ≤ pSim.eval m) ∧ Monotone pSim.eval ∧
      ∀ (lam : ℝ) (T t' N n₂ : ℕ) (x y : List Bool),
        lam ≤ 1 → x.length ≤ N → y.length = n₂ → n₂ ≤ N →
        pSim.eval (T + N) ≤ t' →
        condRKAt lam t' (padBits N x) (padBits N y) ≤
          condRKAt lam T x y + (c * (Nat.clog 2 (T + N + 2) + 1) : ℕ) := by
  let FCond : ℕ × List Bool → List Bool := fun a => a.2.take a.1
  let FOut : (ℕ × List Bool) × List Bool → List Bool := fun a => padBits a.2.length a.1.2
  have hFCond : ComputableInPolyTime FCond (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.snd encUnary encBits) (ComputableInPolyTime.fst encUnary encBits)
  have hFOut : ComputableInPolyTime FOut (encPair (encPair encUnary encBits) encBits) encBits :=
    computableInPolyTime_padBits.comp
      ((ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.snd (encPair encUnary encBits) encBits)).prod poly_out_snd)
  obtain ⟨p0, c0, hp0_ge, hp0_mono, hsim⟩ := exists_condRKAt_map_of_binaryParam hFCond hFOut
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen⟩ := exists_condRKAt_le_length_add
  let pIn : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C (cL + 2)
  let pSim : Polynomial ℕ := p0.comp pIn + pL.comp pIn
  refine ⟨pSim, c0, fun m => ?_, fun a b hab => pSim.monotone_eval hab,
    fun lam T t' N n₂ x y hlam hx hy hn₂ ht' => ?_⟩
  · have h1 := hpL_ge (pIn.eval m)
    have h2 : m ≤ pIn.eval m := by
      simp [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      omega
    simp only [pSim, Polynomial.eval_add, Polynomial.eval_comp]
    omega
  · have hy'_len : (padBits N y).length = N := length_padBits (by omega)
    have hFC : FCond (n₂, padBits N y) = y := by
      dsimp only [FCond]; rw [← hy, take_padBits]
    have hFO : FOut ((n₂, x), padBits N y) = padBits N x := by
      dsimp only [FOut]; rw [hy'_len]
    by_cases hbig : (N + cL : ℕ∞) < condRKAt lam T x y
    · have htL : pL.eval ((padBits N x).length + (padBits N y).length) ≤ t' := by
        have hx'_len : (padBits N x).length = N := length_padBits hx
        have h1 : pL.eval ((padBits N x).length + (padBits N y).length) ≤
          pL.eval (pIn.eval (T + N)) := by
          refine hpL_mono ?_
          rw [hx'_len, hy'_len]
          simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega
        have h2 : pL.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hrk : condRKAt lam t' (padBits N x) (padBits N y) ≤ (N + cL : ℕ) := by
        calc condRKAt lam t' (padBits N x) (padBits N y)
            ≤ condRKAt 1 t' (padBits N x) (padBits N y) := condRKAt_mono_lam hlam _ _ _
          _ ≤ ((padBits N x).length + cL : ℕ) := hlen _ _ t' htL
          _ = (N + cL : ℕ) := by rw [length_padBits hx]
      exact hrk.trans (hbig.le.trans le_self_add)
    · push Not at hbig
      have hne : condRKAt lam T x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbig
      set k := (condRKAt lam T x y).toNat
      have hk_eq : condRKAt lam T x y = (k : ℕ∞) := (ENat.natCast_toNat hne).symm
      have hk_le : k ≤ N + cL := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hbig
      have harg_le : T + n₂ + k + (padBits N y).length ≤ pIn.eval (T + N) := by
        rw [hy'_len]
        simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        omega
      have ht0 : p0.eval (T + n₂ + k + (padBits N y).length) ≤ t' := by
        have h1 := hp0_mono harg_le
        have h2 : p0.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hsim_res := hsim (lam := lam) (M := n₂) (T := T) (k := k) (t' := t')
        (a := x) (y' := padBits N y) (by simp [hFC, ← hk_eq]) ht0
      rw [hFO] at hsim_res
      have hclog_le : Nat.clog 2 (T + n₂ + 2) ≤ Nat.clog 2 (T + N + 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hc_le : c0 * (Nat.clog 2 (T + n₂ + 2) + 1) ≤ c0 * (Nat.clog 2 (T + N + 2) + 1) :=
        Nat.mul_le_mul_left c0 (by omega)
      exact hsim_res.trans (by rw [hk_eq]; exact add_le_add le_rfl (Nat.cast_le.mpr hc_le))

/-- Unpadding invariance for `condRKAt`:
given `|x| = n₁ ≤ N` and `|y| ≤ N`,
`condRKAt lam t' x y ≤ condRKAt lam T (padBits N x) (padBits N y) + c * (⌈log₂(T + N + 2)⌉ + 1)`
whenever `t' ≥ p(T + N)`. -/
theorem exists_condRKAt_unpadBits :
    ∃ (pSim : Polynomial ℕ) (c : ℕ),
      (∀ m, m + 1 ≤ pSim.eval m) ∧ Monotone pSim.eval ∧
      ∀ (lam : ℝ) (T t' N n₁ : ℕ) (x y : List Bool),
        lam ≤ 1 → x.length = n₁ → n₁ ≤ N → y.length ≤ N →
        pSim.eval (T + N) ≤ t' →
        condRKAt lam t' x y ≤
          condRKAt lam T (padBits N x) (padBits N y) + (c * (Nat.clog 2 (T + N + 2) + 1) : ℕ) := by
  let FCond : ℕ × List Bool → List Bool := fun a => padBits a.1.unpair.2 a.2
  let FOut : (ℕ × List Bool) × List Bool → List Bool := fun a => a.1.2.take a.1.1.unpair.1
  have hFCond : ComputableInPolyTime FCond (encPair encUnary encBits) encBits :=
    computableInPolyTime_padBits.comp
      (((ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.unary_unpair' (ComputableInPolyTime.fst encUnary encBits))).prod
        (ComputableInPolyTime.snd encUnary encBits))
  have hFOut : ComputableInPolyTime FOut (encPair (encPair encUnary encBits) encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput poly_out_snd
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.unary_unpair'
          ((ComputableInPolyTime.fst encUnary encBits).comp
            (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))))
  obtain ⟨p0, c0, hp0_ge, hp0_mono, hsim⟩ := exists_condRKAt_map_of_binaryParam hFCond hFOut
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen⟩ := exists_condRKAt_le_length_add
  let pIn : Polynomial ℕ :=
    (Polynomial.C 4 * Polynomial.X + Polynomial.C (cL + 2)) ^ 2 + Polynomial.C 10
  let pSim : Polynomial ℕ := p0.comp pIn + pL.comp pIn
  let C : ℕ := 2 * c0 + c0
  refine ⟨pSim, C, fun m => ?_, fun a b hab => pSim.monotone_eval hab,
    fun lam T t' N n₁ x y hlam hx hn₁ hy ht' => ?_⟩
  · have h1 := hpL_ge (pIn.eval m)
    have h2 : m ≤ pIn.eval m := by
      have hm1 : m + 1 ≤ (4 * m + (cL + 2)) ^ 2 + 10 := by
        have hsq : m + 1 ≤ 4 * m + (cL + 2) := by omega
        have : 4 * m + (cL + 2) ≤ (4 * m + (cL + 2)) ^ 2 := by
          simp only [Nat.pow_two]; nlinarith
        omega
      simp only [pIn, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    simp only [pSim, Polynomial.eval_add, Polynomial.eval_comp]
    omega
  · have hM_le : Nat.pair n₁ N ≤ (n₁ + N + 1) ^ 2 := by
      unfold Nat.pair; split_ifs <;> nlinarith
    have hFC : FCond (Nat.pair n₁ N, y) = padBits N y := by
      dsimp only [FCond]; simp [Nat.unpair_pair]
    have hFO : FOut ((Nat.pair n₁ N, padBits N x), y) = x := by
      dsimp only [FOut]; simp [Nat.unpair_pair, ← hx, take_padBits]
    by_cases hbig : (N + cL : ℕ∞) < condRKAt lam T (padBits N x) (padBits N y)
    · have htL : pL.eval (x.length + y.length) ≤ t' := by
        have h1 : pL.eval (x.length + y.length) ≤ pL.eval (pIn.eval (T + N)) := by
          refine hpL_mono ?_
          have hsq : x.length + y.length ≤ 4 * (T + N) + (cL + 2) := by omega
          have hpow : 4 * (T + N) + (cL + 2) ≤ (4 * (T + N) + (cL + 2)) ^ 2 := by
            simp only [Nat.pow_two]; nlinarith
          simp only [pIn, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          omega
        have h2 : pL.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hrk : condRKAt lam t' x y ≤ (N + cL : ℕ) := by
        calc condRKAt lam t' x y
            ≤ condRKAt 1 t' x y := condRKAt_mono_lam hlam _ _ _
          _ ≤ (x.length + cL : ℕ) := hlen _ _ t' htL
          _ ≤ (N + cL : ℕ) := by exact_mod_cast (by omega : x.length + cL ≤ N + cL)
      exact hrk.trans (hbig.le.trans le_self_add)
    · push Not at hbig
      have hne : condRKAt lam T (padBits N x) (padBits N y) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbig
      set k := (condRKAt lam T (padBits N x) (padBits N y)).toNat
      have hk_eq : condRKAt lam T (padBits N x) (padBits N y) = (k : ℕ∞) :=
        (ENat.natCast_toNat hne).symm
      have hk_le : k ≤ N + cL := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hbig
      have harg_le : T + Nat.pair n₁ N + k + y.length ≤ pIn.eval (T + N) := by
        have h1 : T + (n₁ + N + 1) ^ 2 + (N + cL) + N ≤ (4 * (T + N) + (cL + 2)) ^ 2 + 10 := by
          have h2 : T + (N + cL) + N ≤ 3 * (T + N) + (cL + 2) := by omega
          have h3 : (n₁ + N + 1) ^ 2 + (3 * (T + N) + (cL + 2)) ≤
              (4 * (T + N) + (cL + 2)) ^ 2 + 10 := by
            have h4 : n₁ + N + 1 ≤ 2 * (T + N) + 1 := by omega
            have h5 : (2 * (T + N) + 1) ^ 2 + (3 * (T + N) + (cL + 2)) ≤
                (4 * (T + N) + (cL + 2)) ^ 2 + 10 := by
              nlinarith
            exact le_trans (add_le_add (Nat.pow_le_pow_left h4 2) le_rfl) h5
          omega
        simp only [pIn, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      have ht0 : p0.eval (T + Nat.pair n₁ N + k + y.length) ≤ t' := by
        have h1 := hp0_mono harg_le
        have h2 : p0.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hsim_res := hsim (lam := lam) (M := Nat.pair n₁ N) (T := T) (k := k) (t' := t')
        (a := padBits N x) (y' := y) (by simp [hFC, ← hk_eq]) ht0
      rw [hFO] at hsim_res
      have hclog_le : Nat.clog 2 (T + Nat.pair n₁ N + 2) ≤
          2 * Nat.clog 2 (T + N + 2) + 2 := by
        have hle : T + Nat.pair n₁ N + 2 ≤ 4 * (T + N + 2) ^ 2 := by
          have h1 : n₁ + N + 1 ≤ 2 * (T + N + 2) := by omega
          have h2 : (n₁ + N + 1) ^ 2 ≤ (2 * (T + N + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
          nlinarith
        refine (Nat.clog_mono_right 2 hle).trans ?_
        refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
        rw [pow_add 2, pow_mul 2]
        calc 4 * (T + N + 2) ^ 2
            ≤ 4 * (2 ^ Nat.clog 2 (T + N + 2)) ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) _) 2)
          _ = (2 ^ 2) ^ Nat.clog 2 (T + N + 2) * 2 ^ 2 := by
              rw [← pow_mul, mul_comm (Nat.clog 2 (T + N + 2)) 2, pow_mul]; norm_num; ring
      have hc_le : c0 * (Nat.clog 2 (T + Nat.pair n₁ N + 2) + 1) ≤
          C * (Nat.clog 2 (T + N + 2) + 1) := by
        dsimp only [C]
        have h1 : Nat.clog 2 (T + Nat.pair n₁ N + 2) + 1 ≤ 3 * (Nat.clog 2 (T + N + 2) + 1) := by
          omega
        calc c0 * (Nat.clog 2 (T + Nat.pair n₁ N + 2) + 1)
            ≤ c0 * (3 * (Nat.clog 2 (T + N + 2) + 1)) := Nat.mul_le_mul_left c0 h1
          _ = (2 * c0 + c0) * (Nat.clog 2 (T + N + 2) + 1) := by ring
      exact hsim_res.trans (by rw [hk_eq]; exact add_le_add le_rfl (Nat.cast_le.mpr hc_le))

/-- Pair-padding invariance for `rk`:
`rk t' (encPair encBits encBits (padBits N x, padBits N y)) ≤
  rk T (encPair encBits encBits (x, y)) + O(log(T + N + 2))`. -/
theorem exists_rk_pair_padBits :
    ∃ (pSim : Polynomial ℕ) (c : ℕ),
      (∀ m, m + 1 ≤ pSim.eval m) ∧ Monotone pSim.eval ∧
      ∀ (T t' N : ℕ) (x y : List Bool),
        x.length ≤ N → y.length ≤ N →
        pSim.eval (T + N) ≤ t' →
        rk t' (encPair encBits encBits (padBits N x, padBits N y)) ≤
          rk T (encPair encBits encBits (x, y)) + (c * (Nat.clog 2 (T + N + 2) + 1) : ℕ) := by
  let FCond : ℕ × List Bool → List Bool := fun _ => []
  let FOut : (ℕ × List Bool) × List Bool → List Bool := fun a =>
    let N := a.1.1
    let z := a.1.2
    encPair encBits encBits (padBits N (unframe z), padBits N (dropFrame z))
  have hFCond : ComputableInPolyTime FCond (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.const []
  have hFOut : ComputableInPolyTime FOut (encPair (encPair encUnary encBits) encBits) encBits := by
    have hN : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.1)
        (encPair (encPair encUnary encBits) encBits) encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hz : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2)
        (encPair (encPair encUnary encBits) encBits) encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hp1 := computableInPolyTime_padBits.comp (hN.prod (ComputableInPolyTime.unframe.comp hz))
    have hp2 := computableInPolyTime_padBits.comp (hN.prod (ComputableInPolyTime.dropFrame.comp hz))
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hp1) hp2)
      (fun a => by simp [FOut, encPair_apply])
  obtain ⟨p0, c0, hp0_ge, hp0_mono, hsim⟩ := exists_condRKAt_map_of_binaryParam hFCond hFOut
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen⟩ := exists_condRKAt_le_length_add
  let pIn : Polynomial ℕ := Polynomial.C 8 * Polynomial.X + Polynomial.C (cL + 10)
  let pSim : Polynomial ℕ := p0.comp pIn + pL.comp pIn
  refine ⟨pSim, c0, fun m => ?_, fun a b hab => pSim.monotone_eval hab,
    fun T t' N x y hx hy ht' => ?_⟩
  · have h1 := hpL_ge (pIn.eval m)
    have h2 : m ≤ pIn.eval m := by
      simp [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      omega
    simp only [pSim, Polynomial.eval_add, Polynomial.eval_comp]
    omega
  · have hFO : FOut ((N, encPair encBits encBits (x, y)), []) =
        encPair encBits encBits (padBits N x, padBits N y) := by
      simp [FOut]
    have hpair_len : (encPair encBits encBits (x, y)).length ≤ 3 * N + 1 := by
      simp [encPair_apply, length_frame]; omega
    have hpair_pad_len : (encPair encBits encBits (padBits N x, padBits N y)).length ≤
      3 * N + 1 := by
      simp [encPair_apply, length_frame, length_padBits hx, length_padBits hy]
      omega
    by_cases hbig : (3 * N + 1 + cL : ℕ∞) < rk T (encPair encBits encBits (x, y))
    · have htL : pL.eval ((encPair encBits encBits (padBits N x, padBits N y)).length +
          ([] : List Bool).length) ≤ t' := by
        have h1 : pL.eval ((encPair encBits encBits (padBits N x, padBits N y)).length +
            ([] : List Bool).length) ≤ pL.eval (pIn.eval (T + N)) := by
          refine hpL_mono ?_
          simp only [List.length_nil, add_zero, pIn, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          omega
        have h2 : pL.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hrk : rk t' (encPair encBits encBits (padBits N x, padBits N y)) ≤
          (3 * N + 1 + cL : ℕ) := by
        calc rk t' (encPair encBits encBits (padBits N x, padBits N y))
            ≤ condRKAt 1 t' _ [] := condRKAt_mono_lam (by norm_num) _ _ _
          _ ≤ ((encPair encBits encBits (padBits N x, padBits N y)).length + cL : ℕ) :=
              hlen _ [] t' htL
          _ ≤ (3 * N + 1 + cL : ℕ) := by exact_mod_cast (by omega :
              (encPair encBits encBits (padBits N x, padBits N y)).length + cL ≤ 3 * N + 1 + cL)
      exact hrk.trans (hbig.le.trans le_self_add)
    · push Not at hbig
      have hne : rk T (encPair encBits encBits (x, y)) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbig
      set k := (rk T (encPair encBits encBits (x, y))).toNat
      have hk_eq : rk T (encPair encBits encBits (x, y)) = (k : ℕ∞) :=
        (ENat.natCast_toNat hne).symm
      have hk_le : k ≤ 3 * N + 1 + cL := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hbig
      have harg_le : T + N + k + ([] : List Bool).length ≤ pIn.eval (T + N) := by
        simp only [List.length_nil, pIn, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      have ht0 : p0.eval (T + N + k + ([] : List Bool).length) ≤ t' := by
        have h1 := hp0_mono harg_le
        have h2 : p0.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hcond_le : condRKAt (2 / 3) T (encPair encBits encBits (x, y)) (FCond (N, [])) ≤
          (k : ℕ∞) := by
        change rk T (encPair encBits encBits (x, y)) ≤ (k : ℕ∞)
        rw [hk_eq]
      have hsim_res := hsim (lam := 2 / 3) (M := N) (T := T) (k := k) (t' := t')
        (a := encPair encBits encBits (x, y)) (y' := []) hcond_le ht0
      rw [hFO] at hsim_res
      rw [rk_eq, rkAt_eq, rk_eq, rkAt_eq]
      have hk_eq' : condRKAt (2 / 3) T (encPair encBits encBits (x, y)) [] = (k : ℕ∞) := hk_eq
      rw [hk_eq']
      exact hsim_res

/-- Pair-unpadding invariance for `rk`:
`rk t' (encPair encBits encBits (x, y)) ≤
  rk T (encPair encBits encBits (padBits N x, padBits N y)) + O(log(T + N + 2))`. -/
theorem exists_rk_pair_unpadBits :
    ∃ (pSim : Polynomial ℕ) (c : ℕ),
      (∀ m, m + 1 ≤ pSim.eval m) ∧ Monotone pSim.eval ∧
      ∀ (T t' N n₁ n₂ : ℕ) (x y : List Bool),
        x.length = n₁ → y.length = n₂ → n₁ ≤ N → n₂ ≤ N →
        pSim.eval (T + N) ≤ t' →
        rk t' (encPair encBits encBits (x, y)) ≤
          rk T (encPair encBits encBits (padBits N x, padBits N y)) +
            (c * (Nat.clog 2 (T + N + 2) + 1) : ℕ) := by
  let FCond : ℕ × List Bool → List Bool := fun _ => []
  let FOut : (ℕ × List Bool) × List Bool → List Bool := fun a =>
    let n₁ := a.1.1.unpair.1
    let n₂ := a.1.1.unpair.2
    let z := a.1.2
    encPair encBits encBits ((unframe z).take n₁, (dropFrame z).take n₂)
  have hFCond : ComputableInPolyTime FCond (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.const []
  have hFOut : ComputableInPolyTime FOut (encPair (encPair encUnary encBits) encBits) encBits := by
    have hM : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.1)
        (encPair (encPair encUnary encBits) encBits) encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hz : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2)
        (encPair (encPair encUnary encBits) encBits) encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hu := ComputableInPolyTime.unary_unpair' hM
    have hn1 := (ComputableInPolyTime.fst encUnary encUnary).comp hu
    have hn2 := (ComputableInPolyTime.snd encUnary encUnary).comp hu
    have ht1 := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.unframe.comp hz) hn1
    have ht2 := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.dropFrame.comp hz) hn2
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp ht1) ht2)
      (fun a => by simp [FOut, encPair_apply])
  obtain ⟨p0, c0, hp0_ge, hp0_mono, hsim⟩ := exists_condRKAt_map_of_binaryParam hFCond hFOut
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen⟩ := exists_condRKAt_le_length_add
  let pIn : Polynomial ℕ :=
    (Polynomial.C 4 * Polynomial.X + Polynomial.C (cL + 10)) ^ 2 + Polynomial.C 20
  let pSim : Polynomial ℕ := p0.comp pIn + pL.comp pIn
  let C : ℕ := 2 * c0 + c0
  refine ⟨pSim, C, fun m => ?_, fun a b hab => pSim.monotone_eval hab,
    fun T t' N n₁ n₂ x y hx hy hn₁ hn₂ ht' => ?_⟩
  · have h1 := hpL_ge (pIn.eval m)
    have h2 : m ≤ pIn.eval m := by
      have hm1 : m + 1 ≤ 4 * m + (cL + 10) := by omega
      have hsq : 4 * m + (cL + 10) ≤ (4 * m + (cL + 10)) ^ 2 := by
        simp only [Nat.pow_two]; nlinarith
      simp only [pIn, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    simp only [pSim, Polynomial.eval_add, Polynomial.eval_comp]
    omega
  · have hM_le : Nat.pair n₁ n₂ ≤ (n₁ + n₂ + 1) ^ 2 := by
      unfold Nat.pair; split_ifs <;> nlinarith
    have hFO : FOut ((Nat.pair n₁ n₂, encPair encBits encBits (padBits N x, padBits N y)), []) =
        encPair encBits encBits (x, y) := by
      simp [FOut, Nat.unpair_pair, ← hx, ← hy, take_padBits]
    have hpair_len : (encPair encBits encBits (x, y)).length ≤ 3 * N + 1 := by
      simp [encPair_apply, length_frame]; omega
    by_cases hbig : (3 * N + 1 + cL : ℕ∞) <
        rk T (encPair encBits encBits (padBits N x, padBits N y))
    · have htL : pL.eval ((encPair encBits encBits (x, y)).length + ([] : List Bool).length) ≤
      t' := by
        have h1 : pL.eval ((encPair encBits encBits (x, y)).length + ([] : List Bool).length) ≤
            pL.eval (pIn.eval (T + N)) := by
          refine hpL_mono ?_
          have h2 : 3 * N + 1 ≤ 4 * (T + N) + (cL + 10) := by omega
          have h3 : 4 * (T + N) + (cL + 10) ≤ (4 * (T + N) + (cL + 10)) ^ 2 := by
            simp only [Nat.pow_two]; nlinarith
          simp only [List.length_nil, pIn, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        have h2 : pL.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hrk : rk t' (encPair encBits encBits (x, y)) ≤ (3 * N + 1 + cL : ℕ) := by
        calc rk t' (encPair encBits encBits (x, y))
            ≤ condRKAt 1 t' _ [] := condRKAt_mono_lam (by norm_num) _ _ _
          _ ≤ ((encPair encBits encBits (x, y)).length + cL : ℕ) := hlen _ [] t' htL
          _ ≤ (3 * N + 1 + cL : ℕ) := by exact_mod_cast (by omega :
              (encPair encBits encBits (x, y)).length + cL ≤ 3 * N + 1 + cL)
      exact hrk.trans (hbig.le.trans le_self_add)
    · push Not at hbig
      have hne : rk T (encPair encBits encBits (padBits N x, padBits N y)) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hbig
      set k := (rk T (encPair encBits encBits (padBits N x, padBits N y))).toNat
      have hk_eq : rk T (encPair encBits encBits (padBits N x, padBits N y)) = (k : ℕ∞) :=
        (ENat.natCast_toNat hne).symm
      have hk_le : k ≤ 3 * N + 1 + cL := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hbig
      have harg_le : T + Nat.pair n₁ n₂ + k + ([] : List Bool).length ≤ pIn.eval (T + N) := by
        have h1 : n₁ + n₂ + 1 ≤ 2 * (T + N) + 1 := by omega
        have h2 : (n₁ + n₂ + 1) ^ 2 ≤ (2 * (T + N) + 1) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : T + (2 * (T + N) + 1) ^ 2 + (3 * N + 1 + cL) ≤
            (4 * (T + N) + (cL + 10)) ^ 2 + 20 := by nlinarith
        simp only [List.length_nil, pIn, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have ht0 : p0.eval (T + Nat.pair n₁ n₂ + k + ([] : List Bool).length) ≤ t' := by
        have h1 := hp0_mono harg_le
        have h2 : p0.eval (pIn.eval (T + N)) ≤ pSim.eval (T + N) := by
          simp [pSim, Polynomial.eval_add, Polynomial.eval_comp]
        exact h1.trans (h2.trans ht')
      have hcond_le : condRKAt (2 / 3) T
          (encPair encBits encBits (padBits N x, padBits N y)) (FCond (Nat.pair n₁ n₂, [])) ≤
          (k : ℕ∞) := by
        change rk T (encPair encBits encBits (padBits N x, padBits N y)) ≤ (k : ℕ∞)
        rw [hk_eq]
      have hsim_res := hsim (lam := 2 / 3) (M := Nat.pair n₁ n₂) (T := T) (k := k) (t' := t')
        (a := encPair encBits encBits (padBits N x, padBits N y)) (y' := []) hcond_le ht0
      rw [hFO] at hsim_res
      have hclog_le : Nat.clog 2 (T + Nat.pair n₁ n₂ + 2) ≤
          2 * Nat.clog 2 (T + N + 2) + 2 := by
        have hle : T + Nat.pair n₁ n₂ + 2 ≤ 4 * (T + N + 2) ^ 2 := by
          have h1 : n₁ + n₂ + 1 ≤ 2 * (T + N + 2) := by omega
          have h2 : (n₁ + n₂ + 1) ^ 2 ≤ (2 * (T + N + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
          nlinarith
        refine (Nat.clog_mono_right 2 hle).trans ?_
        refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
        rw [pow_add 2, pow_mul 2]
        calc 4 * (T + N + 2) ^ 2
            ≤ 4 * (2 ^ Nat.clog 2 (T + N + 2)) ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) _) 2)
          _ = (2 ^ 2) ^ Nat.clog 2 (T + N + 2) * 2 ^ 2 := by
              rw [← pow_mul, mul_comm (Nat.clog 2 (T + N + 2)) 2, pow_mul]; norm_num; ring
      have hc_le : c0 * (Nat.clog 2 (T + Nat.pair n₁ n₂ + 2) + 1) ≤
          C * (Nat.clog 2 (T + N + 2) + 1) := by
        dsimp only [C]
        have h1 : Nat.clog 2 (T + Nat.pair n₁ n₂ + 2) + 1 ≤ 3 * (Nat.clog 2 (T + N + 2) + 1) := by
          omega
        calc c0 * (Nat.clog 2 (T + Nat.pair n₁ n₂ + 2) + 1)
            ≤ c0 * (3 * (Nat.clog 2 (T + N + 2) + 1)) := Nat.mul_le_mul_left c0 h1
          _ = (2 * c0 + c0) * (Nat.clog 2 (T + N + 2) + 1) := by ring
      rw [rk_eq, rkAt_eq, rk_eq, rkAt_eq]
      have hk_eq' : condRKAt (2 / 3) T (encPair encBits encBits (padBits N x, padBits N y)) [] =
          (k : ℕ∞) := hk_eq
      rw [hk_eq']
      exact hsim_res.trans (add_le_add le_rfl (Nat.cast_le.mpr hc_le))

end Papers.arxiv_2409_12744
