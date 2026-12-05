module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13324.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2402_13324.Combinators
import Papers.arxiv_2402_13324.CombinatorsRep
import Papers.arxiv_2402_13324.CombinatorsSeq
import Papers.arxiv_2402_13324.Concentration
import Papers.arxiv_2402_13324.ShortPRSToPDOWFHelpers
import Papers.arxiv_2402_13324.ShortPRSToPDOWFPseudo

/-!
# Short-PRSs Imply Quantum PD-OWFs (Theorem `thm:OWF`)

Completes the formalization of **Theorem `thm:OWF`** (`main.tex:319-322`, adapted from
Barhoush–Salvail 2023, Theorem 6) of Samuel Bouaziz--Ermann and Garazi Muguruza, *"Quantum
Pseudorandomness Cannot Be Shrunk In a Black-Box Way"* (`arXiv:2402.13324`), proving one-wayness
of `bs23OWF` via Haar box-probability bounds (`haar_box_prob_le`) and combining it with
`bs23_pseudodet`.

## Main results

* `exists_pdowf_of_existsShortPRS`: **Theorem `thm:OWF`** (`main.tex:319-322`), constructing a
  `μ`-PD-OWF `F : {0,1}^{ℓ(λ)} → {0,1}^{ℓ(λ)}` with `ℓ(λ) = Θ(λ^{c/6})` and
  `μ(λ) = O(λ^{-c/12 + 1})` from any `(c log λ)`-short PRS with `c > 12`.
* `existsPDOWF_of_existsShortPRS`: existence corollary `ExistsShortPRS O c → ExistsPDOWF O`
  for `c > 12`.
-/

open Cslib Cslib.Crypto Cslib.Quantum Turing.MultiTapeTM MeasureTheory
open scoped NNReal ENNReal

public section

namespace Papers.arxiv_2402_13324

/-- **One-wayness of `bs23OWF`**: no classical-input QPT inverter `A` can invert `bs23OWF` with
non-negligible probability relative to `O`. -/
private theorem bs23_secure (O : QuantumOracle) {c : ℝ} (hc : 12 < c)
    {n : ℕ → ℕ} {φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (n lam)}
    (hn_log : IsLogOutput c n) (hPRS : IsPRS O n φ)
    {S : QPTAlgorithm}
    (hS : ∀ (lam : ℕ) (k : Fin lam → Bool) (g : List Bool → ENNReal),
      ∑' y, S.classicalOutputPMF O (List.ofFn k) y * g y =
        ∑ z : Fin (n lam) → Bool, ENNReal.ofReal (‖(φ lam k).ofLp z‖ ^ 2) * g (List.ofFn z))
    (hn_poly : ComputableInPolyTime n encUnary encUnary)
    {Cpow Kdeg : ℕ} {t : Polynomial ℕ}
    (hd_le_poly : ∀ lam, bs23Dim n lam ≤ Cpow * (lam + 1) ^ Kdeg)
    (hd_pb : PolyBounded (fun lam : ℕ => (encUnary lam).length) (bs23Dim n))
    (ht_mono : Monotone t.eval)
    (ht_ge : ∀ lam, 10000 * (lam + 1) * (bs23Dim n lam) ^ 2 * (bs23Len n lam) ^ 4 ≤ t.eval lam)
    (hℓ_asymp : ∀ᶠ lam : ℕ in Filter.atTop,
      (lam : ℝ) ^ (c / 6) / 2 ≤ (bs23Len n lam : ℝ) ∧
        (bs23Len n lam : ℝ) ≤ (lam : ℝ) ^ (c / 6))
    (A : QPTAlgorithm) :
    Negligible (owfInversionProb O (bs23Len n) (bs23OWF n t S hn_poly hd_pb) A) := by
  let d := bs23Dim n
  let ℓ := bs23Len n
  let idx := bs23Idx n
  let F := bs23OWF n t S hn_poly hd_pb
  have hd_pos : ∀ lam, 1 ≤ d lam := one_le_bs23Dim n
  have hℓ_pos : ∀ lam, 1 ≤ ℓ lam := one_le_bs23Len n
  have hℓ_le_d : ∀ lam, ℓ lam ≤ d lam := bs23Len_le_bs23Dim n
  have ht_poly : ComputableInPolyTime t.eval encUnary encUnary := ComputableInPolyTime.unary_eval t
  have hq_D : ComputableInPolyTime (fun lam => t.eval lam * n lam) encUnary encUnary := by fun_prop
  have hextract_poly := computableInPolyTime_bs23ExtractBits t hn_poly hd_pb
  let δ : ℕ → ℝ := fun lam => 1 / (100 * (d lam : ℝ) * (ℓ lam : ℝ) ^ 2)
  have hδ_pos : ∀ lam, 0 < δ lam := fun lam => by
    have : (0 : ℝ) < d lam := by exact_mod_cast hd_pos lam
    have : (0 : ℝ) < ℓ lam := by exact_mod_cast hℓ_pos lam
    dsimp only [δ]; positivity
  have hhoeff_exp : ∀ lam : ℕ,
      Real.exp (-2 * ((t.eval lam : ℕ) : ℝ) * (δ lam) ^ 2) ≤
        Real.exp (-2 * (lam + 1 : ℝ)) := fun lam => by
    apply Real.exp_le_exp.mpr
    have hdR : (0 : ℝ) < d lam := by exact_mod_cast hd_pos lam
    have hℓR : (0 : ℝ) < ℓ lam := by exact_mod_cast hℓ_pos lam
    have htR : 10000 * ((lam : ℝ) + 1) * (d lam : ℝ) ^ 2 * (ℓ lam : ℝ) ^ 4 ≤
        ((t.eval lam : ℕ) : ℝ) := by
      exact_mod_cast ht_ge lam
    have hsimp : -2 * ((t.eval lam : ℕ) : ℝ) * (δ lam) ^ 2 =
        -2 * ((t.eval lam : ℕ) : ℝ) / (10000 * (d lam : ℝ) ^ 2 * (ℓ lam : ℝ) ^ 4) := by
      dsimp only [δ]; field_simp [hdR.ne', hℓR.ne']; ring
    rw [hsimp, div_le_iff₀ (by positivity : (0 : ℝ) < 10000 * (d lam : ℝ) ^ 2 * (ℓ lam : ℝ) ^ 4)]
    linarith
  -- Build the inversion distinguisher `D_inv = measureInputThenRun ... (seqTwoCalls A F ...)`.
  let yOfU : List Bool → List Bool := fun u =>
    let p := decBitsPairS.decode u
    let lam := p.1.length
    bs23ExtractBits n t (lam, Cslib.BitString.listRows (t.eval lam) (n lam) p.2)
  have hyOfU_poly : ComputableInPolyTime yOfU encBits encBits := by
    have hlam : ComputableInPolyTime (fun u : List Bool => (decBitsPairS.decode u).1.length)
        encBits encUnary := by fun_prop
    have hraw : ComputableInPolyTime (fun u : List Bool => (decBitsPairS.decode u).2)
        encBits encBits := by fun_prop
    have hrows : ComputableInPolyTime
        (fun u : List Bool =>
          Cslib.BitString.listRows (t.eval (decBitsPairS.decode u).1.length)
            (n (decBitsPairS.decode u).1.length) (decBitsPairS.decode u).2)
        encBits (encList encBits) :=
      ComputableInPolyTime.bitsRowsWithInput (ht_poly.comp hlam) (hn_poly.comp hlam) hraw
    exact hextract_poly.comp (hlam.prod hrows)
  let mkQ₁ : List Bool → List Bool := fun u =>
    encPair encUnary encBits ((decBitsPairS.decode u).1.length, yOfU u)
  have hmkQ₁ : ComputableInPolyTime mkQ₁ encBits encBits := by
    have hlam : ComputableInPolyTime (fun u : List Bool => (decBitsPairS.decode u).1.length)
        encBits encUnary := by fun_prop
    exact (hlam.prod hyOfU_poly).of_enc_eq fun _ => rfl
  let mkQ₂ : List Bool × List Bool → List Bool := fun q =>
    encPair encUnary encBits ((decBitsPairS.decode q.1).1.length, q.2)
  have hmkQ₂ : ComputableInPolyTime mkQ₂ (encPair encBits encBits) encBits := by
    have hlam : ComputableInPolyTime
        (fun q : List Bool × List Bool => (decBitsPairS.decode q.1).1.length)
        (encPair encBits encBits) encUnary := by fun_prop
    exact (hlam.prod (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
  let post_inv : List Bool × List Bool × List Bool → List Bool := fun q =>
    [decide (q.2.2 = yOfU q.1)]
  have hpost_inv : ComputableInPolyTime post_inv
      (encPair encBits (encPair encBits encBits)) encBits := by
    have hy : ComputableInPolyTime
        (fun q : List Bool × List Bool × List Bool => yOfU q.1)
        (encPair encBits (encPair encBits encBits)) encBits :=
      hyOfU_poly.comp (ComputableInPolyTime.fst _ _)
    have hy' : ComputableInPolyTime
        (fun q : List Bool × List Bool × List Bool => q.2.2)
        (encPair encBits (encPair encBits encBits)) encBits := by fun_prop
    have heq := ComputableInPolyTime.decide_eq' hy' hy
    exact (ComputableInPolyTime.of_finite fun b : Bool => [b]).comp heq
  obtain ⟨cA, dA, hA_fin⟩ := A.computableInPolyTime_finish.polyBounded_length.exists_le
  let L₁ : ℕ → ℕ := fun N => 2 * N + Cpow * (N + 1) ^ Kdeg + 2
  have hL₁ : ComputableInPolyTime L₁ encUnary encUnary := by
    have : ComputableInPolyTime (fun N : ℕ => (N + 1) ^ Kdeg) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow Kdeg).comp (by fun_prop)
    fun_prop
  let L₂ : ℕ → ℕ := fun N =>
    2 * N + cA * (2 * L₁ N + maxUpTo A.steps (L₁ N) + 3) ^ dA + 2
  have hL₂ : ComputableInPolyTime L₂ encUnary encUnary := by
    have hms : ComputableInPolyTime (fun N => maxUpTo A.steps (L₁ N)) encUnary encUnary :=
      (computableInPolyTime_maxUpTo A.computableInPolyTime_steps).comp hL₁
    have hpow : ComputableInPolyTime
        (fun N => (2 * L₁ N + maxUpTo A.steps (L₁ N) + 3) ^ dA) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow dA).comp (by fun_prop)
    fun_prop
  let B_inv : QPTAlgorithm :=
    seqTwoCalls A F L₁ L₂ mkQ₁ mkQ₂ post_inv hL₁ hL₂ hmkQ₁ hmkQ₂ hpost_inv
  let D_inv : QPTAlgorithm :=
    measureInputThenRun (fun lam => t.eval lam * n lam) hq_D B_inv
  have hq_inv : ∀ lam, D_inv.qWidth (encUnary lam).length = t.eval lam * n lam := fun lam => by
    simp [D_inv, measureInputThenRun_qWidth]
  have hcast_ofFn : ∀ {a b : ℕ} (h : a = b) (f : Fin b → Bool),
      List.ofFn (f ∘ Fin.cast h) = List.ofFn f := by
    rintro a _ rfl f; rfl
  have hB_inv_accept : ∀ (lam : ℕ) (raw : List Bool),
      let u := encPair encBits encBits (encUnary lam, raw)
      let y := bs23ExtractBits n t (lam, Cslib.BitString.listRows (t.eval lam) (n lam) raw)
      B_inv.classicalAcceptProb O u =
        (((A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
          (evalOWF O F lam x').map fun y' => decide (y' = y)) true).toReal := fun lam raw => by
    dsimp only
    let u := encPair encBits encBits (encUnary lam, raw)
    let y := bs23ExtractBits n t (lam, Cslib.BitString.listRows (t.eval lam) (n lam) raw)
    have hdec_u : decBitsPairS.decode u = (encUnary lam, raw) := decBitsPairS.decode_enc _
    have hlen1 : (encUnary lam).length = lam := List.length_replicate
    have hlam_le_u : lam ≤ u.length := by
      dsimp only [u]
      rw [length_encPair]
      dsimp only
      simp only [encBits_apply, hlen1]
      omega
    have hy_eq : yOfU u = y := by simp [yOfU, hdec_u, y]
    have hmk₁_eq : mkQ₁ u = encPair encUnary encBits (lam, y) := by
      simp [mkQ₁, hdec_u, hy_eq]
    have hmk₂_eq : ∀ x', mkQ₂ (u, x') = encPair encUnary encBits (lam, x') := fun x' => by
      simp [mkQ₂, hdec_u]
    have hLen₁ : (mkQ₁ u).length ≤ L₁ u.length := by
      rw [hmk₁_eq, length_encPair]
      dsimp only
      simp only [encBits_apply, hlen1]
      have hy_len : y.length = ℓ lam := length_bs23ExtractBits n t lam _
      have hℓ_bound : ℓ lam ≤ Cpow * (u.length + 1) ^ Kdeg :=
        ((hℓ_le_d lam).trans (hd_le_poly lam)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlam_le_u 1) _))
      dsimp only [L₁]
      omega
    have hLen₂ : ∀ x' ∈ (A.classicalOutputPMF O (mkQ₁ u)).support,
        (mkQ₂ (u, x')).length ≤ L₂ u.length := fun x' hx' => by
      rw [hmk₂_eq, length_encPair]
      dsimp only
      simp only [encBits_apply, hlen1]
      have hx'_len : x'.length ≤
          cA * (2 * L₁ u.length + maxUpTo A.steps (L₁ u.length) + 3) ^ dA := by
        have hmem : ∃ h : Fin (A.steps (mkQ₁ u).length) → Bool,
            A.finish (mkQ₁ u, List.ofFn h) = x' := by
          by_contra hnone
          push Not at hnone
          have h0 : A.classicalOutputPMF O (mkQ₁ u) x' = 0 := by
            have hsum : A.classicalOutputPMF O (mkQ₁ u) x' =
                ∑' z, A.classicalOutputPMF O (mkQ₁ u) z * (if z = x' then 1 else 0) := by
              rw [tsum_eq_single x']; · simp
              · intro z hz; simp [hz]
            rw [hsum, tsum_classicalOutputPMF_mul]
            refine Finset.sum_eq_zero fun h _ => ?_
            simp [hnone h]
          rw [PMF.mem_support_iff] at hx'
          exact hx' h0
        rcases hmem with ⟨h, rfl⟩
        have hfin_b := hA_fin (mkQ₁ u, List.ofFn h)
        simp only [encBits_apply] at hfin_b
        have harg_le : (encPair encBits encBits (mkQ₁ u, List.ofFn h)).length + 1 ≤
            2 * L₁ u.length + maxUpTo A.steps (L₁ u.length) + 3 := by
          rw [length_encPair]
          dsimp only
          simp only [encBits_apply, List.length_ofFn]
          have hs_le : A.steps (mkQ₁ u).length ≤ maxUpTo A.steps (L₁ u.length) :=
            le_maxUpTo A.steps hLen₁
          omega
        exact hfin_b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg_le _))
      dsimp only [L₂]
      omega
    rw [QPTAlgorithm.classicalAcceptProb_eq,
      B_inv.acceptProb_eq_outputPMF_headD O u (ket fun _ => false) (norm_ket _),
      ← QPTAlgorithm.classicalOutputPMF_eq,
      classicalOutputPMF_seqTwoCalls A F L₁ L₂ mkQ₁ mkQ₂ post_inv hL₁ hL₂ hmkQ₁ hmkQ₂ hpost_inv
        O u hLen₁ hLen₂,
      PMF.map_bind]
    simp_rw [hmk₁_eq, hmk₂_eq, PMF.map_comp]
    congr 2
    refine congrArg (PMF.bind (A.classicalOutputPMF O (encPair encUnary encBits (lam, y)))) ?_
    funext x'
    rw [evalOWF_eq]
    congr 1
    funext y'
    simp [post_inv, hy_eq, y]
  -- Exact identity `(owfInversionProb O ℓ F A lam : ℝ) = prsRealProb O n φ t D_inv hq_inv lam`.
  have hinv_eq_real : ∀ lam : ℕ, lam ≤ ℓ lam →
      (owfInversionProb O ℓ F A lam : ℝ) =
        prsRealProb O n φ t D_inv hq_inv lam := fun lam hleℓ => by
    let invScore : List Bool → ENNReal := fun y =>
      ((A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
        (evalOWF O F lam x').map fun y' => decide (y' = y)) true
    have hD_key : ∀ k : Fin lam → Bool,
        D_inv.acceptProb O (encUnary lam)
            (castQubits (hq_inv lam).symm (stateTensorPow (t.eval lam) (φ lam k))) =
          ((evalOWF O F lam (List.ofFn k)).bind (fun y =>
            (A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
              (evalOWF O F lam x').map fun y' => decide (y' = y)) true).toReal := fun k => by
      rw [acceptProb_measureInputThenRun_tensorPow (fun m => t.eval m * n m) hq_D B_inv O
        (encUnary lam) (hq_inv lam) (φ lam k)]
      have hrows : ∀ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
          Cslib.BitString.listRows (t.eval lam) (n lam)
            (List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs ∘ Fin.cast (hq_inv lam))) =
            List.ofFn fun r : Fin (t.eval lam) => List.ofFn (zs r) := fun zs => by
        rw [hcast_ofFn (hq_inv lam)]
        exact listRows_blockSplitEquiv_symm zs
      simp_rw [hB_inv_accept lam, hrows]
      rw [PMF.bind_apply, evalOWF_bs23OWF n t S hn_poly hd_pb ht_mono]
      have hmk_k : bs23MkQuery (encPair encUnary encBits (lam, List.ofFn k)) = List.ofFn k := by
        rw [bs23MkQuery_of_le_length lam (List.ofFn k) (by simp), List.take_of_length_le (by simp)]
      rw [hmk_k]
      have hmap_tsum : ∑' y, ((iidListPMF (S.classicalOutputPMF O (List.ofFn k)) (t.eval lam)).map
            fun outs => bs23ExtractBits n t (lam, outs)) y * invScore y =
          ∑' outs, iidListPMF (S.classicalOutputPMF O (List.ofFn k)) (t.eval lam) outs *
            invScore (bs23ExtractBits n t (lam, outs)) := by
        simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        refine tsum_congr fun outs => ?_
        rw [tsum_eq_single (bs23ExtractBits n t (lam, outs))]
        · simp
        · intro y hy; simp [hy]
      change _ = (∑' y, ((iidListPMF (S.classicalOutputPMF O (List.ofFn k)) (t.eval lam)).map
        fun outs => bs23ExtractBits n t (lam, outs)) y * invScore y).toReal
      rw [hmap_tsum, tsum_iidListPMF_singleSampleGen hS lam k (t.eval lam),
        ENNReal.toReal_sum fun zs _ =>
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)]
      refine Finset.sum_congr rfl fun zs _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => sq_nonneg _)]
    rw [owfInversionProb_eq, Real.coe_toNNReal _ ENNReal.toReal_nonneg, prsRealProb_eq]
    let proj : (Fin (ℓ lam) → Bool) → (Fin lam → Bool) := fun x i =>
      x ⟨i.val, lt_of_lt_of_le i.isLt hleℓ⟩
    have heval_proj : ∀ x : Fin (ℓ lam) → Bool,
        evalOWF O F lam (List.ofFn x) = evalOWF O F lam (List.ofFn (proj x)) := fun x => by
      rw [evalOWF_bs23OWF n t S hn_poly hd_pb ht_mono,
        evalOWF_bs23OWF n t S hn_poly hd_pb ht_mono]
      have h1 : bs23MkQuery (encPair encUnary encBits (lam, List.ofFn x)) = List.ofFn (proj x) := by
        rw [bs23MkQuery_of_le_length lam (List.ofFn x) (by simp [hleℓ])]
        apply List.ext_getElem
        · simp [hleℓ]
        · intro i hi₁ hi₂
          simp only [List.length_ofFn] at hi₂
          simp [proj]
      have h2 : bs23MkQuery (encPair encUnary encBits (lam, List.ofFn (proj x))) =
          List.ofFn (proj x) := by
        rw [bs23MkQuery_of_le_length lam (List.ofFn (proj x)) (by simp),
          List.take_of_length_le (by simp)]
      rw [h1, h2]
    rw [PMF.bind_apply, tsum_fintype]
    simp_rw [heval_proj]
    let e : (Fin (ℓ lam) → Bool) ≃ (Fin lam → Bool) × (Fin (ℓ lam - lam) → Bool) :=
      { toFun := fun x => (proj x, fun j => x ⟨lam + j.val, by omega⟩)
        invFun := fun p i =>
          if hi : i.val < lam then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - lam, by omega⟩
        left_inv := fun x => by
          funext i
          by_cases hi : i.val < lam
          · simp [proj, hi]
          · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp; omega
        right_inv := fun p => by
          ext i
          · simp [proj, i.isLt]
          · have hnot : ¬ (lam + i.val < lam) := by omega
            simp [hnot] }
    have hproj_e : ∀ p, proj (e.symm p) = p.1 := fun p => by funext i; simp [proj, e, i.isLt]
    have hcard_eq : (Fintype.card (Fin (ℓ lam) → Bool) : ENNReal) =
        ENNReal.ofReal ((2 : ℝ) ^ ℓ lam) := by
      simp [Fintype.card_bool, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [hproj_e, Cslib.Probability.PMF.uniformOfFintype_apply, hcard_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    rw [ENNReal.toReal_sum fun k _ => by
      refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)) (PMF.apply_ne_top _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hD_key k, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    have hsplit : (2 : ℝ) ^ ℓ lam = (2 : ℝ) ^ (ℓ lam - lam) * (2 : ℝ) ^ lam := by
      rw [← pow_add, Nat.sub_add_cancel hleℓ]
    rw [hsplit]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (ℓ lam - lam) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
    field_simp [hpos1.ne', hpos2.ne']
  -- Upper bound on `prsIdealProb O n t D_inv hq_inv lam` via `haar_box_prob_le` and union bound.
  have hideal_bound : ∀ lam : ℕ,
      prsIdealProb O n t D_inv hq_inv lam ≤
        (2 : ℝ) ^ lam *
          ((3 / 5 : ℝ) ^ ℓ lam + 2 * Real.exp (-(2 ^ n lam : ℝ) / 300) +
            Real.exp (-2 * (lam + 1 : ℝ))) := fun lam => by
    let sumKeyProb : List Bool → ℝ := fun y =>
      ∑ k' : Fin lam → Bool, owfOutputProb O F lam (List.ofFn k') y
    have hB_le_sumKey : ∀ (raw : List Bool),
        let y := bs23ExtractBits n t (lam, Cslib.BitString.listRows (t.eval lam) (n lam) raw)
        B_inv.classicalAcceptProb O (encPair encBits encBits (encUnary lam, raw)) ≤
          sumKeyProb y := fun raw => by
      dsimp only
      rw [hB_inv_accept lam raw]
      let y := bs23ExtractBits n t (lam, Cslib.BitString.listRows (t.eval lam) (n lam) raw)
      have hpt_x' : ∀ x' : List Bool,
          evalOWF O F lam x' y ≤
            ∑ k' : Fin lam → Bool, evalOWF O F lam (List.ofFn k') y := fun x' => by
        let q := bs23MkQuery (encPair encUnary encBits (lam, x'))
        have hqlen : q.length = lam := length_bs23MkQuery lam x'
        let k' : Fin lam → Bool := fun i => q[i.val]'(by omega)
        have hqk' : List.ofFn k' = q := by
          apply List.ext_getElem
          · simp [hqlen]
          · intro i hi₁ hi₂; simp [k']
        have heq_ev : evalOWF O F lam x' = evalOWF O F lam (List.ofFn k') := by
          rw [evalOWF_bs23OWF n t S hn_poly hd_pb ht_mono,
            evalOWF_bs23OWF n t S hn_poly hd_pb ht_mono]
          have hmk_k' : bs23MkQuery (encPair encUnary encBits (lam, List.ofFn k')) = q := by
            rw [bs23MkQuery_of_le_length lam (List.ofFn k') (by simp),
              List.take_of_length_le (by simp), hqk']
          rw [hmk_k']
        rw [heq_ev]
        exact Finset.single_le_sum (f := fun j : Fin lam → Bool => evalOWF O F lam (List.ofFn j) y)
          (fun _ _ => zero_le) (Finset.mem_univ k')
      have hbind_le : ((A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
            (evalOWF O F lam x').map fun y' => decide (y' = y)) true ≤
          ∑ k' : Fin lam → Bool, evalOWF O F lam (List.ofFn k') y := by
        rw [PMF.bind_apply]
        calc ∑' x', A.classicalOutputPMF O (encPair encUnary encBits (lam, y)) x' *
                ((evalOWF O F lam x').map fun y' => decide (y' = y)) true
            = ∑' x', A.classicalOutputPMF O (encPair encUnary encBits (lam, y)) x' *
                evalOWF O F lam x' y := by
              refine tsum_congr fun x' => ?_
              congr 1
              rw [PMF.map_apply, tsum_eq_single y]
              · simp
              · intro y' hy'; simp [hy']
          _ ≤ ∑' x', A.classicalOutputPMF O (encPair encUnary encBits (lam, y)) x' *
                (∑ k' : Fin lam → Bool, evalOWF O F lam (List.ofFn k') y) :=
              tsum_le_tsum fun x' => mul_le_mul' le_rfl (hpt_x' x')
          _ = ∑ k' : Fin lam → Bool, evalOWF O F lam (List.ofFn k') y := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc (((A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
              (evalOWF O F lam x').map fun y' => decide (y' = y)) true).toReal
          ≤ (∑ k' : Fin lam → Bool, evalOWF O F lam (List.ofFn k') y).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _) hbind_le
        _ = sumKeyProb y := by
            rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
            simp only [sumKeyProb, owfOutputProb_eq]
    let hitProb : (Fin (ℓ lam) → Bool) → Qubits (n lam) → ℝ := fun y₀ ν =>
      ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
        if bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) = List.ofFn y₀ then
          ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2
        else 0
    have hD_inv_le_hit : ∀ ν : Qubits (n lam),
        D_inv.acceptProb O (encUnary lam)
            (castQubits (hq_inv lam).symm (stateTensorPow (t.eval lam) ν)) ≤
          ∑ y₀ : Fin (ℓ lam) → Bool, sumKeyProb (List.ofFn y₀) * hitProb y₀ ν := fun ν => by
      rw [acceptProb_measureInputThenRun_tensorPow (fun m => t.eval m * n m) hq_D B_inv O
        (encUnary lam) (hq_inv lam) ν]
      have hrows : ∀ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
          Cslib.BitString.listRows (t.eval lam) (n lam)
            (List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs ∘ Fin.cast (hq_inv lam))) =
            List.ofFn fun r : Fin (t.eval lam) => List.ofFn (zs r) := fun zs => by
        rw [hcast_ofFn (hq_inv lam)]
        exact listRows_blockSplitEquiv_symm zs
      have hstep1 : ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
            (∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2) *
              B_inv.classicalAcceptProb O (encPair encBits encBits (encUnary lam,
                List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs ∘
                  Fin.cast (hq_inv lam)))) ≤
          ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
            (∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2) *
              sumKeyProb (bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r))) :=
        Finset.sum_le_sum fun zs _ => by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => sq_nonneg _)
          have h1 := hB_le_sumKey (List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs ∘
            Fin.cast (hq_inv lam)))
          simpa only [hrows zs] using h1
      refine hstep1.trans_eq ?_
      have hsplit_y : ∀ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
          (∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2) *
            sumKeyProb (bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r))) =
          ∑ y₀ : Fin (ℓ lam) → Bool,
            sumKeyProb (List.ofFn y₀) *
              (if bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) = List.ofFn y₀ then
                ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2
              else 0) := fun zs => by
        let y_zs : Fin (ℓ lam) → Bool := fun j =>
          decide (7 * t.eval lam ≤
            10 * d lam * (Finset.univ.filter fun r => zs r = idx lam j).card)
        have hy_eq : bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) =
            List.ofFn y_zs := bs23ExtractBits_ofFn n t lam zs
        rw [hy_eq, Finset.sum_eq_single y_zs]
        · simp [mul_comm]
        · intro y₀ _ hy₀
          have hne : List.ofFn y_zs ≠ List.ofFn y₀ := fun h => hy₀ (List.ofFn_inj.mp h).symm
          simp [hne]
        · simp
      simp_rw [hsplit_y]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₀ _ => by rw [← Finset.mul_sum]
    have hhit_int : ∀ y₀ : Fin (ℓ lam) → Bool, Integrable (hitProb y₀) (haarStateMeasure (n lam)) :=
      fun y₀ => by
        have hc : Continuous (hitProb y₀) := by
          refine continuous_finsetSum _ fun zs _ => ?_
          split_ifs
          · refine continuous_finsetProd _ fun r _ => ?_
            exact ((continuous_apply (zs r)).comp
              (PiLp.continuous_ofLp 2 (fun _ : Fin (n lam) → Bool => ℂ))).norm.pow 2
          · exact continuous_const
        refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
        filter_upwards [ae_norm_eq_one_haarStateMeasure (n lam)] with ν hν
        have h0 : 0 ≤ hitProb y₀ ν := Finset.sum_nonneg fun _ _ => by
          split_ifs <;> [exact Finset.prod_nonneg fun _ _ => sq_nonneg _; exact le_rfl]
        have h1 : hitProb y₀ ν ≤ 1 := by
          calc hitProb y₀ ν
              ≤ ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
                  ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2 :=
                Finset.sum_le_sum fun _ _ => by
                  split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => sq_nonneg _]
            _ = 1 := sum_all_tensor_norm_sq hν
        rw [Real.norm_of_nonneg h0]
        exact h1
    have hhit_bound : ∀ y₀ : Fin (ℓ lam) → Bool,
        ∫ ν, hitProb y₀ ν ∂haarStateMeasure (n lam) ≤
          (3 / 5 : ℝ) ^ ℓ lam + 2 * Real.exp (-(2 ^ n lam : ℝ) / 300) +
            Real.exp (-2 * (lam + 1 : ℝ)) := fun y₀ => by
      let S_idx : Finset (Fin (n lam) → Bool) := Finset.univ.image (idx lam)
      have hS_card : S_idx.card = ℓ lam := by
        rw [Finset.card_image_of_injective _ (bs23Idx_injective n lam), Finset.card_univ,
          Fintype.card_fin]
      classical
      let y_ext : (Fin (n lam) → Bool) → Bool := fun z =>
        if h : ∃ j : Fin (ℓ lam), idx lam j = z then y₀ h.choose else false
      have hy_ext_idx : ∀ j : Fin (ℓ lam), y_ext (idx lam j) = y₀ j := fun j => by
        have h : ∃ i : Fin (ℓ lam), idx lam i = idx lam j := ⟨j, rfl⟩
        simp only [y_ext, h, ↓reduceDIte]
        congr 1
        exact bs23Idx_injective n lam h.choose_spec
      let Box : Set (Qubits (n lam)) :=
        {ν | ∀ z ∈ S_idx,
          if y_ext z then 7 / (10 * (2 ^ n lam : ℝ)) - δ lam ≤ ‖ν.ofLp z‖ ^ 2
          else ‖ν.ofLp z‖ ^ 2 ≤ 7 / (10 * (2 ^ n lam : ℝ)) + δ lam}
      have hBox_meas : MeasurableSet Box := by
        have hrew : Box = ⋂ z ∈ S_idx,
            if y_ext z then {ν | 7 / (10 * (2 ^ n lam : ℝ)) - δ lam ≤ ‖ν.ofLp z‖ ^ 2}
            else {ν | ‖ν.ofLp z‖ ^ 2 ≤ 7 / (10 * (2 ^ n lam : ℝ)) + δ lam} := by
          ext ν; simp only [Box, Set.mem_ofPred_eq, Set.mem_iInter]
          constructor
          · intro h z hz; specialize h z hz; split_ifs at h ⊢ <;> exact h
          · intro h z hz; specialize h z hz; split_ifs at h ⊢ <;> exact h
        rw [hrew]
        refine Finset.measurableSet_biInter S_idx fun z _ => ?_
        have hm : Measurable fun ν : Qubits (n lam) => ‖ν.ofLp z‖ ^ 2 :=
          (((continuous_apply z).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin (n lam) → Bool => ℂ))).norm.pow 2).measurable
        split_ifs
        · exact measurableSet_le measurable_const hm
        · exact measurableSet_le hm measurable_const
      have hBox_prob : (haarStateMeasure (n lam)).real Box ≤
          (3 / 5 : ℝ) ^ ℓ lam + 2 * Real.exp (-(2 ^ n lam : ℝ) / 300) := by
        have hδ_le : δ lam ≤ (100 * (2 ^ n lam : ℝ))⁻¹ := by
          dsimp only [δ, d]
          rw [bs23Dim_eq, one_div]
          apply inv_anti₀ (by positivity)
          have hℓ1 : (1 : ℝ) ≤ (ℓ lam : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ ℓ lam := by exact_mod_cast hℓ_pos lam
            nlinarith
          push_cast
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n lam by positivity]
        have hbox := haar_box_prob_le S_idx y_ext (hδ_pos lam).le hδ_le
        rw [hS_card] at hbox
        exact hbox
      have hout_box : ∀ ν : Qubits (n lam), ‖ν‖ = 1 → ν ∉ Box →
          hitProb y₀ ν ≤ Real.exp (-2 * (lam + 1 : ℝ)) := fun ν hν hnotBox => by
        simp only [Box, Set.mem_ofPred_eq, not_forall] at hnotBox
        rcases hnotBox with ⟨z, hzS, hzbad⟩
        rcases Finset.mem_image.mp hzS with ⟨j, _, rfl⟩
        rw [hy_ext_idx j] at hzbad
        let p := ‖ν.ofLp (idx lam j)‖ ^ 2
        have hp0 : 0 ≤ p := sq_nonneg _
        have hp1 : p ≤ 1 := coord_norm_sq_le_one hν (idx lam j)
        cases hyj : y₀ j
        · simp only [hyj, Bool.false_eq_true, ↓reduceIte, not_le] at hzbad
          have hsub : ∀ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
              bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) = List.ofFn y₀ →
              ((Finset.univ.filter fun r => zs r = idx lam j).card : ℝ) ≤
                ((t.eval lam : ℕ) : ℝ) * (p - δ lam) := fun zs he => by
            rw [bs23ExtractBits_ofFn, List.ofFn_inj] at he
            have hj := congrFun he j
            rw [hyj, decide_eq_false_iff_not, not_le] at hj
            have h1 : 10 * (d lam : ℝ) *
                ((Finset.univ.filter fun r => zs r = idx lam j).card : ℝ) <
                7 * ((t.eval lam : ℕ) : ℝ) := by exact_mod_cast hj
            have hτ : ((Finset.univ.filter fun r => zs r = idx lam j).card : ℝ) <
                ((t.eval lam : ℕ) : ℝ) * (7 / (10 * (2 ^ n lam : ℝ))) := by
              dsimp only [d] at h1
              rw [bs23Dim_eq] at h1
              rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
              push_cast at h1; linarith
            have hM_nn : (0 : ℝ) ≤ (t.eval lam : ℕ) := Nat.cast_nonneg _
            nlinarith
          calc hitProb y₀ ν
              ≤ ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
                  if ((Finset.univ.filter fun r => zs r = idx lam j).card : ℝ) ≤
                      ((t.eval lam : ℕ) : ℝ) * (p - δ lam) then
                    ∏ r, ‖ν.ofLp (zs r)‖ ^ 2
                  else 0 := Finset.sum_le_sum fun zs _ => by
                by_cases he : bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) =
                    List.ofFn y₀
                · rw [ite_eq_left he, ite_eq_left (hsub zs he)]
                · rw [ite_eq_right he]
                  split_ifs <;> [exact Finset.prod_nonneg fun _ _ => sq_nonneg _; exact le_rfl]
            _ = ∑ v : Fin (t.eval lam) → Bool with
                  (countTrue v : ℝ) ≤ ((t.eval lam : ℕ) : ℝ) * (p - δ lam), bernWeight p v := by
                rw [sum_tensorPow_count_eq_bernWeight hν (idx lam j)
                  (P := fun c : ℕ => (c : ℝ) ≤ ((t.eval lam : ℕ) : ℝ) * (p - δ lam)),
                  ← Finset.sum_filter]
            _ ≤ Real.exp (-2 * ((t.eval lam : ℕ) : ℝ) * (δ lam) ^ 2) :=
                bernoulli_lower_tail_le hp0 hp1 (hδ_pos lam).le
            _ ≤ Real.exp (-2 * (lam + 1 : ℝ)) := hhoeff_exp lam
        · simp only [hyj, ↓reduceIte, not_le] at hzbad
          have hsub : ∀ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
              bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) = List.ofFn y₀ →
              ((t.eval lam : ℕ) : ℝ) * (p + δ lam) ≤
                ((Finset.univ.filter fun r => zs r = idx lam j).card : ℝ) := fun zs he => by
            rw [bs23ExtractBits_ofFn, List.ofFn_inj] at he
            have hj := congrFun he j
            rw [hyj, decide_eq_true_eq] at hj
            have h1 : 7 * ((t.eval lam : ℕ) : ℝ) ≤
                10 * (d lam : ℝ) *
                  ((Finset.univ.filter fun r => zs r = idx lam j).card : ℝ) := by
              exact_mod_cast hj
            have hτ : ((t.eval lam : ℕ) : ℝ) * (7 / (10 * (2 ^ n lam : ℝ))) ≤
                ((Finset.univ.filter fun r => zs r = idx lam j).card : ℝ) := by
              dsimp only [d] at h1
              rw [bs23Dim_eq] at h1
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              push_cast at h1; linarith
            have hM_nn : (0 : ℝ) ≤ (t.eval lam : ℕ) := Nat.cast_nonneg _
            nlinarith
          calc hitProb y₀ ν
              ≤ ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
                  if ((t.eval lam : ℕ) : ℝ) * (p + δ lam) ≤
                      ((Finset.univ.filter fun r => zs r = idx lam j).card : ℝ) then
                    ∏ r, ‖ν.ofLp (zs r)‖ ^ 2
                  else 0 := Finset.sum_le_sum fun zs _ => by
                by_cases he : bs23ExtractBits n t (lam, List.ofFn fun r => List.ofFn (zs r)) =
                    List.ofFn y₀
                · rw [ite_eq_left he, ite_eq_left (hsub zs he)]
                · rw [ite_eq_right he]
                  split_ifs <;> [exact Finset.prod_nonneg fun _ _ => sq_nonneg _; exact le_rfl]
            _ = ∑ v : Fin (t.eval lam) → Bool with
                  ((t.eval lam : ℕ) : ℝ) * (p + δ lam) ≤ (countTrue v : ℝ), bernWeight p v := by
                rw [sum_tensorPow_count_eq_bernWeight hν (idx lam j)
                  (P := fun c : ℕ => ((t.eval lam : ℕ) : ℝ) * (p + δ lam) ≤ (c : ℝ)),
                  ← Finset.sum_filter]
            _ ≤ Real.exp (-2 * ((t.eval lam : ℕ) : ℝ) * (δ lam) ^ 2) :=
                bernoulli_upper_tail_le hp0 hp1 (hδ_pos lam).le
            _ ≤ Real.exp (-2 * (lam + 1 : ℝ)) := hhoeff_exp lam
      let up : Qubits (n lam) → ℝ := fun ν =>
        Box.indicator (fun _ => (1 : ℝ)) ν + Real.exp (-2 * (lam + 1 : ℝ))
      have hup_int : Integrable up (haarStateMeasure (n lam)) :=
        ((integrable_const (1 : ℝ)).indicator hBox_meas).add (integrable_const _)
      have hae_le : hitProb y₀ ≤ᵐ[haarStateMeasure (n lam)] up := by
        filter_upwards [ae_norm_eq_one_haarStateMeasure (n lam)] with ν hν
        by_cases hB : ν ∈ Box
        · simp only [up, Set.indicator_of_mem hB]
          have hle1 : hitProb y₀ ν ≤ 1 := by
            calc hitProb y₀ ν
                ≤ ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
                    ∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2 :=
                  Finset.sum_le_sum fun _ _ => by
                    split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => sq_nonneg _]
              _ = 1 := sum_all_tensor_norm_sq hν
          linarith [Real.exp_pos (-2 * (lam + 1 : ℝ))]
        · simp only [up, Set.indicator_of_notMem hB, zero_add]
          exact hout_box ν hν hB
      have hint_up : ∫ ν, up ν ∂haarStateMeasure (n lam) =
          (haarStateMeasure (n lam)).real Box + Real.exp (-2 * (lam + 1 : ℝ)) := by
        rw [integral_add ((integrable_const (1 : ℝ)).indicator hBox_meas) (integrable_const _),
          integral_indicator_const (1 : ℝ) hBox_meas, integral_const]
        simp
      exact (integral_mono_ae (hhit_int y₀) hup_int hae_le).trans (by linarith [hBox_prob])
    rw [prsIdealProb_eq]
    let g_inv : Qubits (n lam) → ℝ := fun ν =>
      D_inv.acceptProb O (encUnary lam)
        (castQubits (hq_inv lam).symm (stateTensorPow (t.eval lam) ν))
    have hg_inv_int : Integrable g_inv (haarStateMeasure (n lam)) := by
      have hrew : g_inv = fun ν =>
          ∑ zs : Fin (t.eval lam) → Fin (n lam) → Bool,
            (∏ r : Fin (t.eval lam), ‖ν.ofLp (zs r)‖ ^ 2) *
              B_inv.classicalAcceptProb O (encPair encBits encBits (encUnary lam,
                List.ofFn ((blockSplitEquiv (t.eval lam) (n lam)).symm zs ∘
                  Fin.cast (hq_inv lam)))) :=
        funext fun ν => acceptProb_measureInputThenRun_tensorPow (fun m => t.eval m * n m) hq_D
          B_inv O (encUnary lam) (hq_inv lam) ν
      have hcont : Continuous g_inv := by
        rw [hrew]
        refine continuous_finsetSum _ fun zs _ => Continuous.mul ?_ continuous_const
        refine continuous_finsetProd _ fun r _ => ?_
        exact ((continuous_apply (zs r)).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin (n lam) → Bool => ℂ))).norm.pow 2
      refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
      filter_upwards [ae_norm_eq_one_haarStateMeasure (n lam)] with ν hν
      rw [Real.norm_of_nonneg (D_inv.acceptProb_nonneg O _ _)]
      exact D_inv.acceptProb_le_one O _ (by
        rw [LinearIsometryEquiv.norm_map, norm_stateTensorPow, hν, one_pow])
    have hsum_int : Integrable (fun ν =>
          ∑ y₀ : Fin (ℓ lam) → Bool, sumKeyProb (List.ofFn y₀) * hitProb y₀ ν)
        (haarStateMeasure (n lam)) :=
      integrable_finsetSum Finset.univ fun y₀ _ => (hhit_int y₀).const_mul _
    have hsum_key_le : ∑ y₀ : Fin (ℓ lam) → Bool, sumKeyProb (List.ofFn y₀) ≤ (2 : ℝ) ^ lam := by
      dsimp only [sumKeyProb]
      rw [Finset.sum_comm]
      calc ∑ k' : Fin lam → Bool, ∑ y₀ : Fin (ℓ lam) → Bool,
              owfOutputProb O F lam (List.ofFn k') (List.ofFn y₀)
          ≤ ∑ _k' : Fin lam → Bool, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k' _ => ?_
            have hle_tsum : ∑ y₀ : Fin (ℓ lam) → Bool,
                  evalOWF O F lam (List.ofFn k') (List.ofFn y₀) ≤ 1 := by
              have hinj : Function.Injective (List.ofFn (α := Bool) (n := ℓ lam)) :=
                fun _ _ h => List.ofFn_inj.mp h
              calc ∑ y₀ : Fin (ℓ lam) → Bool,
                      evalOWF O F lam (List.ofFn k') (List.ofFn y₀)
                  = ∑ y ∈ Finset.univ.image (List.ofFn (α := Bool) (n := ℓ lam)),
                      evalOWF O F lam (List.ofFn k') y :=
                    (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
                _ ≤ ∑' y, evalOWF O F lam (List.ofFn k') y := sum_le_tsum _
                _ = 1 := PMF.tsum_coe _
            calc ∑ y₀ : Fin (ℓ lam) → Bool, owfOutputProb O F lam (List.ofFn k') (List.ofFn y₀)
                = (∑ y₀ : Fin (ℓ lam) → Bool,
                    evalOWF O F lam (List.ofFn k') (List.ofFn y₀)).toReal := by
                  simp_rw [owfOutputProb_eq]
                  exact (ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _).symm
              _ ≤ (1 : ENNReal).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle_tsum
              _ = 1 := ENNReal.toReal_one
        _ = (2 : ℝ) ^ lam := by simp [Fintype.card_bool]
    calc ∫ ν, g_inv ν ∂haarStateMeasure (n lam)
        ≤ ∫ ν, (∑ y₀ : Fin (ℓ lam) → Bool, sumKeyProb (List.ofFn y₀) * hitProb y₀ ν)
            ∂haarStateMeasure (n lam) :=
          integral_mono hg_inv_int hsum_int hD_inv_le_hit
      _ = ∑ y₀ : Fin (ℓ lam) → Bool,
            sumKeyProb (List.ofFn y₀) * ∫ ν, hitProb y₀ ν ∂haarStateMeasure (n lam) := by
          rw [integral_finsetSum Finset.univ fun y₀ _ => (hhit_int y₀).const_mul _]
          refine Finset.sum_congr rfl fun y₀ _ => integral_const_mul _ _
      _ ≤ ∑ y₀ : Fin (ℓ lam) → Bool,
            sumKeyProb (List.ofFn y₀) *
              ((3 / 5 : ℝ) ^ ℓ lam + 2 * Real.exp (-(2 ^ n lam : ℝ) / 300) +
                Real.exp (-2 * (lam + 1 : ℝ))) :=
          Finset.sum_le_sum fun y₀ _ =>
            mul_le_mul_of_nonneg_left (hhit_bound y₀)
              (Finset.sum_nonneg fun _ _ => owfOutputProb_nonneg _ _ _ _ _)
      _ = (∑ y₀ : Fin (ℓ lam) → Bool, sumKeyProb (List.ofFn y₀)) *
            ((3 / 5 : ℝ) ^ ℓ lam + 2 * Real.exp (-(2 ^ n lam : ℝ) / 300) +
              Real.exp (-2 * (lam + 1 : ℝ))) := by rw [← Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ lam *
            ((3 / 5 : ℝ) ^ ℓ lam + 2 * Real.exp (-(2 ^ n lam : ℝ) / 300) +
              Real.exp (-2 * (lam + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_right hsum_key_le (by positivity)
  have hadv_inv : Negligible (prsAdvantage O n φ t D_inv hq_inv) :=
    hPRS.pseudorandom t D_inv hq_inv
  have h4_neg : Negligible (fun lam : ℕ => Real.toNNReal (4 * (1 / 2 : ℝ) ^ lam)) :=
    negligible_const_mul_inv_two_pow 4 (by norm_num)
  have hsum_neg : Negligible (fun lam : ℕ =>
      Real.toNNReal (4 * (1 / 2 : ℝ) ^ lam) + prsAdvantage O n φ t D_inv hq_inv lam) :=
    h4_neg.add hadv_inv
  refine negligible_of_eventually_le hsum_neg ?_
  have h4lam_le_ℓ : ∀ᶠ lam : ℕ in Filter.atTop, 4 * lam ≤ ℓ lam := by
    have hten : Filter.Tendsto (fun lam : ℕ => (lam : ℝ) ^ (c / 6 - 1))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < c / 6 - 1)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hℓ_asymp, hten.eventually (Filter.eventually_ge_atTop (8 : ℝ)),
      Filter.eventually_ge_atTop 1] with lam hℓa hbig h1
    have hlam_pos : (0 : ℝ) < lam := by exact_mod_cast h1
    have hmul : 4 * (lam : ℝ) ≤ (lam : ℝ) ^ (c / 6) / 2 := by
      have hsplit : (lam : ℝ) ^ (c / 6) = (lam : ℝ) * (lam : ℝ) ^ (c / 6 - 1) := by
        rw [← Real.rpow_one_add' hlam_pos.le (by linarith)]; congr 1; ring
      rw [hsplit]; nlinarith
    exact_mod_cast hmul.trans hℓa.1
  have h600_le_d : ∀ᶠ lam : ℕ in Filter.atTop, 600 * (lam : ℝ) ≤ (2 : ℝ) ^ n lam := by
    rw [isLogOutput_iff] at hn_log
    have hten : Filter.Tendsto (fun lam : ℕ => (lam : ℝ) ^ (c - 1))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < c - 1)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hn_log, hten.eventually (Filter.eventually_ge_atTop (1200 : ℝ)),
      Filter.eventually_ge_atTop 1] with lam hlog hbig h1
    have hlam_pos : (0 : ℝ) < lam := by exact_mod_cast h1
    have hmul : 600 * (lam : ℝ) ≤ (lam : ℝ) ^ c / 2 := by
      have hsplit : (lam : ℝ) ^ c = (lam : ℝ) * (lam : ℝ) ^ (c - 1) := by
        rw [← Real.rpow_one_add' hlam_pos.le (by linarith)]; congr 1; ring
      rw [hsplit]; nlinarith
    exact hmul.trans hlog.1
  filter_upwards [h4lam_le_ℓ, h600_le_d] with lam h4ℓ h600d
  have hleℓ : lam ≤ ℓ lam := by omega
  have hstep_inv := hinv_eq_real lam hleℓ
  have hdiff : prsRealProb O n φ t D_inv hq_inv lam ≤
      prsIdealProb O n t D_inv hq_inv lam + (prsAdvantage O n φ t D_inv hq_inv lam : ℝ) := by
    rw [prsAdvantage_eq, Real.coe_toNNReal _ (abs_nonneg _)]
    linarith [(abs_le.mp (le_refl |prsRealProb O n φ t D_inv hq_inv lam -
      prsIdealProb O n t D_inv hq_inv lam|)).2]
  have hterm1 : (2 : ℝ) ^ lam * (3 / 5 : ℝ) ^ ℓ lam ≤ (1 / 2 : ℝ) ^ lam := by
    have h35 : (3 / 5 : ℝ) ^ ℓ lam ≤ (3 / 5 : ℝ) ^ (4 * lam) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h4ℓ
    calc (2 : ℝ) ^ lam * (3 / 5 : ℝ) ^ ℓ lam
        ≤ (2 : ℝ) ^ lam * (3 / 5 : ℝ) ^ (4 * lam) :=
          mul_le_mul_of_nonneg_left h35 (by positivity)
      _ = (2 * (3 / 5 : ℝ) ^ 4) ^ lam := by rw [mul_pow, ← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ lam := pow_le_pow_left₀ (by positivity) (by norm_num) lam
  have h2e2 : (2 : ℝ) * Real.exp (-2) ≤ 1 / 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, show (2 : ℝ) * (Real.exp 2)⁻¹ = 2 / Real.exp 2 by rw [div_eq_mul_inv],
      div_le_iff₀ (Real.exp_pos 2)]
    linarith
  have hterm2 : (2 : ℝ) ^ lam * (2 * Real.exp (-(2 ^ n lam : ℝ) / 300)) ≤
      2 * (1 / 2 : ℝ) ^ lam := by
    have hexp : Real.exp (-(2 ^ n lam : ℝ) / 300) ≤ Real.exp (-2 * (lam : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (2 : ℝ) ^ lam * (2 * Real.exp (-(2 ^ n lam : ℝ) / 300))
        ≤ 2 * ((2 : ℝ) ^ lam * Real.exp (-2 * (lam : ℝ))) := by
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ lam by positivity]
      _ = 2 * ((2 * Real.exp (-2)) ^ lam) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 3; ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ lam :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2e2 lam) (by norm_num)
  have hterm3 : (2 : ℝ) ^ lam * Real.exp (-2 * (lam + 1 : ℝ)) ≤ (1 / 2 : ℝ) ^ lam := by
    have hexp : Real.exp (-2 * (lam + 1 : ℝ)) ≤ Real.exp (-2 * (lam : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (2 : ℝ) ^ lam * Real.exp (-2 * (lam + 1 : ℝ))
        ≤ (2 : ℝ) ^ lam * Real.exp (-2 * (lam : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 * Real.exp (-2)) ^ lam := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) ^ lam := pow_le_pow_left₀ (by positivity) h2e2 lam
  have hideal4 : prsIdealProb O n t D_inv hq_inv lam ≤ 4 * (1 / 2 : ℝ) ^ lam := by
    have h := hideal_bound lam
    linarith [show (2 : ℝ) ^ lam * ((3 / 5 : ℝ) ^ ℓ lam + 2 * Real.exp (-(2 ^ n lam : ℝ) / 300) +
        Real.exp (-2 * (lam + 1 : ℝ))) =
        (2 : ℝ) ^ lam * (3 / 5 : ℝ) ^ ℓ lam +
          (2 : ℝ) ^ lam * (2 * Real.exp (-(2 ^ n lam : ℝ) / 300)) +
          (2 : ℝ) ^ lam * Real.exp (-2 * (lam + 1 : ℝ)) by ring]
  have hreal_le : (owfInversionProb O ℓ F A lam : ℝ) ≤
      ((Real.toNNReal (4 * (1 / 2 : ℝ) ^ lam) + prsAdvantage O n φ t D_inv hq_inv lam : ℝ≥0) :
        ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  exact_mod_cast hreal_le

/-- **Theorem `thm:OWF` (`main.tex:319-322`, adapted from Barhoush–Salvail 2023, Theorem 6)**:
if a `(c log λ)`-short PRS exists relative to quantum oracle `O` with `c > 12`, then there exists
a `μ`-quantum pseudo-deterministic one-way function `F : {0,1}^{ℓ(λ)} → {0,1}^{ℓ(λ)}` relative to
`O` with input and output length `ℓ(λ) = Θ(λ^{c/6})` (`λ^{c/6}/2 ≤ ℓ(λ) ≤ λ^{c/6}` eventually)
and pseudodeterminism error `μ(λ) = O(λ^{-c/12 + 1})`. -/
theorem exists_pdowf_of_existsShortPRS (O : QuantumOracle) {c : ℝ} (hc : 12 < c)
    (h : ExistsShortPRS O c) :
    ∃ (ℓ : ℕ → ℕ) (μ : ℕ → ℝ) (F : QPTAlgorithm),
      IsPDOWF O ℓ ℓ μ F ∧
      (∀ᶠ lam : ℕ in Filter.atTop,
        (lam : ℝ) ^ (c / 6) / 2 ≤ (ℓ lam : ℝ) ∧ (ℓ lam : ℝ) ≤ (lam : ℝ) ^ (c / 6)) ∧
      (∃ C > (0 : ℝ), ∀ᶠ lam : ℕ in Filter.atTop,
        0 ≤ μ lam ∧ μ lam ≤ C * (lam : ℝ) ^ (-(c / 12 - 1))) := by
  rw [existsShortPRS_iff] at h
  rcases h with ⟨n, hn_log, hPRS_ex⟩
  rw [existsPRS_iff] at hPRS_ex
  rcases hPRS_ex with ⟨φ, hPRS⟩
  rcases hPRS.efficient with ⟨G, hGn, hGprep⟩
  subst hGn
  have hGprep' : G.Prepares O φ := by
    rw [QPTStateGenerator.prepares_iff] at hGprep ⊢
    intro lam k
    simpa [castQubits_refl] using hGprep lam k
  have hn_poly : ComputableInPolyTime G.outQubits encUnary encUnary :=
    G.computableInPolyTime_outQubits
  obtain ⟨Cpow, Kdeg, t, _, hd_le_poly, hd_pb, ht_mono, ht_ge, hℓ_asymp⟩ :=
    bs23_poly_params hc hn_log
  obtain ⟨S, _, hS_tsum⟩ := exists_singleSampleGen G
  have hS : ∀ (lam : ℕ) (k : Fin lam → Bool) (g : List Bool → ENNReal),
      ∑' y, S.classicalOutputPMF O (List.ofFn k) y * g y =
        ∑ z : Fin (G.outQubits lam) → Bool,
          ENNReal.ofReal (‖(φ lam k).ofLp z‖ ^ 2) * g (List.ofFn z) :=
    fun lam k g => hS_tsum O φ hGprep' lam k g
  obtain ⟨μ, hμ_c12, hpd⟩ := bs23_pseudodet O hc hn_log hPRS
    (fun lam k => QPTStateGenerator.norm_eq_one_of_prepares hGprep' lam k) hS hn_poly
    hd_le_poly hd_pb ht_mono ht_ge hℓ_asymp
  have hℓ_poly := computableInPolyTime_bs23Len hn_poly hd_pb
  refine ⟨bs23Len G.outQubits, μ, bs23OWF G.outQubits t S hn_poly hd_pb, ?_, hℓ_asymp, hμ_c12⟩
  exact
    { polyTime_m := hℓ_poly
      polyTime_ℓ := hℓ_poly
      m_pos_eventually := Filter.Eventually.of_forall (one_le_bs23Len G.outQubits)
      qWidth_zero := bs23OWF_qWidth G.outQubits t S hn_poly hd_pb
      output_length := bs23OWF_output_length G.outQubits t S hn_poly hd_pb ht_mono O
      mu_bound := ⟨c / 12 - 1, by linarith, hμ_c12⟩
      pseudodet := hpd
      secure := fun A _ =>
        bs23_secure O hc hn_log hPRS hS hn_poly hd_le_poly hd_pb ht_mono ht_ge hℓ_asymp A }

/-- Existence corollary of **Theorem `thm:OWF`**: any `(c log λ)`-short PRS with `c > 12` yields a
quantum pseudo-deterministic one-way function relative to the same oracle `O`. -/
theorem existsPDOWF_of_existsShortPRS (O : QuantumOracle) {c : ℝ} (hc : 12 < c)
    (h : ExistsShortPRS O c) :
    ExistsPDOWF O := by
  rw [existsPDOWF_iff]
  rcases exists_pdowf_of_existsShortPRS O hc h with ⟨ℓ, μ, F, hF, _, _⟩
  exact ⟨ℓ, ℓ, μ, F, hF⟩

end Papers.arxiv_2402_13324
