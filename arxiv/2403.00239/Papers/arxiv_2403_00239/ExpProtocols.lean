module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Feng, Zhihua Xia, Zhifeng Xu, Jiasi
   Weng, Jian Weng, "OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear
   Activation Functions in Recurrent Neural Network", arXiv:2403.00239,
   https://arxiv.org/abs/2403.00239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import Papers.arxiv_2403_00239.Activations
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secure 2PC Exponential Protocols and Hybrid-Model Privacy (OPAF §3.5, §4.1, §4.2)

This module formalizes Algorithms 1 and 2 of Feng, Xia, Xu, Weng, and Weng,
*OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear Activation Functions in
Recurrent Neural Network* (`arXiv:2403.00239`), inside `CslibFrontier.Crypto.Protocols.MPC`,
together with reusable 2-party additive-sharing privacy lemmas shared with `SigmoidTanhProtocols`.

1. **Algorithm 1 (`expProtocol`, §4.1, `main.tex:455-484`)**: 9-call protocol in the
   `(F_CrossTerm, F_msb, F_msbTOwrap, F_AND, F_Mux, F_TR)`-hybrid model.
2. **Algorithm 2 (`expnProtocol`, §4.2, `main.tex:539-562`)**: 5-call negative-input protocol in
   the `(F_CrossTerm, F_msbTOwrap, F_Mux, F_TR)`-hybrid model.

## Main definitions

* `twoPartyEmb`: canonical 2-party oracle slot embedding `Fin 2 ↪ Fin 2`.
* `ExpOp`, `expSpec`, `expWorld`, `expSchedule`, `expProtocol`, `expFunctionality`, `expSim`.
* `ExpnOp`, `expnSpec`, `expnWorld`, `expnSchedule`, `expnProtocol`, `expnFunctionality`,
  `expnSim`.

## Main results

* `bind_sampleAdditiveShares_of_restrict`, `bind_two_sampleAdditiveShares_sum`,
  `bind_add_zeroShares_refresh`: exact 2-party additive-sharing privacy reduction lemmas.
* `expProtocol_correct`, `expProtocolTarget_val_eq_expTruncApprox`,
  `sfp_expProtocolTarget_eq_expTruncApprox`, `expProtocol_ulp_le_six`,
  `perfectSemiHonestPrivateProper_expProtocol`, `expProtocol_semiHonestAdvantage_eq_zero`:
  correctness, no-overflow ULP bridge, and hybrid-model privacy of Algorithm 1.
* `expnProtocol_correct`, `expnProtocolTarget_val_eq_expnTruncApprox`,
  `sfp_expnProtocolTarget_eq_expnTruncApprox`, `expnProtocol_ulp_le_one`,
  `perfectSemiHonestPrivateProper_expnProtocol`, `expnProtocol_semiHonestAdvantage_eq_zero`:
  correctness, no-overflow ULP bridge, and hybrid-model privacy of Algorithm 2.
-/

public section

namespace Papers.arxiv_2403_00239

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Reusable 2-Party Additive-Sharing Privacy Lemmas -/

/-- Canonical embedding of both parties `Fin 2 ↪ Fin 2` for 2PC oracle calls. -/
@[expose, reducible] def twoPartyEmb : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)

/-- `twoPartyEmb` acts as the identity on party indices. -/
theorem twoPartyEmb_apply (i : Fin 2) : twoPartyEmb i = i := by rfl

/-- Core privacy reduction step for any 2-party ideal oracle returning fresh uniform additive
shares `sampleAdditiveShares 2 t`: if the continuation `k` depends only on the coalition's
shares `I.restrict s` whenever `s 0 + s 1 = t`, the oracle call reduces to drawing independent
uniform coalition shares `PMF.uniformOfFintype ((i : I) → G)`. -/
theorem bind_sampleAdditiveShares_of_restrict {G β : Type} [AddCommGroup G] [Fintype G]
    {I : Finset (Fin 2)} (hI : I ≠ Finset.univ) (t : G)
    (k : (Fin 2 → G) → PMF β) (k' : ((i : I) → G) → PMF β)
    (hk : ∀ s, s 0 + s 1 = t → k s = k' (I.restrict s)) :
    (ProbComp.eval (ProbComp.sampleAdditiveShares 2 t)).bind k =
      (PMF.uniformOfFintype ((i : I) → G)).bind k' := by
  have hsupp : ∀ s ∈ (ProbComp.eval (ProbComp.sampleAdditiveShares 2 t)).support,
      k s = (k' ∘ I.restrict) s := fun s hs =>
    hk s (by simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares t hs)
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ hsupp, ← PMF.bind_map,
    ProbComp.eval_restrict_sampleAdditiveShares I hI t]

/-- Two-party share addition privacy lemma: sampling independent 2-party additive sharings
`r ~ sampleAdditiveShares 2 rVal` and `m ~ sampleAdditiveShares 2 mVal` yields the exact same
joint distribution of `(I.restrict r, I.restrict m, r + m)` as sampling
`y ~ sampleAdditiveShares 2 (rVal + mVal)` and `rI ~ Uniform(I → G)` independently and setting
`mI := I.restrict y - rI`. -/
theorem bind_two_sampleAdditiveShares_sum {G β : Type} [AddCommGroup G] [Fintype G]
    {I : Finset (Fin 2)} (hI : I ≠ Finset.univ) (rVal mVal : G)
    (f : ((i : I) → G) → ((i : I) → G) → (Fin 2 → G) → β) :
    (ProbComp.eval (ProbComp.sampleAdditiveShares 2 rVal)).bind (fun r =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 mVal)).map (fun m =>
        f (I.restrict r) (I.restrict m) (r + m))) =
    (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (rVal + mVal))).bind (fun y =>
      (PMF.uniformOfFintype ((i : I) → G)).map (fun rI =>
        f rI (I.restrict y - rI) y)) := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, j₀ ∉ I := by
    by_contra! h
    exact hI (Finset.eq_univ_iff_forall.mpr h)
  let E : Finset (Fin 2) := Finset.univ.erase j₀
  have hIE : I ⊆ E := fun i hi =>
    Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ hi), Finset.mem_univ i⟩
  have hcomplete_add : ∀ (rE mE : (k : E) → G),
      ProbComp.completeSharesErase j₀ rVal rE + ProbComp.completeSharesErase j₀ mVal mE =
        ProbComp.completeSharesErase j₀ (rVal + mVal) (rE + mE) := by
    intro rE mE
    ext i
    by_cases hi : i = j₀
    · subst hi
      simp [ProbComp.completeSharesErase, Finset.sum_add_distrib]
      abel
    · simp [ProbComp.completeSharesErase, hi]
  have hrestrict_complete : ∀ (val : G) (sub : (k : E) → G),
      I.restrict (ProbComp.completeSharesErase j₀ val sub) =
        fun i => sub ⟨i.1, hIE i.2⟩ := by
    intro val sub
    ext ⟨i, hi⟩
    have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
    simp [Finset.restrict, ProbComp.completeSharesErase, hne]
  rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ rVal,
    ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ mVal,
    ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ (rVal + mVal)]
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, hcomplete_add, hrestrict_complete]
  have hinner : ∀ rE : (k : E) → G,
      (PMF.uniformOfFintype ((k : E) → G)).map (fun mE =>
        f (fun i => rE ⟨i.1, hIE i.2⟩) (fun i => mE ⟨i.1, hIE i.2⟩)
          (ProbComp.completeSharesErase j₀ (rVal + mVal) (rE + mE))) =
      (PMF.uniformOfFintype ((k : E) → G)).map (fun yE =>
        f (fun i => rE ⟨i.1, hIE i.2⟩) (fun i => (yE - rE) ⟨i.1, hIE i.2⟩)
          (ProbComp.completeSharesErase j₀ (rVal + mVal) yE)) := by
    intro rE
    rw [PMF.map, PMF.map]
    have heq := Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.subRight rE)
      (PMF.pure ∘ fun mE =>
        f (fun i => rE ⟨i.1, hIE i.2⟩) (fun i => mE ⟨i.1, hIE i.2⟩)
          (ProbComp.completeSharesErase j₀ (rVal + mVal) (rE + mE)))
    rw [← heq]
    refine congrArg (PMF.uniformOfFintype ((k : E) → G)).bind (funext fun yE => ?_)
    have hadd : rE + (yE - rE) = yE := add_sub_cancel rE yE
    change PMF.pure (f (fun i => rE ⟨i.1, hIE i.2⟩) (fun i => (yE - rE) ⟨i.1, hIE i.2⟩)
        (ProbComp.completeSharesErase j₀ (rVal + mVal) (rE + (yE - rE)))) = _
    rw [hadd]
    rfl
  refine Eq.trans (congrArg (PMF.uniformOfFintype ((k : E) → G)).bind (funext hinner)) ?_
  simp only [PMF.map]
  rw [PMF.bind_comm]
  refine congrArg (PMF.uniformOfFintype ((k : E) → G)).bind (funext fun yE => ?_)
  have hmap_res :
      (PMF.uniformOfFintype ((k : E) → G)).map (fun rE (i : I) => rE ⟨i.1, hIE i.2⟩) =
        PMF.uniformOfFintype ((i : I) → G) := by
    by_cases hIempty : I = ∅
    · subst hIempty
      ext u
      have hu : ∀ v : (i : (∅ : Finset (Fin 2))) → G, v = u := fun v =>
        funext fun i => (Finset.notMem_empty _ i.2).elim
      have hsum1 := PMF.tsum_coe ((PMF.uniformOfFintype ((k : E) → G)).map
        (fun rE (i : (∅ : Finset (Fin 2))) => rE ⟨i.1, hIE i.2⟩))
      have hsum2 := PMF.tsum_coe (PMF.uniformOfFintype ((i : (∅ : Finset (Fin 2))) → G))
      rw [tsum_eq_single u (fun v hv => absurd (hu v) hv)] at hsum1 hsum2
      exact hsum1.trans hsum2.symm
    · have hIeq : I = E := by
        obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hIempty
        apply Finset.Subset.antisymm hIE
        intro x hx
        have hxj : x ≠ j₀ := (Finset.mem_erase.mp hx).1
        have hkj : k ≠ j₀ := fun h => hj₀ (h ▸ hk)
        have hxk : x = k := by omega
        exact hxk ▸ hk
      let e : ((k : E) → G) ≃ ((i : I) → G) :=
        { toFun := fun rE i => rE ⟨i.1, hIE i.2⟩
          invFun := fun rI k => rI ⟨k.1, hIeq ▸ k.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact PMF.uniformOfFintype_map_equiv e
  rw [← hmap_res, PMF.bind_map]
  rfl

/-- Additive zero-share refresh lemma: adding independent zero-shares
`z ~ sampleAdditiveShares 2 0` to any additive shares `y` summing to `target` yields uniform
shares `y' ~ sampleAdditiveShares 2 target`, with `I.restrict z = I.restrict y' - I.restrict y`. -/
theorem bind_add_zeroShares_refresh {G β : Type} [AddCommGroup G] [Fintype G]
    {I : Finset (Fin 2)} (hI : I ≠ Finset.univ) (target : G)
    (y : Fin 2 → G) (hy : y 0 + y 1 = target)
    (f : ((i : I) → G) → (Fin 2 → G) → β) :
    (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (0 : G))).map
        (fun z => f (I.restrict z) (y + z)) =
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 target)).map
        (fun y' => f (I.restrict y' - I.restrict y) y') := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, j₀ ∉ I := by
    by_contra! h
    exact hI (Finset.eq_univ_iff_forall.mpr h)
  let E : Finset (Fin 2) := Finset.univ.erase j₀
  have hIE : I ⊆ E := fun i hi =>
    Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ hi), Finset.mem_univ i⟩
  have hy_sum : ∑ i : Fin 2, y i = target := by simpa [Fin.sum_univ_two] using hy
  have hy_eq : y = ProbComp.completeSharesErase j₀ target (E.restrict y) :=
    (ProbComp.completeSharesErase_restrict_erase j₀ hy_sum).symm
  have hcomplete_add : ∀ (zE : (k : E) → G),
      y + ProbComp.completeSharesErase j₀ 0 zE =
        ProbComp.completeSharesErase j₀ target (E.restrict y + zE) := by
    intro zE
    conv_lhs => rw [hy_eq]
    ext i
    by_cases hi : i = j₀
    · subst hi
      simp [ProbComp.completeSharesErase, Finset.sum_add_distrib]
      abel
    · simp [ProbComp.completeSharesErase, hi]
  have hrestrict_complete : ∀ (val : G) (sub : (k : E) → G),
      I.restrict (ProbComp.completeSharesErase j₀ val sub) =
        fun i => sub ⟨i.1, hIE i.2⟩ := by
    intro val sub
    ext ⟨i, hi⟩
    have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
    simp [Finset.restrict, ProbComp.completeSharesErase, hne]
  rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ (0 : G),
    ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ target]
  simp only [PMF.map_comp, Function.comp_def, hcomplete_add, hrestrict_complete]
  rw [PMF.map, PMF.map]
  have heq := Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.subRight (E.restrict y))
    (PMF.pure ∘ fun zE => f (fun i => zE ⟨i.1, hIE i.2⟩)
      (ProbComp.completeSharesErase j₀ target (E.restrict y + zE)))
  change (PMF.uniformOfFintype ((k : E) → G)).bind
      (PMF.pure ∘ fun zE => f (fun i => zE ⟨i.1, hIE i.2⟩)
        (ProbComp.completeSharesErase j₀ target (E.restrict y + zE))) = _
  rw [← heq]
  refine congrArg (PMF.uniformOfFintype ((k : E) → G)).bind (funext fun yE => ?_)
  have hadd : E.restrict y + (yE - E.restrict y) = yE := add_sub_cancel _ _
  have hsub : (fun i : I => (yE - E.restrict y) ⟨i.1, hIE i.2⟩) =
      (fun i : I => yE ⟨i.1, hIE i.2⟩) - I.restrict y := by
    ext ⟨i, hi⟩
    rfl
  change PMF.pure (f (fun i => (yE - E.restrict y) ⟨i.1, hIE i.2⟩)
      (ProbComp.completeSharesErase j₀ target (E.restrict y + (yE - E.restrict y)))) = _
  rw [hadd, hsub]
  rfl

/-! ### Section 4.1: Exponential Protocol `F_exp` (Algorithm 1, `main.tex:455-484`) -/

/-- The 6 ideal building-block functionalities invoked by Algorithm 1 (`main.tex:455-484`,
Table 6 `tab:BuildingBlocks`). -/
inductive ExpOp : Type where
  | crossTerm
  | msb
  | msbToWrap
  | andBit
  | mux
  | tr
  deriving DecidableEq, Repr

/-- Multi-oracle specification for the `(F_CrossTerm, F_msb, F_msbTOwrap, F_AND, F_Mux,
F_TR)`-hybrid model of Algorithm 1 (`main.tex:334-350, 484`). -/
@[expose, reducible] def expSpec (l n s s' : ℕ) : MultiOracleSpec where
  Op := ExpOp
  arity _ := 2
  Query
    | .crossTerm, _ => ZMod (2 ^ n)
    | .msb, _ => ZMod (2 ^ l)
    | .msbToWrap, _ => ZMod (2 ^ l) × ZMod 2
    | .andBit, _ => ZMod 2 × ZMod 2
    | .mux, _ => ZMod (2 ^ n) × ZMod 2
    | .tr, _ => ZMod (2 ^ n)
  Answer
    | .crossTerm, _ => ZMod (2 ^ n)
    | .msb, _ => ZMod 2
    | .msbToWrap, _ => ZMod 2
    | .andBit, _ => ZMod 2
    | .mux, _ => ZMod (2 ^ n)
    | .tr, _ => ZMod (2 ^ (n - (2 * s' - s)))

/-- Ideal memoryless world realizing all 6 functionalities of `expSpec` via fresh uniform
2-out-of-2 additive/Boolean sharing (`main.tex:334-350`). -/
noncomputable def expWorld (l n s s' : ℕ) : MultiOracleWorld (expSpec l n s s')
  | .crossTerm, q => ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ n)) (q 0 * q 1)
  | .msb, q => ProbComp.sampleAdditiveShares 2 (G := ZMod 2) (msb (reconstAdd (q 0) (q 1)))
  | .msbToWrap, q => ProbComp.sampleAdditiveShares 2 (G := ZMod 2) (wrap (q 0).1 (q 1).1)
  | .andBit, q =>
      ProbComp.sampleAdditiveShares 2 (G := ZMod 2)
        (reconstBool (q 0).1 (q 1).1 * reconstBool (q 0).2 (q 1).2)
  | .mux, q =>
      ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ n))
        (if reconstBool (q 0).2 (q 1).2 = 1 then reconstAdd (q 0).1 (q 1).1 else (0 : ZMod (2 ^ n)))
  | .tr, q =>
      ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ (n - (2 * s' - s))))
        ((((reconstAdd (q 0) (q 1)).val / 2 ^ (2 * s' - s) : ℕ) :
          ZMod (2 ^ (n - (2 * s' - s)))))

/-- Exact 9-call synchronous schedule of Algorithm 1 (`main.tex:468-479`):
3 `F_CrossTerm`, 1 `F_msb`, 1 `F_msbTOwrap`, 1 `F_AND`, 2 `F_Mux`, 1 `F_TR`. -/
@[expose, reducible] def expSchedule (l n s s' : ℕ) : Schedule 2 (expSpec l n s s') :=
  [ .oracle ExpOp.crossTerm twoPartyEmb,
    .oracle ExpOp.crossTerm twoPartyEmb,
    .oracle ExpOp.crossTerm twoPartyEmb,
    .oracle ExpOp.msb twoPartyEmb,
    .oracle ExpOp.msbToWrap twoPartyEmb,
    .oracle ExpOp.andBit twoPartyEmb,
    .oracle ExpOp.mux twoPartyEmb,
    .oracle ExpOp.mux twoPartyEmb,
    .oracle ExpOp.tr twoPartyEmb ]

/-- Deterministic intermediate ring value `rst ∈ ZMod (2 ^ n)` reconstructed at Step 9 of
Algorithm 1 (`main.tex:464-478`). -/
noncomputable def expRstTarget (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l)) : ZMod (2 ^ n) :=
  let a' := expLocalA l n (s : ℤ) (s' : ℤ) (x 0) * expLocalA l n (s : ℤ) (s' : ℤ) (x 1)
  let b' := expLocalB l n (s : ℤ) (s' : ℤ) (x 0) * expLocalB l n (s : ℤ) (s' : ℤ) (x 1)
  let c' := expLocalC l n (s : ℤ) (s' : ℤ) (x 0) * expLocalC l n (s : ℤ) (s' : ℤ) (x 1)
  let w := wrap (x 0) (x 1)
  let m := msb (reconstAdd (x 0) (x 1))
  if w * m = 1 then c' else if w + m = 1 then b' else a'

/-- Deterministic truncated output target of Algorithm 1 at Step 10 (`main.tex:479`). -/
noncomputable def expProtocolTarget (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l)) :
    ZMod (2 ^ (n - (2 * s' - s))) :=
  (((expRstTarget l n s s' x).val / 2 ^ (2 * s' - s) : ℕ) : ZMod (2 ^ (n - (2 * s' - s))))

/-- Ideal 2PC functionality realized by Algorithm 1: returns fresh uniform additive shares of
`expProtocolTarget l n s s' x` (`main.tex:455-484`). -/
noncomputable def expFunctionality (l n s s' : ℕ) :
    Functionality 2 (fun _ => ZMod (2 ^ l)) (fun _ => ZMod (2 ^ (n - (2 * s' - s)))) :=
  fun x => ProbComp.sampleAdditiveShares 2 (expProtocolTarget l n s s' x)

/-- Formal 2-party protocol for Algorithm 1 (`F_exp`, `main.tex:455-482`) in `expSpec`. -/
noncomputable def expProtocol (l n s s' : ℕ) :
    Protocol 2 (expSpec l n s s') (expSchedule l n s s')
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ (n - (2 * s' - s)))) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (spec := expSpec l n s s') (op := ExpOp.crossTerm) (parties := twoPartyEmb)
      (fun _ st => expLocalA l n (s : ℤ) (s' : ℤ) st.1) <|
    Steps.oracle (spec := expSpec l n s s') (op := ExpOp.crossTerm) (parties := twoPartyEmb)
      (fun _ st => expLocalB l n (s : ℤ) (s' : ℤ) st.1.1) <|
    Steps.oracle (spec := expSpec l n s s') (op := ExpOp.crossTerm) (parties := twoPartyEmb)
      (fun _ st => expLocalC l n (s : ℤ) (s' : ℤ) st.1.1.1) <|
    Steps.oracle (spec := expSpec l n s s') (op := ExpOp.msb) (parties := twoPartyEmb)
      (fun _ st => st.1.1.1.1) <|
    Steps.oracle (spec := expSpec l n s s') (op := ExpOp.msbToWrap) (parties := twoPartyEmb)
      (fun p st => (st.1.1.1.1.1, st.2 p rfl)) <|
    Steps.oracle (spec := expSpec l n s s') (op := ExpOp.andBit) (parties := twoPartyEmb)
      (fun p st => (st.2 p rfl, st.1.2 p rfl)) <|
    Steps.oracle (spec := expSpec l n s s') (op := ExpOp.mux) (parties := twoPartyEmb)
      (fun p st =>
        (st.1.1.1.1.2 p rfl - st.1.1.1.1.1.2 p rfl,
          st.1.1.2 p rfl + st.1.2 p rfl)) <|
    Steps.oracle (spec := expSpec l n s s') (op := ExpOp.mux) (parties := twoPartyEmb)
      (fun p st =>
        (st.1.1.1.1.2 p rfl - st.1.1.1.1.1.1.2 p rfl,
          st.1.2 p rfl)) <|
    Steps.oracle (spec := expSpec l n s s') (op := ExpOp.tr) (parties := twoPartyEmb)
      (fun p st =>
        st.1.2 p rfl + st.2 p rfl + st.1.1.1.1.1.1.1.2 p rfl) <|
    Steps.done (fun p st => st.2 p rfl)

private def expViewOf {l n s s' : ℕ} (i : Fin 2) (xi : ZMod (2 ^ l))
    (a' b' c' : ZMod (2 ^ n)) (m w wm : ZMod 2) (t1 t2 : ZMod (2 ^ n))
    (y : ZMod (2 ^ (n - (2 * s' - s)))) :
    PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (expSchedule l n s s') i where
  input := xi
  coins := ()
  received :=
    (fun _ _ => a', fun _ _ => b', fun _ _ => c', fun _ _ => m, fun _ _ => w,
      fun _ _ => wm, fun _ _ => t1, fun _ _ => t2, fun _ _ => y, ())

private theorem evalWith_expProtocol (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l)) :
    (expProtocol l n s s').evalWith (expWorld l n s s') x =
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (expLocalA l n (s : ℤ) (s' : ℤ) (x 0) * expLocalA l n (s : ℤ) (s' : ℤ) (x 1)))).bind
        fun a' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (expLocalB l n (s : ℤ) (s' : ℤ) (x 0) * expLocalB l n (s : ℤ) (s' : ℤ) (x 1)))).bind
        fun b' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (expLocalC l n (s : ℤ) (s' : ℤ) (x 0) * expLocalC l n (s : ℤ) (s' : ℤ) (x 1)))).bind
        fun c' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (msb (reconstAdd (x 0) (x 1))))).bind
        fun m =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (wrap (x 0) (x 1)))).bind
        fun w =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (reconstBool (w 0) (w 1) * reconstBool (m 0) (m 1)))).bind
        fun wm =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (if reconstBool (m 0 + w 0) (m 1 + w 1) = 1 then
            reconstAdd (b' 0 - a' 0) (b' 1 - a' 1)
          else 0))).bind
        fun t1 =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (if reconstBool (wm 0) (wm 1) = 1 then
            reconstAdd (c' 0 - a' 0) (c' 1 - a' 1)
          else 0))).bind
        fun t2 =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          ((((reconstAdd (t1 0 + t2 0 + a' 0) (t1 1 + t2 1 + a' 1)).val /
            2 ^ (2 * s' - s) : ℕ) : ZMod (2 ^ (n - (2 * s' - s))))))).map
        fun y =>
          (fun i => expViewOf i (x i) (a' i) (b' i) (c' i) (m i) (w i) (wm i)
            (t1 i) (t2 i) (y i), y) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin 2 => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [expProtocol, expWorld, Steps.evalWith_oracle, Steps.evalWith_done,
    Protocol.outputOfView, Steps.outputAt, Round.deliverOracle_apply,
    PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun a' => congrArg _ (funext fun b' =>
    congrArg _ (funext fun c' => congrArg _ (funext fun m =>
    congrArg _ (funext fun w => congrArg _ (funext fun wm =>
    congrArg _ (funext fun t1 => congrArg _ (funext fun t2 =>
    congrArg _ (funext fun y => congrArg PMF.pure ?_)))))))))
  refine Prod.ext (funext fun i => ?_) rfl
  refine PartyView.ext rfl rfl ?_
  refine Prod.ext (Round.received_oracle_ext fun _ hs => congrArg a' hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg b' hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg c' hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg m hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg w hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg wm hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg t1 hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg t2 hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg y hs) rfl))))))))

/-- Exact output correctness of Algorithm 1 (`main.tex:455-482`): on every execution in the
support of `expWorld`, the parties' output shares sum to `expProtocolTarget l n s s' x`. -/
theorem expProtocol_correct (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l))
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (expSchedule l n s s') i) × (Fin 2 → ZMod (2 ^ (n - (2 * s' - s))))}
    (hres : res ∈ ((expProtocol l n s s').evalWith (expWorld l n s s') x).support) :
    reconstAdd (res.2 0) (res.2 1) = expProtocolTarget l n s s' x := by
  rw [evalWith_expProtocol] at hres
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨a', ha', b', hb', c', hc', m, hm, w, hw, wm, hwm, t1, ht1, t2, ht2, y, hy, rfl⟩
  have ha's : a' 0 + a' 1 = expLocalA l n (s : ℤ) (s' : ℤ) (x 0) *
      expLocalA l n (s : ℤ) (s' : ℤ) (x 1) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ ha'
  have hb's : b' 0 + b' 1 = expLocalB l n (s : ℤ) (s' : ℤ) (x 0) *
      expLocalB l n (s : ℤ) (s' : ℤ) (x 1) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hb'
  have hc's : c' 0 + c' 1 = expLocalC l n (s : ℤ) (s' : ℤ) (x 0) *
      expLocalC l n (s : ℤ) (s' : ℤ) (x 1) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hc'
  have hms : m 0 + m 1 = msb (reconstAdd (x 0) (x 1)) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hm
  have hws : w 0 + w 1 = wrap (x 0) (x 1) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hw
  have hwms : wm 0 + wm 1 = wrap (x 0) (x 1) * msb (reconstAdd (x 0) (x 1)) := by
    have h := ProbComp.sum_sampleAdditiveShares _ hwm
    simpa [Fin.sum_univ_two, reconstBool_eq_add, hws, hms] using h
  have ht1s : t1 0 + t1 1 =
      if wrap (x 0) (x 1) + msb (reconstAdd (x 0) (x 1)) = 1 then
        (b' 0 + b' 1) - (a' 0 + a' 1)
      else 0 := by
    have h := ProbComp.sum_sampleAdditiveShares _ ht1
    have hmw : reconstBool (m 0 + w 0) (m 1 + w 1) =
        wrap (x 0) (x 1) + msb (reconstAdd (x 0) (x 1)) := by
      rw [reconstBool_eq_add, ← hws, ← hms]
      ring
    have hba : reconstAdd (b' 0 - a' 0) (b' 1 - a' 1) = (b' 0 + b' 1) - (a' 0 + a' 1) := by
      rw [reconstAdd_eq_add]; ring
    simpa [Fin.sum_univ_two, hmw, hba] using h
  have ht2s : t2 0 + t2 1 =
      if wrap (x 0) (x 1) * msb (reconstAdd (x 0) (x 1)) = 1 then
        (c' 0 + c' 1) - (a' 0 + a' 1)
      else 0 := by
    have h := ProbComp.sum_sampleAdditiveShares _ ht2
    have hca : reconstAdd (c' 0 - a' 0) (c' 1 - a' 1) = (c' 0 + c' 1) - (a' 0 + a' 1) := by
      rw [reconstAdd_eq_add]; ring
    have hwm' : reconstBool (wm 0) (wm 1) = wrap (x 0) (x 1) * msb (reconstAdd (x 0) (x 1)) := by
      rw [reconstBool_eq_add]; exact hwms
    simpa [Fin.sum_univ_two, hwm', hca] using h
  have hrst : reconstAdd (t1 0 + t2 0 + a' 0) (t1 1 + t2 1 + a' 1) = expRstTarget l n s s' x := by
    have hsum : reconstAdd (t1 0 + t2 0 + a' 0) (t1 1 + t2 1 + a' 1) =
        (t1 0 + t1 1) + (t2 0 + t2 1) + (a' 0 + a' 1) := by
      rw [reconstAdd_eq_add]; ring
    rw [hsum, ht1s, ht2s, expRstRing_eq_selected, ha's, hb's, hc's]
    rfl
  have hys := reconstAdd_of_mem_support_sampleAdditiveShares _ hy
  simpa [hrst, expProtocolTarget] using hys

/-- Proper-coalition simulator for Algorithm 1 (`main.tex:484`): samples independent uniform
intermediate shares for rounds 1–8 and embeds the coalition's ideal output `yI` into round 9. -/
noncomputable def expSim (l n s s' : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (expSchedule l n s s')
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ (n - (2 * s' - s)))) I :=
  fun xI yI => do
    let a'I ← ProbComp.uniform ((i : I) → ZMod (2 ^ n))
    let b'I ← ProbComp.uniform ((i : I) → ZMod (2 ^ n))
    let c'I ← ProbComp.uniform ((i : I) → ZMod (2 ^ n))
    let mI ← ProbComp.uniform ((i : I) → ZMod 2)
    let wI ← ProbComp.uniform ((i : I) → ZMod 2)
    let wmI ← ProbComp.uniform ((i : I) → ZMod 2)
    let t1I ← ProbComp.uniform ((i : I) → ZMod (2 ^ n))
    let t2I ← ProbComp.uniform ((i : I) → ZMod (2 ^ n))
    return fun i =>
      expViewOf i.1 (xI i) (a'I i) (b'I i) (c'I i) (mI i) (wI i) (wmI i) (t1I i) (t2I i) (yI i)

/-- **Security of Algorithm 1 (`main.tex:484`)**: `expProtocol` satisfies exact
`PerfectSemiHonestPrivateProper` in the `(F_CrossTerm, F_msb, F_msbTOwrap, F_AND, F_Mux,
F_TR)`-hybrid model realizing `expFunctionality`. -/
theorem perfectSemiHonestPrivateProper_expProtocol (l n s s' : ℕ) :
    PerfectSemiHonestPrivateProper (expProtocol l n s s') (expWorld l n s s')
      (expFunctionality l n s s') (expSim l n s s') := by
  intro I hI x
  symm
  rw [Protocol.realJoint, evalWith_expProtocol]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
  set aVal : ZMod (2 ^ n) :=
    expLocalA l n (s : ℤ) (s' : ℤ) (x 0) * expLocalA l n (s : ℤ) (s' : ℤ) (x 1)
  set bVal : ZMod (2 ^ n) :=
    expLocalB l n (s : ℤ) (s' : ℤ) (x 0) * expLocalB l n (s : ℤ) (s' : ℤ) (x 1)
  set cVal : ZMod (2 ^ n) :=
    expLocalC l n (s : ℤ) (s' : ℤ) (x 0) * expLocalC l n (s : ℤ) (s' : ℤ) (x 1)
  set mVal : ZMod 2 := msb (reconstAdd (x 0) (x 1))
  set wVal : ZMod 2 := wrap (x 0) (x 1)
  let tail : ((i : I) → ZMod (2 ^ n)) → ((i : I) → ZMod (2 ^ n)) → ((i : I) → ZMod (2 ^ n)) →
      ((i : I) → ZMod 2) → ((i : I) → ZMod 2) → ((i : I) → ZMod 2) →
      ((i : I) → ZMod (2 ^ n)) → ((i : I) → ZMod (2 ^ n)) →
      PMF (((i : I) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (expSchedule l n s s') i) × (Fin 2 → ZMod (2 ^ (n - (2 * s' - s))))) :=
    fun a'I b'I c'I mI wI wmI t1I t2I =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (expProtocolTarget l n s s' x))).map fun y =>
        (fun i : I => expViewOf i.1 (x i.1) (a'I i) (b'I i) (c'I i) (mI i) (wI i) (wmI i)
          (t1I i) (t2I i) (y i.1), y)
  have hred :
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 aVal)).bind (fun a' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 bVal)).bind (fun b' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 cVal)).bind (fun c' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 mVal)).bind (fun m =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 wVal)).bind (fun w =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (reconstBool (w 0) (w 1) * reconstBool (m 0) (m 1)))).bind (fun wm =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (if reconstBool (m 0 + w 0) (m 1 + w 1) = 1 then
          reconstAdd (b' 0 - a' 0) (b' 1 - a' 1)
        else 0))).bind (fun t1 =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (if reconstBool (wm 0) (wm 1) = 1 then
          reconstAdd (c' 0 - a' 0) (c' 1 - a' 1)
        else 0))).bind (fun t2 =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        ((((reconstAdd (t1 0 + t2 0 + a' 0) (t1 1 + t2 1 + a' 1)).val /
          2 ^ (2 * s' - s) : ℕ) : ZMod (2 ^ (n - (2 * s' - s))))))).map fun y =>
        (I.restrict fun i => expViewOf i (x i) (a' i) (b' i) (c' i) (m i) (w i) (wm i)
          (t1 i) (t2 i) (y i), y))))))))) =
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ n))).bind (fun a'I =>
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ n))).bind (fun b'I =>
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ n))).bind (fun c'I =>
      (PMF.uniformOfFintype ((i : I) → ZMod 2)).bind (fun mI =>
      (PMF.uniformOfFintype ((i : I) → ZMod 2)).bind (fun wI =>
      (PMF.uniformOfFintype ((i : I) → ZMod 2)).bind (fun wmI =>
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ n))).bind (fun t1I =>
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ n))).bind (fun t2I =>
        tail a'I b'I c'I mI wI wmI t1I t2I)))))))) := by
    refine bind_sampleAdditiveShares_of_restrict hI aVal _ _ fun a' ha' => ?_
    refine bind_sampleAdditiveShares_of_restrict hI bVal _ _ fun b' hb' => ?_
    refine bind_sampleAdditiveShares_of_restrict hI cVal _ _ fun c' hc' => ?_
    refine bind_sampleAdditiveShares_of_restrict hI mVal _ _ fun m hm => ?_
    refine bind_sampleAdditiveShares_of_restrict hI wVal _ _ fun w hw => ?_
    have hwm_arg : reconstBool (w 0) (w 1) * reconstBool (m 0) (m 1) = wVal * mVal := by
      rw [reconstBool_eq_add, reconstBool_eq_add, hw, hm]
    rw [hwm_arg]
    refine bind_sampleAdditiveShares_of_restrict hI (wVal * mVal) _ _ fun wm hwm => ?_
    have hmw : reconstBool (m 0 + w 0) (m 1 + w 1) = wVal + mVal := by
      rw [reconstBool_eq_add, ← hw, ← hm]; ring
    have hba : reconstAdd (b' 0 - a' 0) (b' 1 - a' 1) = bVal - aVal := by
      rw [reconstAdd_eq_add, ← hb', ← ha']; ring
    have hca : reconstAdd (c' 0 - a' 0) (c' 1 - a' 1) = cVal - aVal := by
      rw [reconstAdd_eq_add, ← hc', ← ha']; ring
    have hwm' : reconstBool (wm 0) (wm 1) = wVal * mVal := by rw [reconstBool_eq_add]; exact hwm
    rw [hmw, hba, hwm', hca]
    refine bind_sampleAdditiveShares_of_restrict hI _ _ _ fun t1 ht1 => ?_
    refine bind_sampleAdditiveShares_of_restrict hI _ _ _ fun t2 ht2 => ?_
    have hrst : reconstAdd (t1 0 + t2 0 + a' 0) (t1 1 + t2 1 + a' 1) = expRstTarget l n s s' x := by
      have hsum : reconstAdd (t1 0 + t2 0 + a' 0) (t1 1 + t2 1 + a' 1) =
          (t1 0 + t1 1) + (t2 0 + t2 1) + (a' 0 + a' 1) := by rw [reconstAdd_eq_add]; ring
      rw [hsum, ht1, ht2, ha', expRstRing_eq_selected]
      rfl
    rw [hrst]
    rfl
  rw [hred, eval_idealJoint]
  simp only [expFunctionality, expSim, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform, Function.comp_def, Finset.restrict_def,
    tail, PMF.map, PMF.bind_bind, PMF.pure_bind]
  symm
  rw [PMF.bind_comm]; refine congrArg _ (funext fun a'I => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun b'I => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun c'I => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun mI => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun wI => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun wmI => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun t1I => ?_)
  rw [PMF.bind_comm]

/-- Zero distinguishing advantage against every distinguisher for Algorithm 1. -/
theorem expProtocol_semiHonestAdvantage_eq_zero (l n s s' : ℕ) {I : Finset (Fin 2)}
    (hI : I ≠ Finset.univ) (x : Fin 2 → ZMod (2 ^ l))
    (D : (((i : I) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (expSchedule l n s s') i) × (Fin 2 → ZMod (2 ^ (n - (2 * s' - s))))) → ProbComp Bool) :
    semiHonestAdvantage (expProtocol l n s s') (expWorld l n s s')
      (expFunctionality l n s s') I (expSim l n s s' I) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ _).mpr
    (perfectSemiHonestPrivateProper_expProtocol l n s s' I hI x) D

/-! ### Section 4.2: Negative-Input Exponential Protocol `F_expn` (Algorithm 2) -/

/-- The 4 ideal building-block functionalities invoked by Algorithm 2 (`main.tex:539-562`,
Table 6 `tab:BuildingBlocks`). -/
inductive ExpnOp : Type where
  | crossTerm
  | msbToWrap
  | mux
  | tr
  deriving DecidableEq, Repr

/-- Multi-oracle specification for the `(F_CrossTerm, F_msbTOwrap, F_Mux, F_TR)`-hybrid model of
Algorithm 2 (`main.tex:539-562`). -/
@[expose, reducible] def expnSpec (l n s s' : ℕ) : MultiOracleSpec where
  Op := ExpnOp
  arity _ := 2
  Query
    | .crossTerm, _ => ZMod (2 ^ n)
    | .msbToWrap, _ => ZMod (2 ^ l) × ZMod 2
    | .mux, _ => ZMod (2 ^ n) × ZMod 2
    | .tr, _ => ZMod (2 ^ n)
  Answer
    | .crossTerm, _ => ZMod (2 ^ n)
    | .msbToWrap, _ => ZMod 2
    | .mux, _ => ZMod (2 ^ n)
    | .tr, _ => ZMod (2 ^ (n - (2 * s' - s)))

/-- Ideal memoryless world realizing `expnSpec`. -/
noncomputable def expnWorld (l n s s' : ℕ) : MultiOracleWorld (expnSpec l n s s')
  | .crossTerm, q => ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ n)) (q 0 * q 1)
  | .msbToWrap, q => ProbComp.sampleAdditiveShares 2 (G := ZMod 2) (wrap (q 0).1 (q 1).1)
  | .mux, q =>
      ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ n))
        (if reconstBool (q 0).2 (q 1).2 = 1 then reconstAdd (q 0).1 (q 1).1 else (0 : ZMod (2 ^ n)))
  | .tr, q =>
      ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ (n - (2 * s' - s))))
        ((((reconstAdd (q 0) (q 1)).val / 2 ^ (2 * s' - s) : ℕ) :
          ZMod (2 ^ (n - (2 * s' - s)))))

/-- Exact 5-call synchronous schedule of Algorithm 2 (`main.tex:551-557`):
2 `F_CrossTerm`, 1 `F_msbTOwrap`, 1 `F_Mux`, 1 `F_TR`. -/
@[expose, reducible] def expnSchedule (l n s s' : ℕ) : Schedule 2 (expnSpec l n s s') :=
  [ .oracle ExpnOp.crossTerm twoPartyEmb,
    .oracle ExpnOp.crossTerm twoPartyEmb,
    .oracle ExpnOp.msbToWrap twoPartyEmb,
    .oracle ExpnOp.mux twoPartyEmb,
    .oracle ExpnOp.tr twoPartyEmb ]

/-- Deterministic intermediate ring value `rst ∈ ZMod (2 ^ n)` reconstructed at Step 7 of
Algorithm 2 (`main.tex:548-556`). -/
noncomputable def expnRstTarget (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l)) : ZMod (2 ^ n) :=
  let a' := expLocalB l n (s : ℤ) (s' : ℤ) (x 0) * expLocalB l n (s : ℤ) (s' : ℤ) (x 1)
  let b' := expLocalC l n (s : ℤ) (s' : ℤ) (x 0) * expLocalC l n (s : ℤ) (s' : ℤ) (x 1)
  if wrap (x 0) (x 1) = 1 then b' else a'

/-- Deterministic truncated output target of Algorithm 2 at Step 8 (`main.tex:557`). -/
noncomputable def expnProtocolTarget (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l)) :
    ZMod (2 ^ (n - (2 * s' - s))) :=
  (((expnRstTarget l n s s' x).val / 2 ^ (2 * s' - s) : ℕ) : ZMod (2 ^ (n - (2 * s' - s))))

/-- When `msb(x) = 1`, Algorithm 2's target coincides with Algorithm 1's target. -/
theorem expnProtocolTarget_eq_expProtocolTarget {l n s s' : ℕ} {x : Fin 2 → ZMod (2 ^ l)}
    (hmsb : msb (reconstAdd (x 0) (x 1)) = 1) :
    expnProtocolTarget l n s s' x = expProtocolTarget l n s s' x := by
  unfold expnProtocolTarget expProtocolTarget expnRstTarget expRstTarget
  rcases wrap_eq_zero_or_one (x 0) (x 1) with hw | hw <;> simp [hw, hmsb]

/-- Ideal 2PC functionality realized by Algorithm 2 (`main.tex:539-562`). -/
noncomputable def expnFunctionality (l n s s' : ℕ) :
    Functionality 2 (fun _ => ZMod (2 ^ l)) (fun _ => ZMod (2 ^ (n - (2 * s' - s)))) :=
  fun x => ProbComp.sampleAdditiveShares 2 (expnProtocolTarget l n s s' x)

/-- Formal 2-party protocol for Algorithm 2 (`F_expn`, `main.tex:539-559`) in `expnSpec`. -/
noncomputable def expnProtocol (l n s s' : ℕ) :
    Protocol 2 (expnSpec l n s s') (expnSchedule l n s s')
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ (n - (2 * s' - s)))) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (spec := expnSpec l n s s') (op := ExpnOp.crossTerm) (parties := twoPartyEmb)
      (fun _ st => expLocalB l n (s : ℤ) (s' : ℤ) st.1) <|
    Steps.oracle (spec := expnSpec l n s s') (op := ExpnOp.crossTerm) (parties := twoPartyEmb)
      (fun _ st => expLocalC l n (s : ℤ) (s' : ℤ) st.1.1) <|
    Steps.oracle (spec := expnSpec l n s s') (op := ExpnOp.msbToWrap) (parties := twoPartyEmb)
      (fun p st => (st.1.1.1, if p = 0 then (0 : ZMod 2) else 1)) <|
    Steps.oracle (spec := expnSpec l n s s') (op := ExpnOp.mux) (parties := twoPartyEmb)
      (fun p st => (st.1.2 p rfl - st.1.1.2 p rfl, st.2 p rfl)) <|
    Steps.oracle (spec := expnSpec l n s s') (op := ExpnOp.tr) (parties := twoPartyEmb)
      (fun p st => st.2 p rfl + st.1.1.1.2 p rfl) <|
    Steps.done (fun p st => st.2 p rfl)

private def expnViewOf {l n s s' : ℕ} (i : Fin 2) (xi : ZMod (2 ^ l))
    (a' b' : ZMod (2 ^ n)) (w : ZMod 2) (tmp2 : ZMod (2 ^ n))
    (y : ZMod (2 ^ (n - (2 * s' - s)))) :
    PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (expnSchedule l n s s') i where
  input := xi
  coins := ()
  received := (fun _ _ => a', fun _ _ => b', fun _ _ => w, fun _ _ => tmp2, fun _ _ => y, ())

private theorem evalWith_expnProtocol (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l)) :
    (expnProtocol l n s s').evalWith (expnWorld l n s s') x =
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (expLocalB l n (s : ℤ) (s' : ℤ) (x 0) * expLocalB l n (s : ℤ) (s' : ℤ) (x 1)))).bind
        fun a' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (expLocalC l n (s : ℤ) (s' : ℤ) (x 0) * expLocalC l n (s : ℤ) (s' : ℤ) (x 1)))).bind
        fun b' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (wrap (x 0) (x 1)))).bind
        fun w =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (if reconstBool (w 0) (w 1) = 1 then
            reconstAdd (b' 0 - a' 0) (b' 1 - a' 1)
          else 0))).bind
        fun tmp2 =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          ((((reconstAdd (tmp2 0 + a' 0) (tmp2 1 + a' 1)).val /
            2 ^ (2 * s' - s) : ℕ) : ZMod (2 ^ (n - (2 * s' - s))))))).map
        fun y =>
          (fun i => expnViewOf i (x i) (a' i) (b' i) (w i) (tmp2 i) (y i), y) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin 2 => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [expnProtocol, expnWorld, Steps.evalWith_oracle, Steps.evalWith_done,
    Protocol.outputOfView, Steps.outputAt, Round.deliverOracle_apply,
    PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun a' => congrArg _ (funext fun b' =>
    congrArg _ (funext fun w => congrArg _ (funext fun tmp2 =>
    congrArg _ (funext fun y => congrArg PMF.pure ?_)))))
  refine Prod.ext (funext fun i => ?_) rfl
  refine PartyView.ext rfl rfl ?_
  refine Prod.ext (Round.received_oracle_ext fun _ hs => congrArg a' hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg b' hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg w hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg tmp2 hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg y hs) rfl))))

/-- Exact output correctness of Algorithm 2 (`main.tex:539-559`). -/
theorem expnProtocol_correct (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l))
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (expnSchedule l n s s') i) × (Fin 2 → ZMod (2 ^ (n - (2 * s' - s))))}
    (hres : res ∈ ((expnProtocol l n s s').evalWith (expnWorld l n s s') x).support) :
    reconstAdd (res.2 0) (res.2 1) = expnProtocolTarget l n s s' x := by
  rw [evalWith_expnProtocol] at hres
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨a', ha', b', hb', w, hw, tmp2, htmp2, y, hy, rfl⟩
  have ha's : a' 0 + a' 1 = expLocalB l n (s : ℤ) (s' : ℤ) (x 0) *
      expLocalB l n (s : ℤ) (s' : ℤ) (x 1) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ ha'
  have hb's : b' 0 + b' 1 = expLocalC l n (s : ℤ) (s' : ℤ) (x 0) *
      expLocalC l n (s : ℤ) (s' : ℤ) (x 1) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hb'
  have hws : w 0 + w 1 = wrap (x 0) (x 1) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hw
  have htmp2s : tmp2 0 + tmp2 1 =
      if wrap (x 0) (x 1) = 1 then (b' 0 + b' 1) - (a' 0 + a' 1) else 0 := by
    have h := ProbComp.sum_sampleAdditiveShares _ htmp2
    have hba : reconstAdd (b' 0 - a' 0) (b' 1 - a' 1) = (b' 0 + b' 1) - (a' 0 + a' 1) := by
      rw [reconstAdd_eq_add]; ring
    simpa [Fin.sum_univ_two, reconstBool_eq_add, hws, hba] using h
  have hrst : reconstAdd (tmp2 0 + a' 0) (tmp2 1 + a' 1) = expnRstTarget l n s s' x := by
    have hsum : reconstAdd (tmp2 0 + a' 0) (tmp2 1 + a' 1) =
        (tmp2 0 + tmp2 1) + (a' 0 + a' 1) := by rw [reconstAdd_eq_add]; ring
    rw [hsum, htmp2s, expnRstRing_eq_selected, ha's, hb's]
    rfl
  have hys := reconstAdd_of_mem_support_sampleAdditiveShares _ hy
  simpa [hrst, expnProtocolTarget] using hys

/-- Proper-coalition simulator for Algorithm 2 (`main.tex:562`). -/
noncomputable def expnSim (l n s s' : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (expnSchedule l n s s')
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ (n - (2 * s' - s)))) I :=
  fun xI yI => do
    let a'I ← ProbComp.uniform ((i : I) → ZMod (2 ^ n))
    let b'I ← ProbComp.uniform ((i : I) → ZMod (2 ^ n))
    let wI ← ProbComp.uniform ((i : I) → ZMod 2)
    let tmp2I ← ProbComp.uniform ((i : I) → ZMod (2 ^ n))
    return fun i => expnViewOf i.1 (xI i) (a'I i) (b'I i) (wI i) (tmp2I i) (yI i)

/-- **Security of Algorithm 2 (`main.tex:562`)**: `expnProtocol` satisfies exact
`PerfectSemiHonestPrivateProper` in the `(F_CrossTerm, F_msbTOwrap, F_Mux, F_TR)`-hybrid model. -/
theorem perfectSemiHonestPrivateProper_expnProtocol (l n s s' : ℕ) :
    PerfectSemiHonestPrivateProper (expnProtocol l n s s') (expnWorld l n s s')
      (expnFunctionality l n s s') (expnSim l n s s') := by
  intro I hI x
  symm
  rw [Protocol.realJoint, evalWith_expnProtocol]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
  set aVal : ZMod (2 ^ n) :=
    expLocalB l n (s : ℤ) (s' : ℤ) (x 0) * expLocalB l n (s : ℤ) (s' : ℤ) (x 1)
  set bVal : ZMod (2 ^ n) :=
    expLocalC l n (s : ℤ) (s' : ℤ) (x 0) * expLocalC l n (s : ℤ) (s' : ℤ) (x 1)
  set wVal : ZMod 2 := wrap (x 0) (x 1)
  let tail : ((i : I) → ZMod (2 ^ n)) → ((i : I) → ZMod (2 ^ n)) → ((i : I) → ZMod 2) →
      ((i : I) → ZMod (2 ^ n)) →
      PMF (((i : I) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (expnSchedule l n s s') i) × (Fin 2 → ZMod (2 ^ (n - (2 * s' - s))))) :=
    fun a'I b'I wI tmp2I =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (expnProtocolTarget l n s s' x))).map fun y =>
        (fun i : I => expnViewOf i.1 (x i.1) (a'I i) (b'I i) (wI i) (tmp2I i) (y i.1), y)
  have hred :
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 aVal)).bind (fun a' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 bVal)).bind (fun b' =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 wVal)).bind (fun w =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (if reconstBool (w 0) (w 1) = 1 then
          reconstAdd (b' 0 - a' 0) (b' 1 - a' 1)
        else 0))).bind (fun tmp2 =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        ((((reconstAdd (tmp2 0 + a' 0) (tmp2 1 + a' 1)).val /
          2 ^ (2 * s' - s) : ℕ) : ZMod (2 ^ (n - (2 * s' - s))))))).map fun y =>
        (I.restrict fun i => expnViewOf i (x i) (a' i) (b' i) (w i) (tmp2 i) (y i), y))))) =
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ n))).bind (fun a'I =>
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ n))).bind (fun b'I =>
      (PMF.uniformOfFintype ((i : I) → ZMod 2)).bind (fun wI =>
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ n))).bind (fun tmp2I =>
        tail a'I b'I wI tmp2I)))) := by
    refine bind_sampleAdditiveShares_of_restrict hI aVal _ _ fun a' ha' => ?_
    refine bind_sampleAdditiveShares_of_restrict hI bVal _ _ fun b' hb' => ?_
    refine bind_sampleAdditiveShares_of_restrict hI wVal _ _ fun w hw => ?_
    have hba : reconstAdd (b' 0 - a' 0) (b' 1 - a' 1) = bVal - aVal := by
      rw [reconstAdd_eq_add, ← hb', ← ha']; ring
    have hw' : reconstBool (w 0) (w 1) = wVal := by rw [reconstBool_eq_add]; exact hw
    rw [hw', hba]
    refine bind_sampleAdditiveShares_of_restrict hI _ _ _ fun tmp2 htmp2 => ?_
    have hrst : reconstAdd (tmp2 0 + a' 0) (tmp2 1 + a' 1) = expnRstTarget l n s s' x := by
      have hsum : reconstAdd (tmp2 0 + a' 0) (tmp2 1 + a' 1) =
          (tmp2 0 + tmp2 1) + (a' 0 + a' 1) := by rw [reconstAdd_eq_add]; ring
      rw [hsum, htmp2, ha', expnRstRing_eq_selected]
      rfl
    rw [hrst]
    rfl
  rw [hred, eval_idealJoint]
  simp only [expnFunctionality, expnSim, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform, Function.comp_def, Finset.restrict_def,
    tail, PMF.map, PMF.bind_bind, PMF.pure_bind]
  symm
  rw [PMF.bind_comm]; refine congrArg _ (funext fun a'I => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun b'I => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun wI => ?_)
  rw [PMF.bind_comm]

/-- Zero distinguishing advantage against every distinguisher for Algorithm 2. -/
theorem expnProtocol_semiHonestAdvantage_eq_zero (l n s s' : ℕ) {I : Finset (Fin 2)}
    (hI : I ≠ Finset.univ) (x : Fin 2 → ZMod (2 ^ l))
    (D : (((i : I) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (expnSchedule l n s s') i) × (Fin 2 → ZMod (2 ^ (n - (2 * s' - s))))) → ProbComp Bool) :
    semiHonestAdvantage (expnProtocol l n s s') (expnWorld l n s s')
      (expnFunctionality l n s s') I (expnSim l n s s' I) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ _).mpr
    (perfectSemiHonestPrivateProper_expnProtocol l n s s' I hI x) D

/-! ### No-Overflow Bridge Between Ring Protocol Targets and Fixed-Point ULP Bounds -/

private theorem fix_exp_mul_fix_exp (n s' : ℕ) (u₁ u₂ : ℝ) :
    fix n (Real.exp u₁) (s' : ℤ) * fix n (Real.exp u₂) (s' : ℤ) =
      ((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat * ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℕ) :
        ZMod (2 ^ n)) := by
  have h1 : 0 ≤ ⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋ := Int.floor_nonneg.mpr (by positivity)
  have h2 : 0 ≤ ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [fix_eq_intCast, fix_eq_intCast, zpow_natCast,
    ← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2]
  push_cast
  rfl

private theorem expRstTarget_eq_natCast (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l)) :
    let u := expSelectedExponents (x 0) (x 1) (s : ℤ)
    let k₁ := ⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat
    let k₂ := ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat
    expRstTarget l n s s' x = ((k₁ * k₂ : ℕ) : ZMod (2 ^ n)) := by
  dsimp only
  unfold expRstTarget
  rw [expSelectedExponents_eq]
  dsimp only
  split_ifs with h1 h2
  · rw [expLocalC_eq, expLocalC_eq]
    exact fix_exp_mul_fix_exp n s' _ _
  · rw [expLocalB_eq, expLocalB_eq]
    exact fix_exp_mul_fix_exp n s' _ _
  · rw [expLocalA_eq, expLocalA_eq]
    exact fix_exp_mul_fix_exp n s' _ _

private theorem expnRstTarget_eq_natCast (l n s s' : ℕ) (x : Fin 2 → ZMod (2 ^ l)) :
    let u := expnSelectedExponents (x 0) (x 1) (s : ℤ)
    let k₁ := ⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat
    let k₂ := ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat
    expnRstTarget l n s s' x = ((k₁ * k₂ : ℕ) : ZMod (2 ^ n)) := by
  dsimp only
  unfold expnRstTarget
  rw [expnSelectedExponents_eq]
  dsimp only
  split_ifs with h
  · rw [expLocalC_eq, expLocalC_eq]
    exact fix_exp_mul_fix_exp n s' _ _
  · rw [expLocalB_eq, expLocalB_eq]
    exact fix_exp_mul_fix_exp n s' _ _

private theorem prod_floor_exp_le (s' : ℕ) (u₁ u₂ : ℝ) :
    ((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat * ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℕ) : ℝ) ≤
      Real.exp (u₁ + u₂) * (2 : ℝ) ^ (2 * s') := by
  have h1nn : 0 ≤ ⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋ := Int.floor_nonneg.mpr (by positivity)
  have h2nn : 0 ≤ ⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋ := Int.floor_nonneg.mpr (by positivity)
  have hk1 : ((⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat : ℕ) : ℝ) ≤ Real.exp u₁ * (2 : ℝ) ^ s' := by
    have h := Int.floor_le (Real.exp u₁ * (2 : ℝ) ^ s')
    rwa [← Int.toNat_of_nonneg h1nn, Int.cast_natCast] at h
  have hk2 : ((⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℕ) : ℝ) ≤ Real.exp u₂ * (2 : ℝ) ^ s' := by
    have h := Int.floor_le (Real.exp u₂ * (2 : ℝ) ^ s')
    rwa [← Int.toNat_of_nonneg h2nn, Int.cast_natCast] at h
  push_cast
  calc (⌊Real.exp u₁ * (2 : ℝ) ^ s'⌋.toNat : ℝ) * (⌊Real.exp u₂ * (2 : ℝ) ^ s'⌋.toNat : ℝ)
      ≤ (Real.exp u₁ * (2 : ℝ) ^ s') * (Real.exp u₂ * (2 : ℝ) ^ s') :=
        mul_le_mul hk1 hk2 (by positivity) (by positivity)
    _ = (Real.exp u₁ * Real.exp u₂) * ((2 : ℝ) ^ s' * (2 : ℝ) ^ s') := by ring
    _ = Real.exp (u₁ + u₂) * (2 : ℝ) ^ (2 * s') := by
        rw [← Real.exp_add, ← pow_add, ← two_mul]

private theorem exp_eight_lt_4096 : Real.exp 8 < 4096 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h8]
  calc (Real.exp 1) ^ 8 < (2.7182818286 : ℝ) ^ 8 := by gcongr
    _ < 4096 := by norm_num

/-- No-overflow value bridge for Algorithm 1 (`F_exp`): for 4-bit integer width `l = s + 4`,
`s ≤ s'`, and intermediate ring bitwidth `n ≥ 2 * s' + 12`, `expProtocolTarget` equals
`expTruncApprox` as a natural number without modular wraparound. -/
theorem expProtocolTarget_val_eq_expTruncApprox {s s' n : ℕ} (hs : s ≤ s')
    (hn : 2 * s' + 12 ≤ n) (x : Fin 2 → ZMod (2 ^ (s + 4))) :
    (expProtocolTarget (s + 4) n s s' x).val = expTruncApprox s s' (x 0) (x 1) := by
  let u := expSelectedExponents (x 0) (x 1) (s : ℤ)
  let k₁ := ⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat
  let k₂ := ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat
  have hrev_lt : rev (reconstAdd (x 0) (x 1)) (s : ℤ) < 8 := by
    have hb := (sfp_bounds (l := s + 4) (by omega) (reconstAdd (x 0) (x 1))).2
    have hpow : (2 : ℝ) ^ (s : ℤ) = (2 : ℝ) ^ s := zpow_natCast 2 s
    have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have h2 : ((2 ^ (s + 4 - 1) : ℤ) : ℝ) = 8 * (2 : ℝ) ^ s := by
      have hsub : s + 4 - 1 = s + 3 := by omega
      rw [hsub]
      push_cast
      rw [pow_add]
      norm_num
      ring
    rw [rev_eq_sfp_div, hpow, div_lt_iff₀ h2s]
    have hb' : (sfp (reconstAdd (x 0) (x 1)) : ℝ) < ((2 ^ (s + 4 - 1) : ℤ) : ℝ) := by
      exact_mod_cast hb
    linarith
  have hsum : u.1 + u.2 = rev (reconstAdd (x 0) (x 1)) (s : ℤ) :=
    expSelectedExponents_sum (x 0) (x 1) (s : ℤ)
  have hexp_lt : Real.exp (u.1 + u.2) < 4096 := by
    calc Real.exp (u.1 + u.2) < Real.exp 8 := Real.exp_lt_exp.mpr (by linarith)
      _ < 4096 := exp_eight_lt_4096
  have hprod_real : ((k₁ * k₂ : ℕ) : ℝ) < (2 ^ (2 * s' + 12) : ℝ) := by
    have hle := prod_floor_exp_le s' u.1 u.2
    have hpow : (2 : ℝ) ^ (2 * s' + 12) = 4096 * (2 : ℝ) ^ (2 * s') := by
      rw [pow_add]
      norm_num
      ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * s') := by positivity
    have hmul : Real.exp (u.1 + u.2) * (2 : ℝ) ^ (2 * s') < 4096 * (2 : ℝ) ^ (2 * s') :=
      mul_lt_mul_of_pos_right hexp_lt h2pos
    linarith
  have hprod_lt_pow : k₁ * k₂ < 2 ^ (2 * s' + 12) := by exact_mod_cast hprod_real
  have hprod_lt_n : k₁ * k₂ < 2 ^ n :=
    lt_of_lt_of_le hprod_lt_pow (Nat.pow_le_pow_right (by norm_num) hn)
  have hrst_val : (expRstTarget (s + 4) n s s' x).val = k₁ * k₂ := by
    rw [expRstTarget_eq_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hprod_lt_n]
  have htrunc_eq : expTruncApprox s s' (x 0) (x 1) = (k₁ * k₂) / 2 ^ (2 * s' - s) := by
    rw [expTruncApprox_eq]
  have htrunc_lt : expTruncApprox s s' (x 0) (x 1) < 2 ^ (s + 12) := by
    rw [htrunc_eq, Nat.div_lt_iff_lt_mul (by positivity)]
    have hpow_eq : 2 ^ (2 * s' + 12) = 2 ^ (s + 12) * 2 ^ (2 * s' - s) := by
      rw [← pow_add]
      congr 1
      omega
    omega
  have htrunc_lt_out : expTruncApprox s s' (x 0) (x 1) < 2 ^ (n - (2 * s' - s)) :=
    lt_of_lt_of_le htrunc_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold expProtocolTarget
  rw [hrst_val, ← htrunc_eq, ZMod.val_natCast, Nat.mod_eq_of_lt htrunc_lt_out]

/-- Signed fixed-point bridge for Algorithm 1 (`F_exp`): when `s ≤ s'` and `2 * s' + 13 ≤ n`
(equivalently output bitwidth `bw_o = n - (2 * s' - s) ≥ s + 13`, `main.tex:854`),
`sfp (expProtocolTarget (s + 4) n s s' x) = expTruncApprox s s' (x 0) (x 1)`. -/
theorem sfp_expProtocolTarget_eq_expTruncApprox {s s' n : ℕ} (hs : s ≤ s')
    (hn : 2 * s' + 13 ≤ n) (x : Fin 2 → ZMod (2 ^ (s + 4))) :
    sfp (expProtocolTarget (s + 4) n s s' x) = (expTruncApprox s s' (x 0) (x 1) : ℤ) := by
  have hval := expProtocolTarget_val_eq_expTruncApprox hs (by omega : 2 * s' + 12 ≤ n) x
  have hlt : (expProtocolTarget (s + 4) n s s' x).val < 2 ^ (n - (2 * s' - s) - 1) := by
    rw [hval]
    have hbound : expTruncApprox s s' (x 0) (x 1) < 2 ^ (s + 12) := by
      let u := expSelectedExponents (x 0) (x 1) (s : ℤ)
      let k₁ := ⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat
      let k₂ := ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat
      have hrev_lt : rev (reconstAdd (x 0) (x 1)) (s : ℤ) < 8 := by
        have hb := (sfp_bounds (l := s + 4) (by omega) (reconstAdd (x 0) (x 1))).2
        have hpow : (2 : ℝ) ^ (s : ℤ) = (2 : ℝ) ^ s := zpow_natCast 2 s
        have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
        have h2 : ((2 ^ (s + 4 - 1) : ℤ) : ℝ) = 8 * (2 : ℝ) ^ s := by
          have hsub : s + 4 - 1 = s + 3 := by omega
          rw [hsub]
          push_cast
          rw [pow_add]
          norm_num
          ring
        rw [rev_eq_sfp_div, hpow, div_lt_iff₀ h2s]
        have hb' : (sfp (reconstAdd (x 0) (x 1)) : ℝ) < ((2 ^ (s + 4 - 1) : ℤ) : ℝ) := by
          exact_mod_cast hb
        linarith
      have hexp_lt : Real.exp (u.1 + u.2) < 4096 := by
        have hsum : u.1 + u.2 = rev (reconstAdd (x 0) (x 1)) (s : ℤ) :=
          expSelectedExponents_sum (x 0) (x 1) (s : ℤ)
        calc Real.exp (u.1 + u.2) < Real.exp 8 := Real.exp_lt_exp.mpr (by linarith)
          _ < 4096 := exp_eight_lt_4096
      have hprod_real : ((k₁ * k₂ : ℕ) : ℝ) < (2 ^ (2 * s' + 12) : ℝ) := by
        have hle := prod_floor_exp_le s' u.1 u.2
        have hpow : (2 : ℝ) ^ (2 * s' + 12) = 4096 * (2 : ℝ) ^ (2 * s') := by
          rw [pow_add]; norm_num; ring
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * s') := by positivity
        linarith [mul_lt_mul_of_pos_right hexp_lt h2pos]
      have hprod_lt : k₁ * k₂ < 2 ^ (2 * s' + 12) := by exact_mod_cast hprod_real
      rw [expTruncApprox_eq, Nat.div_lt_iff_lt_mul (by positivity)]
      have hpow_eq : 2 ^ (2 * s' + 12) = 2 ^ (s + 12) * 2 ^ (2 * s' - s) := by
        rw [← pow_add]; congr 1; omega
      change k₁ * k₂ < 2 ^ (s + 12) * 2 ^ (2 * s' - s)
      omega
    exact lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm : msb (expProtocolTarget (s + 4) n s s' x) = 0 := (msb_eq_zero_iff _).mpr hlt
  rw [sfp_eq_val_of_msb_zero hm, hval]

/-- End-to-end ULP guarantee for Algorithm 1 (`F_exp`): on every execution in the support of
`expWorld`, for `l = s + 4`, `s + 9 ≤ s'`, and `2 * s' + 13 ≤ n` (output bitwidth `≥ s + 13`),
the reconstructed ring output has `ulpIntError ≤ 6` (`main.tex:768-778, 854-856, 903`). -/
theorem expProtocol_ulp_le_six {s s' n : ℕ} (hs' : s + 9 ≤ s') (hn : 2 * s' + 13 ≤ n)
    (x : Fin 2 → ZMod (2 ^ (s + 4)))
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ (s + 4))) (fun _ => Unit)
        (expSchedule (s + 4) n s s') i) × (Fin 2 → ZMod (2 ^ (n - (2 * s' - s))))}
    (hres : res ∈ ((expProtocol (s + 4) n s s').evalWith (expWorld (s + 4) n s s') x).support) :
    ulpIntError (Real.exp (rev (reconstAdd (x 0) (x 1)) (s : ℤ)))
      (reconstAdd (res.2 0) (res.2 1)) (s : ℤ) ≤ 6 := by
  rw [ulpIntError_eq, expProtocol_correct (s + 4) n s s' x hres,
    sfp_expProtocolTarget_eq_expTruncApprox (by omega) hn x]
  exact exp_ulp_le_six s s' hs' (x 0) (x 1)

/-- No-overflow value bridge for Algorithm 2 (`F_expn`): for negative inputs (`msb(x) = 1`),
`s ≤ s'`, and intermediate ring bitwidth `n ≥ 2 * s'`, `expnProtocolTarget` equals
`expnTruncApprox` as a natural number without modular wraparound. -/
theorem expnProtocolTarget_val_eq_expnTruncApprox {l n s s' : ℕ} (hs : s ≤ s')
    (hn : 2 * s' ≤ n) (x : Fin 2 → ZMod (2 ^ l))
    (hmsb : msb (reconstAdd (x 0) (x 1)) = 1) :
    (expnProtocolTarget l n s s' x).val = expnTruncApprox s s' (x 0) (x 1) := by
  let u := expnSelectedExponents (x 0) (x 1) (s : ℤ)
  let k₁ := ⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat
  let k₂ := ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat
  have hneg : rev (reconstAdd (x 0) (x 1)) (s : ℤ) < 0 :=
    (msb_eq_one_iff_rev_neg _ _).mp hmsb
  have hsum : u.1 + u.2 = rev (reconstAdd (x 0) (x 1)) (s : ℤ) := by
    change (expnSelectedExponents (x 0) (x 1) (s : ℤ)).1 +
        (expnSelectedExponents (x 0) (x 1) (s : ℤ)).2 = _
    rw [expnSelectedExponents_eq_exp (x 0) (x 1) (s : ℤ) hmsb]
    exact expSelectedExponents_sum (x 0) (x 1) (s : ℤ)
  have hexp_lt : Real.exp (u.1 + u.2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hprod_real : ((k₁ * k₂ : ℕ) : ℝ) < (2 ^ (2 * s') : ℝ) := by
    have hle := prod_floor_exp_le s' u.1 u.2
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * s') := by positivity
    have hmul : Real.exp (u.1 + u.2) * (2 : ℝ) ^ (2 * s') < 1 * (2 : ℝ) ^ (2 * s') :=
      mul_lt_mul_of_pos_right hexp_lt h2pos
    linarith
  have hprod_lt_pow : k₁ * k₂ < 2 ^ (2 * s') := by exact_mod_cast hprod_real
  have hprod_lt_n : k₁ * k₂ < 2 ^ n :=
    lt_of_lt_of_le hprod_lt_pow (Nat.pow_le_pow_right (by norm_num) hn)
  have hrst_val : (expnRstTarget l n s s' x).val = k₁ * k₂ := by
    rw [expnRstTarget_eq_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hprod_lt_n]
  have htrunc_eq : expnTruncApprox s s' (x 0) (x 1) = (k₁ * k₂) / 2 ^ (2 * s' - s) := by
    rw [expnTruncApprox_eq]
  have htrunc_lt : expnTruncApprox s s' (x 0) (x 1) < 2 ^ s := by
    rw [htrunc_eq, Nat.div_lt_iff_lt_mul (by positivity)]
    have hpow_eq : 2 ^ (2 * s') = 2 ^ s * 2 ^ (2 * s' - s) := by
      rw [← pow_add]
      congr 1
      omega
    omega
  have htrunc_lt_out : expnTruncApprox s s' (x 0) (x 1) < 2 ^ (n - (2 * s' - s)) :=
    lt_of_lt_of_le htrunc_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold expnProtocolTarget
  rw [hrst_val, ← htrunc_eq, ZMod.val_natCast, Nat.mod_eq_of_lt htrunc_lt_out]

/-- Signed fixed-point bridge for Algorithm 2 (`F_expn`): for negative inputs (`msb(x) = 1`),
`s ≤ s'`, and `2 * s' + 1 ≤ n` (in particular for output bitwidth `bw_o = n - (2 * s' - s) ≥ s + 2`,
`main.tex:854`), `sfp (expnProtocolTarget l n s s' x) = expnTruncApprox s s' (x 0) (x 1)`. -/
theorem sfp_expnProtocolTarget_eq_expnTruncApprox {l n s s' : ℕ} (hs : s ≤ s')
    (hn : 2 * s' + 1 ≤ n) (x : Fin 2 → ZMod (2 ^ l))
    (hmsb : msb (reconstAdd (x 0) (x 1)) = 1) :
    sfp (expnProtocolTarget l n s s' x) = (expnTruncApprox s s' (x 0) (x 1) : ℤ) := by
  have hval := expnProtocolTarget_val_eq_expnTruncApprox hs (by omega : 2 * s' ≤ n) x hmsb
  have hlt : (expnProtocolTarget l n s s' x).val < 2 ^ (n - (2 * s' - s) - 1) := by
    rw [hval]
    let u := expnSelectedExponents (x 0) (x 1) (s : ℤ)
    let k₁ := ⌊Real.exp u.1 * (2 : ℝ) ^ s'⌋.toNat
    let k₂ := ⌊Real.exp u.2 * (2 : ℝ) ^ s'⌋.toNat
    have hneg : rev (reconstAdd (x 0) (x 1)) (s : ℤ) < 0 :=
      (msb_eq_one_iff_rev_neg _ _).mp hmsb
    have hsum : u.1 + u.2 = rev (reconstAdd (x 0) (x 1)) (s : ℤ) := by
      change (expnSelectedExponents (x 0) (x 1) (s : ℤ)).1 +
          (expnSelectedExponents (x 0) (x 1) (s : ℤ)).2 = _
      rw [expnSelectedExponents_eq_exp (x 0) (x 1) (s : ℤ) hmsb]
      exact expSelectedExponents_sum (x 0) (x 1) (s : ℤ)
    have hexp_lt : Real.exp (u.1 + u.2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hprod_real : ((k₁ * k₂ : ℕ) : ℝ) < (2 ^ (2 * s') : ℝ) := by
      have hle := prod_floor_exp_le s' u.1 u.2
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * s') := by positivity
      linarith [mul_lt_mul_of_pos_right hexp_lt h2pos]
    have hprod_lt : k₁ * k₂ < 2 ^ (2 * s') := by exact_mod_cast hprod_real
    have htrunc_lt : expnTruncApprox s s' (x 0) (x 1) < 2 ^ s := by
      rw [expnTruncApprox_eq, Nat.div_lt_iff_lt_mul (by positivity)]
      have hpow_eq : 2 ^ (2 * s') = 2 ^ s * 2 ^ (2 * s' - s) := by
        rw [← pow_add]; congr 1; omega
      change k₁ * k₂ < 2 ^ s * 2 ^ (2 * s' - s)
      omega
    exact lt_of_lt_of_le htrunc_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm : msb (expnProtocolTarget l n s s' x) = 0 := (msb_eq_zero_iff _).mpr hlt
  rw [sfp_eq_val_of_msb_zero hm, hval]

/-- End-to-end ULP guarantee for Algorithm 2 (`F_expn`): on every execution in the support of
`expnWorld`, for `l = s + 4`, negative input `msb(x) = 1`, `s + 12 ≤ s'`, and `2 * s' + 1 ≤ n`
(output bitwidth `≥ s + 2`, `main.tex:854`), the reconstructed ring output has
`ulpIntError ≤ 1` (`main.tex:786-802, 856-858, 904`). -/
theorem expnProtocol_ulp_le_one {s s' n : ℕ} (hs' : s + 12 ≤ s') (hn : 2 * s' + 1 ≤ n)
    (x : Fin 2 → ZMod (2 ^ (s + 4))) (hmsb : msb (reconstAdd (x 0) (x 1)) = 1)
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ (s + 4))) (fun _ => Unit)
        (expnSchedule (s + 4) n s s') i) × (Fin 2 → ZMod (2 ^ (n - (2 * s' - s))))}
    (hres : res ∈ ((expnProtocol (s + 4) n s s').evalWith (expnWorld (s + 4) n s s') x).support) :
    ulpIntError (Real.exp (rev (reconstAdd (x 0) (x 1)) (s : ℤ)))
      (reconstAdd (res.2 0) (res.2 1)) (s : ℤ) ≤ 1 := by
  rw [ulpIntError_eq, expnProtocol_correct (s + 4) n s s' x hres,
    sfp_expnProtocolTarget_eq_expnTruncApprox (by omega) hn x hmsb]
  exact expn_ulp_le_one s s' hs' (x 0) (x 1) hmsb

end Papers.arxiv_2403_00239
