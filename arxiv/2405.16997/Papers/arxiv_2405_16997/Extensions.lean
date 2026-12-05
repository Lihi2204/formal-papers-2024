module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Kim, "Program Synthesis is
   $\Sigma_3^0$-Complete", arXiv:2405.16997, https://arxiv.org/abs/2405.16997. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16997.Variants
import PaperLib.Computability.TuringDegree.PostTheorem
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Partrec.List

/-!
# Complex Specifications, Quantitative Objectives, Hyperproperties, and Section 7 Variants

This module formalizes the remaining Section 6 extensions (`6variants.tex:381-437`) and
Section 7 discussion results (`7related.tex:33-68`) of Jinwoo Kim,
*"Program Synthesis is $\Sigma_3^0$-Complete"* (`arXiv:2405.16997`), together with joint
non-vacuity witnesses on concrete intended-domain objects:
* Complex specifications: $\Sigma_1^0$ specifications remain $\Sigma_3^0$-complete under total
  correctness, and arbitrary $\Sigma_{n+1}^0$ or $\Pi_n^0$ specifications place synthesis in
  $\Sigma_{n+3}^0$.
* Quantitative objectives (`6variants.tex:413-422`): bounding a computable syntactic cost
  function `cost(f) ≤ B` preserves $\Sigma_3^0$-completeness.
* $k$-run hyperproperties (`6variants.tex:424-437`): finite multi-run specifications remain
  $\Sigma_3^0$-complete.
* Section 7 discussion (`7related.tex:33-68`):
  - Fixing the grammar to `gImp` while forbidding specifications from inspecting `f` collapses
    synthesis to $\Pi_2^0$-completeness (`TOT_IMP`).
  - Conversely, fixing the grammar to the constant grammar `gConst` with syntax-independent
    $\Sigma_1^0$ specifications restores $\Sigma_3^0$-completeness (`COF_IMP`).
* Concrete positive and negative non-vacuity witnesses for all headline synthesis and index-set
  decision problems.

## Main definitions

* `Papers.arxiv_2405_16997.RealizablePred`: synthesis realizability for an arbitrary
  relational specification `Φ : State → Stmt → State → Prop`.
* `Papers.arxiv_2405_16997.SYNTH_sigma1`: synthesis with $\Sigma_1^0$ specifications.
* `Papers.arxiv_2405_16997.SYNTH_quant`: synthesis with quantitative syntactic cost bounds.
* `Papers.arxiv_2405_16997.SYNTH_hyper`: synthesis with $k$-run hyperproperty specifications.
* `Papers.arxiv_2405_16997.SYNTH_IMP_no_f`, `SYNTH_const_sigma1_no_f`: Section 7 variants.

## Main results

* `Papers.arxiv_2405_16997.inSigma_add_three_of_spec_sigma`,
  `inSigma_add_three_of_spec_pi` (`6variants.tex:408-411`).
* `Papers.arxiv_2405_16997.sigmaComplete_three_synth_sigma1` (`6variants.tex:392-395`).
* `Papers.arxiv_2405_16997.sigmaComplete_three_synth_quant` (`6variants.tex:413-422`).
* `Papers.arxiv_2405_16997.sigmaComplete_three_synth_hyper` (`6variants.tex:424-437`).
* `Papers.arxiv_2405_16997.piComplete_two_synth_imp_no_f`,
  `sigmaComplete_three_synth_const_sigma1_no_f` (`7related.tex:33-68`).
* `Papers.arxiv_2405_16997.nonvacuity_witnesses`: joint non-vacuity witnesses.
-/

public section

open Encodable Denumerable PaperLib.Computability TauCeti.ArithmeticalHierarchy

namespace Papers.arxiv_2405_16997

/-! ### Complex specifications: $\Sigma_{n+1}^0$ / $\Pi_n^0$ → $\Sigma_{n+3}^0$
(`6variants.tex:381-411`) -/

/-- Synthesis realizability over grammar `G` for an arbitrary specification predicate
`Φ : State → Stmt → State → Prop`. -/
@[expose]
def RealizablePred (G : RTG) (Φ : State → Stmt → State → Prop) : Prop :=
  ∃ f : Stmt, G.mem f ∧ ∀ σ : State, ∃ π : State, EvalStmt f σ π ∧ Φ σ f π

/-- **Complex specifications (`6variants.tex:408-411`)**: For any uniform family of $\Sigma_{n+1}^0$
specifications `Φ`, program synthesis over `(G, a)` lies in $\Sigma_{n+3}^0$. -/
theorem inSigma_add_three_of_spec_sigma {α : Type*} [Primcodable α] {n : ℕ}
    {Φ : α → State → Stmt → State → Prop}
    (hΦ : InSigma (n + 1) (fun p : α × ((State × Stmt) × State) ↦ Φ p.1 p.2.1.1 p.2.1.2 p.2.2)) :
    InSigma (n + 3) (fun p : RTG × α ↦ RealizablePred p.1 (Φ p.2)) := by
  -- Inner `Σ_{n+1}` predicate on `(((RTG × α) × ℕ) × ℕ) × ℕ` decoding `f`, `σ`, and `(π, av, bv)`.
  have hsem0 : InSigma 0 (fun q : (((RTG × α) × ℕ) × ℕ) × ℕ ↦
      let G := q.1.1.1.1
      let f := ofNat Stmt q.1.1.2
      let σ := decodeState q.1.2
      let π := decodeState q.2.unpair.1
      let av := q.2.unpair.2.unpair.1
      let bv := q.2.unpair.2.unpair.2
      G.memBool f = true ∧ checkSemBeta f σ π av bv = true) := by
    let b : (((RTG × α) × ℕ) × ℕ) × ℕ → Bool := fun q ↦
      let G := q.1.1.1.1
      let f := ofNat Stmt q.1.1.2
      let σ := decodeState q.1.2
      let π := decodeState q.2.unpair.1
      let av := q.2.unpair.2.unpair.1
      let bv := q.2.unpair.2.unpair.2
      G.memBool f && checkSemBeta f σ π av bv
    have hb : Primrec b := by
      have hG : Primrec (fun q : (((RTG × α) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hf : Primrec (fun q : (((RTG × α) × ℕ) × ℕ) × ℕ ↦ ofNat Stmt q.1.1.2) :=
        (Primrec.ofNat (α := Stmt)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      have hσ : Primrec (fun q : (((RTG × α) × ℕ) × ℕ) × ℕ ↦ decodeState q.1.2) :=
        primrec_decodeState.comp (Primrec.snd.comp Primrec.fst)
      have hπ : Primrec (fun q : (((RTG × α) × ℕ) × ℕ) × ℕ ↦ decodeState q.2.unpair.1) :=
        primrec_decodeState.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      have hu2 : Primrec (fun q : (((RTG × α) × ℕ) × ℕ) × ℕ ↦ q.2.unpair.2) :=
        Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
      have hav := Primrec.fst.comp (Primrec.unpair.comp hu2)
      have hbv := Primrec.snd.comp (Primrec.unpair.comp hu2)
      exact Primrec.and.comp (primrec_rtg_memBool.comp hG hf)
        (primrec_checkSemBeta.comp (((hf.pair hσ).pair hπ).pair (hav.pair hbv)))
    exact isSigma_zero_iff.2 ⟨b, hb.computableIn, fun q ↦ by simp [b]⟩
  have hΦ_pull : InSigma (n + 1) (fun q : (((RTG × α) × ℕ) × ℕ) × ℕ ↦
      Φ q.1.1.1.2 (decodeState q.1.2) (ofNat Stmt q.1.1.2) (decodeState q.2.unpair.1)) := by
    have hmap : Primrec (fun q : (((RTG × α) × ℕ) × ℕ) × ℕ ↦
        (q.1.1.1.2, ((decodeState q.1.2, ofNat Stmt q.1.1.2), decodeState q.2.unpair.1))) :=
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (((primrec_decodeState.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.ofNat (α := Stmt)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
          (primrec_decodeState.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))
    exact hΦ.preimage hmap.computableIn
  have hinner : InSigma (n + 1) (fun q : (((RTG × α) × ℕ) × ℕ) × ℕ ↦
      (q.1.1.1.1.memBool (ofNat Stmt q.1.1.2) = true ∧
        checkSemBeta (ofNat Stmt q.1.1.2) (decodeState q.1.2) (decodeState q.2.unpair.1)
          q.2.unpair.2.unpair.1 q.2.unpair.2.unpair.2 = true) ∧
      Φ q.1.1.1.2 (decodeState q.1.2) (ofNat Stmt q.1.1.2) (decodeState q.2.unpair.1)) :=
    (hsem0.of_le (Nat.zero_le (n + 1))).and hΦ_pull
  have hex : InSigma (n + 1) (fun r : ((RTG × α) × ℕ) × ℕ ↦
      ∃ w : ℕ,
        (r.1.1.1.memBool (ofNat Stmt r.1.2) = true ∧
          checkSemBeta (ofNat Stmt r.1.2) (decodeState r.2) (decodeState w.unpair.1)
            w.unpair.2.unpair.1 w.unpair.2.unpair.2 = true) ∧
        Φ r.1.1.2 (decodeState r.2) (ofNat Stmt r.1.2) (decodeState w.unpair.1)) :=
    hinner.exists_nat
  have hpi : InPi (n + 2) (fun s : (RTG × α) × ℕ ↦
      ∀ σCode : ℕ, ∃ w : ℕ,
        (s.1.1.memBool (ofNat Stmt s.2) = true ∧
          checkSemBeta (ofNat Stmt s.2) (decodeState σCode) (decodeState w.unpair.1)
            w.unpair.2.unpair.1 w.unpair.2.unpair.2 = true) ∧
        Φ s.1.2 (decodeState σCode) (ofNat Stmt s.2) (decodeState w.unpair.1)) :=
    isPi_succ_iff.2 ⟨_, hex, fun _ ↦ Iff.rfl⟩
  refine isSigma_succ_iff.2 ⟨_, hpi, fun ⟨G, a⟩ ↦ ?_⟩
  simp only [RealizablePred, evalStmt_iff_exists_checkSemBeta]
  constructor
  · rintro ⟨f, hG, hf⟩
    refine ⟨encode f, fun σCode ↦ ?_⟩
    obtain ⟨π, ⟨av, bv, hsem⟩, hφ⟩ := hf (decodeState σCode)
    refine ⟨Nat.pair (encode π) (Nat.pair av bv), ?_⟩
    have hmemB : G.memBool f = true := hG
    simpa [Nat.unpair_pair, ofNat_encode, decodeState_encode, hmemB] using ⟨hsem, hφ⟩
  · rintro ⟨fCode, hf⟩
    obtain ⟨w0, ⟨hG, -⟩, -⟩ := hf 0
    refine ⟨ofNat Stmt fCode, hG, fun σ ↦ ?_⟩
    obtain ⟨w, ⟨-, hsem⟩, hφ⟩ := hf (encode σ)
    simp only [decodeState_encode] at hsem hφ
    exact ⟨decodeState w.unpair.1, ⟨w.unpair.2.unpair.1, w.unpair.2.unpair.2, hsem⟩, hφ⟩

/-- **Complex specifications (`6variants.tex:408-411`)**: For any uniform family of $\Pi_n^0$
specifications `Φ`, program synthesis over `(G, a)` lies in $\Sigma_{n+3}^0$. -/
theorem inSigma_add_three_of_spec_pi {α : Type*} [Primcodable α] {n : ℕ}
    {Φ : α → State → Stmt → State → Prop}
    (hΦ : InPi n (fun p : α × ((State × Stmt) × State) ↦ Φ p.1 p.2.1.1 p.2.1.2 p.2.2)) :
    InSigma (n + 3) (fun p : RTG × α ↦ RealizablePred p.1 (Φ p.2)) :=
  inSigma_add_three_of_spec_sigma hΦ.sigma_succ

/-- $\Sigma_1^0$ specification represented by a `PrimCode` checked with an existentially
quantified witness `w : ℕ`. -/
@[expose]
def sigmaOneHolds (c : PrimCode) (σ : State) (f : Stmt) (π : State) : Prop :=
  ∃ w : ℕ, c.eval (Nat.pair (encode σ) (Nat.pair (encode f) (Nat.pair (encode π) w))) ≠ 0

/-- Program synthesis with $\Sigma_1^0$ specifications (`6variants.tex:386-395`). -/
@[expose]
def SYNTH_sigma1 : Problem (RTG × PrimCode) :=
  fun p ↦ RealizablePred p.1 (sigmaOneHolds p.2)

/-- **Synthesis with $\Sigma_1^0$ specifications is $\Sigma_3^0$-complete**
(`6variants.tex:392-395`). -/
theorem sigmaComplete_three_synth_sigma1 : SigmaComplete 3 SYNTH_sigma1 := by
  constructor
  · have hΦ : InSigma 1 (fun p : PrimCode × ((State × Stmt) × State) ↦
        sigmaOneHolds p.1 p.2.1.1 p.2.1.2 p.2.2) := by
      let b : (PrimCode × ((State × Stmt) × State)) × ℕ → Bool := fun q ↦
        decide (q.1.1.eval (Nat.pair (encode q.1.2.1.1)
          (Nat.pair (encode q.1.2.1.2) (Nat.pair (encode q.1.2.2) q.2))) ≠ 0)
      have hb : Computable b := by
        have hc : Computable (fun q : (PrimCode × ((State × Stmt) × State)) × ℕ ↦ q.1.1) :=
          Computable.fst.comp Computable.fst
        have harg : Primrec (fun q : (PrimCode × ((State × Stmt) × State)) × ℕ ↦
            Nat.pair (encode q.1.2.1.1)
              (Nat.pair (encode q.1.2.1.2) (Nat.pair (encode q.1.2.2) q.2))) :=
          Primrec₂.natPair.comp
            (Primrec.encode.comp
              (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec₂.natPair.comp
              (Primrec.encode.comp
                (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
              (Primrec₂.natPair.comp
                (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
                Primrec.snd))
        have hev := computable₂_primCode_eval.comp hc harg.to_comp
        have hne0 : Primrec (fun n : ℕ ↦ decide (n ≠ 0)) :=
          (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide
        exact hne0.to_comp.comp hev
      exact isSigma_one_iff.2 ⟨b, computableIn_empty_iff.2 hb, fun _ ↦ by simp [b, sigmaOneHolds]⟩
    exact inSigma_add_three_of_spec_sigma (n := 0) hΦ
  · intro Q hQ
    let dropW : PrimCode → PrimCode := fun c ↦
      .comp c (.pair .left (.pair (.comp .left .right) (.comp .left (.comp .right .right))))
    have hdropW : Primrec dropW :=
      primrec_primCode_comp.comp Primrec.id
        (Primrec.const (PrimCode.pair .left
          (.pair (.comp .left .right) (.comp .left (.comp .right .right)))))
    have hred : ManyOneReducible SYNTH SYNTH_sigma1 := by
      refine ⟨fun p ↦ (p.1, dropW p.2.code),
        Computable.fst.pair (hdropW.comp (primrec_primSpec_code.comp Primrec.snd)).to_comp,
        fun ⟨G, φ⟩ ↦ ?_⟩
      simp only [synth_iff, SYNTH_sigma1, realizable_iff, RealizablePred, Set.mem_univ,
        forall_true_left, sigmaOneHolds, PrimSpec.holds_iff, dropW, PrimCode.eval_comp,
        PrimCode.eval_pair, PrimCode.eval_left, PrimCode.eval_right, Nat.unpair_pair]
      exact exists_congr fun f ↦ and_congr_right fun _ ↦ forall_congr' fun σ ↦
        exists_congr fun π ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩
    exact (sigmaComplete_three_synth.2 Q hQ).trans hred

/-! ### Quantitative objectives (`6variants.tex:413-422`) -/

/-- Program synthesis with a computable quantitative syntactic cost objective `(cost, B)`,
requiring `cost(f) ≤ B` in addition to functional correctness (`6variants.tex:413-422`). -/
@[expose]
def SYNTH_quant : Problem ((RTG × PrimSpec) × (PrimCode × ℕ)) :=
  fun p ↦ ∃ f : Stmt, p.1.1.mem f ∧ p.2.1.eval (encode f) ≤ p.2.2 ∧
    ∀ σ : State, ∃ π : State, EvalStmt f σ π ∧ p.1.2.holds σ f π

/-- **Quantitative synthesis is $\Sigma_3^0$-complete** (`6variants.tex:413-422`). -/
theorem sigmaComplete_three_synth_quant : SigmaComplete 3 SYNTH_quant := by
  constructor
  · have hΦ : InSigma 0 (fun p : (PrimSpec × (PrimCode × ℕ)) × ((State × Stmt) × State) ↦
        p.1.2.1.eval (encode p.2.1.2) ≤ p.1.2.2 ∧ p.1.1.holds p.2.1.1 p.2.1.2 p.2.2) := by
      let b : (PrimSpec × (PrimCode × ℕ)) × ((State × Stmt) × State) → Bool := fun p ↦
        decide (p.1.2.1.eval (encode p.2.1.2) ≤ p.1.2.2) &&
          p.1.1.evalBool p.2.1.1 p.2.1.2 p.2.2
      have hb : Computable b := by
        have hc : Computable (fun p : (PrimSpec × (PrimCode × ℕ)) × ((State × Stmt) × State) ↦
            p.1.2.1) :=
          Computable.fst.comp (Computable.snd.comp Computable.fst)
        have hfe : Computable (fun p : (PrimSpec × (PrimCode × ℕ)) × ((State × Stmt) × State) ↦
            encode p.2.1.2) :=
          Primrec.encode.to_comp.comp
            (Computable.snd.comp (Computable.fst.comp Computable.snd))
        have hcost := computable₂_primCode_eval.comp hc hfe
        have hB : Computable (fun p : (PrimSpec × (PrimCode × ℕ)) × ((State × Stmt) × State) ↦
            p.1.2.2) :=
          Computable.snd.comp (Computable.snd.comp Computable.fst)
        have hleNat : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 ≤ p.2)) :=
          (Primrec.nat_le.comp Primrec.fst Primrec.snd).decide
        have hle := hleNat.to_comp.comp (hcost.pair hB)
        have hφ : Computable (fun p : (PrimSpec × (PrimCode × ℕ)) × ((State × Stmt) × State) ↦
            p.1.1) := Computable.fst.comp Computable.fst
        have hσ : Computable (fun p : (PrimSpec × (PrimCode × ℕ)) × ((State × Stmt) × State) ↦
            p.2.1.1) := Computable.fst.comp (Computable.fst.comp Computable.snd)
        have hf : Computable (fun p : (PrimSpec × (PrimCode × ℕ)) × ((State × Stmt) × State) ↦
            p.2.1.2) := Computable.snd.comp (Computable.fst.comp Computable.snd)
        have hπ : Computable (fun p : (PrimSpec × (PrimCode × ℕ)) × ((State × Stmt) × State) ↦
            p.2.2) := Computable.snd.comp Computable.snd
        have hspec := computable_primSpec_evalBool.comp ((hφ.pair hσ).pair (hf.pair hπ))
        exact Primrec.and.to_comp.comp hle hspec
      exact isSigma_zero_iff.2 ⟨b, computableIn_empty_iff.2 hb,
        fun _ ↦ by simp [b, PrimSpec.evalBool_eq_true_iff]⟩
    have h3 := inSigma_add_three_of_spec_sigma (n := 0)
      (Φ := fun (a : PrimSpec × (PrimCode × ℕ)) σ f π ↦
        a.2.1.eval (encode f) ≤ a.2.2 ∧ a.1.holds σ f π)
      hΦ.one_of_zero
    have hmap : Computable (fun p : (RTG × PrimSpec) × (PrimCode × ℕ) ↦ (p.1.1, (p.1.2, p.2))) :=
      (Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd)
    refine (h3.preimage (computableIn_empty_iff.2 hmap)).of_eq fun ⟨⟨G, φ⟩, ⟨cost, B⟩⟩ ↦ ?_
    simp only [SYNTH_quant, RealizablePred]
    constructor
    · rintro ⟨f, hG, hf⟩
      obtain ⟨_, -, hle, -⟩ := hf State.empty
      exact ⟨f, hG, hle, fun σ ↦ by obtain ⟨π, hπ, -, hφ⟩ := hf σ; exact ⟨π, hπ, hφ⟩⟩
    · rintro ⟨f, hG, hle, hf⟩
      exact ⟨f, hG, fun σ ↦ by obtain ⟨π, hπ, hφ⟩ := hf σ; exact ⟨π, hπ, hle, hφ⟩⟩
  · intro Q hQ
    have hred : ManyOneReducible SYNTH SYNTH_quant := by
      refine ⟨fun p ↦ (p, (.zero, 0)),
        Computable.id.pair (Computable.const (PrimCode.zero, 0)), fun ⟨G, φ⟩ ↦ ?_⟩
      simp [synth_iff, SYNTH_quant, realizable_iff]
    exact (sigmaComplete_three_synth.2 Q hQ).trans hred

/-! ### Finite $k$-run hyperproperties (`6variants.tex:424-437`) -/

/-- Program synthesis for a $k$-run hyperproperty specification (`6variants.tex:424-437`):
given `(G, k, c)`, asks whether there exists `f ∈ L(G)` such that for every `k`-tuple of input
states `σs` (`σs.length = k`), `f` terminates on each `σs[i]` with output `πs[i]` such that
`c.eval (pair (encode σs) (pair (encode f) (encode πs))) ≠ 0`. -/
@[expose]
def SYNTH_hyper : Problem ((RTG × ℕ) × PrimCode) :=
  fun p ↦
    let G := p.1.1
    let k := p.1.2
    let c := p.2
    ∃ f : Stmt, G.mem f ∧
      ∀ (σs : List State) (hσlen : σs.length = k),
        ∃ (πs : List State) (hπlen : πs.length = k),
          (∀ i (hi : i < k), EvalStmt f (σs[i]'(hσlen.symm ▸ hi)) (πs[i]'(hπlen.symm ▸ hi))) ∧
          c.eval (Nat.pair (encode σs) (Nat.pair (encode f) (encode πs))) ≠ 0

private theorem computable_list_all_ext {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Computable l) (hp : Computable₂ p) :
    Computable (fun a ↦ (l a).all (p a)) := by
  have heq : (fun a ↦ (l a).all (p a)) = fun a ↦ (l a).foldl (fun acc b ↦ acc && p a b) true := by
    funext a
    suffices ∀ (xs : List β) (init : Bool),
        xs.foldl (fun acc b ↦ acc && p a b) init = (init && xs.all (p a)) by
      simpa using (this (l a) true).symm
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [ih, Bool.and_assoc]
  rw [heq]
  have hstep : Computable₂ (fun (a : α) (sb : Bool × β) ↦ sb.1 && p a sb.2) :=
    Primrec.and.to_comp.comp
      (Computable.fst.comp Computable.snd)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
  exact Computable.list_foldl hl (Computable.const true) hstep

/-- **Synthesis with finite $k$-run hyperproperties is $\Sigma_3^0$-complete**
(`6variants.tex:424-437`). -/
theorem sigmaComplete_three_synth_hyper : SigmaComplete 3 SYNTH_hyper := by
  constructor
  · let chk : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ → Bool := fun q ↦
      let G := q.1.1.1.1.1
      let k := q.1.1.1.1.2
      let c := q.1.1.1.2
      let f : Stmt := ofNat Stmt q.1.1.2
      let σs : List State := decodeList q.1.2
      let ws : List (State × (ℕ × ℕ)) := decodeList q.2
      let πs : List State := ws.map Prod.fst
      G.memBool f &&
        (decide (σs.length ≠ k) ||
          (decide (ws.length = k) &&
            ((List.range k).all fun i ↦
              let σ := (σs[i]?).getD State.empty
              let w := (ws[i]?).getD (State.empty, (0, 0))
              checkSemBeta f σ w.1 w.2.1 w.2.2) &&
            decide (c.eval (Nat.pair (encode σs) (Nat.pair (encode f) (encode πs))) ≠ 0)))
    have hchk : Computable chk := by
      have hG : Computable (fun q : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.1) :=
        Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst)))
      have hk : Computable (fun q : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.2) :=
        Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst)))
      have hc : Computable (fun q : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2) :=
        Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      have hf : Computable (fun q : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ ↦
          ofNat Stmt q.1.1.2) :=
        (Computable.ofNat (α := Stmt)).comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst))
      have hσs : Computable (fun q : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ ↦
          decodeList (α := State) q.1.2) :=
        primrec_decodeList.to_comp.comp (Computable.snd.comp Computable.fst)
      have hws : Computable (fun q : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ ↦
          decodeList (α := State × (ℕ × ℕ)) q.2) :=
        primrec_decodeList.to_comp.comp Computable.snd
      have hπs : Computable (fun q : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ ↦
          (decodeList (α := State × (ℕ × ℕ)) q.2).map Prod.fst) :=
        Computable.list_map hws
          (show Computable₂ (fun (_ : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ)
              (w : State × (ℕ × ℕ)) ↦ w.1) from Computable.fst.comp Computable.snd)
      have hmem := primrec_rtg_memBool.to_comp.comp hG hf
      have hneNat : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 ≠ p.2)) :=
        (Primrec.eq.comp Primrec.fst Primrec.snd).not.decide
      have heqNat : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 = p.2)) :=
        (Primrec.eq.comp Primrec.fst Primrec.snd).decide
      have hneLen := hneNat.to_comp.comp ((Primrec.list_length.to_comp.comp hσs).pair hk)
      have hwsLen := heqNat.to_comp.comp ((Primrec.list_length.to_comp.comp hws).pair hk)
      have hrange := Primrec.list_range.to_comp.comp hk
      have hitem : Computable₂
          (fun (q : ((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ) (i : ℕ) ↦
            let σ := ((decodeList (α := State) q.1.2)[i]?).getD State.empty
            let w := ((decodeList (α := State × (ℕ × ℕ)) q.2)[i]?).getD (State.empty, (0, 0))
            checkSemBeta (ofNat Stmt q.1.1.2) σ w.1 w.2.1 w.2.2) := by
        have hσ := Primrec.option_getD.to_comp.comp
          (Primrec.list_getElem?.to_comp.comp (hσs.comp Computable.fst) Computable.snd)
          (Computable.const State.empty)
        have hw := Primrec.option_getD.to_comp.comp
          (Primrec.list_getElem?.to_comp.comp (hws.comp Computable.fst) Computable.snd)
          (Computable.const (State.empty, (0, 0)))
        have hf' : Computable (fun u : (((((RTG × ℕ) × PrimCode) × ℕ) × ℕ) × ℕ) × ℕ ↦
            ofNat Stmt u.1.1.1.2) := hf.comp Computable.fst
        exact primrec_checkSemBeta.to_comp.comp
          (((hf'.pair hσ).pair (Computable.fst.comp hw)).pair (Computable.snd.comp hw))
      have hall := computable_list_all_ext hrange hitem
      have harg := Primrec₂.natPair.to_comp.comp
        (Primrec.encode.to_comp.comp hσs)
        (Primrec₂.natPair.to_comp.comp
          (Primrec.encode.to_comp.comp hf) (Primrec.encode.to_comp.comp hπs))
      have hne0 : Primrec (fun n : ℕ ↦ decide (n ≠ 0)) :=
        (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide
      have hspec := hne0.to_comp.comp (computable₂_primCode_eval.comp hc harg)
      exact Primrec.and.to_comp.comp
        hmem (Primrec.or.to_comp.comp
          hneLen (Primrec.and.to_comp.comp
            (Primrec.and.to_comp.comp hwsLen hall) hspec))
    have hsig1 : InSigma 1 (fun r : (((RTG × ℕ) × PrimCode) × ℕ) × ℕ ↦
        ∃ w : ℕ, chk (r, w) = true) :=
      isSigma_one_iff.2 ⟨chk, computableIn_empty_iff.2 hchk, fun _ ↦ Iff.rfl⟩
    have hpi2 : InPi 2 (fun s : ((RTG × ℕ) × PrimCode) × ℕ ↦
        ∀ σCode : ℕ, ∃ w : ℕ, chk ((s, σCode), w) = true) :=
      isPi_succ_iff.2 ⟨_, hsig1, fun _ ↦ Iff.rfl⟩
    refine isSigma_succ_iff.2 ⟨_, hpi2, fun ⟨⟨G, k⟩, c⟩ ↦ ?_⟩
    dsimp only [SYNTH_hyper]
    constructor
    · rintro ⟨f, hG, hf⟩
      refine ⟨encode f, fun σCode ↦ ?_⟩
      set σs : List State := decodeList σCode
      have hmemB : G.memBool f = true := hG
      by_cases hlen : σs.length = k
      · obtain ⟨πs, hπlen, hevs, hspec⟩ := hf σs hlen
        have hex : ∀ i : Fin k, ∃ ab : ℕ × ℕ,
            checkSemBeta f (σs[i.1]'(hlen.symm ▸ i.2))
              (πs[i.1]'(hπlen.symm ▸ i.2)) ab.1 ab.2 = true := fun i ↦ by
          obtain ⟨av, bv, h⟩ := (evalStmt_iff_exists_checkSemBeta _ _ _).1 (hevs i.1 i.2)
          exact ⟨(av, bv), h⟩
        let ws : List (State × (ℕ × ℕ)) :=
          List.ofFn fun i : Fin k ↦ (πs[i.1]'(hπlen.symm ▸ i.2), Classical.choose (hex i))
        have hws_map : ws.map Prod.fst = πs := by
          apply List.ext_getElem (by simp [ws, hπlen])
          intro i hi1 hi2
          simp [ws]
        refine ⟨encode ws, ?_⟩
        have hlen' : (decodeList (α := State) σCode).length = k := hlen
        simp only [chk, ofNat_encode, decodeList_encode, hmemB, Bool.true_and, hlen', ne_eq,
          not_true_eq_false, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.mem_range, hws_map]
        refine ⟨⟨by simp [ws], fun i hi ↦ ?_⟩, hspec⟩
        have hspec_i := Classical.choose_spec (hex ⟨i, hi⟩)
        have hws_len : i < ws.length := by simp [ws, hi]
        have hσ_len : i < (decodeList (α := State) σCode).length := hlen'.symm ▸ hi
        simp only [List.getElem?_eq_getElem hσ_len, List.getElem?_eq_getElem hws_len,
          Option.getD_some, ws, List.getElem_ofFn]
        exact hspec_i
      · refine ⟨0, ?_⟩
        simp only [chk, ofNat_encode, hmemB, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl hlen
    · rintro ⟨fCode, hf⟩
      obtain ⟨w0, hw0⟩ := hf 0
      simp only [chk, Bool.and_eq_true] at hw0
      refine ⟨ofNat Stmt fCode, hw0.1, fun σs hlen ↦ ?_⟩
      obtain ⟨w, hw⟩ := hf (encode σs)
      simp only [chk, decodeList_encode, hlen, ne_eq, not_true_eq_false, decide_false,
        Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hw
      let ws := decodeList (α := State × (ℕ × ℕ)) w
      refine ⟨ws.map Prod.fst, by simp [ws, hw.2.1.1], fun i hi ↦ ?_, hw.2.2⟩
      have h := hw.2.1.2 i hi
      have hws_len : i < (decodeList (α := State × (ℕ × ℕ)) w).length := by omega
      have hσ_len : i < σs.length := hlen.symm ▸ hi
      simp only [List.getElem?_eq_getElem hσ_len, List.getElem?_eq_getElem hws_len,
        Option.getD_some] at h
      exact (evalStmt_iff_exists_checkSemBeta _ _ _).2 ⟨_, _, by simpa [ws] using h⟩
  · intro Q hQ
    have hhead : Nat.Primrec (fun n : ℕ ↦
        encode (((decodeList (α := State) n)[0]?).getD State.empty)) :=
      Primrec.nat_iff.1 <|
        Primrec.encode.comp <| Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (primrec_decodeList (α := State)) (Primrec.const 0))
          (Primrec.const State.empty)
    obtain ⟨cHead, hcHead⟩ := PrimCode.exists_code hhead
    let liftArg : PrimCode :=
      .pair (.comp cHead .left)
        (.pair (.comp .left .right) (.comp cHead (.comp .right .right)))
    have hred : ManyOneReducible SYNTH SYNTH_hyper := by
      refine ⟨fun p ↦ ((p.1, 1), .comp p.2.code liftArg),
        ((Computable.fst.pair (Computable.const 1)).pair
          (primrec_primCode_comp.to_comp.comp
            (primrec_primSpec_code.to_comp.comp Computable.snd)
            (Computable.const liftArg))),
        fun ⟨G, φ⟩ ↦ ?_⟩
      simp only [synth_iff, SYNTH_hyper, realizable_iff, Set.mem_univ, forall_true_left]
      have harg_eq : ∀ (σ π : State) (f : Stmt),
          liftArg.eval (Nat.pair (encode [σ]) (Nat.pair (encode f) (encode [π]))) =
            Nat.pair (encode σ) (Nat.pair (encode f) (encode π)) := fun σ π f ↦ by
        simp only [liftArg, PrimCode.eval_pair, PrimCode.eval_comp, PrimCode.eval_left,
          PrimCode.eval_right, Nat.unpair_pair, hcHead, decodeList_encode]
        rfl
      constructor
      · rintro ⟨f, hG, hf⟩
        refine ⟨f, hG, fun σs hlen ↦ ?_⟩
        cases σs with
        | nil => simp at hlen
        | cons σ rest =>
          cases rest with
          | nil =>
            obtain ⟨π, hπ, hφ⟩ := hf σ
            refine ⟨[π], rfl, fun i hi ↦ ?_, ?_⟩
            · have hi0 : i = 0 := by omega
              subst hi0; exact hπ
            · simp only [PrimCode.eval_comp, harg_eq]
              exact hφ
          | cons _ _ => simp at hlen
      · rintro ⟨f, hG, hf⟩
        refine ⟨f, hG, fun σ ↦ ?_⟩
        obtain ⟨πs, hlen, hevs, hspec⟩ := hf [σ] rfl
        cases πs with
        | nil => simp at hlen
        | cons π rest =>
          cases rest with
          | nil =>
            refine ⟨π, hevs 0 (by decide), ?_⟩
            simp only [PrimCode.eval_comp, harg_eq] at hspec
            exact hspec
          | cons _ _ => simp at hlen
    exact (sigmaComplete_three_synth.2 Q hQ).trans hred

/-! ### Section 7 Discussion Variants (`7related.tex:33-68`) -/

/-- Section 7 variant 1 (`7related.tex:36-54`): fixed grammar `gImp` with syntax-independent
$\Sigma_0^0$ specification `φ(x, y)` on natural-number input/output `(x, y)` (disallowing `φ`
from referencing `f`). -/
@[expose]
def SYNTH_IMP_no_f : Problem PrimCode :=
  fun c ↦ ∃ f : Stmt, gImp.mem f ∧
    ∀ x : ℕ, ∃ π : State, EvalStmt f (State.initNat x) π ∧
      c.eval (Nat.pair x (π.get 0).toNat) ≠ 0

/-- **Section 7 variant 1 (`7related.tex:36-54`)**: Fixing `G = gImp` while forbidding
specifications from inspecting `f` reduces synthesis to $\Pi_2^0$-completeness. -/
theorem piComplete_two_synth_imp_no_f : PiComplete 2 SYNTH_IMP_no_f := by
  -- First show `SYNTH_IMP_no_f c ↔ ∀ x : ℕ, ∃ y : ℕ, c.eval (Nat.pair x y) ≠ 0`.
  have hchar : ∀ c : PrimCode, SYNTH_IMP_no_f c ↔ ∀ x : ℕ, ∃ y : ℕ, c.eval (Nat.pair x y) ≠ 0 := by
    intro c
    constructor
    · rintro ⟨f, -, hf⟩ x
      obtain ⟨π, -, hφ⟩ := hf x
      exact ⟨(π.get 0).toNat, hφ⟩
    · intro htot
      have hchk : Computable₂ (fun x y : ℕ ↦ decide (c.eval (Nat.pair x y) ≠ 0)) := by
        have hev := computable₂_primCode_eval.comp (Computable.const c)
          (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)
        have hne0 : Primrec (fun n : ℕ ↦ decide (n ≠ 0)) :=
          (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide
        exact hne0.to_comp.comp hev
      have hsearch : Partrec (fun x : ℕ ↦
          Nat.rfind fun y ↦ Part.some (decide (c.eval (Nat.pair x y) ≠ 0))) :=
        Partrec.rfind (hchk.of_eq fun _ ↦ rfl)
      obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hsearch)
      let f : Stmt := compile code
      refine ⟨f, mem_gImp f, fun x ↦ ?_⟩
      obtain ⟨y0, hy0⟩ := htot x
      have hdom : (Nat.rfind fun y ↦ Part.some (decide (c.eval (Nat.pair x y) ≠ 0))).Dom :=
        Nat.rfind_dom.2 ⟨y0, by simp [hy0], fun _ ↦ trivial⟩
      set y := (Nat.rfind fun y ↦ Part.some (decide (c.eval (Nat.pair x y) ≠ 0))).get hdom
      have hy_rf : y ∈ Nat.rfind fun y ↦ Part.some (decide (c.eval (Nat.pair x y) ≠ 0)) :=
        Part.get_mem hdom
      have hy_mem : y ∈ code.eval x := by
        rw [congrFun hcode x]; exact hy_rf
      have hy_ok : c.eval (Nat.pair x y) ≠ 0 := by
        have h1 := (Nat.mem_rfind.1 hy_rf).1
        simpa using h1
      obtain ⟨π, hπ, hπ0⟩ := (compile_eval_iff code x y).2 hy_mem
      refine ⟨π, hπ, ?_⟩
      simpa [hπ0] using hy_ok
  constructor
  · have hsig1 : InSigma 1 (fun p : PrimCode × ℕ ↦ ∃ y : ℕ, p.1.eval (Nat.pair p.2 y) ≠ 0) := by
      let b : (PrimCode × ℕ) × ℕ → Bool := fun q ↦
        decide (q.1.1.eval (Nat.pair q.1.2 q.2) ≠ 0)
      have hb : Computable b := by
        have hev := computable₂_primCode_eval.comp
          (Computable.fst.comp Computable.fst)
          (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
        have hne0 : Primrec (fun n : ℕ ↦ decide (n ≠ 0)) :=
          (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide
        exact hne0.to_comp.comp hev
      exact isSigma_one_iff.2 ⟨b, computableIn_empty_iff.2 hb, fun _ ↦ by simp [b]⟩
    exact isPi_succ_iff.2 ⟨_, hsig1, hchar⟩
  · intro Q hQ
    let totPred : Stmt → (ℕ × ℕ) → Bool := fun g xy ↦
      (execStmt xy.2 g (State.initNat xy.1)).isSome
    have htotPred : Primrec₂ totPred :=
      Primrec.option_isSome.comp <|
        primrec_execStmt.comp
          ((Primrec.snd.comp Primrec.snd).pair
            (Primrec.fst.pair (primrec_state_initNat.comp (Primrec.fst.comp Primrec.snd))))
    obtain ⟨F, hF_prim, hF_spec⟩ := PrimCode.exists_primrec_family htotPred
    have hred : ManyOneReducible TOT_IMP SYNTH_IMP_no_f := by
      refine ⟨F, hF_prim.to_comp, fun g ↦ ?_⟩
      rw [hchar (F g), tot_imp_iff]
      refine forall_congr' fun x ↦ ?_
      have heq : ∀ y, ((F g).eval (Nat.pair x y) ≠ 0) ↔
          (execStmt y g (State.initNat x)).isSome = true := fun y ↦ by
        simpa [totPred, encode_prod_val] using hF_spec g (x, y)
      simp only [heq, impHalts_iff, evalStmt_iff_exists_execStmt, Option.isSome_iff_exists]
      exact ⟨fun ⟨π, t, ht⟩ ↦ ⟨t, π, ht⟩, fun ⟨t, π, ht⟩ ↦ ⟨π, t, ht⟩⟩
    exact (piComplete_two_tot_imp.2 Q hQ).trans hred

/-- Section 7 variant 2 (`7related.tex:59-67`): fixed constant grammar `gConst` with
syntax-independent $\Sigma_1^0$ specification `∃ w, c.eval (pair (pair x y) w) ≠ 0`. -/
@[expose]
def SYNTH_const_sigma1_no_f : Problem PrimCode :=
  fun c ↦ ∃ f : Stmt, gConst.mem f ∧
    ∀ x : ℕ, ∃ π : State, EvalStmt f (State.initNat x) π ∧
      ∃ w : ℕ, c.eval (Nat.pair (Nat.pair x (π.get 0).toNat) w) ≠ 0

/-- **Section 7 variant 2 (`7related.tex:59-67`)**: Even with syntax-independent specifications
and the constant grammar `gConst`, allowing $\Sigma_1^0$ specifications makes synthesis
$\Sigma_3^0$-complete again. -/
theorem sigmaComplete_three_synth_const_sigma1_no_f : SigmaComplete 3 SYNTH_const_sigma1_no_f := by
  have hchar : ∀ c : PrimCode, SYNTH_const_sigma1_no_f c ↔
      ∃ M : ℕ, ∀ x : ℕ, ∃ w : ℕ, c.eval (Nat.pair (Nat.pair x M) w) ≠ 0 := by
    intro c
    constructor
    · rintro ⟨f, hf_mem, hf⟩
      obtain ⟨M, hM⟩ := exists_const_of_mem_gConst hf_mem
      refine ⟨M, fun x ↦ ?_⟩
      obtain ⟨π, hπ, w, hw⟩ := hf x
      have hπ_eq := evalStmt_deterministic hπ (hM _)
      subst hπ_eq
      exact ⟨w, by simpa [State.get_set_self, Int.toNat_natCast] using hw⟩
    · rintro ⟨M, hM⟩
      refine ⟨.assign 0 (AExp.ofNat M), mem_gConst_ofNat M, fun x ↦ ?_⟩
      obtain ⟨w, hw⟩ := hM x
      refine ⟨(State.initNat x).set 0 (M : ℤ),
        by simpa [evalAExp_ofNat] using EvalStmt.assign 0 (AExp.ofNat M) (State.initNat x),
        w, by simpa using hw⟩
  constructor
  · have hsig1 : InSigma 1 (fun p : (PrimCode × ℕ) × ℕ ↦
        ∃ w : ℕ, p.1.1.eval (Nat.pair (Nat.pair p.2 p.1.2) w) ≠ 0) := by
      let b : ((PrimCode × ℕ) × ℕ) × ℕ → Bool := fun q ↦
        decide (q.1.1.1.eval (Nat.pair (Nat.pair q.1.2 q.1.1.2) q.2) ≠ 0)
      have hb : Computable b := by
        have hev := computable₂_primCode_eval.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Primrec₂.natPair.to_comp.comp
            (Primrec₂.natPair.to_comp.comp
              (Computable.snd.comp Computable.fst)
              (Computable.snd.comp (Computable.fst.comp Computable.fst)))
            Computable.snd)
        have hne0 : Primrec (fun n : ℕ ↦ decide (n ≠ 0)) :=
          (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide
        exact hne0.to_comp.comp hev
      exact isSigma_one_iff.2 ⟨b, computableIn_empty_iff.2 hb, fun _ ↦ by simp [b]⟩
    have hpi2 : InPi 2 (fun p : PrimCode × ℕ ↦
        ∀ x : ℕ, ∃ w : ℕ, p.1.eval (Nat.pair (Nat.pair x p.2) w) ≠ 0) :=
      isPi_succ_iff.2 ⟨_, hsig1, fun _ ↦ Iff.rfl⟩
    exact isSigma_succ_iff.2 ⟨_, hpi2, hchar⟩
  · intro Q hQ
    let cofConstPred : Stmt → ((ℕ × ℕ) × ℕ) → Bool := fun g p ↦
      decide (p.1.1 < p.1.2) || (execStmt p.2 g (State.initNat p.1.1)).isSome
    have hcofConstPred : Primrec₂ cofConstPred := by
      have hg : Primrec (fun u : Stmt × ((ℕ × ℕ) × ℕ) ↦ u.1) := Primrec.fst
      have hx : Primrec (fun u : Stmt × ((ℕ × ℕ) × ℕ) ↦ u.2.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
      have hM : Primrec (fun u : Stmt × ((ℕ × ℕ) × ℕ) ↦ u.2.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
      have hw : Primrec (fun u : Stmt × ((ℕ × ℕ) × ℕ) ↦ u.2.2) :=
        Primrec.snd.comp Primrec.snd
      exact Primrec.or.comp (Primrec.nat_lt.comp hx hM).decide
        (Primrec.option_isSome.comp
          (primrec_execStmt.comp (hw.pair (hg.pair (primrec_state_initNat.comp hx)))))
    obtain ⟨F, hF_prim, hF_spec⟩ := PrimCode.exists_primrec_family hcofConstPred
    have hred : ManyOneReducible COF_IMP SYNTH_const_sigma1_no_f := by
      refine ⟨F, hF_prim.to_comp, fun g ↦ ?_⟩
      rw [hchar (F g), cof_imp_iff_bddAbove]
      have heq : ∀ x M w, ((F g).eval (Nat.pair (Nat.pair x M) w) ≠ 0) ↔
          (x < M ∨ (execStmt w g (State.initNat x)).isSome = true) := fun x M w ↦ by
        have h := hF_spec g ((x, M), w)
        simpa [cofConstPred, encode_prod_val] using h
      simp only [heq]
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨b + 1, fun x ↦ ?_⟩
        by_cases hlt : x < b + 1
        · exact ⟨0, Or.inl hlt⟩
        · have hhalt : ImpHalts g x := by
            by_contra hnh; have := hb x hnh; omega
          obtain ⟨πg, hπg⟩ := hhalt
          obtain ⟨w, hw⟩ := evalStmt_iff_exists_execStmt.1 hπg
          exact ⟨w, Or.inr (by simp [hw])⟩
      · rintro ⟨M, hM⟩
        refine ⟨M, fun x hnh ↦ ?_⟩
        obtain ⟨w, hlt | hex⟩ := hM x
        · omega
        · obtain ⟨πg, hπg⟩ := Option.isSome_iff_exists.1 hex
          exact absurd ⟨πg, evalStmt_iff_exists_execStmt.2 ⟨w, hπg⟩⟩ hnh
    exact (sigmaComplete_three_cof_imp.2 Q hQ).trans hred

/-! ### Joint non-vacuity witnesses on concrete intended-domain objects -/

/-- Always-true specification `φ_⊤ := 1`. -/
@[expose]
def trueSpec : PrimSpec :=
  ⟨.comp .succ .zero⟩

/-- Always-false specification `φ_⊥ := 0`. -/
@[expose]
def falseSpec : PrimSpec :=
  ⟨.zero⟩

/-- Non-terminating `IMP` loop `while true do noop`. -/
@[expose]
def divergeStmt : Stmt :=
  .whileDo .tt Stmt.noop

private theorem not_evalStmt_divergeStmt (σ π : State) : ¬EvalStmt divergeStmt σ π := by
  intro h
  suffices ∀ s σ π, EvalStmt s σ π → s ≠ divergeStmt from this divergeStmt σ π h rfl
  intro s σ π hev
  induction hev with
  | assign _ _ _ | seq _ _ _ _ | ifTrue _ _ _ | ifFalse _ => intro heq; cases heq
  | whileFalse hb => intro heq; cases heq; simp at hb
  | whileTrue _ _ _ _ ih2 => intro heq; exact ih2 heq

/-- **Joint non-vacuity witnesses** confirming that every headline synthesis and index-set
decision problem in this formalization is non-trivially inhabited and has concrete negative
instances (eliminating any possibility of vacuous definitions). -/
theorem nonvacuity_witnesses :
    (SYNTH (gImp, trueSpec) ∧ ¬SYNTH (gImp, falseSpec)) ∧
    (SYNTH_IMP trueSpec ∧ ¬SYNTH_IMP falseSpec) ∧
    (SYNTH_fin ((gImp, trueSpec), [State.empty]) ∧
      ¬SYNTH_fin ((gImp, falseSpec), [State.empty])) ∧
    (SYNTH_lf (gConst, trueSpec) ∧ ¬SYNTH_lf (gConst, falseSpec)) ∧
    (SYNTH_part (gConst, trueSpec) ∧ ¬SYNTH_part (gConst, falseSpec)) ∧
    (COF_IMP Stmt.noop ∧ ¬COF_IMP divergeStmt) ∧
    (FIN_IMP divergeStmt ∧ ¬FIN_IMP Stmt.noop) ∧
    (TOT_IMP Stmt.noop ∧ ¬TOT_IMP divergeStmt) ∧
    (HALT_IMP (Stmt.noop, 0) ∧ ¬HALT_IMP (divergeStmt, 0)) := by
  have htrue : ∀ σ f π, trueSpec.holds σ f π := fun _ _ _ ↦ by
    simp [trueSpec, PrimSpec.holds_iff]
  have hfalse : ∀ σ f π, ¬falseSpec.holds σ f π := fun _ _ _ ↦ by
    simp [falseSpec, PrimSpec.holds_iff]
  have hnoop_halts : ∀ x, ImpHalts Stmt.noop x := fun x ↦ ⟨State.initNat x, evalStmt_noop _⟩
  have hdiv_nhalts : ∀ x, ¬ImpHalts divergeStmt x := fun x ⟨π, hπ⟩ ↦
    not_evalStmt_divergeStmt _ π hπ
  refine ⟨⟨⟨Stmt.noop, mem_gImp _, fun σ _ ↦ ⟨σ, evalStmt_noop σ, htrue _ _ _⟩⟩,
      fun ⟨_, _, hf⟩ ↦ by obtain ⟨π, -, h⟩ := hf State.empty trivial; exact hfalse _ _ _ h⟩,
    ⟨⟨Stmt.noop, mem_gImp _, fun σ _ ↦ ⟨σ, evalStmt_noop σ, htrue _ _ _⟩⟩,
      fun ⟨_, _, hf⟩ ↦ by obtain ⟨π, -, h⟩ := hf State.empty trivial; exact hfalse _ _ _ h⟩,
    ⟨⟨Stmt.noop, mem_gImp _, fun σ _ ↦ ⟨σ, evalStmt_noop σ, htrue _ _ _⟩⟩,
      fun ⟨_, _, hf⟩ ↦ by obtain ⟨π, -, h⟩ := hf State.empty (by simp); exact hfalse _ _ _ h⟩,
    ⟨⟨isLoopFree_gConst, .assign 0 .zero, mem_gConst_ofNat 0,
        fun σ _ ↦ ⟨σ.set 0 0, EvalStmt.assign 0 .zero σ, htrue _ _ _⟩⟩,
      fun ⟨_, _, _, hf⟩ ↦ by obtain ⟨π, -, h⟩ := hf State.empty trivial; exact hfalse _ _ _ h⟩,
    ⟨⟨.assign 0 .zero, mem_gConst_ofNat 0, fun _ _ _ _ ↦ htrue _ _ _⟩,
      fun ⟨f, hfm, hf⟩ ↦ by
        obtain ⟨M, hM⟩ := exists_const_of_mem_gConst hfm
        exact hfalse _ _ _ (hf State.empty trivial _ (hM State.empty))⟩,
    ⟨(cof_imp_iff_bddAbove _).2 ⟨0, fun x hnh ↦ absurd (hnoop_halts x) hnh⟩,
      fun h ↦ by
        obtain ⟨b, hb⟩ := (cof_imp_iff_bddAbove _).1 h
        have := hb (b + 1) (hdiv_nhalts _)
        omega⟩,
    ⟨(fin_imp_iff_bddAbove _).2 ⟨0, fun x hh ↦ absurd hh (hdiv_nhalts x)⟩,
      fun h ↦ by
        obtain ⟨b, hb⟩ := (fin_imp_iff_bddAbove _).1 h
        have := hb (b + 1) (hnoop_halts _)
        omega⟩,
    ⟨hnoop_halts, fun h ↦ hdiv_nhalts 0 (h 0)⟩,
    ⟨hnoop_halts 0, hdiv_nhalts 0⟩⟩

end Papers.arxiv_2405_16997
