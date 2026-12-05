module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19071.MixturesAndModels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Lower Bounds and Deterministic-vs-Randomized Minimax Comparison

This module formalizes under standard Lean axioms the comparison between randomized and
deterministic game values together with the randomized lower bounds for online bin stretching on
`m = 2`, `m = 3`, and `m = 4` bins from Lhomme, Catusse, and Brauner (`arXiv:2405.19071v1`).

## Main declarations

* `Papers.arxiv_2405_19071.RequestAnswerGame.randWorstCase_toBehavioral`,
  `Papers.arxiv_2405_19071.RequestAnswerGame.randGameValue_le_detGameValue_of_measurable`,
  `Papers.arxiv_2405_19071.RequestAnswerGame.randGameValue_le_detGameValue_of_countable`:
  deterministic-to-behavioral embedding identities and `randGameValue ≤ detGameValue` for general
  request-answer games.
* `Papers.arxiv_2405_19071.onlineBinStretchingGame_randGameValue_le_detGameValue`,
  `Papers.arxiv_2405_19071.onlineBinStretching_two_randGameValue_le_four_thirds`:
  unconditional inequality `(onlineBinStretchingGame m).randGameValue ≤
  (onlineBinStretchingGame m).detGameValue` for every `m ≥ 1` via step-indexed dyadic downward
  item quantization, specialized to `(onlineBinStretchingGame 2).randGameValue ≤ 4 / 3`.
* `Papers.arxiv_2405_19071.onlineBinStretching_two_not_isCompetitiveRand`,
  `Papers.arxiv_2405_19071.exists_hard_discretizedInstance_two_rand`,
  `Papers.arxiv_2405_19071.onlineBinStretching_two_rand_lower_bound`,
  `Papers.arxiv_2405_19071.onlineBinStretching_two_randGameValue_mem_Icc`:
  the `7 / 6` randomized lower bound for `m = 2` bins on granularity `g = 3` and the competitive
  interval `[7 / 6, 4 / 3]`.
* `Papers.arxiv_2405_19071.exists_hard_discretizedInstance_three_rand`,
  `Papers.arxiv_2405_19071.onlineBinStretching_three_not_isCompetitiveRand`,
  `Papers.arxiv_2405_19071.onlineBinStretching_three_rand_lower_bound`:
  the `19 / 16` randomized lower bound for `m = 3` bins on granularity `g = 4`.
* `Papers.arxiv_2405_19071.exists_hard_discretizedInstance_four_rand`,
  `Papers.arxiv_2405_19071.onlineBinStretching_four_not_isCompetitiveRand`,
  `Papers.arxiv_2405_19071.onlineBinStretching_four_rand_lower_bound`:
  the `11 / 9` randomized lower bound for `m = 4` bins on granularity `g = 3`.

## Source correspondence

* Section 2.1, Property 2.1 (`source_2.tex`, lines 199–201) & Section 2.2 (`source_2.tex`,
  lines 225–232): deterministic-vs-randomized minimax comparison and the `7 / 6` randomized lower
  bound for two bins.
* Section 4.1, Theorem 4.1 (`source_2.tex`, lines 646–660): discretized linear-programming lower
  bounds `7 / 6` (`m = 2`), `19 / 16` (`m = 3`), and `11 / 9` (`m = 4`).
* Appendix B (`source_2.tex`, lines 1170–1185): step-indexed dyadic downward quantization `T^δ`
  preserving unit-bin feasibility while bounding cumulative rounding loss.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_19071

open MeasureTheory

/-! ### Deterministic-to-Randomized Embedding and General Minimax Comparison -/

namespace RequestAnswerGame

/-- Embedding a measurable deterministic online algorithm into `BehavioralOnlineAlg` preserves its
worst-case payoff on every request-answer game. -/
@[simp, grind =]
theorem randWorstCase_toBehavioral {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : DetOnlineAlg Req Dec)
    (hmeas : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A.step h.prevReqs h.prevDecs h.currReq)) :
    G.randWorstCase (A.toBehavioral hmeas) = G.detWorstCase A := by
  change sSup ((fun I ↦ G.expectedPayoff (A.toBehavioral hmeas) I) '' G.instances) =
    sSup ((fun I ↦ G.payoff I (A.run I)) '' G.instances)
  simp

/-- Embedding a measurable deterministic online algorithm into `BehavioralOnlineAlg` preserves
`c`-competitiveness. -/
@[simp, grind =]
theorem isCompetitiveRand_toBehavioral_iff {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : DetOnlineAlg Req Dec)
    (hmeas : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A.step h.prevReqs h.prevDecs h.currReq))
    (c : ℝ) :
    G.IsCompetitiveRand (A.toBehavioral hmeas) c ↔ G.IsCompetitiveDet A c := by
  change (∀ I ∈ G.instances, G.expectedPayoff (A.toBehavioral hmeas) I ≤ c) ↔
    ∀ I ∈ G.instances, G.payoff I (A.run I) ≤ c
  simp

/-- The randomized minimax game value is bounded above by the deterministic worst-case payoff of
any measurable deterministic online algorithm. -/
theorem randGameValue_le_detWorstCase_of_measurable {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (G : RequestAnswerGame Req Dec) (A : DetOnlineAlg Req Dec)
    (hmeas : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A.step h.prevReqs h.prevDecs h.currReq))
    (hbdd : BddBelow (Set.range G.randWorstCase)) :
    G.randGameValue ≤ G.detWorstCase A :=
  (G.randGameValue_le_randWorstCase (A.toBehavioral hmeas) hbdd).trans_eq
    (G.randWorstCase_toBehavioral A hmeas)

/-- Whenever all deterministic online algorithms on `G` have measurable step histories, the
randomized minimax value is at most the deterministic minimax value. -/
theorem randGameValue_le_detGameValue_of_measurable {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Nonempty Dec]
    (G : RequestAnswerGame Req Dec)
    (hmeas : ∀ (A : DetOnlineAlg Req Dec) (i : ℕ),
      Measurable (fun h : StepHistory Req Dec i ↦ A.step h.prevReqs h.prevDecs h.currReq))
    (hbdd : BddBelow (Set.range G.randWorstCase)) :
    G.randGameValue ≤ G.detGameValue := by
  let A₀ : DetOnlineAlg Req Dec := ⟨fun _ _ _ ↦ Classical.arbitrary Dec⟩
  refine le_csInf ⟨G.detWorstCase A₀, A₀, rfl⟩ ?_
  rintro _ ⟨A, rfl⟩
  exact G.randGameValue_le_detWorstCase_of_measurable A (hmeas A) hbdd

private theorem measurable_of_finite_pi_prod {n₁ n₂ : ℕ} {α : Fin n₁ → Type*} {β γ : Type*}
    [∀ j, MeasurableSpace (α j)] [∀ j, Countable (α j)] [∀ j, MeasurableSingletonClass (α j)]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    (f : (∀ j : Fin n₁, α j) × (Fin n₂ → β) → γ) :
    Measurable f := by
  have hsing : MeasurableSingletonClass ((∀ j : Fin n₁, α j) × (Fin n₂ → β)) := ⟨by
    rintro ⟨c₁, c₂⟩
    have hc₁ : MeasurableSet ({c₁} : Set (∀ j : Fin n₁, α j)) := by
      have hEq : ({c₁} : Set _) = ⋂ j : Fin n₁, (fun x : ∀ j, α j ↦ x j) ⁻¹' {c₁ j} := by
        ext x; simp [funext_iff]
      exact hEq ▸ MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) (measurableSet_singleton _)
    have hc₂ : MeasurableSet ({c₂} : Set (Fin n₂ → β)) := by
      have hEq : ({c₂} : Set _) = ⋂ j : Fin n₂, (fun x : Fin n₂ → β ↦ x j) ⁻¹' {c₂ j} := by
        ext x; simp [funext_iff]
      exact hEq ▸ MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) (measurableSet_singleton _)
    have hprod : ({(c₁, c₂)} : Set _) = ({c₁} : Set _) ×ˢ ({c₂} : Set _) := by
      ext ⟨x₁, x₂⟩; simp
    exact hprod ▸ hc₁.prod hc₂⟩
  exact measurable_of_countable f

/-- On countable request and decision spaces with measurable singletons, the randomized minimax
value is at most the deterministic minimax value. -/
theorem randGameValue_le_detGameValue_of_countable {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    [Countable Req] [MeasurableSingletonClass Req]
    [Countable Dec] [MeasurableSingletonClass Dec] [Nonempty Dec]
    (G : RequestAnswerGame Req Dec)
    (hbdd : BddBelow (Set.range G.randWorstCase)) :
    G.randGameValue ≤ G.detGameValue :=
  G.randGameValue_le_detGameValue_of_measurable
    (fun _ _ ↦ measurable_of_finite_pi_prod _) hbdd

end RequestAnswerGame

/-! ### Unconditional `randGameValue ≤ detGameValue` for Online Bin Stretching -/

/-- Randomized worst-case payoffs on `onlineBinStretchingGame m` are bounded below by `0` for
every `m ≥ 1`. -/
theorem onlineBinStretchingGame_rand_bddBelow {m : ℕ} [NeZero m] :
    BddBelow (Set.range (onlineBinStretchingGame m).randWorstCase) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, rfl⟩
  have hnil : ([] : List ℝ) ∈ (onlineBinStretchingGame m).instances :=
    ⟨fun _ h ↦ absurd h (List.not_mem_nil), ⟨fun k ↦ Fin.elim0 k, fun _ ↦ by norm_num⟩⟩
  have h0_pt : ∀ ω : SampleStream,
      0 ≤ (onlineBinStretchingGame m).payoff [] (A.run [] ω) :=
    fun ω ↦ stretchingPayoff_nonneg hnil (A.run [] ω)
  have hint := integral_mono (integrable_const (0 : ℝ))
    ((onlineBinStretchingGame m).integrable_payoff_run A []) h0_pt
  have h0_exp : 0 ≤ (onlineBinStretchingGame m).expectedPayoff A [] := by
    simpa [RequestAnswerGame.expectedPayoff_def, integral_const, smul_eq_mul] using hint
  exact h0_exp.trans
    (le_csSup (onlineBinStretchingGame_rand_bddAbove A) ⟨[], hnil, rfl⟩)

/-- Stepwise finite threshold quantizer returning the largest index `c ≤ M` (scanned up to `n`)
satisfying `c ≤ M * x`. -/
private noncomputable def quantCodeAux (M : ℕ) (x : ℝ) : ℕ → Fin (M + 1)
  | 0 => ⟨0, Nat.zero_lt_succ M⟩
  | k + 1 =>
    if ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) * x then
      ⟨min (k + 1) M, Nat.lt_succ_of_le (min_le_right _ _)⟩
    else
      quantCodeAux M x k

private theorem measurable_quantCodeAux (M : ℕ) :
    ∀ n : ℕ, Measurable (fun x : ℝ ↦ quantCodeAux M x n)
  | 0 => measurable_const
  | k + 1 => by
    have hcond : MeasurableSet {x : ℝ | ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) * x} :=
      measurableSet_le measurable_const (measurable_const.mul measurable_id)
    exact Measurable.ite hcond measurable_const (measurable_quantCodeAux M k)

private theorem quantCodeAux_spec {M : ℕ} {x : ℝ} (hx₀ : 0 ≤ x) :
    ∀ {n : ℕ}, n ≤ M → (M : ℝ) * x < ((n + 1 : ℕ) : ℝ) →
      (((quantCodeAux M x n).1 : ℝ) ≤ (M : ℝ) * x ∧
        (M : ℝ) * x < ((quantCodeAux M x n).1 : ℝ) + 1)
  | 0, _, hlt => by
    simp only [quantCodeAux, Nat.cast_zero, zero_add]
    refine ⟨by positivity, ?_⟩
    simpa using hlt
  | k + 1, hkM, hlt => by
    simp only [quantCodeAux]
    split_ifs with hge
    · dsimp
      rw [Nat.min_eq_left hkM]
      refine ⟨hge, ?_⟩
      push_cast at hlt ⊢
      linarith
    · exact quantCodeAux_spec hx₀ (Nat.le_of_succ_le hkM) (lt_of_not_ge hge)

private noncomputable def quantCode (M : ℕ) (x : ℝ) : Fin (M + 1) :=
  quantCodeAux M x M

private noncomputable def dequantVal (M : ℕ) (c : Fin (M + 1)) : ℝ :=
  (c.1 : ℝ) / (M : ℝ)

private noncomputable def roundDyadicAt (n₀ k : ℕ) (x : ℝ) : ℝ :=
  dequantVal (2 ^ (n₀ + k + 1)) (quantCode (2 ^ (n₀ + k + 1)) x)

private theorem roundDyadicAt_bounds (n₀ k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ roundDyadicAt n₀ k x ∧ roundDyadicAt n₀ k x ≤ x ∧
      x - roundDyadicAt n₀ k x ≤ (1 : ℝ) / (2 : ℝ) ^ (n₀ + k + 1) := by
  let M : ℕ := 2 ^ (n₀ + k + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMx_lt : (M : ℝ) * x < ((M + 1 : ℕ) : ℝ) := by
    have hle : (M : ℝ) * x ≤ (M : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg M)
    push_cast
    linarith
  obtain ⟨hlo, hhi⟩ := quantCodeAux_spec hx.1 le_rfl hMx_lt
  change 0 ≤ ((quantCodeAux M x M).1 : ℝ) / (M : ℝ) ∧
    ((quantCodeAux M x M).1 : ℝ) / (M : ℝ) ≤ x ∧
    x - ((quantCodeAux M x M).1 : ℝ) / (M : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (n₀ + k + 1)
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ (n₀ + k + 1) := by simp [M]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_iff₀ hM_pos).mpr ?_, ?_⟩
  · linarith
  · rw [← hM_cast, sub_le_iff_le_add, ← add_div, le_div_iff₀ hM_pos]
    linarith

private noncomputable def roundDyadicSeq (n₀ s : ℕ) (I : List ℝ) : List ℝ :=
  List.ofFn (fun j : Fin I.length ↦ roundDyadicAt n₀ (s + j.1) I[j.1])

@[simp]
private theorem roundDyadicSeq_nil (n₀ s : ℕ) : roundDyadicSeq n₀ s [] = [] :=
  rfl

@[simp]
private theorem roundDyadicSeq_length (n₀ s : ℕ) (I : List ℝ) :
    (roundDyadicSeq n₀ s I).length = I.length := by
  simp [roundDyadicSeq]

private theorem roundDyadicSeq_cons (n₀ s : ℕ) (r : ℝ) (rest : List ℝ) :
    roundDyadicSeq n₀ s (r :: rest) =
      roundDyadicAt n₀ s r :: roundDyadicSeq n₀ (s + 1) rest := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    cases k with
    | zero => simp [roundDyadicSeq]
    | succ k =>
      simp [roundDyadicSeq, Nat.add_assoc, Nat.add_comm 1 k]

private theorem roundDyadicSeq_concat (n₀ s : ℕ) (I : List ℝ) (r : ℝ) :
    roundDyadicSeq n₀ s (I ++ [r]) =
      roundDyadicSeq n₀ s I ++ [roundDyadicAt n₀ (s + I.length) r] := by
  induction I generalizing s with
  | nil => simp [roundDyadicSeq]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, roundDyadicSeq_cons]
    rw [ih (s + 1)]
    simp [Nat.add_assoc, Nat.add_comm 1 xs.length]

/-- Step-quantized deterministic online algorithm running `A` on the downward dyadic-rounded
request stream `roundDyadicSeq n₀ 0 I`. -/
private noncomputable def quantizeDetAlg {m : ℕ} (n₀ : ℕ) (A : DetOnlineAlg ℝ (Fin m)) :
    DetOnlineAlg ℝ (Fin m) where
  step I_prev D_prev r :=
    A.step (roundDyadicSeq n₀ 0 I_prev) D_prev (roundDyadicAt n₀ I_prev.length r)

private theorem quantizeDetAlg_run {m : ℕ} (n₀ : ℕ) (A : DetOnlineAlg ℝ (Fin m)) (I : List ℝ) :
    (quantizeDetAlg n₀ A).run I = A.run (roundDyadicSeq n₀ 0 I) := by
  have hrunFrom : ∀ (I_prev : List ℝ) (D_prev : List (Fin m)) (J : List ℝ),
      (quantizeDetAlg n₀ A).runFrom I_prev D_prev J =
        A.runFrom (roundDyadicSeq n₀ 0 I_prev) D_prev (roundDyadicSeq n₀ I_prev.length J) := by
    intro I_prev D_prev J
    induction J generalizing I_prev D_prev with
    | nil => simp [roundDyadicSeq]
    | cons r rest ih =>
      simp only [DetOnlineAlg.runFrom_cons, roundDyadicSeq_cons]
      have hstep : (quantizeDetAlg n₀ A).step I_prev D_prev r =
          A.step (roundDyadicSeq n₀ 0 I_prev) D_prev (roundDyadicAt n₀ I_prev.length r) := rfl
      rw [hstep, ih (I_prev ++ [r]) _, roundDyadicSeq_concat]
      simp
  simpa [DetOnlineAlg.run_def] using hrunFrom [] [] I

private theorem measurable_quantizeDetAlg {m : ℕ} (n₀ : ℕ) (A : DetOnlineAlg ℝ (Fin m))
    (i : ℕ) :
    Measurable (fun h : StepHistory ℝ (Fin m) i ↦
      (quantizeDetAlg n₀ A).step h.prevReqs h.prevDecs h.currReq) := by
  let Code := (∀ j : Fin (i + 1), Fin (2 ^ (n₀ + j.1 + 1) + 1)) × (Fin i → Fin m)
  let encode : StepHistory ℝ (Fin m) i → Code :=
    fun h ↦ (fun j ↦ quantCode (2 ^ (n₀ + j.1 + 1)) (h.1 j), h.2)
  let decodeStep : Code → Fin m := fun c ↦
    let reqs : List ℝ :=
      List.ofFn (fun j : Fin i ↦ dequantVal (2 ^ (n₀ + j.1 + 1)) (c.1 j.castSucc))
    let decs : List (Fin m) := List.ofFn c.2
    let curr : ℝ := dequantVal (2 ^ (n₀ + i + 1)) (c.1 (Fin.last i))
    A.step reqs decs curr
  have heq : (fun h : StepHistory ℝ (Fin m) i ↦
      (quantizeDetAlg n₀ A).step h.prevReqs h.prevDecs h.currReq) = decodeStep ∘ encode := by
    funext h
    dsimp [quantizeDetAlg, decodeStep, encode]
    rw [StepHistory.prevReqs_def, StepHistory.prevDecs_def, StepHistory.currReq_def]
    have hreqs : roundDyadicSeq n₀ 0 (List.ofFn fun j : Fin i ↦ h.1 j.castSucc) =
        List.ofFn (fun j : Fin i ↦
          dequantVal (2 ^ (n₀ + j.1 + 1))
            (quantCode (2 ^ (n₀ + j.1 + 1)) (h.1 j.castSucc))) := by
      apply List.ext_getElem
      · simp
      · intro k _ _
        simp only [roundDyadicSeq, List.getElem_ofFn, zero_add]
        rfl
    have hlen_ofFn : (List.ofFn fun j : Fin i ↦ h.1 j.castSucc).length = i := List.length_ofFn
    rw [hreqs, hlen_ofFn]
    rfl
  have henc : Measurable encode := by
    refine (measurable_pi_iff.mpr fun j ↦ ?_).prodMk measurable_snd
    exact (measurable_quantCodeAux (2 ^ (n₀ + j.1 + 1)) _).comp
      ((measurable_pi_apply j).comp measurable_fst)
  rw [heq]
  exact (RequestAnswerGame.measurable_of_finite_pi_prod decodeStep).comp henc

private theorem sum_inv_two_pow_le_one (L : ℕ) :
    (∑ k : Fin L, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1)) ≤ 1 := by
  have hsum_eq : ∀ n : ℕ,
      (∑ k : Fin n, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1)) = 1 - (1 : ℝ) / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  rw [hsum_eq L]
  have hpos : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ L := by positivity
  linarith

private theorem fitsInUnitBins_roundDyadicSeq {m : ℕ} (n₀ : ℕ) {I : List ℝ}
    (hI : FitsInUnitBins m I) :
    FitsInUnitBins m (roundDyadicSeq n₀ 0 I) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    have hkI : k < I.length := by simpa using hk
    have hxI : I[k] ∈ Set.Icc (0 : ℝ) 1 := hI.mem_Icc (List.getElem_mem hkI)
    have hval : (roundDyadicSeq n₀ 0 I)[k] = roundDyadicAt n₀ k I[k] := by
      simp [roundDyadicSeq]
    rw [hval]
    exact (roundDyadicAt_bounds n₀ k hxI).1
  · obtain ⟨assign, hbin⟩ := hI.2
    let e : Fin (roundDyadicSeq n₀ 0 I).length → Fin I.length :=
      Fin.cast (roundDyadicSeq_length n₀ 0 I)
    refine ⟨fun k ↦ assign (e k), fun b ↦ ?_⟩
    have hle_sum :
        (∑ k : Fin (roundDyadicSeq n₀ 0 I).length,
          if assign (e k) = b then (roundDyadicSeq n₀ 0 I)[k.1] else 0) ≤
        ∑ k : Fin I.length, if assign k = b then I[k.1] else 0 := by
      have hbij :
          (∑ k : Fin (roundDyadicSeq n₀ 0 I).length,
            if assign (e k) = b then (roundDyadicSeq n₀ 0 I)[k.1] else 0) =
          ∑ k : Fin I.length, if assign k = b then roundDyadicAt n₀ k.1 I[k.1] else 0 := by
        refine Finset.sum_bij (fun k _ ↦ e k) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa [e] using congrArg Fin.val h))
          (fun k _ ↦ ⟨Fin.cast (roundDyadicSeq_length n₀ 0 I).symm k, Finset.mem_univ _,
            by simp [e]⟩)
          (fun k _ ↦ ?_)
        simp only [roundDyadicSeq, List.getElem_ofFn, zero_add]
        rfl
      rw [hbij]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs
      · exact (roundDyadicAt_bounds n₀ k.1 (hI.mem_Icc (List.getElem_mem k.2))).2.1
      · exact le_rfl
    exact hle_sum.trans (hbin b)

/-- Unconditional minimax inequality for online bin stretching: for every positive number of bins
`m ≥ 1`, the randomized minimax game value is at most the deterministic minimax game value. -/
theorem onlineBinStretchingGame_randGameValue_le_detGameValue {m : ℕ} [NeZero m] :
    (onlineBinStretchingGame m).randGameValue ≤ (onlineBinStretchingGame m).detGameValue := by
  let A₀ : DetOnlineAlg ℝ (Fin m) := ⟨fun _ _ _ ↦ 0⟩
  refine le_csInf ⟨(onlineBinStretchingGame m).detWorstCase A₀, A₀, rfl⟩ ?_
  rintro _ ⟨A, rfl⟩
  have hbddA : BddAbove
      ((fun I ↦ (onlineBinStretchingGame m).payoff I (A.run I)) ''
        (onlineBinStretchingGame m).instances) := by
    refine ⟨(m : ℝ), ?_⟩
    rintro _ ⟨I, hI, rfl⟩
    exact stretchingPayoff_le_bins hI (A.run I)
  have hstep_n₀ : ∀ n₀ : ℕ,
      (onlineBinStretchingGame m).randGameValue ≤
        (onlineBinStretchingGame m).detWorstCase A + (1 : ℝ) / (2 : ℝ) ^ n₀ := by
    intro n₀
    have hmeas := measurable_quantizeDetAlg n₀ A
    refine ((onlineBinStretchingGame m).randGameValue_le_detWorstCase_of_measurable
      (quantizeDetAlg n₀ A) hmeas onlineBinStretchingGame_rand_bddBelow).trans ?_
    have hnil : ([] : List ℝ) ∈ (onlineBinStretchingGame m).instances :=
      ⟨fun _ h ↦ absurd h (List.not_mem_nil), ⟨fun k ↦ Fin.elim0 k, fun _ ↦ by norm_num⟩⟩
    refine (onlineBinStretchingGame m).detWorstCase_le (quantizeDetAlg n₀ A) ⟨[], hnil⟩ ?_
    intro I hI
    let I' := roundDyadicSeq n₀ 0 I
    have hI' : FitsInUnitBins m I' := fitsInUnitBins_roundDyadicSeq n₀ hI
    have hpayI' : stretchingPayoff m I' (A.run I') ≤
        (onlineBinStretchingGame m).detWorstCase A :=
      le_csSup hbddA ⟨I', hI', rfl⟩
    rw [onlineBinStretchingGame_payoff, quantizeDetAlg_run]
    refine stretchingPayoff_le fun b ↦ ?_
    let D := A.run I'
    have hlenD : D.length = I.length := by
      rw [DetOnlineAlg.run_length, roundDyadicSeq_length]
    have hlenD' : D.length = I'.length := DetOnlineAlg.run_length A I'
    have hload_diff : binLoad I D b - binLoad I' D b ≤ (1 : ℝ) / (2 : ℝ) ^ n₀ := by
      have hmin₁ : min I.length D.length = I.length := by omega
      have hmin₂ : min I'.length D.length = I.length := by
        rw [roundDyadicSeq_length]
        omega
      have hb₁ : binLoad I D b =
          ∑ k : Fin I.length, if D[k.1]'(by omega) = b then I[k.1] else 0 := by
        rw [binLoad_def]
        refine Finset.sum_bij (fun k _ ↦ Fin.cast hmin₁ k) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨Fin.cast hmin₁.symm k, Finset.mem_univ _, by simp⟩)
          (fun _ _ ↦ rfl)
      have hb₂ : binLoad I' D b =
          ∑ k : Fin I.length,
            if D[k.1]'(by omega) = b then roundDyadicAt n₀ k.1 I[k.1] else 0 := by
        rw [binLoad_def]
        refine Finset.sum_bij (fun k _ ↦ Fin.cast hmin₂ k) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨Fin.cast hmin₂.symm k, Finset.mem_univ _, by simp⟩)
          (fun k _ ↦ ?_)
        simp only [I', roundDyadicSeq, List.getElem_ofFn, zero_add]
        rfl
      rw [hb₁, hb₂, ← Finset.sum_sub_distrib]
      have hle_err :
          (∑ k : Fin I.length,
            ((if D[k.1]'(by omega) = b then I[k.1] else 0) -
              (if D[k.1]'(by omega) = b then roundDyadicAt n₀ k.1 I[k.1] else 0))) ≤
          ∑ k : Fin I.length, (1 : ℝ) / (2 : ℝ) ^ (n₀ + k.1 + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs
        · exact (roundDyadicAt_bounds n₀ k.1 (hI.mem_Icc (List.getElem_mem k.2))).2.2
        · rw [sub_zero]
          positivity
      have hfactor :
          (∑ k : Fin I.length, (1 : ℝ) / (2 : ℝ) ^ (n₀ + k.1 + 1)) =
            ((1 : ℝ) / (2 : ℝ) ^ n₀) *
              ∑ k : Fin I.length, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_add]
        ring
      calc
        (∑ k : Fin I.length,
            ((if D[k.1]'(by omega) = b then I[k.1] else 0) -
              (if D[k.1]'(by omega) = b then roundDyadicAt n₀ k.1 I[k.1] else 0)))
          ≤ ((1 : ℝ) / (2 : ℝ) ^ n₀) *
              ∑ k : Fin I.length, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1) := hfactor ▸ hle_err
        _ ≤ ((1 : ℝ) / (2 : ℝ) ^ n₀) * 1 :=
            mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_one I.length) (by positivity)
        _ = (1 : ℝ) / (2 : ℝ) ^ n₀ := mul_one _
    have hloadI' : binLoad I' D b ≤ (onlineBinStretchingGame m).detWorstCase A :=
      (binLoad_le_stretchingPayoff I' D b).trans hpayI'
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / ε)
  have htwo : (n₀ : ℝ) < (2 : ℝ) ^ n₀ := by
    exact_mod_cast Nat.lt_two_pow_self
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
  have herr_le : (1 : ℝ) / (2 : ℝ) ^ n₀ ≤ ε := by
    rw [div_le_iff₀ hpow_pos]
    have h1 : 1 < ε * (n₀ : ℝ) := (div_lt_iff₀' hε).mp hn₀
    have h2 : ε * (n₀ : ℝ) < ε * (2 : ℝ) ^ n₀ := mul_lt_mul_of_pos_left htwo hε
    linarith
  exact (hstep_n₀ n₀).trans (add_le_add_right herr_le _)

/-- The randomized minimax game value of 2-bin online bin stretching is at most `4 / 3`. -/
theorem onlineBinStretching_two_randGameValue_le_four_thirds :
    (onlineBinStretchingGame 2).randGameValue ≤ 4 / 3 :=
  onlineBinStretchingGame_randGameValue_le_detGameValue.trans_eq
    detGameValue_onlineBinStretching_two_eq_four_thirds

/-! ### Reusable Discretized Adversarial Request-Trie Engine -/

/-- Scales an integer numerator sequence `seq` by granularity `g` into item sizes `k / g`. -/
private noncomputable def scaleItems (g : ℕ) (seq : List ℕ) : List ℝ :=
  seq.map (fun x : ℕ ↦ (x : ℝ) / (g : ℝ))

@[simp]
private theorem scaleItems_nil (g : ℕ) : scaleItems g [] = [] :=
  rfl

@[simp]
private theorem scaleItems_length (g : ℕ) (seq : List ℕ) :
    (scaleItems g seq).length = seq.length := by
  simp [scaleItems]

@[simp]
private theorem getElem_scaleItems (g : ℕ) (seq : List ℕ) (i : ℕ)
    (hi : i < (scaleItems g seq).length) :
    (scaleItems g seq)[i]'hi = (seq[i]'(by simpa using hi) : ℝ) / (g : ℝ) := by
  simp [scaleItems]

private theorem scaleItems_append (g : ℕ) (s₁ s₂ : List ℕ) :
    scaleItems g (s₁ ++ s₂) = scaleItems g s₁ ++ scaleItems g s₂ := by
  simp [scaleItems]

/-- Integer numerator sum placed into bin `b` by decision sequence `D` on integer sequence `seq`. -/
private def intBinLoad {m : ℕ} (seq : List ℕ) (D : List (Fin m)) (b : Fin m) : ℕ :=
  ∑ k : Fin (min seq.length D.length),
    if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
      seq[k.1]'(lt_of_lt_of_le k.2 (min_le_left _ _))
    else 0

@[simp]
private theorem intBinLoad_nil {m : ℕ} (b : Fin m) :
    intBinLoad ([] : List ℕ) ([] : List (Fin m)) b = 0 := by
  simp [intBinLoad]

private theorem binLoad_scaleItems {m : ℕ} (g : ℕ) (seq : List ℕ) (D : List (Fin m))
    (b : Fin m) :
    binLoad (scaleItems g seq) D b = (intBinLoad seq D b : ℝ) / (g : ℝ) := by
  rw [binLoad_def, intBinLoad]
  have hmin : min (scaleItems g seq).length D.length = min seq.length D.length := by simp
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_bij (fun k _ ↦ Fin.cast hmin k) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ ↦ ⟨Fin.cast hmin.symm k, Finset.mem_univ _, by simp⟩)
    (fun k _ ↦ ?_)
  simp only [getElem_scaleItems, Fin.val_cast]
  split_ifs <;> simp

private theorem intBinLoad_concat {m : ℕ} (seq : List ℕ) (D : List (Fin m))
    (hlen : D.length = seq.length) (x : ℕ) (d b : Fin m) :
    intBinLoad (seq ++ [x]) (D ++ [d]) b =
      intBinLoad seq D b + (if d = b then x else 0) := by
  rw [intBinLoad, intBinLoad]
  have hm₁ : min (seq ++ [x]).length (D ++ [d]).length = seq.length + 1 := by
    simp [hlen]
  have hm₂ : min seq.length D.length = seq.length := by omega
  let e₁ : Fin (min (seq ++ [x]).length (D ++ [d]).length) ≃ Fin (seq.length + 1) :=
    Fin.castOrderIso hm₁ |>.toEquiv
  let e₂ : Fin (min seq.length D.length) ≃ Fin seq.length :=
    Fin.castOrderIso hm₂ |>.toEquiv
  have hs₁ :
      (∑ k : Fin (min (seq ++ [x]).length (D ++ [d]).length),
        if (D ++ [d])[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
          (seq ++ [x])[k.1]'(lt_of_lt_of_le k.2 (min_le_left _ _))
        else 0) =
      ∑ k : Fin (seq.length + 1),
        if (D ++ [d])[k.1]'(by simp [hlen]; omega) = b then
          (seq ++ [x])[k.1]'(by simp; omega)
        else 0 :=
    Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl
  have hs₂ :
      (∑ k : Fin (min seq.length D.length),
        if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
          seq[k.1]'(lt_of_lt_of_le k.2 (min_le_left _ _))
        else 0) =
      ∑ k : Fin seq.length, if D[k.1]'(by omega) = b then seq[k.1] else 0 :=
    Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl
  rw [hs₁, hs₂, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkD : k.1 < D.length := by omega
    simp [Fin.val_castSucc, List.getElem_append_left k.2, List.getElem_append_left hkD]
  · simp [Fin.val_last, hlen]

private theorem intBinLoad_le_append {m : ℕ} (seq₁ seq₂ : List ℕ) (D₁ D₂ : List (Fin m))
    (hlen₁ : D₁.length = seq₁.length) (hlen₂ : D₂.length = seq₂.length) (b : Fin m) :
    intBinLoad seq₁ D₁ b ≤ intBinLoad (seq₁ ++ seq₂) (D₁ ++ D₂) b := by
  induction seq₂ using List.reverseRecOn generalizing D₂ with
  | nil =>
    have hD₂ : D₂ = [] := List.eq_nil_of_length_eq_zero hlen₂
    subst hD₂
    simp
  | append_singleton xs x ih =>
    have hD₂_split : D₂ = D₂.take xs.length ++ [D₂[xs.length]'(by simp at hlen₂; omega)] := by
      have hlen' : D₂.length = xs.length + 1 := by simpa using hlen₂
      conv_lhs => rw [← List.take_append_drop xs.length D₂]
      congr 1
      apply List.ext_getElem
      · simp [hlen']
      · intro k hk _
        have hk0 : k = 0 := by simp [hlen'] at hk; omega
        subst hk0
        simp
    rw [hD₂_split, ← List.append_assoc, ← List.append_assoc]
    have htake_len : (D₂.take xs.length).length = xs.length :=
      List.length_take_of_le (by simp at hlen₂; omega)
    have hstep := intBinLoad_concat (seq₁ ++ xs) (D₁ ++ D₂.take xs.length)
      (by simp [hlen₁, htake_len]) x (D₂[xs.length]'(by simp at hlen₂; omega)) b
    rw [hstep]
    exact (ih (D₂.take xs.length) htake_len).trans (Nat.le_add_right _ _)

private theorem scaleItems_mem_discretizedInstances {m g : ℕ} (hg : 0 < g)
    (seq : List ℕ) (assign : List (Fin m)) (hlen : assign.length = seq.length)
    (hpack : ∀ b : Fin m, intBinLoad seq assign b ≤ g) :
    scaleItems g seq ∈ DiscretizedInstances m g := by
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rw [scaleItems, List.mem_map] at hy
    obtain ⟨k, _, rfl⟩ := hy
    positivity
  · have hbound : ∀ k : Fin (scaleItems g seq).length, k.1 < assign.length := by
      intro k
      have hk : k.1 < seq.length := k.2.trans_eq (scaleItems_length g seq)
      omega
    refine ⟨fun k ↦ assign[k.1]'(hbound k), fun b ↦ ?_⟩
    have hsum_eq :
        (∑ k : Fin (scaleItems g seq).length,
          if assign[k.1]'(hbound k) = b then (scaleItems g seq)[k.1] else 0) =
        binLoad (scaleItems g seq) assign b := by
      rw [binLoad_def]
      have hmin : min (scaleItems g seq).length assign.length = (scaleItems g seq).length := by
        simp [hlen]
      refine Finset.sum_bij (fun k _ ↦ Fin.cast hmin.symm k) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨Fin.cast hmin k, Finset.mem_univ _, by simp⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq, binLoad_scaleItems, div_le_one hgR]
    exact_mod_cast hpack b
  · intro y hy
    rw [scaleItems, List.mem_map] at hy
    obtain ⟨k, _, rfl⟩ := hy
    exact ⟨k, rfl⟩

/-- Finite adversarial request trie with weighted leaves carrying offline `Fin m` packings. -/
private inductive AdvTrie (m : ℕ) : Type where
  | leaf (weight : ℕ) (offlineAssign : List (Fin m)) : AdvTrie m
  | branch (children : List (ℕ × AdvTrie m)) : AdvTrie m

private def AdvTrie.path {m : ℕ} : List ℕ → AdvTrie m → AdvTrie m
  | [], t => t
  | x :: xs, t => .branch [(x, AdvTrie.path xs t)]

private def AdvTrie.totalWeight {m : ℕ} : AdvTrie m → ℕ
  | .leaf w _ => w
  | .branch children => go children
where
  go : List (ℕ × AdvTrie m) → ℕ
    | [] => 0
    | (_, sub) :: rest => sub.totalWeight + go rest

private def AdvTrie.valid {m : ℕ} (g : ℕ) : List ℕ → AdvTrie m → Bool
  | pref, .leaf _ assign =>
    (assign.length == pref.length) &&
      (List.finRange m).all fun b ↦ decide (intBinLoad pref assign b ≤ g)
  | pref, .branch children => go pref children
where
  go : List ℕ → List (ℕ × AdvTrie m) → Bool
    | _, [] => true
    | pref, (x, sub) :: rest => sub.valid g (pref ++ [x]) && go pref rest

private def maxLoadList : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxLoadList xs)

private def minList : List ℕ → ℕ
  | [] => 0
  | [v] => v
  | v :: u :: rest => min v (minList (u :: rest))

private theorem minList_le_of_mem {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → minList l ≤ x
  | [], h => absurd h List.not_mem_nil
  | [v], h => by
    rcases List.mem_singleton.mp h with rfl
    exact le_rfl
  | v :: u :: rest, h => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (minList_le_of_mem hrest)

private def getLoad {m : ℕ} (loads : List ℕ) (b : Fin m) : ℕ :=
  loads.getD b.1 0

private def canonBin {m : ℕ} (loads : List ℕ) (b : Fin m) : Fin m :=
  ((List.finRange m).find? fun b' ↦ getLoad loads b' == getLoad loads b).getD b

private def repBins (m : ℕ) (loads : List ℕ) : List (Fin m) :=
  (List.finRange m).filter fun b ↦ canonBin loads b == b

private theorem getLoad_eq_getElem {m : ℕ} (loads : List ℕ) (hlen : loads.length = m)
    (b : Fin m) :
    getLoad loads b = loads[b.1]'(b.2.trans_eq hlen.symm) := by
  rw [getLoad, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (b.2.trans_eq hlen.symm), Option.getD_some]

private theorem getLoad_canonBin {m : ℕ} (loads : List ℕ) (b : Fin m) :
    getLoad loads (canonBin loads b) = getLoad loads b := by
  rw [canonBin]
  cases hfind : (List.finRange m).find? (fun b' ↦ getLoad loads b' == getLoad loads b) with
  | none =>
    have hall := List.find?_eq_none.mp hfind b (List.mem_finRange b)
    simp at hall
  | some b₀ =>
    have hb₀ := List.find?_some hfind
    simpa using hb₀

private theorem canonBin_mem_repBins {m : ℕ} (loads : List ℕ) (b : Fin m) :
    canonBin loads b ∈ repBins m loads := by
  rw [repBins, List.mem_filter]
  refine ⟨List.mem_finRange _, ?_⟩
  have hload := getLoad_canonBin loads b
  have hpred : (fun b' : Fin m ↦ getLoad loads b' == getLoad loads (canonBin loads b)) =
      (fun b' : Fin m ↦ getLoad loads b' == getLoad loads b) := by
    funext b'
    rw [hload]
  rw [beq_iff_eq]
  conv_lhs => rw [canonBin]
  rw [hpred]
  conv_rhs => rw [canonBin]
  cases hfind : (List.finRange m).find? (fun b' ↦ getLoad loads b' == getLoad loads b) with
  | none =>
    have hall := List.find?_eq_none.mp hfind b (List.mem_finRange b)
    simp at hall
  | some _ => rfl

private theorem exists_getLoad_eq_maxLoadList {m : ℕ} [NeZero m] (loads : List ℕ)
    (hlen : loads.length = m) :
    ∃ b : Fin m, getLoad loads b = maxLoadList loads := by
  have haux : ∀ l : List ℕ, l ≠ [] → ∃ idx : Fin l.length, l[idx.1] = maxLoadList l := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _
      cases xs with
      | nil =>
        refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        simp [maxLoadList]
      | cons y ys =>
        rcases le_total x (maxLoadList (y :: ys)) with hle | hge
        · obtain ⟨idx, hidx⟩ := ih (List.cons_ne_nil y ys)
          refine ⟨idx.succ, ?_⟩
          change (y :: ys)[idx.1] = max x (maxLoadList (y :: ys))
          rw [Nat.max_eq_right hle, hidx]
        · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
          change x = max x (maxLoadList (y :: ys))
          exact (Nat.max_eq_left hge).symm
  have hne : loads ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    exact NeZero.ne m hlen.symm
  obtain ⟨idx, hidx⟩ := haux loads hne
  refine ⟨Fin.cast hlen idx, ?_⟩
  rw [getLoad_eq_getElem loads hlen]
  exact hidx

private theorem getLoad_set_swap {m : ℕ} (loads : List ℕ) (hlen : loads.length = m)
    (b₀ b₁ : Fin m) (heq : getLoad loads b₀ = getLoad loads b₁) (x : ℕ) (k : Fin m) :
    getLoad (loads.set b₀.1 (getLoad loads b₀ + x)) (Equiv.swap b₀ b₁ k) =
      if k = b₁ then getLoad loads b₁ + x else getLoad loads k := by
  have hget_set : ∀ j : Fin m,
      getLoad (loads.set b₀.1 (getLoad loads b₀ + x)) j =
        if j = b₀ then getLoad loads b₀ + x else getLoad loads j := by
    intro j
    rw [getLoad_eq_getElem _ (by simp [hlen]), getLoad_eq_getElem loads hlen,
      getLoad_eq_getElem loads hlen, List.getElem_set]
    by_cases hjb : b₀.1 = j.1
    · have hjb' : j = b₀ := Fin.ext hjb.symm
      simp [hjb, hjb']
    · have hjb' : j ≠ b₀ := fun h ↦ hjb (congrArg Fin.val h).symm
      simp [hjb, hjb']
  rw [hget_set]
  by_cases hk₁ : k = b₁
  · rw [hk₁, Equiv.swap_apply_right, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), heq]
  · by_cases hk₀ : k = b₀
    · have hne : b₁ ≠ b₀ := fun h ↦ hk₁ (hk₀.trans h.symm)
      rw [hk₀, Equiv.swap_apply_left, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hk₁ (hk₀.trans h)), heq]
    · rw [Equiv.swap_apply_of_ne_of_ne hk₀ hk₁,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hk₀ h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hk₁ h)]

/-- Symmetry-pruned exact minimum integer score on `AdvTrie m` with cap `cap`. -/
private def AdvTrie.minScore {m : ℕ} (cap : ℕ) : AdvTrie m → List ℕ → ℕ
  | t, loads =>
    if cap ≤ maxLoadList loads then
      t.totalWeight * cap
    else
      match t with
      | .leaf w _ => w * maxLoadList loads
      | .branch children => go children loads
where
  go : List (ℕ × AdvTrie m) → List ℕ → ℕ
    | [], _ => 0
    | (x, sub) :: rest, loads =>
      let stepScores := (repBins m loads).map fun b ↦
        sub.minScore cap (loads.set b.1 (getLoad loads b + x))
      minList stepScores + go rest loads

/-- Weighted stretching-payoff sum of deterministic algorithm `A` across all leaves of `t`. -/
private noncomputable def AdvTrie.detPayoffSum {m : ℕ} (g : ℕ)
    (A : DetOnlineAlg ℝ (Fin m)) : List ℕ → AdvTrie m → ℝ
  | pref, .leaf w _ =>
    (w : ℝ) * stretchingPayoff m (scaleItems g pref) (A.run (scaleItems g pref))
  | pref, .branch children => go pref children
where
  go : List ℕ → List (ℕ × AdvTrie m) → ℝ
    | _, [] => 0
    | pref, (x, sub) :: rest =>
      sub.detPayoffSum g A (pref ++ [x]) + go pref rest

/-- Weighted expected stretching-payoff sum of behavioral algorithm `B` across all leaves of `t`. -/
private noncomputable def AdvTrie.expectedPayoffSum {m : ℕ} (g : ℕ)
    (B : BehavioralOnlineAlg ℝ (Fin m)) : List ℕ → AdvTrie m → ℝ
  | pref, .leaf w _ =>
    (w : ℝ) * (onlineBinStretchingGame m).expectedPayoff B (scaleItems g pref)
  | pref, .branch children => go pref children
where
  go : List ℕ → List (ℕ × AdvTrie m) → ℝ
    | _, [] => 0
    | pref, (x, sub) :: rest =>
      sub.expectedPayoffSum g B (pref ++ [x]) + go pref rest

private theorem AdvTrie.lowerBound_leaf_of_prefix_load {m : ℕ} [NeZero m] {g : ℕ} (hg : 0 < g)
    (A : DetOnlineAlg ℝ (Fin m)) (b : Fin m) (c : ℕ) :
    ∀ (pref : List ℕ) (t : AdvTrie m),
      c ≤ intBinLoad pref (A.run (scaleItems g pref)) b →
      ((t.totalWeight * c : ℕ) : ℝ) / (g : ℝ) ≤ t.detPayoffSum g A pref
  | pref, .leaf w _, hload => by
    have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
    have hbin : (c : ℝ) / (g : ℝ) ≤
        binLoad (scaleItems g pref) (A.run (scaleItems g pref)) b := by
      rw [binLoad_scaleItems]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hload) hgR.le
    have hpay : (c : ℝ) / (g : ℝ) ≤
        stretchingPayoff m (scaleItems g pref) (A.run (scaleItems g pref)) :=
      hbin.trans (binLoad_le_stretchingPayoff _ _ b)
    dsimp [AdvTrie.totalWeight, AdvTrie.detPayoffSum]
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg w)
  | pref, .branch children, hload => by
    dsimp [AdvTrie.totalWeight, AdvTrie.detPayoffSum]
    exact go_le pref children hload
where
  go_le : ∀ (pref : List ℕ) (children : List (ℕ × AdvTrie m)),
      c ≤ intBinLoad pref (A.run (scaleItems g pref)) b →
      ((AdvTrie.totalWeight.go children * c : ℕ) : ℝ) / (g : ℝ) ≤
        AdvTrie.detPayoffSum.go g A pref children
    | _, [], _ => by simp [AdvTrie.totalWeight.go, AdvTrie.detPayoffSum.go]
    | pref, (x, sub) :: rest, hload => by
      dsimp [AdvTrie.totalWeight.go, AdvTrie.detPayoffSum.go]
      have hload_next : c ≤ intBinLoad (pref ++ [x]) (A.run (scaleItems g (pref ++ [x]))) b := by
        rw [scaleItems_append, DetOnlineAlg.run_append]
        exact hload.trans (intBinLoad_le_append pref [x] _ _
          (by simp) (by simp) b)
      have h₁ := AdvTrie.lowerBound_leaf_of_prefix_load hg A b c (pref ++ [x]) sub hload_next
      have h₂ := go_le pref rest hload
      push_cast at h₁ h₂ ⊢
      rw [add_mul, add_div]
      linarith

private theorem AdvTrie.minScore_le_detPayoffSum {m : ℕ} [NeZero m] {g : ℕ} (hg : 0 < g)
    (cap : ℕ) (A : DetOnlineAlg ℝ (Fin m)) :
    ∀ (t : AdvTrie m) (pref loads : List ℕ) (σ : Equiv.Perm (Fin m)),
      loads.length = m →
      (∀ b : Fin m, intBinLoad pref (A.run (scaleItems g pref)) b = getLoad loads (σ b)) →
      ((t.minScore cap loads : ℝ) / (g : ℝ)) ≤ t.detPayoffSum g A pref
  | t, pref, loads, σ, hlen, hloads => by
    rw [AdvTrie.minScore.eq_def]
    dsimp only
    split_ifs with hcap
    · obtain ⟨b₀, hb₀⟩ := exists_getLoad_eq_maxLoadList loads hlen
      have hreal : cap ≤ intBinLoad pref (A.run (scaleItems g pref)) (σ.symm b₀) := by
        rw [hloads (σ.symm b₀), Equiv.apply_symm_apply, hb₀]
        exact hcap
      exact AdvTrie.lowerBound_leaf_of_prefix_load hg A (σ.symm b₀) cap pref t hreal
    · cases t with
      | leaf w _ =>
        obtain ⟨b₀, hb₀⟩ := exists_getLoad_eq_maxLoadList loads hlen
        have hreal : maxLoadList loads ≤
            intBinLoad pref (A.run (scaleItems g pref)) (σ.symm b₀) := by
          rw [hloads (σ.symm b₀), Equiv.apply_symm_apply, hb₀]
        exact AdvTrie.lowerBound_leaf_of_prefix_load hg A (σ.symm b₀) (maxLoadList loads)
          pref (.leaf w []) hreal
      | branch children =>
        dsimp [AdvTrie.detPayoffSum]
        exact go_le children pref loads σ hlen hloads
where
  go_le : ∀ (children : List (ℕ × AdvTrie m)) (pref loads : List ℕ) (σ : Equiv.Perm (Fin m)),
      loads.length = m →
      (∀ b : Fin m, intBinLoad pref (A.run (scaleItems g pref)) b = getLoad loads (σ b)) →
      ((AdvTrie.minScore.go cap children loads : ℝ) / (g : ℝ)) ≤
        AdvTrie.detPayoffSum.go g A pref children
    | [], _, _, _, _, _ => by simp [AdvTrie.minScore.go, AdvTrie.detPayoffSum.go]
    | (x, sub) :: rest, pref, loads, σ, hlen, hloads => by
      dsimp [AdvTrie.minScore.go, AdvTrie.detPayoffSum.go]
      let b_real : Fin m := A.step (scaleItems g pref) (A.run (scaleItems g pref))
        ((x : ℝ) / (g : ℝ))
      let b₁ : Fin m := σ b_real
      let b₀ : Fin m := canonBin loads b₁
      have hb₀_mem : b₀ ∈ repBins m loads := canonBin_mem_repBins loads b₁
      have hb₀_eq : getLoad loads b₀ = getLoad loads b₁ := getLoad_canonBin loads b₁
      let loads' : List ℕ := loads.set b₀.1 (getLoad loads b₀ + x)
      let σ' : Equiv.Perm (Fin m) := σ.trans (Equiv.swap b₀ b₁)
      have hlen' : loads'.length = m := by simp [loads', hlen]
      have hloads' : ∀ b : Fin m,
          intBinLoad (pref ++ [x]) (A.run (scaleItems g (pref ++ [x]))) b =
            getLoad loads' (σ' b) := by
        intro b
        have hrun_next : A.run (scaleItems g (pref ++ [x])) =
            A.run (scaleItems g pref) ++ [b_real] := by
          rw [scaleItems_append]
          exact A.run_concat (scaleItems g pref) ((x : ℝ) / (g : ℝ))
        rw [hrun_next, intBinLoad_concat pref _ (by simp) x b_real b, hloads b]
        have hswap := getLoad_set_swap loads hlen b₀ b₁ hb₀_eq x (σ b)
        dsimp [loads', σ']
        rw [hswap]
        have hiff : (σ b = b₁) ↔ (b_real = b) := by
          dsimp [b₁]
          exact ⟨fun h ↦ (σ.injective h).symm, fun h ↦ congrArg σ h.symm⟩
        by_cases hb : b_real = b
        · rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hb),
            ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad (hiff.mpr hb)), hiff.mpr hb]
        · rw [ite_eq_right_iff.mpr fun hbad ↦ False.elim (hb hbad),
            ite_eq_right_iff.mpr fun hbad ↦ False.elim (hb (hiff.mp hbad)), add_zero]
      have hsub := AdvTrie.minScore_le_detPayoffSum hg cap A sub (pref ++ [x]) loads' σ'
        hlen' hloads'
      have hmem_map : sub.minScore cap loads' ∈
          (repBins m loads).map (fun b ↦
            sub.minScore cap (loads.set b.1 (getLoad loads b + x))) :=
        List.mem_map.mpr ⟨b₀, hb₀_mem, rfl⟩
      have hmin : minList ((repBins m loads).map (fun b ↦
          sub.minScore cap (loads.set b.1 (getLoad loads b + x)))) ≤ sub.minScore cap loads' :=
        minList_le_of_mem hmem_map
      have hminR : ((minList ((repBins m loads).map (fun b ↦
          sub.minScore cap (loads.set b.1 (getLoad loads b + x)))) : ℝ) / (g : ℝ)) ≤
            sub.detPayoffSum g A (pref ++ [x]) := by
        have hgR : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
        exact (div_le_div_of_nonneg_right (by exact_mod_cast hmin) hgR).trans hsub
      have hrest := go_le rest pref loads σ hlen hloads
      push_cast
      rw [add_div]
      linarith

private theorem AdvTrie.integrable_detPayoffSum {m : ℕ} (g : ℕ)
    (B : BehavioralOnlineAlg ℝ (Fin m)) :
    ∀ (t : AdvTrie m) (pref : List ℕ),
      Integrable (fun ω ↦ t.detPayoffSum g (B.toDetAt ω) pref) sampleStreamMeasure
  | .leaf w _, pref => by
    dsimp [AdvTrie.detPayoffSum]
    have hfun : (fun ω : SampleStream ↦
        (w : ℝ) * stretchingPayoff m (scaleItems g pref)
          ((B.toDetAt ω).run (scaleItems g pref))) =
        fun ω : SampleStream ↦
          (w : ℝ) * (onlineBinStretchingGame m).payoff (scaleItems g pref)
            (B.run (scaleItems g pref) ω) := by
      funext ω
      simp [BehavioralOnlineAlg.toDetAt_run]
    rw [hfun]
    exact ((onlineBinStretchingGame m).integrable_payoff_run B (scaleItems g pref)).const_mul _
  | .branch children, pref => go_int children pref
where
  go_int : ∀ (children : List (ℕ × AdvTrie m)) (pref : List ℕ),
      Integrable (fun ω ↦ AdvTrie.detPayoffSum.go g (B.toDetAt ω) pref children)
        sampleStreamMeasure
    | [], _ => by
      dsimp [AdvTrie.detPayoffSum.go]
      exact integrable_const 0
    | (x, sub) :: rest, pref => by
      dsimp [AdvTrie.detPayoffSum.go]
      exact (AdvTrie.integrable_detPayoffSum g B sub (pref ++ [x])).add (go_int rest pref)

private theorem AdvTrie.expectedPayoffSum_eq_integral {m : ℕ} (g : ℕ)
    (B : BehavioralOnlineAlg ℝ (Fin m)) :
    ∀ (t : AdvTrie m) (pref : List ℕ),
      t.expectedPayoffSum g B pref =
        ∫ ω, t.detPayoffSum g (B.toDetAt ω) pref ∂sampleStreamMeasure
  | .leaf w _, pref => by
    dsimp [AdvTrie.expectedPayoffSum, AdvTrie.detPayoffSum]
    have hfun : (fun ω : SampleStream ↦
        (w : ℝ) * stretchingPayoff m (scaleItems g pref)
          ((B.toDetAt ω).run (scaleItems g pref))) =
        fun ω : SampleStream ↦
          (w : ℝ) * (onlineBinStretchingGame m).payoff (scaleItems g pref)
            (B.run (scaleItems g pref) ω) := by
      funext ω
      simp [BehavioralOnlineAlg.toDetAt_run]
    rw [hfun, integral_const_mul, RequestAnswerGame.expectedPayoff_def]
  | .branch children, pref => by
    dsimp [AdvTrie.expectedPayoffSum, AdvTrie.detPayoffSum]
    exact go_eq children pref
where
  go_eq : ∀ (children : List (ℕ × AdvTrie m)) (pref : List ℕ),
      AdvTrie.expectedPayoffSum.go g B pref children =
        ∫ ω, AdvTrie.detPayoffSum.go g (B.toDetAt ω) pref children ∂sampleStreamMeasure
    | [], _ => by simp [AdvTrie.expectedPayoffSum.go, AdvTrie.detPayoffSum.go]
    | (x, sub) :: rest, pref => by
      dsimp [AdvTrie.expectedPayoffSum.go, AdvTrie.detPayoffSum.go]
      rw [integral_add (AdvTrie.integrable_detPayoffSum g B sub (pref ++ [x]))
        (AdvTrie.integrable_detPayoffSum.go_int g B rest pref),
        ← AdvTrie.expectedPayoffSum_eq_integral g B sub (pref ++ [x]),
        ← go_eq rest pref]

private theorem AdvTrie.expectedPayoffSum_eq_zero_of_totalWeight_zero {m : ℕ} (g : ℕ)
    (B : BehavioralOnlineAlg ℝ (Fin m)) :
    ∀ (t : AdvTrie m) (pref : List ℕ),
      t.totalWeight = 0 → t.expectedPayoffSum g B pref = 0
  | .leaf w _, pref, hw => by
    dsimp [AdvTrie.totalWeight] at hw
    subst hw
    simp [AdvTrie.expectedPayoffSum]
  | .branch children, pref, hw => by
    dsimp [AdvTrie.totalWeight] at hw
    dsimp [AdvTrie.expectedPayoffSum]
    exact go_zero children pref hw
where
  go_zero : ∀ (children : List (ℕ × AdvTrie m)) (pref : List ℕ),
      AdvTrie.totalWeight.go children = 0 →
      AdvTrie.expectedPayoffSum.go g B pref children = 0
    | [], _, _ => rfl
    | (x, sub) :: rest, pref, hw => by
      dsimp [AdvTrie.totalWeight.go] at hw
      dsimp [AdvTrie.expectedPayoffSum.go]
      have hw₁ : sub.totalWeight = 0 := by omega
      have hw₂ : AdvTrie.totalWeight.go rest = 0 := by omega
      rw [AdvTrie.expectedPayoffSum_eq_zero_of_totalWeight_zero g B sub (pref ++ [x]) hw₁,
        go_zero rest pref hw₂, add_zero]

private theorem AdvTrie.exists_hard_leaf {m : ℕ} {g : ℕ} (hg : 0 < g)
    (B : BehavioralOnlineAlg ℝ (Fin m)) (v : ℝ) :
    ∀ (t : AdvTrie m) (pref : List ℕ),
      t.valid g pref = true →
      0 < t.totalWeight →
      (t.totalWeight : ℝ) * v ≤ t.expectedPayoffSum g B pref →
      ∃ I ∈ DiscretizedInstances m g, v ≤ (onlineBinStretchingGame m).expectedPayoff B I
  | .leaf w assign, pref, hval, hw, hsum => by
    dsimp [AdvTrie.totalWeight] at hw hsum
    dsimp [AdvTrie.expectedPayoffSum] at hsum
    dsimp [AdvTrie.valid] at hval
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hval
    have hpack : ∀ b : Fin m, intBinLoad pref assign b ≤ g := by
      intro b
      simpa using hval.2 b (List.mem_finRange b)
    have hmem : scaleItems g pref ∈ DiscretizedInstances m g :=
      scaleItems_mem_discretizedInstances hg pref assign hval.1 hpack
    have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
    exact ⟨scaleItems g pref, hmem, le_of_mul_le_mul_left hsum hwR⟩
  | .branch children, pref, hval, hw, hsum => by
    dsimp [AdvTrie.valid] at hval
    dsimp [AdvTrie.totalWeight] at hw hsum
    dsimp [AdvTrie.expectedPayoffSum] at hsum
    exact go_exists children pref hval hw hsum
where
  go_exists : ∀ (children : List (ℕ × AdvTrie m)) (pref : List ℕ),
      AdvTrie.valid.go g pref children = true →
      0 < AdvTrie.totalWeight.go children →
      (AdvTrie.totalWeight.go children : ℝ) * v ≤ AdvTrie.expectedPayoffSum.go g B pref children →
      ∃ I ∈ DiscretizedInstances m g, v ≤ (onlineBinStretchingGame m).expectedPayoff B I
    | [], _, _, hw, _ => absurd hw (Nat.lt_irrefl 0)
    | (x, sub) :: rest, pref, hval, hw, hsum => by
      dsimp [AdvTrie.valid.go] at hval
      rw [Bool.and_eq_true] at hval
      dsimp [AdvTrie.totalWeight.go] at hw hsum
      dsimp [AdvTrie.expectedPayoffSum.go] at hsum
      by_cases hsub0 : sub.totalWeight = 0
      · have hexp0 :=
          AdvTrie.expectedPayoffSum_eq_zero_of_totalWeight_zero g B sub (pref ++ [x]) hsub0
        have hw' : 0 < AdvTrie.totalWeight.go rest := by omega
        have hsum' : (AdvTrie.totalWeight.go rest : ℝ) * v ≤
            AdvTrie.expectedPayoffSum.go g B pref rest := by
          rw [hsub0, hexp0] at hsum
          push_cast at hsum
          linarith
        exact go_exists rest pref hval.2 hw' hsum'
      · have hsub_pos : 0 < sub.totalWeight := Nat.pos_of_ne_zero hsub0
        by_cases hle : (sub.totalWeight : ℝ) * v ≤ sub.expectedPayoffSum g B (pref ++ [x])
        · exact AdvTrie.exists_hard_leaf hg B v sub (pref ++ [x]) hval.1 hsub_pos hle
        · have hlt : sub.expectedPayoffSum g B (pref ++ [x]) < (sub.totalWeight : ℝ) * v :=
            lt_of_not_ge hle
          have hrest_pos : 0 < AdvTrie.totalWeight.go rest := by
            by_contra hrest0
            have hr0 : (AdvTrie.branch rest).totalWeight = 0 := by
              dsimp [AdvTrie.totalWeight]
              omega
            have hrexp0 : AdvTrie.expectedPayoffSum.go g B pref rest = 0 :=
              AdvTrie.expectedPayoffSum_eq_zero_of_totalWeight_zero g B (.branch rest) pref hr0
            have hr0' : AdvTrie.totalWeight.go rest = 0 := hr0
            rw [hr0', hrexp0] at hsum
            push_cast at hsum
            linarith
          have hsum' : (AdvTrie.totalWeight.go rest : ℝ) * v ≤
              AdvTrie.expectedPayoffSum.go g B pref rest := by
            push_cast at hsum
            linarith
          exact go_exists rest pref hval.2 hrest_pos hsum'

/-- Master bridge theorem from a verified finite `AdvTrie m` certificate to a hard discretized
instance against every behavioral online algorithm. -/
private theorem AdvTrie.exists_discretized_lower_bound {m g : ℕ} [NeZero m] (cap : ℕ)
    (hg : 0 < g) (t : AdvTrie m) (hval : t.valid g [] = true) (hw : 0 < t.totalWeight)
    {v : ℝ} (hv : v ≤ (t.minScore cap (List.replicate m 0) : ℝ) / ((t.totalWeight * g : ℕ) : ℝ))
    (B : BehavioralOnlineAlg ℝ (Fin m)) :
    ∃ I ∈ DiscretizedInstances m g, v ≤ (onlineBinStretchingGame m).expectedPayoff B I := by
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hwR : (0 : ℝ) < (t.totalWeight : ℝ) := Nat.cast_pos.mpr hw
  have hpt : ∀ ω : SampleStream,
      ((t.minScore cap (List.replicate m 0) : ℝ) / (g : ℝ)) ≤
        t.detPayoffSum g (B.toDetAt ω) [] := by
    intro ω
    refine AdvTrie.minScore_le_detPayoffSum hg cap (B.toDetAt ω) t [] (List.replicate m 0)
      (Equiv.refl (Fin m)) (by simp) ?_
    intro b
    simp [getLoad]
  have hint := integral_mono
    (integrable_const ((t.minScore cap (List.replicate m 0) : ℝ) / (g : ℝ)))
    (AdvTrie.integrable_detPayoffSum g B t []) hpt
  have hexp : ((t.minScore cap (List.replicate m 0) : ℝ) / (g : ℝ)) ≤
      t.expectedPayoffSum g B [] := by
    rw [AdvTrie.expectedPayoffSum_eq_integral]
    simpa [integral_const, smul_eq_mul] using hint
  have hmul : (t.totalWeight : ℝ) * v ≤ t.expectedPayoffSum g B [] := by
    have hwg_pos : (0 : ℝ) < ((t.totalWeight * g : ℕ) : ℝ) := by
      push_cast
      positivity
    have hv' : (t.totalWeight : ℝ) * v ≤
        (t.minScore cap (List.replicate m 0) : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hgR]
      have h1 := (le_div_iff₀ hwg_pos).mp hv
      push_cast at h1
      linarith
    exact hv'.trans hexp
  exact AdvTrie.exists_hard_leaf hg B v t [] hval hw hmul

private theorem randWorstCase_ge_of_discretized {m g : ℕ} [NeZero m] {v : ℝ}
    {A : BehavioralOnlineAlg ℝ (Fin m)}
    (hex : ∃ I ∈ DiscretizedInstances m g, v ≤ (onlineBinStretchingGame m).expectedPayoff A I) :
    v ≤ (onlineBinStretchingGame m).randWorstCase A := by
  obtain ⟨I, hI, hle⟩ := hex
  exact hle.trans
    (le_csSup (onlineBinStretchingGame_rand_bddAbove A)
      ⟨I, discretizedInstances_subset m g hI, rfl⟩)

private theorem not_isCompetitiveRand_of_discretized {m g : ℕ} {v c : ℝ}
    {A : BehavioralOnlineAlg ℝ (Fin m)}
    (hex : ∃ I ∈ DiscretizedInstances m g, v ≤ (onlineBinStretchingGame m).expectedPayoff A I)
    (hc : c < v) :
    ¬ (onlineBinStretchingGame m).IsCompetitiveRand A c := by
  intro hcomp
  obtain ⟨I, hI, hle⟩ := hex
  have hle' := hcomp I (discretizedInstances_subset m g hI)
  linarith

private theorem discretized_randGameValue_ge_of_forall {m g : ℕ} [NeZero m] {v : ℝ}
    (hall : ∀ A : BehavioralOnlineAlg ℝ (Fin m),
      ∃ I ∈ DiscretizedInstances m g, v ≤ (onlineBinStretchingGame m).expectedPayoff A I) :
    v ≤ ((onlineBinStretchingGame m).restrict (DiscretizedInstances m g)).randGameValue := by
  refine ((onlineBinStretchingGame m).restrict (DiscretizedInstances m g)).le_randGameValue ?_ hall
  intro A
  exact (onlineBinStretchingGame_rand_bddAbove A).mono
    (Set.image_mono (discretizedInstances_subset m g))

private theorem randGameValue_ge_of_forall_discretized {m g : ℕ} [NeZero m] {v : ℝ}
    (hall : ∀ A : BehavioralOnlineAlg ℝ (Fin m),
      ∃ I ∈ DiscretizedInstances m g, v ≤ (onlineBinStretchingGame m).expectedPayoff A I) :
    v ≤ (onlineBinStretchingGame m).randGameValue := by
  refine (onlineBinStretchingGame m).le_randGameValue onlineBinStretchingGame_rand_bddAbove
    fun A ↦ ?_
  obtain ⟨I, hI, hle⟩ := hall A
  exact ⟨I, discretizedInstances_subset m g hI, hle⟩

/-! ### Randomized Lower Bound `7 / 6` for `m = 2` Bins -/

/-- Discretized adversarial request trie for `m = 2` bins at granularity `g = 3`:
uniform mixture over `[1/3, 1/3, 1/3, 1]` and `[1/3, 1/3, 2/3, 2/3]`. -/
private def advTrieTwo : AdvTrie 2 :=
  AdvTrie.path [1, 1] (.branch [
    (1, AdvTrie.path [3] (.leaf 1 [0, 0, 0, 1])),
    (2, AdvTrie.path [2] (.leaf 1 [0, 1, 0, 1]))
  ])

private theorem advTrieTwo_valid : advTrieTwo.valid 3 [] = true := by decide

private theorem advTrieTwo_weight : advTrieTwo.totalWeight = 2 := rfl

private theorem advTrieTwo_minScore :
    advTrieTwo.minScore 4 (List.replicate 2 0) = 7 := by decide

/-- For every behavioral randomized online algorithm on `2` bins, there exists a granularity-`3`
instance in `DiscretizedInstances 2 3` on which the expected stretching payoff is at least `7 / 6`.
-/
theorem exists_hard_discretizedInstance_two_rand (A : BehavioralOnlineAlg ℝ (Fin 2)) :
    ∃ I ∈ DiscretizedInstances 2 3,
      7 / 6 ≤ (onlineBinStretchingGame 2).expectedPayoff A I := by
  refine AdvTrie.exists_discretized_lower_bound 4 (by decide) advTrieTwo advTrieTwo_valid
    (by rw [advTrieTwo_weight]; decide) ?_ A
  rw [advTrieTwo_minScore, advTrieTwo_weight]
  norm_num

/-- Every behavioral randomized online algorithm for `2`-bin online bin stretching has worst-case
expected stretching factor at least `7 / 6`. -/
theorem onlineBinStretching_two_randWorstCase_ge (A : BehavioralOnlineAlg ℝ (Fin 2)) :
    7 / 6 ≤ (onlineBinStretchingGame 2).randWorstCase A :=
  randWorstCase_ge_of_discretized (exists_hard_discretizedInstance_two_rand A)

/-- For the online bin stretching problem with two bins, no behavioral randomized online algorithm
is `c`-competitive for any stretching factor `c < 7 / 6`. -/
theorem onlineBinStretching_two_not_isCompetitiveRand
    (A : BehavioralOnlineAlg ℝ (Fin 2)) {c : ℝ} (hc : c < 7 / 6) :
    ¬ (onlineBinStretchingGame 2).IsCompetitiveRand A c :=
  not_isCompetitiveRand_of_discretized (exists_hard_discretizedInstance_two_rand A) hc

/-- Lower bound `7 / 6` on the randomized minimax value of `2`-bin online bin stretching restricted
to `DiscretizedInstances 2 3`. -/
theorem onlineBinStretching_two_discretized_rand_lower_bound :
    7 / 6 ≤ ((onlineBinStretchingGame 2).restrict (DiscretizedInstances 2 3)).randGameValue :=
  discretized_randGameValue_ge_of_forall exists_hard_discretizedInstance_two_rand

/-- Lower bound `7 / 6` on the randomized minimax competitive ratio of `2`-bin online bin
stretching. -/
theorem onlineBinStretching_two_rand_lower_bound :
    7 / 6 ≤ (onlineBinStretchingGame 2).randGameValue :=
  randGameValue_ge_of_forall_discretized exists_hard_discretizedInstance_two_rand

/-- The randomized minimax game value of `2`-bin online bin stretching lies in `[7 / 6, 4 / 3]`. -/
theorem onlineBinStretching_two_randGameValue_mem_Icc :
    (onlineBinStretchingGame 2).randGameValue ∈ Set.Icc (7 / 6 : ℝ) (4 / 3) :=
  ⟨onlineBinStretching_two_rand_lower_bound,
    onlineBinStretching_two_randGameValue_le_four_thirds⟩

/-! ### Randomized Lower Bound `19 / 16` for `m = 3` Bins -/

/-- Discretized adversarial request trie for `m = 3` bins at granularity `g = 4`:
weights `(2, 1, 1) / 4` on `[1/4, 1/4, 1/4, 1, 1/4, 1]`, `[1/4, 1/4, 1/4, 1, 2/4, 3/4]`, and
`[1/4, 1/4, 1/4, 3/4, 3/4, 3/4]`. -/
private def advTrieThree : AdvTrie 3 :=
  AdvTrie.path [1, 1, 1] (.branch [
    (4, .branch [
      (1, AdvTrie.path [4] (.leaf 2 [0, 0, 0, 1, 0, 2])),
      (2, AdvTrie.path [3] (.leaf 1 [0, 0, 1, 2, 0, 1]))
    ]),
    (3, AdvTrie.path [3, 3] (.leaf 1 [0, 1, 2, 0, 1, 2]))
  ])

private theorem advTrieThree_valid : advTrieThree.valid 4 [] = true := by decide

private theorem advTrieThree_weight : advTrieThree.totalWeight = 4 := rfl

private theorem advTrieThree_minScore :
    advTrieThree.minScore 6 (List.replicate 3 0) = 19 := by decide

/-- For every behavioral randomized online algorithm on `3` bins, there exists a granularity-`4`
instance in `DiscretizedInstances 3 4` on which the expected stretching payoff is at least
`19 / 16`. -/
theorem exists_hard_discretizedInstance_three_rand (A : BehavioralOnlineAlg ℝ (Fin 3)) :
    ∃ I ∈ DiscretizedInstances 3 4,
      19 / 16 ≤ (onlineBinStretchingGame 3).expectedPayoff A I := by
  refine AdvTrie.exists_discretized_lower_bound 6 (by decide) advTrieThree advTrieThree_valid
    (by rw [advTrieThree_weight]; decide) ?_ A
  rw [advTrieThree_minScore, advTrieThree_weight]
  norm_num

/-- Every behavioral randomized online algorithm for `3`-bin online bin stretching has worst-case
expected stretching factor at least `19 / 16`. -/
theorem onlineBinStretching_three_randWorstCase_ge (A : BehavioralOnlineAlg ℝ (Fin 3)) :
    19 / 16 ≤ (onlineBinStretchingGame 3).randWorstCase A :=
  randWorstCase_ge_of_discretized (exists_hard_discretizedInstance_three_rand A)

/-- For the online bin stretching problem with three bins, no behavioral randomized online
algorithm is `c`-competitive for any stretching factor `c < 19 / 16`. -/
theorem onlineBinStretching_three_not_isCompetitiveRand
    (A : BehavioralOnlineAlg ℝ (Fin 3)) {c : ℝ} (hc : c < 19 / 16) :
    ¬ (onlineBinStretchingGame 3).IsCompetitiveRand A c :=
  not_isCompetitiveRand_of_discretized (exists_hard_discretizedInstance_three_rand A) hc

/-- Lower bound `19 / 16` on the randomized minimax value of `3`-bin online bin stretching
restricted to `DiscretizedInstances 3 4`. -/
theorem onlineBinStretching_three_discretized_rand_lower_bound :
    19 / 16 ≤ ((onlineBinStretchingGame 3).restrict (DiscretizedInstances 3 4)).randGameValue :=
  discretized_randGameValue_ge_of_forall exists_hard_discretizedInstance_three_rand

/-- Lower bound `19 / 16` on the randomized minimax competitive ratio of `3`-bin online bin
stretching. -/
theorem onlineBinStretching_three_rand_lower_bound :
    19 / 16 ≤ (onlineBinStretchingGame 3).randGameValue :=
  randGameValue_ge_of_forall_discretized exists_hard_discretizedInstance_three_rand

/-! ### Randomized Lower Bound `11 / 9` for `m = 4` Bins -/

/-- Discretized adversarial request trie for `m = 4` bins at granularity `g = 3`:
weights `(3, 1, 1, 2, 2) / 9` on five length-8 sequences sharing the prefix `[1/3, 1/3, 1/3, 1/3]`.
-/
private def advTrieFour : AdvTrie 4 :=
  AdvTrie.path [1, 1, 1, 1] (.branch [
    (2, AdvTrie.path [2, 2, 2] (.leaf 3 [0, 1, 2, 3, 0, 1, 2, 3])),
    (3, AdvTrie.path [1] (.branch [
      (2, AdvTrie.path [2] (.leaf 1 [0, 0, 0, 2, 1, 3, 2, 3])),
      (3, AdvTrie.path [1] (.leaf 1 [0, 0, 0, 1, 2, 1, 3, 1]))
    ])),
    (1, .branch [
      (1, AdvTrie.path [3, 3] (.leaf 2 [0, 0, 0, 1, 1, 1, 2, 3])),
      (3, AdvTrie.path [2, 2] (.leaf 2 [0, 0, 0, 2, 3, 1, 2, 3]))
    ])
  ])

private theorem advTrieFour_valid : advTrieFour.valid 3 [] = true := by decide

private theorem advTrieFour_weight : advTrieFour.totalWeight = 9 := rfl

private theorem advTrieFour_minScore :
    advTrieFour.minScore 4 (List.replicate 4 0) = 33 := by decide

/-- For every behavioral randomized online algorithm on `4` bins, there exists a granularity-`3`
instance in `DiscretizedInstances 4 3` on which the expected stretching payoff is at least `11 / 9`.
-/
theorem exists_hard_discretizedInstance_four_rand (A : BehavioralOnlineAlg ℝ (Fin 4)) :
    ∃ I ∈ DiscretizedInstances 4 3,
      11 / 9 ≤ (onlineBinStretchingGame 4).expectedPayoff A I := by
  refine AdvTrie.exists_discretized_lower_bound 4 (by decide) advTrieFour advTrieFour_valid
    (by rw [advTrieFour_weight]; decide) ?_ A
  rw [advTrieFour_minScore, advTrieFour_weight]
  norm_num

/-- Every behavioral randomized online algorithm for `4`-bin online bin stretching has worst-case
expected stretching factor at least `11 / 9`. -/
theorem onlineBinStretching_four_randWorstCase_ge (A : BehavioralOnlineAlg ℝ (Fin 4)) :
    11 / 9 ≤ (onlineBinStretchingGame 4).randWorstCase A :=
  randWorstCase_ge_of_discretized (exists_hard_discretizedInstance_four_rand A)

/-- For the online bin stretching problem with four bins, no behavioral randomized online algorithm
is `c`-competitive for any stretching factor `c < 11 / 9`. -/
theorem onlineBinStretching_four_not_isCompetitiveRand
    (A : BehavioralOnlineAlg ℝ (Fin 4)) {c : ℝ} (hc : c < 11 / 9) :
    ¬ (onlineBinStretchingGame 4).IsCompetitiveRand A c :=
  not_isCompetitiveRand_of_discretized (exists_hard_discretizedInstance_four_rand A) hc

/-- Lower bound `11 / 9` on the randomized minimax value of `4`-bin online bin stretching
restricted to `DiscretizedInstances 4 3`. -/
theorem onlineBinStretching_four_discretized_rand_lower_bound :
    11 / 9 ≤ ((onlineBinStretchingGame 4).restrict (DiscretizedInstances 4 3)).randGameValue :=
  discretized_randGameValue_ge_of_forall exists_hard_discretizedInstance_four_rand

/-- Lower bound `11 / 9` on the randomized minimax competitive ratio of `4`-bin online bin
stretching. -/
theorem onlineBinStretching_four_rand_lower_bound :
    11 / 9 ≤ (onlineBinStretchingGame 4).randGameValue :=
  randGameValue_ge_of_forall_discretized exists_hard_discretizedInstance_four_rand

end Papers.arxiv_2405_19071
