module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14019.StageCylinders

/-!
# Stage-Chain Cylinder Factorization Along Visible Visit Times

Factorization of renewal-stage cylinder probabilities along the sequence of visible visit times
of a finite prefix $w = (w_0, \dots, w_R)$ starting in $I$, together with path-segment transition
product helpers for Theorem 4.1 of Pierre Collet and Servet Martínez,
*"Maxentropy completion and properties of some partially defined Stationary Markov chains"*
(`arXiv:2402.14019`).

## Main declarations

* `Papers.arxiv_2402_14019.pathProd`, `Papers.arxiv_2402_14019.pathProd_mul_consecutive`,
  `Papers.arxiv_2402_14019.pathProd_zero_eq_finProd`,
  `Papers.arxiv_2402_14019.pathProd_segment_init`: transition-weight products on index
  intervals $[a, b)$.
* `Papers.arxiv_2402_14019.stageEval`,
  `Papers.arxiv_2402_14019.stage_product_from_vis`: evaluation of the spliced renewal-stage
  chain started from $Y_0 = i_0 \in I$ and exact cylinder probability formula along a prefix
  starting in $I$.

## Source correspondence

* Section 4.2, proof of Theorem 4.1 (`\label{thmreg}`, Equations `\label{eqsecond}`–`\label{eqc1}`).
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section PathProductHelpers

variable {I E : Type*}

/-- Product of transition probabilities $P(w_k, w_{k+1})$ for $k \in [a, b)$. -/
@[expose] noncomputable def pathProd (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    {N : ℕ} (w : Fin (N + 1) → I ⊕ E) (a b : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico a b,
    if hk : k + 1 < N + 1 then P (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩) else 1

theorem pathProd_def (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    {N : ℕ} (w : Fin (N + 1) → I ⊕ E) (a b : ℕ) :
    pathProd P w a b = ∏ k ∈ Finset.Ico a b,
      if hk : k + 1 < N + 1 then P (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩) else 1 := rfl

private lemma inr_getRight {x : I ⊕ E} (hx : x.isRight) :
    Sum.inr (x.getRight hx) = x := by
  cases x with
  | inl _ => simp at hx
  | inr _ => rfl

theorem pathProd_self (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    {N : ℕ} (w : Fin (N + 1) → I ⊕ E) (a : ℕ) :
    pathProd P w a a = 1 := by
  simp [pathProd]

theorem pathProd_succ (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    {N : ℕ} (w : Fin (N + 1) → I ⊕ E) {a : ℕ} (ha : a + 1 < N + 1) :
    pathProd P w a (a + 1) = P (w ⟨a, by omega⟩) (w ⟨a + 1, ha⟩) := by
  simp only [pathProd, Nat.Ico_succ_singleton, Finset.prod_singleton]
  exact dite_eq_left_of_eq_true (eq_true ha)

theorem pathProd_mul_consecutive (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    {N : ℕ} (w : Fin (N + 1) → I ⊕ E) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    pathProd P w a b * pathProd P w b c = pathProd P w a c := by
  simp only [pathProd]
  exact Finset.prod_Ico_consecutive _ hab hbc

theorem pathProd_zero_eq_finProd (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    {N : ℕ} (w : Fin (N + 1) → I ⊕ E) :
    pathProd P w 0 N = ∏ k : Fin N, P (w k.castSucc) (w k.succ) := by
  simp only [pathProd, Nat.Ico_zero_eq_range]
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : k.1 + 1 < N + 1 := by omega
  exact dite_eq_left_of_eq_true (eq_true hk)

theorem pathProd_segment_between (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    {N a b M : ℕ} (w : Fin (N + 1) → I ⊕ E) (d : Fin (M + 1) → E)
    (hab : a + M + 2 = b) (hbN : b < N + 1)
    (hd : ∀ k : Fin (M + 1), w ⟨a + k.1 + 1, by omega⟩ = .inr (d k)) :
    pathProd P w a b =
      P (w ⟨a, by omega⟩) (.inr (d 0)) *
        (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) *
        P (.inr (d (Fin.last M))) (w ⟨b, hbN⟩) := by
  have h1 : pathProd P w a b =
      pathProd P w a (a + 1) * pathProd P w (a + 1) (a + M + 1) *
        pathProd P w (a + M + 1) b := by
    rw [pathProd_mul_consecutive P w (by omega) (by omega),
      pathProd_mul_consecutive P w (by omega) (by omega)]
  rw [h1]
  have hp_first : pathProd P w a (a + 1) = P (w ⟨a, by omega⟩) (.inr (d 0)) := by
    rw [pathProd_succ P w (by omega)]
    have hw0 : w ⟨a + 1, by omega⟩ = .inr (d 0) := by
      have h := hd 0
      simpa using h
    rw [hw0]
  have hp_last : pathProd P w (a + M + 1) b = P (.inr (d (Fin.last M))) (w ⟨b, hbN⟩) := by
    have hb_eq : b = a + M + 1 + 1 := by omega
    subst hb_eq
    rw [pathProd_succ P w hbN]
    have hwl : w ⟨a + M + 1, by omega⟩ = .inr (d (Fin.last M)) := by
      have h := hd (Fin.last M)
      simpa using h
    rw [hwl]
  have hp_mid : pathProd P w (a + 1) (a + M + 1) =
      ∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ) := by
    simp only [pathProd]
    have hshift : Finset.Ico (a + 1) (a + M + 1) =
        Finset.image (fun j : ℕ ↦ j + (a + 1)) (Finset.range M) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        exact ⟨x - (a + 1), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hshift, Finset.prod_image (fun x _ y _ hxy ↦ by omega), ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : k.1 + (a + 1) + 1 < N + 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hk)]
    have hw1 : w ⟨k.1 + (a + 1), by omega⟩ = .inr (d k.castSucc) := by
      have h := hd k.castSucc
      convert h using 2
      ext; dsimp; omega
    have hw2 : w ⟨k.1 + (a + 1) + 1, hk⟩ = .inr (d k.succ) := by
      have h := hd k.succ
      convert h using 2
      ext; dsimp; omega
    rw [hw1, hw2, blockEE_apply]
  rw [hp_first, hp_mid, hp_last]

theorem pathProd_segment_tail (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    {N a M : ℕ} (w : Fin (N + 1) → I ⊕ E) (d : Fin (M + 1) → E)
    (haN : a + M + 1 = N)
    (hd : ∀ k : Fin (M + 1), w ⟨a + k.1 + 1, by omega⟩ = .inr (d k)) :
    pathProd P w a N =
      P (w ⟨a, by omega⟩) (.inr (d 0)) *
        ∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ) := by
  have h1 : pathProd P w a N = pathProd P w a (a + 1) * pathProd P w (a + 1) N :=
    (pathProd_mul_consecutive P w (by omega) (by omega)).symm
  rw [h1, pathProd_succ P w (by omega)]
  have hw0 : w ⟨a + 1, by omega⟩ = .inr (d 0) := by
    have h := hd 0
    simpa using h
  rw [hw0]
  have hp_mid : pathProd P w (a + 1) N =
      ∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ) := by
    simp only [pathProd]
    have hshift : Finset.Ico (a + 1) N =
        Finset.image (fun j : ℕ ↦ j + (a + 1)) (Finset.range M) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        exact ⟨x - (a + 1), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hshift, Finset.prod_image (fun x _ y _ hxy ↦ by omega), ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : k.1 + (a + 1) + 1 < N + 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hk)]
    have hw1 : w ⟨k.1 + (a + 1), by omega⟩ = .inr (d k.castSucc) := by
      have h := hd k.castSucc
      convert h using 2
      ext; dsimp; omega
    have hw2 : w ⟨k.1 + (a + 1) + 1, hk⟩ = .inr (d k.succ) := by
      have h := hd k.succ
      convert h using 2
      ext; dsimp; omega
    rw [hw1, hw2, blockEE_apply]
  rw [hp_mid]

theorem pathProd_segment_init (P : Matrix (I ⊕ E) (I ⊕ E) ℝ)
    {N b M : ℕ} (w : Fin (N + 1) → I ⊕ E) (d : Fin (M + 1) → E)
    (hb : M + 1 = b) (hbN : b < N + 1)
    (hd : ∀ k : Fin (M + 1), w ⟨k.1, by omega⟩ = .inr (d k)) :
    pathProd P w 0 b =
      (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) *
        P (.inr (d (Fin.last M))) (w ⟨b, hbN⟩) := by
  have h1 : pathProd P w 0 b = pathProd P w 0 M * pathProd P w M b :=
    (pathProd_mul_consecutive P w (by omega) (by omega)).symm
  rw [h1]
  have hp_last : pathProd P w M b = P (.inr (d (Fin.last M))) (w ⟨b, hbN⟩) := by
    subst hb
    rw [pathProd_succ P w hbN]
    have hwl : w ⟨M, by omega⟩ = .inr (d (Fin.last M)) := by
      have h := hd (Fin.last M)
      simpa using h
    rw [hwl]
  have hp_mid : pathProd P w 0 M =
      ∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ) := by
    simp only [pathProd, Nat.Ico_zero_eq_range]
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : k.1 + 1 < N + 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hk)]
    have hw1 : w ⟨k.1, by omega⟩ = .inr (d k.castSucc) := hd k.castSucc
    have hw2 : w ⟨k.1 + 1, hk⟩ = .inr (d k.succ) := hd k.succ
    rw [hw1, hw2, blockEE_apply]
  rw [hp_mid, hp_last]

end PathProductHelpers

section StageEvaluation

variable {I E : Type*}

private noncomputable def visFinset {R : ℕ} (w : Fin (R + 1) → I ⊕ E) : Finset (Fin (R + 1)) :=
  Finset.univ.filter fun q ↦ (w q).isLeft

private noncomputable def visSteps {R : ℕ} (w : Fin (R + 1) → I ⊕ E) (hw0 : (w 0).isLeft) :
    Σ m : ℕ, Fin (m + 1) → Fin (R + 1) :=
  have hne : (visFinset w).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hw0⟩⟩
  let k := (visFinset w).card
  ⟨k - 1, fun r ↦
    (visFinset w).orderEmbOfFin rfl ⟨r.1, by have := hne.card_pos; have := r.isLt; omega⟩⟩

private theorem visSteps_zero {R : ℕ} {w : Fin (R + 1) → I ⊕ E} (hw0 : (w 0).isLeft) :
    (visSteps w hw0).2 0 = 0 := by
  have hne : (visFinset w).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hw0⟩⟩
  have h0_mem : (0 : Fin (R + 1)) ∈ visFinset w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hw0⟩
  have hmem_s0 : (visSteps w hw0).2 0 ∈ visFinset w :=
    Finset.orderEmbOfFin_mem (visFinset w) rfl _
  have hle_0 : 0 ≤ (visSteps w hw0).2 0 := Fin.zero_le _
  obtain ⟨r0, hr0⟩ : ∃ r : Fin (visFinset w).card, (visFinset w).orderEmbOfFin rfl r = 0 := by
    have hr := Finset.range_orderEmbOfFin (visFinset w) rfl
    have h0_range : (0 : Fin (R + 1)) ∈ Set.range ((visFinset w).orderEmbOfFin rfl) := by
      rw [hr]; exact h0_mem
    exact h0_range
  have h0_le_r0 : (⟨0, hne.card_pos⟩ : Fin (visFinset w).card) ≤ r0 :=
    Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hmono := ((visFinset w).orderEmbOfFin rfl).monotone h0_le_r0
  rw [hr0] at hmono
  change (visSteps w hw0).2 0 ≤ 0 at hmono
  exact le_antisymm hmono hle_0

private theorem visSteps_strictMono {R : ℕ} {w : Fin (R + 1) → I ⊕ E} (hw0 : (w 0).isLeft) :
    StrictMono (visSteps w hw0).2 := by
  intro a b hab
  exact ((visFinset w).orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hab)

private theorem visSteps_isLeft {R : ℕ} {w : Fin (R + 1) → I ⊕ E} (hw0 : (w 0).isLeft)
    (r : Fin ((visSteps w hw0).1 + 1)) :
    (w ((visSteps w hw0).2 r)).isLeft := by
  have hmem : (visSteps w hw0).2 r ∈ visFinset w := Finset.orderEmbOfFin_mem _ rfl _
  exact (Finset.mem_filter.mp hmem).2

private theorem visSteps_complete {R : ℕ} {w : Fin (R + 1) → I ⊕ E} (hw0 : (w 0).isLeft)
    (q : Fin (R + 1)) (hq : (w q).isLeft) :
    ∃ r : Fin ((visSteps w hw0).1 + 1), (visSteps w hw0).2 r = q := by
  have hne : (visFinset w).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hw0⟩⟩
  have hq_mem : q ∈ visFinset w := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  have hr := Finset.range_orderEmbOfFin (visFinset w) rfl
  have hq_range : q ∈ Set.range ((visFinset w).orderEmbOfFin rfl) := by
    rw [hr]; exact hq_mem
  obtain ⟨r, hr_eq⟩ := hq_range
  refine ⟨⟨r.1, by simp only [visSteps]; have := hne.card_pos; have := r.isLt; omega⟩, hr_eq⟩

/-- Evaluation of the spliced renewal-stage sequence `σ` at offset `q` from the first visible visit
$i_0 \in I$. -/
@[expose] noncomputable def stageEval (i0 : I) (q : ℕ) (σ : ℕ → RenewalStage I E) : I ⊕ E :=
  let z0 : ℕ → I ⊕ E := fun _ ↦ .inl i0
  have hz0 : renewalTime 0 z0 σ ≤ q := by
    rw [renewalTime_zero, firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) (by simp [z0])]
    simp
  let n := Nat.find (exists_renewalTime_interval (t := q) (z' := z0) (stages := σ) hz0)
  if q = renewalTime n z0 σ then .inl (σ n).1
  else (σ n).2.2.2 (q - renewalTime n z0 σ - 1)

theorem stageEval_def (i0 : I) (q : ℕ) (σ : ℕ → RenewalStage I E) :
    stageEval i0 q σ =
      let z0 : ℕ → I ⊕ E := fun _ ↦ .inl i0
      let n := Nat.find (exists_renewalTime_interval (t := q) (z' := z0) (stages := σ)
        (by
          rw [renewalTime_zero,
            firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) (by simp [z0])]
          simp))
      if q = renewalTime n z0 σ then .inl (σ n).1
      else (σ n).2.2.2 (q - renewalTime n z0 σ - 1) := rfl

/-- Cylinder probability for the renewal-stage Markov chain along a finite prefix starting in
$I$ at $w_0 = i_0$. -/
theorem stage_product_from_vis [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    [IsMarkovKernel (stageKernel hP pi)]
    {R : ℕ} (w : Fin (R + 1) → I ⊕ E) (i0 : I) (hw0 : w 0 = .inl i0) :
    TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
      {σ : ℕ → RenewalStage I E | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧
        (σ 0).1 = i0 ∧ ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w q} =
      ENNReal.ofReal (piHatI pi i0 * ∏ q : Fin R, P (w q.castSucc) (w q.succ)) := by
  let z0 : ℕ → I ⊕ E := fun _ ↦ .inl i0
  have hz0_hit : firstHitI z0 = 1 :=
    firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) (by simp [z0])
  have hrt0 : ∀ σ : ℕ → RenewalStage I E, renewalTime 0 z0 σ = 0 := fun σ ↦ by
    rw [renewalTime_zero, hz0_hit]
  have hstageEval_eq : ∀ (q : ℕ) (σ : ℕ → RenewalStage I E),
      stageEval i0 q σ =
        let n := Nat.find (exists_renewalTime_interval (t := q) (z' := z0) (stages := σ)
          (by simp [hrt0]))
        if q = renewalTime n z0 σ then .inl (σ n).1
        else (σ n).2.2.2 (q - renewalTime n z0 σ - 1) := fun _ _ ↦ rfl
  have hw0_left : (w 0).isLeft := by simp [hw0]
  let m : ℕ := (visSteps w hw0_left).1
  let s : Fin (m + 1) → Fin (R + 1) := (visSteps w hw0_left).2
  have hs0 : s 0 = 0 := visSteps_zero hw0_left
  have hs_mono : StrictMono s := visSteps_strictMono hw0_left
  have hs_left : ∀ r : Fin (m + 1), (w (s r)).isLeft := visSteps_isLeft hw0_left
  let iv : Fin (m + 1) → I := fun r ↦ (w (s r)).getLeft (hs_left r)
  have hiv0 : iv 0 = i0 := by
    have h0 : w (s 0) = .inl i0 := by rw [hs0, hw0]
    cases hw : w (s 0) with
    | inl i =>
      rw [hw] at h0
      simp only [iv, hw, Sum.getLeft_inl]
      exact Sum.inl.inj h0
    | inr d =>
      rw [hw] at h0
      cases h0
  have hw_at_s : ∀ r : Fin (m + 1), w (s r) = .inl (iv r) := fun r ↦ by
    have h := hs_left r
    cases hw : w (s r) with
    | inl i => simp [iv, hw]
    | inr d => simp [hw] at h
  have hw_between_isRight : ∀ (r : Fin m) (j : ℕ),
      (s r.castSucc).1 < j → (h2 : j < (s r.succ).1) →
      (w ⟨j, by have hs_le := (s r.succ).isLt; omega⟩).isRight := by
    intro r j h1 h2
    have hj_lt : j < R + 1 := by have hs_le := (s r.succ).isLt; omega
    cases hwj : w ⟨j, hj_lt⟩ with
    | inr d => simp
    | inl i =>
      obtain ⟨r', hr'⟩ := visSteps_complete hw0_left ⟨j, hj_lt⟩ (by simp [hwj])
      have hidx : (s r').1 = j := congrArg Fin.val hr'
      have hlt1 : r.castSucc < r' := hs_mono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
      have hlt2 : r' < r.succ := hs_mono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
      have hlt1' := Fin.lt_def.mp hlt1
      have hlt2' := Fin.lt_def.mp hlt2
      have hcs : r.castSucc.1 = r.1 := rfl
      have hsc : r.succ.1 = r.1 + 1 := rfl
      omega
  have hw_tail_isRight : ∀ j : ℕ, (s (Fin.last m)).1 < j → (hj : j < R + 1) →
      (w ⟨j, hj⟩).isRight := by
    intro j h1 hj
    cases hwj : w ⟨j, hj⟩ with
    | inr d => simp
    | inl i =>
      obtain ⟨r', hr'⟩ := visSteps_complete hw0_left ⟨j, hj⟩ (by simp [hwj])
      have hidx : (s r').1 = j := congrArg Fin.val hr'
      have hlt1 : Fin.last m < r' := hs_mono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
      exact absurd hlt1 (not_lt.mpr (Fin.le_last r'))
  let E_mid : Fin m → Set (RenewalStage I E) := fun r ↦
    if hgap : (s r.succ).1 = (s r.castSucc).1 + 1 then
      {τ | τ.1 = iv r.castSucc ∧ τ.2.1 = iv r.succ ∧ τ.2.2.1 = true}
    else
      let M := (s r.succ).1 - (s r.castSucc).1 - 2
      let d : Fin (M + 1) → E := fun k ↦
        (w ⟨(s r.castSucc).1 + k.1 + 1,
          by have hlt : (s r.castSucc).1 < (s r.succ).1 := hs_mono (Fin.castSucc_lt_succ (i := r))
             have hs_le := (s r.succ).isLt
             have hk := k.2
             omega⟩).getRight
          (hw_between_isRight r ((s r.castSucc).1 + k.1 + 1)
            (by omega) (by have hlt : (s r.castSucc).1 < (s r.succ).1 :=
                             hs_mono (Fin.castSucc_lt_succ (i := r))
                           have hk := k.2
                           omega))
      {τ | τ.1 = iv r.castSucc ∧ τ.2.1 = iv r.succ ∧ τ.2.2.1 = false ∧
        firstHitI τ.2.2.2 = M + 1 ∧ ∀ k : Fin (M + 1), τ.2.2.2 k.1 = .inr (d k)}
  let E_last : Set (RenewalStage I E) :=
    if htail : (s (Fin.last m)).1 = R then
      {τ | τ.1 = iv (Fin.last m)}
    else
      let M := R - (s (Fin.last m)).1 - 1
      let d : Fin (M + 1) → E := fun k ↦
        (w ⟨(s (Fin.last m)).1 + k.1 + 1, by have hk := k.2; omega⟩).getRight
          (hw_tail_isRight ((s (Fin.last m)).1 + k.1 + 1)
            (by omega) (by have hk := k.2; omega))
      {τ | τ.1 = iv (Fin.last m) ∧ τ.2.2.1 = false ∧
        ∀ k : Fin (M + 1), τ.2.2.2 k.1 = .inr (d k)}
  let E_set : Fin (m + 1) → Set (RenewalStage I E) :=
    Fin.lastCases E_last E_mid
  have hmeas_inr_fin : ∀ (N' : ℕ) (f : Fin N' → E),
      MeasurableSet {τ : RenewalStage I E | ∀ k : Fin N', τ.2.2.2 k.1 = .inr (f k)} := by
    intro N' f
    have heq : {τ : RenewalStage I E | ∀ k : Fin N', τ.2.2.2 k.1 = .inr (f k)} =
        ⋂ k : Fin N', (fun τ : RenewalStage I E ↦ τ.2.2.2 k.1) ⁻¹' {.inr (f k)} := by
      ext τ; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ (measurableSet_singleton _).preimage
      ((measurable_pi_apply k.1).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hE_meas : ∀ r : Fin (m + 1), MeasurableSet (E_set r) := by
    intro r
    refine Fin.lastCases ?_ (fun q ↦ ?_) r
    · simp only [E_set, Fin.lastCases_last, E_last]
      split_ifs with htail
      · exact (measurableSet_singleton _).preimage measurable_fst
      · have h1 : MeasurableSet {τ : RenewalStage I E | τ.1 = iv (Fin.last m)} :=
          (measurableSet_singleton _).preimage measurable_fst
        have h2 : MeasurableSet {τ : RenewalStage I E | τ.2.2.1 = false} :=
          (measurableSet_singleton false).preimage
            (measurable_fst.comp (measurable_snd.comp measurable_snd))
        exact h1.inter (h2.inter (hmeas_inr_fin _ _))
    · simp only [E_set, Fin.lastCases_castSucc, E_mid]
      split_ifs with hgap
      · have h1 : MeasurableSet {τ : RenewalStage I E | τ.1 = iv q.castSucc} :=
          (measurableSet_singleton _).preimage measurable_fst
        have h2 : MeasurableSet {τ : RenewalStage I E | τ.2.1 = iv q.succ} :=
          (measurableSet_singleton _).preimage (measurable_fst.comp measurable_snd)
        have h3 : MeasurableSet {τ : RenewalStage I E | τ.2.2.1 = true} :=
          (measurableSet_singleton true).preimage
            (measurable_fst.comp (measurable_snd.comp measurable_snd))
        exact h1.inter (h2.inter h3)
      · have h1 : MeasurableSet {τ : RenewalStage I E | τ.1 = iv q.castSucc} :=
          (measurableSet_singleton _).preimage measurable_fst
        have h2 : MeasurableSet {τ : RenewalStage I E | τ.2.1 = iv q.succ} :=
          (measurableSet_singleton _).preimage (measurable_fst.comp measurable_snd)
        have h3 : MeasurableSet {τ : RenewalStage I E | τ.2.2.1 = false} :=
          (measurableSet_singleton false).preimage
            (measurable_fst.comp (measurable_snd.comp measurable_snd))
        have h4 : MeasurableSet {τ : RenewalStage I E |
            firstHitI τ.2.2.2 = (s q.succ).1 - (s q.castSucc).1 - 2 + 1} :=
          (measurableSet_singleton _).preimage (measurable_firstHitI.comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        exact h1.inter (h2.inter (h3.inter (h4.inter (hmeas_inr_fin _ _))))
  have hE_fst : ∀ (r : Fin (m + 1)) (τ : RenewalStage I E), τ ∈ E_set r → τ.1 = iv r := by
    intro r τ hτ
    refine Fin.lastCases ?_ (fun q ↦ ?_) r hτ
    · simp only [E_set, Fin.lastCases_last, E_last]
      split_ifs
      · intro h; exact h
      · intro h; exact h.1
    · simp only [E_set, Fin.lastCases_castSucc, E_mid]
      split_ifs <;> intro h <;> exact h.1
  have hE_snd : ∀ (r : Fin m) (τ : RenewalStage I E), τ ∈ E_set r.castSucc → τ.2.1 = iv r.succ := by
    intro r τ hτ
    simp only [E_set, Fin.lastCases_castSucc, E_mid] at hτ
    split_ifs at hτ <;> exact hτ.2.1
  have hgood_null : TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
      {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, σ n ∈ goodStageSet I E} = 0 := by
    have heq : {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, σ n ∈ goodStageSet I E} =
        {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, σ n ∉ (goodStageSet I E)ᶜ} := by
      ext σ; simp
    rw [heq]
    exact stageMarkov_ae_event hP hpi.1 measurableSet_goodStageSet.compl
      (stageStepMeasure_goodStageSet_compl hP hpi hH1)
  have hlink_null : TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
      {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, (σ (n + 1)).1 = (σ n).2.1} = 0 := by
    have hunion : {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, (σ (n + 1)).1 = (σ n).2.1} =
        ⋃ n : ℕ, {σ : ℕ → RenewalStage I E | (σ (n + 1)).1 ≠ (σ n).2.1} := by
      ext σ; simp
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    let eqSet : Set (RenewalStage I E × RenewalStage I E) :=
      {p | p.2.1 = p.1.2.1}
    have heqSet_eq : eqSet = ⋃ i : I,
        ({τ : RenewalStage I E | τ.2.1 = i} ×ˢ {τ' : RenewalStage I E | τ'.1 = i}) := by
      ext ⟨τ, τ'⟩
      simp only [eqSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
      exact ⟨fun h ↦ ⟨τ.2.1, rfl, h⟩, fun ⟨i, h1, h2⟩ ↦ h2.trans h1.symm⟩
    have hmeas_eq : MeasurableSet eqSet := by
      rw [heqSet_eq]
      exact MeasurableSet.iUnion fun i ↦
        ((measurableSet_singleton i).preimage (measurable_fst.comp measurable_snd)).prod
          ((measurableSet_singleton i).preimage measurable_fst)
    have hpre : ((fun σ : ℕ → RenewalStage I E ↦ (σ n, σ (n + 1))) ⁻¹' eqSetᶜ) =
        {σ : ℕ → RenewalStage I E | (σ (n + 1)).1 ≠ (σ n).2.1} := by
      ext σ; simp [eqSet]
    have hmeas_pair : Measurable fun σ : ℕ → RenewalStage I E ↦ (σ n, σ (n + 1)) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
    have hinit_p := initStageMeasure_isProbability hP hpi.1
    rw [← hpre, ← Measure.map_apply hmeas_pair hmeas_eq.compl,
      TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.compProd_apply hmeas_eq.compl]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun τ ↦ ?_)
    have hslice : Prod.mk τ ⁻¹' eqSetᶜ =
        ({τ.2.1}ᶜ : Set I) ×ˢ
          ((Set.univ : Set I) ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.univ : Set (ℕ → I ⊕ E)))) := by
      ext τ'; simp [eqSet]
    have hslice_meas : MeasurableSet (({τ.2.1}ᶜ : Set I) ×ˢ
        ((Set.univ : Set I) ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.univ : Set (ℕ → I ⊕ E))))) :=
      (measurableSet_singleton τ.2.1).compl.prod
        (MeasurableSet.univ.prod (MeasurableSet.univ.prod MeasurableSet.univ))
    dsimp only
    rw [hslice, stageKernel_def, Kernel.comap_apply, Kernel.ofFunOfCountable, Kernel.coe_mk,
      stageStepMeasure_def, Measure.sum_apply _ hslice_meas, tsum_fintype]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have := bernoulliMeasure_isProbability
      (switchingProb_nonneg hP.1 (fun a ↦ (hpi.1 a).le) τ.2.1 j)
      (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) τ.2.1 j)
    have := excursionLawFrom_isProbability hP τ.2.1
    simp only [smul_apply, Measure.prod_prod, Measure.dirac_apply' _
      (measurableSet_singleton τ.2.1).compl, Set.indicator_apply, Set.mem_compl_iff,
      Set.mem_singleton_iff, not_true_eq_false, ↓reduceIte, zero_mul, smul_zero]
  have hset_congr :
      TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
        {σ : ℕ → RenewalStage I E | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧
          (σ 0).1 = i0 ∧ ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w q} =
      TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
        {σ : ℕ → RenewalStage I E | ∀ r : Fin (m + 1), σ r.1 ∈ E_set r} := by
    let targetSet := {σ : ℕ → RenewalStage I E | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧
      (σ 0).1 = i0 ∧ ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w q}
    let badSet := {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, σ n ∈ goodStageSet I E} ∪
      {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, (σ (n + 1)).1 = (σ n).2.1}
    have hbad_null : TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
        badSet = 0 := measure_union_null hgood_null hlink_null
    have hsub1 : targetSet ⊆ {σ | ∀ r : Fin (m + 1), σ r.1 ∈ E_set r} ∪ badSet := by
      rintro σ ⟨hgood, h0, hq⟩
      by_cases hlink : ∀ n : ℕ, (σ (n + 1)).1 = (σ n).2.1
      · left
        have hrt_eq : ∀ r : Fin (m + 1), renewalTime r.1 z0 σ = (s r).1 := by
          intro r
          induction r using Fin.induction with
          | zero =>
            change renewalTime 0 z0 σ = (s 0).1
            rw [hrt0, hs0, Fin.val_zero]
          | succ r' ih =>
            have hprev_eq : renewalTime r'.1 z0 σ = (s r'.castSucc).1 := ih
            have hlt_gap : (s r'.castSucc).1 < (s r'.succ).1 :=
              hs_mono (Fin.castSucc_lt_succ (i := r'))
            have hsc : r'.succ.1 = r'.1 + 1 := rfl
            have hcs : r'.castSucc.1 = r'.1 := rfl
            rw [hsc]
            cases hgn : (σ r'.1).2.2.1 with
            | true =>
              have hrt_next : renewalTime (r'.1 + 1) z0 σ = (s r'.castSucc).1 + 1 := by
                rw [renewalTime_succ, ite_eq_left hgn, hprev_eq]
              have hq_next := hq ⟨(s r'.castSucc).1 + 1, by have hs_le := (s r'.succ).isLt; omega⟩
              rw [hstageEval_eq] at hq_next
              dsimp only at hq_next
              have hspec := Nat.find_spec
                (exists_renewalTime_interval (t := (s r'.castSucc).1 + 1) (z' := z0) (stages := σ)
                  (by simp [hrt0]))
              have hlt_s : renewalTime (r'.1 + 1) z0 σ < renewalTime (r'.1 + 1 + 1) z0 σ :=
                renewalTime_strictMono z0 σ (Nat.lt_succ_self _)
              have hidx : Nat.find
                  (exists_renewalTime_interval (t := (s r'.castSucc).1 + 1) (z' := z0)
                    (stages := σ) (by simp [hrt0])) = r'.1 + 1 :=
                renewalTime_interval_unique hspec.1 hspec.2 (by rw [hrt_next])
                  (by rw [← hrt_next]; exact hlt_s)
              simp only [hidx] at hq_next
              rw [ite_eq_left hrt_next.symm] at hq_next
              by_contra hne_s
              have hr_right := hw_between_isRight r' ((s r'.castSucc).1 + 1) (by omega) (by omega)
              rw [← hq_next] at hr_right
              simp at hr_right
            | false =>
              have hrt_next : renewalTime (r'.1 + 1) z0 σ =
                  (s r'.castSucc).1 + firstHitI (σ r'.1).2.2.2 + 1 := by
                rw [renewalTime_succ, ite_eq_right (by simp [hgn]), hprev_eq]
              have hst_good := hgood r'.1
              rw [mem_goodStageSet_iff, mem_goodExcursionSet_iff] at hst_good
              have hhit_ge : (s r'.succ).1 ≤ (s r'.castSucc).1 + firstHitI (σ r'.1).2.2.2 + 1 := by
                by_contra hlt_next
                push Not at hlt_next
                have hs_le := (s r'.succ).isLt
                have hq_next := hq ⟨renewalTime (r'.1 + 1) z0 σ, by omega⟩
                rw [hstageEval_eq] at hq_next
                dsimp only at hq_next
                have hspec := Nat.find_spec
                  (exists_renewalTime_interval (t := renewalTime (r'.1 + 1) z0 σ) (z' := z0)
                    (stages := σ) (by simp [hrt0]))
                have hidx : Nat.find
                    (exists_renewalTime_interval (t := renewalTime (r'.1 + 1) z0 σ) (z' := z0)
                      (stages := σ) (by simp [hrt0])) = r'.1 + 1 :=
                  renewalTime_interval_unique hspec.1 hspec.2 le_rfl
                    (renewalTime_strictMono z0 σ (Nat.lt_succ_self _))
                simp only [hidx, ↓reduceIte] at hq_next
                have hr_right := hw_between_isRight r' (renewalTime (r'.1 + 1) z0 σ)
                  (by omega) (by omega)
                rw [← hq_next] at hr_right
                simp at hr_right
              have hhit_le : (s r'.castSucc).1 + firstHitI (σ r'.1).2.2.2 + 1 ≤ (s r'.succ).1 := by
                by_contra hgt_next
                push Not at hgt_next
                have hq_s := hq (s r'.succ)
                rw [hstageEval_eq] at hq_s
                dsimp only at hq_s
                have hspec := Nat.find_spec
                  (exists_renewalTime_interval (t := (s r'.succ).1) (z' := z0) (stages := σ)
                    (by simp [hrt0]))
                have hidx : Nat.find
                    (exists_renewalTime_interval (t := (s r'.succ).1) (z' := z0) (stages := σ)
                      (by simp [hrt0])) = r'.1 :=
                  renewalTime_interval_unique hspec.1 hspec.2 (by rw [hprev_eq]; omega)
                    (by rw [hrt_next]; exact hgt_next)
                simp only [hidx] at hq_s
                have hne_s : (s r'.succ).1 ≠ renewalTime r'.1 z0 σ := by rw [hprev_eq]; omega
                rw [ite_eq_right hne_s, hw_at_s, hprev_eq] at hq_s
                have hidx_lt :
                    (s r'.succ).1 - (s r'.castSucc).1 - 1 < firstHitI (σ r'.1).2.2.2 := by
                  omega
                rcases Nat.eq_zero_or_pos ((s r'.succ).1 - (s r'.castSucc).1 - 1) with hz | hpos
                · rw [hz] at hq_s
                  have hr0 := hst_good.2
                  rw [hq_s] at hr0
                  simp at hr0
                · have hr := isRight_of_lt_firstHitI hpos hidx_lt
                  rw [hq_s] at hr
                  simp at hr
              omega
        intro r
        refine Fin.lastCases ?_ (fun q ↦ ?_) r
        · simp only [E_set, Fin.lastCases_last, E_last]
          have hrt_last : renewalTime m z0 σ = (s (Fin.last m)).1 := hrt_eq (Fin.last m)
          have hf_last : (σ m).1 = iv (Fin.last m) := by
            have hq_s := hq (s (Fin.last m))
            rw [hstageEval_eq] at hq_s
            dsimp only at hq_s
            have hspec := Nat.find_spec
              (exists_renewalTime_interval (t := (s (Fin.last m)).1) (z' := z0) (stages := σ)
                (by simp [hrt0]))
            have hlt_s := renewalTime_strictMono z0 σ (Nat.lt_succ_self m)
            have hidx : Nat.find
                (exists_renewalTime_interval (t := (s (Fin.last m)).1) (z' := z0) (stages := σ)
                  (by simp [hrt0])) = m :=
              renewalTime_interval_unique hspec.1 hspec.2 (by rw [hrt_last])
                (by rw [← hrt_last]; exact hlt_s)
            simp only [hidx] at hq_s
            rw [ite_eq_left hrt_last.symm, hw_at_s] at hq_s
            exact Sum.inl.inj hq_s
          split_ifs with htail
          · exact hf_last
          · have hs_lt_R : (s (Fin.last m)).1 < R := by
              have := (s (Fin.last m)).isLt
              omega
            have hgn : (σ m).2.2.1 = false := by
              cases hgn : (σ m).2.2.1 with
              | false => rfl
              | true =>
                exfalso
                have hrt_next : renewalTime (m + 1) z0 σ = (s (Fin.last m)).1 + 1 := by
                  rw [renewalTime_succ, ite_eq_left hgn, hrt_last]
                have hq_next := hq ⟨(s (Fin.last m)).1 + 1, by omega⟩
                rw [hstageEval_eq] at hq_next
                dsimp only at hq_next
                have hspec := Nat.find_spec
                  (exists_renewalTime_interval (t := (s (Fin.last m)).1 + 1) (z' := z0)
                    (stages := σ) (by simp [hrt0]))
                have hlt_s := renewalTime_strictMono z0 σ (Nat.lt_succ_self (m + 1))
                have hidx : Nat.find
                    (exists_renewalTime_interval (t := (s (Fin.last m)).1 + 1) (z' := z0)
                      (stages := σ) (by simp [hrt0])) = m + 1 :=
                  renewalTime_interval_unique hspec.1 hspec.2 (by rw [hrt_next])
                    (by rw [← hrt_next]; exact hlt_s)
                simp only [hidx] at hq_next
                rw [ite_eq_left hrt_next.symm] at hq_next
                have hr_right := hw_tail_isRight ((s (Fin.last m)).1 + 1) (by omega) (by omega)
                rw [← hq_next] at hr_right
                simp at hr_right
            refine ⟨hf_last, hgn, fun k ↦ ?_⟩
            have hrt_next : renewalTime (m + 1) z0 σ =
                (s (Fin.last m)).1 + firstHitI (σ m).2.2.2 + 1 := by
              rw [renewalTime_succ, ite_eq_right (by simp [hgn]), hrt_last]
            have hhit_gt : R < renewalTime (m + 1) z0 σ := by
              by_contra hle_r
              push Not at hle_r
              have hq_next := hq ⟨renewalTime (m + 1) z0 σ, by omega⟩
              rw [hstageEval_eq] at hq_next
              dsimp only at hq_next
              have hspec := Nat.find_spec
                (exists_renewalTime_interval (t := renewalTime (m + 1) z0 σ) (z' := z0)
                  (stages := σ) (by simp [hrt0]))
              have hidx : Nat.find
                  (exists_renewalTime_interval (t := renewalTime (m + 1) z0 σ) (z' := z0)
                    (stages := σ) (by simp [hrt0])) = m + 1 :=
                renewalTime_interval_unique hspec.1 hspec.2 le_rfl
                  (renewalTime_strictMono z0 σ (Nat.lt_succ_self _))
              simp only [hidx, ↓reduceIte] at hq_next
              have := one_le_firstHitI (σ m).2.2.2
              have hr_right := hw_tail_isRight (renewalTime (m + 1) z0 σ) (by omega) (by omega)
              rw [← hq_next] at hr_right
              simp at hr_right
            have hk_lt : k.1 < R - (s (Fin.last m)).1 := by have hk := k.2; omega
            have hq_k := hq ⟨(s (Fin.last m)).1 + k.1 + 1, by omega⟩
            rw [hstageEval_eq] at hq_k
            dsimp only at hq_k
            have hspec := Nat.find_spec
              (exists_renewalTime_interval (t := (s (Fin.last m)).1 + k.1 + 1) (z' := z0)
                (stages := σ) (by simp [hrt0]))
            have hidx : Nat.find
                (exists_renewalTime_interval (t := (s (Fin.last m)).1 + k.1 + 1) (z' := z0)
                  (stages := σ) (by simp [hrt0])) = m :=
              renewalTime_interval_unique hspec.1 hspec.2 (by rw [hrt_last]; omega) (by omega)
            simp only [hidx] at hq_k
            have hne_s : (s (Fin.last m)).1 + k.1 + 1 ≠ renewalTime m z0 σ := by
              rw [hrt_last]; omega
            rw [ite_eq_right hne_s] at hq_k
            have hsub_k : (s (Fin.last m)).1 + k.1 + 1 - renewalTime m z0 σ - 1 = k.1 := by
              rw [hrt_last]; omega
            rw [hsub_k] at hq_k
            change (σ m).2.2.2 k.1 = _
            rw [hq_k]
            exact (inr_getRight (hw_tail_isRight ((s (Fin.last m)).1 + k.1 + 1)
              (by omega) (by omega))).symm
        · simp only [E_set, Fin.lastCases_castSucc, E_mid]
          have hrt_q : renewalTime q.1 z0 σ = (s q.castSucc).1 := hrt_eq q.castSucc
          have hrt_qs : renewalTime (q.1 + 1) z0 σ = (s q.succ).1 := hrt_eq q.succ
          have hf_q : (σ q.1).1 = iv q.castSucc := by
            have hq_s := hq (s q.castSucc)
            rw [hstageEval_eq] at hq_s
            dsimp only at hq_s
            have hspec := Nat.find_spec
              (exists_renewalTime_interval (t := (s q.castSucc).1) (z' := z0) (stages := σ)
                (by simp [hrt0]))
            have hlt_s := renewalTime_strictMono z0 σ (Nat.lt_succ_self q.1)
            have hidx : Nat.find
                (exists_renewalTime_interval (t := (s q.castSucc).1) (z' := z0) (stages := σ)
                  (by simp [hrt0])) = q.1 :=
              renewalTime_interval_unique hspec.1 hspec.2 (by rw [hrt_q])
                (by rw [← hrt_q]; exact hlt_s)
            simp only [hidx] at hq_s
            rw [ite_eq_left hrt_q.symm, hw_at_s] at hq_s
            exact Sum.inl.inj hq_s
          have hf_qs : (σ q.1).2.1 = iv q.succ := by
            have hq_s := hq (s q.succ)
            rw [hstageEval_eq] at hq_s
            dsimp only at hq_s
            have hspec := Nat.find_spec
              (exists_renewalTime_interval (t := (s q.succ).1) (z' := z0) (stages := σ)
                (by simp [hrt0]))
            have hlt_s := renewalTime_strictMono z0 σ (Nat.lt_succ_self (q.1 + 1))
            have hidx : Nat.find
                (exists_renewalTime_interval (t := (s q.succ).1) (z' := z0) (stages := σ)
                  (by simp [hrt0])) = q.1 + 1 :=
              renewalTime_interval_unique hspec.1 hspec.2 (by rw [hrt_qs])
                (by rw [← hrt_qs]; exact hlt_s)
            simp only [hidx] at hq_s
            rw [ite_eq_left hrt_qs.symm, hw_at_s] at hq_s
            exact (hlink q.1).symm.trans (Sum.inl.inj hq_s)
          have hlt_gap : (s q.castSucc).1 < (s q.succ).1 := hs_mono (Fin.castSucc_lt_succ (i := q))
          have hcs : q.castSucc.1 = q.1 := rfl
          split_ifs with hgap
          · refine ⟨hf_q, hf_qs, ?_⟩
            cases hgn : (σ q.1).2.2.1 with
            | true => rw [hcs]; exact hgn
            | false =>
              exfalso
              rw [renewalTime_succ, ite_eq_right (by simp [hgn]), hrt_q] at hrt_qs
              have := one_le_firstHitI (σ q.1).2.2.2
              omega
          · have hgn : (σ q.1).2.2.1 = false := by
              cases hgn : (σ q.1).2.2.1 with
              | false => rfl
              | true =>
                exfalso
                rw [renewalTime_succ, ite_eq_left hgn, hrt_q] at hrt_qs
                omega
            have hrt_qs_hit : (s q.castSucc).1 + firstHitI (σ q.1).2.2.2 + 1 = (s q.succ).1 := by
              have hrt_succ := hrt_qs
              rw [renewalTime_succ, ite_eq_right (by simp [hgn]), hrt_q] at hrt_succ
              exact hrt_succ
            have := one_le_firstHitI (σ q.1).2.2.2
            have hhit_goal :
                firstHitI (σ q.castSucc.1).2.2.2 =
                  (s q.succ).1 - (s q.castSucc).1 - 2 + 1 := by
              change firstHitI (σ q.1).2.2.2 = (s q.succ).1 - (s q.castSucc).1 - 2 + 1
              omega
            refine ⟨hf_q, hf_qs, hgn, hhit_goal, fun k ↦ ?_⟩
            have hs_le := (s q.succ).isLt
            have hk_lt : k.1 < (s q.succ).1 - (s q.castSucc).1 - 1 := by have hk := k.2; omega
            have hq_k := hq ⟨(s q.castSucc).1 + k.1 + 1, by omega⟩
            rw [hstageEval_eq] at hq_k
            dsimp only at hq_k
            have hspec := Nat.find_spec
              (exists_renewalTime_interval (t := (s q.castSucc).1 + k.1 + 1) (z' := z0)
                (stages := σ) (by simp [hrt0]))
            have hidx : Nat.find
                (exists_renewalTime_interval (t := (s q.castSucc).1 + k.1 + 1) (z' := z0)
                  (stages := σ) (by simp [hrt0])) = q.1 :=
              renewalTime_interval_unique hspec.1 hspec.2 (by rw [hrt_q]; omega)
                (by rw [hrt_qs]; omega)
            simp only [hidx] at hq_k
            have hne_s : (s q.castSucc).1 + k.1 + 1 ≠ renewalTime q.1 z0 σ := by
              rw [hrt_q]; omega
            rw [ite_eq_right hne_s] at hq_k
            have hsub_k : (s q.castSucc).1 + k.1 + 1 - renewalTime q.1 z0 σ - 1 = k.1 := by
              rw [hrt_q]; omega
            rw [hsub_k] at hq_k
            change (σ q.1).2.2.2 k.1 = _
            rw [hq_k]
            exact (inr_getRight (hw_between_isRight q ((s q.castSucc).1 + k.1 + 1)
              (by omega) (by omega))).symm
      · exact Or.inr (Or.inr hlink)
    have hsub2 : {σ : ℕ → RenewalStage I E | ∀ r : Fin (m + 1), σ r.1 ∈ E_set r} ⊆
        targetSet ∪ badSet := by
      intro σ hmem
      by_cases hgood : ∀ n : ℕ, σ n ∈ goodStageSet I E
      · left
        have hrt_eq : ∀ r : Fin (m + 1), renewalTime r.1 z0 σ = (s r).1 := by
          intro r
          induction r using Fin.induction with
          | zero =>
            change renewalTime 0 z0 σ = (s 0).1
            rw [hrt0, hs0, Fin.val_zero]
          | succ r' ih =>
            have hm_r := hmem r'.castSucc
            simp only [E_set, Fin.lastCases_castSucc, E_mid] at hm_r
            have hlt_gap : (s r'.castSucc).1 < (s r'.succ).1 :=
              hs_mono (Fin.castSucc_lt_succ (i := r'))
            have hsc : r'.succ.1 = r'.1 + 1 := rfl
            have hcs : r'.castSucc.1 = r'.1 := rfl
            rw [hsc]
            rw [hcs] at ih
            split_ifs at hm_r with hgap
            · have hgn_t : (σ r'.1).2.2.1 = true := hm_r.2.2
              rw [renewalTime_succ, ite_eq_left hgn_t, ih, hgap]
            · have hgn_f : (σ r'.1).2.2.1 = false := hm_r.2.2.1
              rw [renewalTime_succ, ite_eq_right (by simp [hgn_f]), ih]
              have hhit := hm_r.2.2.2.1
              change firstHitI (σ r'.1).2.2.2 = (s r'.succ).1 - (s r'.castSucc).1 - 2 + 1 at hhit
              rw [hhit]
              omega
        have hf_eq : ∀ r : Fin (m + 1), (σ r.1).1 = iv r := fun r ↦
          hE_fst r (σ r.1) (hmem r)
        have h0 : (σ 0).1 = i0 := by
          have h := hf_eq 0
          simpa [hiv0] using h
        refine ⟨hgood, h0, fun q ↦ ?_⟩
        rw [hstageEval_eq]
        dsimp only
        by_cases hq_left : (w q).isLeft
        · obtain ⟨r, hr⟩ := visSteps_complete hw0_left q hq_left
          have hq_val : q.1 = renewalTime r.1 z0 σ := by
            rw [hrt_eq r]
            exact congrArg Fin.val hr.symm
          have hspec := Nat.find_spec
            (exists_renewalTime_interval (t := q.1) (z' := z0) (stages := σ) (by simp [hrt0]))
          have hlt_s := renewalTime_strictMono z0 σ (Nat.lt_succ_self r.1)
          have hidx : Nat.find
              (exists_renewalTime_interval (t := q.1) (z' := z0) (stages := σ) (by simp [hrt0])) =
              r.1 :=
            renewalTime_interval_unique hspec.1 hspec.2 (by rw [hq_val])
              (by rw [hq_val]; exact hlt_s)
          rw [hidx, ite_eq_left hq_val, hf_eq r, ← hr, hw_at_s r]
        · have hex_r : ∃ r : Fin (m + 1), (s r).1 ≤ q.1 := ⟨0, by rw [hs0]; simp⟩
          let r_idx := Finset.max' (Finset.univ.filter fun r : Fin (m + 1) ↦ (s r).1 ≤ q.1)
            (let ⟨r, hr⟩ := hex_r; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩)
          have hr_mem : r_idx ∈ Finset.univ.filter fun r : Fin (m + 1) ↦ (s r).1 ≤ q.1 :=
            Finset.max'_mem _ _
          have hr_le : (s r_idx).1 ≤ q.1 := (Finset.mem_filter.mp hr_mem).2
          have hr_ne : (s r_idx).1 ≠ q.1 := by
            intro heq
            have hq_eq : q = s r_idx := Fin.ext heq.symm
            rw [hq_eq] at hq_left
            exact absurd (hs_left r_idx) hq_left
          have hr_lt_next : q.1 < renewalTime (r_idx.1 + 1) z0 σ := by
            rcases Fin.eq_or_lt_of_le (Fin.le_last r_idx) with hr_eq | hr_lt
            · rw [hr_eq]
              have hle_last : (s (Fin.last m)).1 ≤ q.1 := hr_eq ▸ hr_le
              have hne_last : (s (Fin.last m)).1 ≠ q.1 := hr_eq ▸ hr_ne
              have hm_last := hmem (Fin.last m)
              simp only [E_set, Fin.lastCases_last, E_last] at hm_last
              split_ifs at hm_last with htail
              · have hq_lt := q.isLt
                omega
              · have hst := hgood m
                rw [mem_goodStageSet_iff, mem_goodExcursionSet_iff] at hst
                have hm_last_eq : (Fin.last m).1 = m := rfl
                have hgt : R - (s (Fin.last m)).1 - 1 + 1 ≤ firstHitI (σ m).2.2.2 :=
                  lt_firstHitI_of_isRight_of_exists hst.1 fun j hj1 hjb ↦ by
                    have hzk := hm_last.2.2 ⟨j, by omega⟩
                    rw [hm_last_eq] at hzk
                    change (σ m).2.2.2 j = _ at hzk
                    rw [hzk]
                    exact Sum.isRight_inr
                have hgn_m : (σ m).2.2.1 = false := by
                  simpa [hm_last_eq] using hm_last.2.1
                have hrt_m : renewalTime m z0 σ = (s (Fin.last m)).1 := hrt_eq (Fin.last m)
                rw [hm_last_eq, renewalTime_succ, ite_eq_right (by simp [hgn_m]), hrt_m]
                have hq_lt := q.isLt
                omega
            · let r' : Fin m := ⟨r_idx.1, Fin.lt_def.mp hr_lt⟩
              have hr_eq : r_idx = r'.castSucc := Fin.ext rfl
              rw [hr_eq]
              have hnot_le : ¬ (s r'.succ).1 ≤ q.1 := by
                intro hle
                have hle_max := Finset.le_max'
                  (Finset.univ.filter fun r : Fin (m + 1) ↦ (s r).1 ≤ q.1)
                  r'.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
                have hle_r : (r'.succ).1 ≤ r_idx.1 := Fin.le_def.mp hle_max
                have hlt_r : (r'.castSucc).1 < (r'.succ).1 := by
                  simp [Fin.val_castSucc, Fin.val_succ]
                change r'.succ.1 ≤ r'.1 at hle_r
                omega
              have hr_succ : renewalTime (r'.castSucc.1 + 1) z0 σ = (s r'.succ).1 := hrt_eq r'.succ
              rw [hr_succ]
              omega
          have hspec := Nat.find_spec
            (exists_renewalTime_interval (t := q.1) (z' := z0) (stages := σ) (by simp [hrt0]))
          have hidx : Nat.find
              (exists_renewalTime_interval (t := q.1) (z' := z0) (stages := σ) (by simp [hrt0])) =
              r_idx.1 :=
            renewalTime_interval_unique hspec.1 hspec.2
              (by rw [hrt_eq r_idx]; exact hr_le) hr_lt_next
          have hne_rt : q.1 ≠ renewalTime r_idx.1 z0 σ := by rw [hrt_eq r_idx]; exact hr_ne.symm
          rw [hidx, ite_eq_right hne_rt]
          rcases Fin.eq_or_lt_of_le (Fin.le_last r_idx) with hr_eq | hr_lt
          · rw [hr_eq]
            have hle_last : (s (Fin.last m)).1 ≤ q.1 := hr_eq ▸ hr_le
            have hne_last : (s (Fin.last m)).1 ≠ q.1 := hr_eq ▸ hr_ne
            have hm_last := hmem (Fin.last m)
            simp only [E_set, Fin.lastCases_last, E_last] at hm_last
            split_ifs at hm_last with htail
            · have hq_lt := q.isLt
              omega
            · have hrt_l : renewalTime m z0 σ = (s (Fin.last m)).1 := hrt_eq (Fin.last m)
              have hk_lt : q.1 - renewalTime m z0 σ - 1 < R - (s (Fin.last m)).1 - 1 + 1 := by
                rw [hrt_l]; have hq_lt := q.isLt; omega
              have hzk := hm_last.2.2 ⟨q.1 - renewalTime m z0 σ - 1, hk_lt⟩
              have hm_last_eq : (Fin.last m).1 = m := rfl
              rw [hm_last_eq] at hzk ⊢
              change (σ m).2.2.2 (q.1 - renewalTime m z0 σ - 1) = w q
              rw [hzk, inr_getRight]
              have hq_idx : (⟨(s (Fin.last m)).1 + (q.1 - renewalTime m z0 σ - 1) + 1,
                  by omega⟩ : Fin (R + 1)) = q := by
                ext; dsimp; rw [hrt_l]; omega
              rw [hq_idx]
          · let r' : Fin m := ⟨r_idx.1, Fin.lt_def.mp hr_lt⟩
            have hr_eq : r_idx = r'.castSucc := Fin.ext rfl
            rw [hr_eq]
            have hle_r' : (s r'.castSucc).1 ≤ q.1 := hr_eq ▸ hr_le
            have hne_r' : (s r'.castSucc).1 ≠ q.1 := hr_eq ▸ hr_ne
            have hm_mid := hmem r'.castSucc
            simp only [E_set, Fin.lastCases_castSucc, E_mid] at hm_mid
            have hrt_r : renewalTime r'.1 z0 σ = (s r'.castSucc).1 := hrt_eq r'.castSucc
            have hrt_rs : renewalTime (r'.1 + 1) z0 σ = (s r'.succ).1 := hrt_eq r'.succ
            have hrl_lt : q.1 < (s r'.succ).1 := by
              have hrt_s1 : renewalTime (r_idx.1 + 1) z0 σ = (s r'.succ).1 := hrt_rs
              rw [← hrt_s1]
              exact hr_lt_next
            split_ifs at hm_mid with hgap
            · rw [hgap] at hrl_lt
              omega
            · have hk_lt : q.1 - renewalTime r'.1 z0 σ - 1 <
                  (s r'.succ).1 - (s r'.castSucc).1 - 2 + 1 := by
                rw [hrt_r]
                omega
              have hzk := hm_mid.2.2.2.2 ⟨q.1 - renewalTime r'.1 z0 σ - 1, hk_lt⟩
              have hcs_eq : r'.castSucc.1 = r'.1 := rfl
              rw [hcs_eq] at hzk ⊢
              change (σ r'.1).2.2.2 (q.1 - renewalTime r'.1 z0 σ - 1) = w q
              rw [hzk, inr_getRight]
              have hq_idx : (⟨(s r'.castSucc).1 + (q.1 - renewalTime r'.1 z0 σ - 1) + 1,
                  by have := (s r'.succ).isLt; omega⟩ : Fin (R + 1)) = q := by
                ext; dsimp; rw [hrt_r]; omega
              rw [hq_idx]
      · exact Or.inr (Or.inl hgood)
    refine le_antisymm ?_ ?_
    · calc
        TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi) targetSet
          ≤ TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
              ({σ | ∀ r : Fin (m + 1), σ r.1 ∈ E_set r} ∪ badSet) := measure_mono hsub1
        _ ≤ TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
              {σ | ∀ r : Fin (m + 1), σ r.1 ∈ E_set r} +
            TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
              badSet := measure_union_le _ _
        _ = TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
              {σ | ∀ r : Fin (m + 1), σ r.1 ∈ E_set r} := by rw [hbad_null, add_zero]
    · calc
        TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
            {σ | ∀ r : Fin (m + 1), σ r.1 ∈ E_set r}
          ≤ TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
              (targetSet ∪ badSet) := measure_mono hsub2
        _ ≤ TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
              targetSet +
            TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
              badSet := measure_union_le _ _
        _ = TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
              targetSet := by rw [hbad_null, add_zero]
  rw [hset_congr, stageMarkov_cylinder_prod hP hpi.1 m iv E_set hE_meas hE_fst hE_snd, hiv0]
  rw [Fin.prod_univ_castSucc]
  have hmid_val : ∀ r : Fin m,
      stageStepMeasure hP pi (iv r.castSucc) (E_set r.castSucc) =
        ENNReal.ofReal (pathProd P w (s r.castSucc).1 (s r.succ).1) := by
    intro r
    simp only [E_set, Fin.lastCases_castSucc, E_mid]
    have hlt_gap : (s r.castSucc).1 < (s r.succ).1 := hs_mono Fin.castSucc_lt_succ
    split_ifs with hgap
    · have hset_eq : {τ : RenewalStage I E | τ.1 = iv r.castSucc ∧ τ.2.1 = iv r.succ ∧
          τ.2.2.1 = true} =
          {τ : RenewalStage I E | τ.1 = iv r.castSucc ∧ τ.2.1 = iv r.succ ∧
            τ.2.2.1 ∈ ({true} : Set Bool) ∧ τ.2.2.2 ∈ (Set.univ : Set (ℕ → I ⊕ E))} := by
        ext τ; simp
      rw [hset_eq, stageStepMeasure_apply_dirac hP hpi.1 (iv r.castSucc) (iv r.succ)
        (measurableSet_singleton true) MeasurableSet.univ]
      have := excursionLawFrom_isProbability hP (iv r.castSucc)
      have hbern := bernoulliMeasure_singleton_true (switchingProb P pi (iv r.castSucc) (iv r.succ))
      have hs_next : (⟨(s r.castSucc).1 + 1, by omega⟩ : Fin (R + 1)) = s r.succ :=
        Fin.ext hgap.symm
      rw [hbern, measure_univ, mul_one,
        ← ENNReal.ofReal_mul (inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) _ _),
        inducedVisibleMatrix_mul_switchingProb hP.1 (fun a ↦ (hpi.1 a).le),
        hgap, pathProd_succ P w (by omega), hs_next,
        hw_at_s r.castSucc, hw_at_s r.succ, blockII_apply]
    · set M := (s r.succ).1 - (s r.castSucc).1 - 2
      set d : Fin (M + 1) → E := fun k ↦
        (w ⟨(s r.castSucc).1 + k.1 + 1, by have hk := k.2; omega⟩).getRight
          (hw_between_isRight r ((s r.castSucc).1 + k.1 + 1)
            (by omega) (by have hk := k.2; omega))
      have hd_eq : ∀ k : Fin (M + 1),
          w ⟨(s r.castSucc).1 + k.1 + 1, by have hk := k.2; omega⟩ = .inr (d k) := fun k ↦ by
        have hr := hw_between_isRight r ((s r.castSucc).1 + k.1 + 1)
          (by omega) (by have hk := k.2; omega)
        cases hwk : w ⟨(s r.castSucc).1 + k.1 + 1, by have hk := k.2; omega⟩ with
        | inl i => simp [hwk] at hr
        | inr e => simp [d, hwk]
      have hset_eq : {τ : RenewalStage I E | τ.1 = iv r.castSucc ∧ τ.2.1 = iv r.succ ∧
          τ.2.2.1 = false ∧ firstHitI τ.2.2.2 = M + 1 ∧
          ∀ k : Fin (M + 1), τ.2.2.2 k.1 = .inr (d k)} =
          {τ : RenewalStage I E | τ.1 = iv r.castSucc ∧ τ.2.1 = iv r.succ ∧
            τ.2.2.1 ∈ ({false} : Set Bool) ∧
            τ.2.2.2 ∈ {z : ℕ → I ⊕ E | firstHitI z = M + 1 ∧
              ∀ k : Fin (M + 1), z k.1 = .inr (d k)}} := by
        ext τ; simp
      have hZ_meas : MeasurableSet {z : ℕ → I ⊕ E | firstHitI z = M + 1 ∧
          ∀ k : Fin (M + 1), z k.1 = .inr (d k)} := by
        have h1 : MeasurableSet {z : ℕ → I ⊕ E | firstHitI z = M + 1} :=
          (measurableSet_singleton (M + 1)).preimage measurable_firstHitI
        have h2 : MeasurableSet {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)} := by
          have heq : {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)} =
              ⋂ k : Fin (M + 1), (fun z : ℕ → I ⊕ E ↦ z k.1) ⁻¹' {.inr (d k)} := by
            ext z; simp
          rw [heq]
          exact MeasurableSet.iInter fun k ↦
            (measurableSet_singleton _).preimage (measurable_pi_apply k.1)
        exact h1.inter h2
      rw [hset_eq, stageStepMeasure_apply_dirac hP hpi.1 (iv r.castSucc) (iv r.succ)
        (measurableSet_singleton false) hZ_meas]
      have hbern := bernoulliMeasure_singleton_false
        (switchingProb P pi (iv r.castSucc) (iv r.succ))
      have hexc : excursionLawFrom hP (iv r.castSucc)
          {z : ℕ → I ⊕ E | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)} =
          ENNReal.ofReal (entranceOrDefaultDist P (iv r.castSucc) (d 0) *
            (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi) := by
        have hex_null : excursionLawFrom hP (iv r.castSucc) (goodExcursionSet I E)ᶜ = 0 := by
          rw [excursionLawFrom_def]
          exact chainPathLaw_goodExcursionSet_compl hP hpi hH1
            (entranceOrDefaultDist_nonneg hP.1 _) (entranceOrDefaultDist_sum_eq_one P _)
        have hcongr : excursionLawFrom hP (iv r.castSucc)
            {z | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)} =
            excursionLawFrom hP (iv r.castSucc)
              (goodExcursionSet I E ∩
                {z | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) := by
          refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
          have hsub : {z : ℕ → I ⊕ E | firstHitI z = M + 1 ∧
              ∀ k : Fin (M + 1), z k.1 = .inr (d k)} ⊆
              (goodExcursionSet I E ∩
                {z | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) ∪
                (goodExcursionSet I E)ᶜ := by
            intro z hz
            by_cases hg : z ∈ goodExcursionSet I E
            · exact Or.inl ⟨hg, hz⟩
            · exact Or.inr hg
          calc
            excursionLawFrom hP (iv r.castSucc)
                {z | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)}
              ≤ excursionLawFrom hP (iv r.castSucc)
                  ((goodExcursionSet I E ∩
                    {z | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) ∪
                    (goodExcursionSet I E)ᶜ) := measure_mono hsub
            _ ≤ excursionLawFrom hP (iv r.castSucc)
                  (goodExcursionSet I E ∩
                    {z | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) +
                  excursionLawFrom hP (iv r.castSucc) (goodExcursionSet I E)ᶜ :=
                measure_union_le _ _
            _ = excursionLawFrom hP (iv r.castSucc)
                  (goodExcursionSet I E ∩
                    {z | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) := by
                rw [hex_null, add_zero]
        rw [hcongr, excursionLawFrom_def]
        exact chainPathLaw_firstHitI_from_inr hP hpi hH1
          (entranceOrDefaultDist_nonneg hP.1 _) M d
      rw [hbern, hexc]
      have hnn1 : 0 ≤ inducedVisibleMatrix P pi (iv r.castSucc) (iv r.succ) :=
        inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) _ _
      have hnn2 : 0 ≤ 1 - switchingProb P pi (iv r.castSucc) (iv r.succ) :=
        sub_nonneg.mpr (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) _ _)
      rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2)]
      congr 1
      have hsw := inducedVisibleMatrix_mul_one_sub_switchingProb
        hP.1 (fun a ↦ (hpi.1 a).le) (iv r.castSucc) (iv r.succ)
      have hent := sum_blockIE_mul_entranceOrDefaultDist hP.1 (iv r.castSucc) (d 0)
      have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
      have hpi_eq : piHatI pi (iv r.succ) * piMassI pi = pi (.inl (iv r.succ)) := by
        simp only [piHatI_apply]
        rw [mul_comm, mul_inv_cancel_left₀ hI_pos.ne']
      have hseg := pathProd_segment_between P w d (by omega) (s r.succ).2 hd_eq
      rw [hseg, hw_at_s r.castSucc, hw_at_s r.succ, hH1 (d (Fin.last M)) (iv r.succ)]
      calc
        inducedVisibleMatrix P pi (iv r.castSucc) (iv r.succ) *
            (1 - switchingProb P pi (iv r.castSucc) (iv r.succ)) *
            (entranceOrDefaultDist P (iv r.castSucc) (d 0) *
              (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi)
          = ((inducedVisibleMatrix P pi (iv r.castSucc) (iv r.succ) *
              (1 - switchingProb P pi (iv r.castSucc) (iv r.succ))) *
              entranceOrDefaultDist P (iv r.castSucc) (d 0)) *
              (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi := by ring
        _ = (blockIE P (iv r.castSucc) (d 0) * piHatI pi (iv r.succ)) *
              (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * piMassI pi := by
            rw [hsw]
            have hreassoc : (∑ e : E, blockIE P (iv r.castSucc) e) * piHatI pi (iv r.succ) *
                entranceOrDefaultDist P (iv r.castSucc) (d 0) =
                ((∑ e : E, blockIE P (iv r.castSucc) e) *
                  entranceOrDefaultDist P (iv r.castSucc) (d 0)) * piHatI pi (iv r.succ) := by ring
            rw [hreassoc, hent]
        _ = blockIE P (iv r.castSucc) (d 0) *
              (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) *
              (piHatI pi (iv r.succ) * piMassI pi) := by ring
        _ = P (.inl (iv r.castSucc)) (.inr (d 0)) *
              (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * pi (.inl (iv r.succ)) := by
            rw [hpi_eq, blockIE_apply]
  have hlast_val : stageStepMeasure hP pi (iv (Fin.last m)) (E_set (Fin.last m)) =
      ENNReal.ofReal (pathProd P w (s (Fin.last m)).1 R) := by
    simp only [E_set, Fin.lastCases_last, E_last]
    split_ifs with htail
    · have hunion : {τ : RenewalStage I E | τ.1 = iv (Fin.last m)} =
          ⋃ j : I, {τ : RenewalStage I E | τ.1 = iv (Fin.last m) ∧ τ.2.1 = j ∧
            τ.2.2.1 ∈ (Set.univ : Set Bool) ∧ τ.2.2.2 ∈ (Set.univ : Set (ℕ → I ⊕ E))} := by
        ext τ; simp
      have hdisj : Pairwise (Function.onFun Disjoint fun j : I ↦
          {τ : RenewalStage I E | τ.1 = iv (Fin.last m) ∧ τ.2.1 = j ∧
            τ.2.2.1 ∈ (Set.univ : Set Bool) ∧ τ.2.2.2 ∈ (Set.univ : Set (ℕ → I ⊕ E))}) := by
        intro j₁ j₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro τ h1 h2
        exact hne (h1.2.1.symm.trans h2.2.1)
      have hmeas_j : ∀ j : I, MeasurableSet
          {τ : RenewalStage I E | τ.1 = iv (Fin.last m) ∧ τ.2.1 = j ∧
            τ.2.2.1 ∈ (Set.univ : Set Bool) ∧ τ.2.2.2 ∈ (Set.univ : Set (ℕ → I ⊕ E))} := by
        intro j
        have h1 : MeasurableSet {τ : RenewalStage I E | τ.1 = iv (Fin.last m)} :=
          (measurableSet_singleton _).preimage measurable_fst
        have h2 : MeasurableSet {τ : RenewalStage I E | τ.2.1 = j} :=
          (measurableSet_singleton _).preimage (measurable_fst.comp measurable_snd)
        exact h1.inter (h2.inter (MeasurableSet.univ.inter MeasurableSet.univ))
      rw [hunion, measure_iUnion hdisj hmeas_j, tsum_fintype]
      have hterm : ∀ j : I,
          stageStepMeasure hP pi (iv (Fin.last m))
            {τ | τ.1 = iv (Fin.last m) ∧ τ.2.1 = j ∧
              τ.2.2.1 ∈ (Set.univ : Set Bool) ∧ τ.2.2.2 ∈ (Set.univ : Set (ℕ → I ⊕ E))} =
            ENNReal.ofReal (inducedVisibleMatrix P pi (iv (Fin.last m)) j) := by
        intro j
        rw [stageStepMeasure_apply_dirac hP hpi.1 _ j MeasurableSet.univ MeasurableSet.univ]
        have := bernoulliMeasure_isProbability
          (switchingProb_nonneg hP.1 (fun a ↦ (hpi.1 a).le) (iv (Fin.last m)) j)
          (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) (iv (Fin.last m)) j)
        have := excursionLawFrom_isProbability hP (iv (Fin.last m))
        simp only [measure_univ, mul_one]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun j _ ↦ inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) _ j),
        inducedVisibleMatrix_rowSum_eq_one hP hpi.1 _, htail, pathProd_self]
    · set M := R - (s (Fin.last m)).1 - 1
      set d : Fin (M + 1) → E := fun k ↦
        (w ⟨(s (Fin.last m)).1 + k.1 + 1, by have hk := k.2; omega⟩).getRight
          (hw_tail_isRight ((s (Fin.last m)).1 + k.1 + 1)
            (by omega) (by have hk := k.2; omega))
      have hd_eq : ∀ k : Fin (M + 1),
          w ⟨(s (Fin.last m)).1 + k.1 + 1, by have hk := k.2; omega⟩ = .inr (d k) := fun k ↦ by
        have hr := hw_tail_isRight ((s (Fin.last m)).1 + k.1 + 1)
          (by omega) (by have hk := k.2; omega)
        cases hwk : w ⟨(s (Fin.last m)).1 + k.1 + 1, by have hk := k.2; omega⟩ with
        | inl i => simp [hwk] at hr
        | inr e => simp [d, hwk]
      have hunion : {τ : RenewalStage I E | τ.1 = iv (Fin.last m) ∧ τ.2.2.1 = false ∧
          ∀ k : Fin (M + 1), τ.2.2.2 k.1 = .inr (d k)} =
          ⋃ j : I, {τ : RenewalStage I E | τ.1 = iv (Fin.last m) ∧ τ.2.1 = j ∧
            τ.2.2.1 ∈ ({false} : Set Bool) ∧
            τ.2.2.2 ∈ {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}} := by
        ext τ; simp
      have hdisj : Pairwise (Function.onFun Disjoint fun j : I ↦
          {τ : RenewalStage I E | τ.1 = iv (Fin.last m) ∧ τ.2.1 = j ∧
            τ.2.2.1 ∈ ({false} : Set Bool) ∧
            τ.2.2.2 ∈ {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}}) := by
        intro j₁ j₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro τ h1 h2
        exact hne (h1.2.1.symm.trans h2.2.1)
      have hZ_meas : MeasurableSet {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)} := by
        have heq : {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)} =
            ⋂ k : Fin (M + 1), (fun z : ℕ → I ⊕ E ↦ z k.1) ⁻¹' {.inr (d k)} := by
          ext z; simp
        rw [heq]
        exact MeasurableSet.iInter fun k ↦
          (measurableSet_singleton _).preimage (measurable_pi_apply k.1)
      have hmeas_j : ∀ j : I, MeasurableSet
          {τ : RenewalStage I E | τ.1 = iv (Fin.last m) ∧ τ.2.1 = j ∧
            τ.2.2.1 ∈ ({false} : Set Bool) ∧
            τ.2.2.2 ∈ {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}} := by
        intro j
        have h1 : MeasurableSet {τ : RenewalStage I E | τ.1 = iv (Fin.last m)} :=
          (measurableSet_singleton _).preimage measurable_fst
        have h2 : MeasurableSet {τ : RenewalStage I E | τ.2.1 = j} :=
          (measurableSet_singleton _).preimage (measurable_fst.comp measurable_snd)
        have h3 : MeasurableSet {τ : RenewalStage I E | τ.2.2.1 ∈ ({false} : Set Bool)} :=
          (measurableSet_singleton false).preimage
            (measurable_fst.comp (measurable_snd.comp measurable_snd))
        exact h1.inter (h2.inter (h3.inter
          (hZ_meas.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
      rw [hunion, measure_iUnion hdisj hmeas_j, tsum_fintype]
      have hexc : excursionLawFrom hP (iv (Fin.last m))
          {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)} =
          ENNReal.ofReal (entranceOrDefaultDist P (iv (Fin.last m)) (d 0) *
            ∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) := by
        have hex_null : excursionLawFrom hP (iv (Fin.last m)) (goodExcursionSet I E)ᶜ = 0 := by
          rw [excursionLawFrom_def]
          exact chainPathLaw_goodExcursionSet_compl hP hpi hH1
            (entranceOrDefaultDist_nonneg hP.1 _) (entranceOrDefaultDist_sum_eq_one P _)
        have hcongr : excursionLawFrom hP (iv (Fin.last m))
            {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)} =
            excursionLawFrom hP (iv (Fin.last m))
              (goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) := by
          refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
          have hsub : {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)} ⊆
              (goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) ∪
                (goodExcursionSet I E)ᶜ := by
            intro z hz
            by_cases hg : z ∈ goodExcursionSet I E
            · exact Or.inl ⟨hg, hz⟩
            · exact Or.inr hg
          calc
            excursionLawFrom hP (iv (Fin.last m))
                {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}
              ≤ excursionLawFrom hP (iv (Fin.last m))
                  ((goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) ∪
                    (goodExcursionSet I E)ᶜ) := measure_mono hsub
            _ ≤ excursionLawFrom hP (iv (Fin.last m))
                  (goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) +
                  excursionLawFrom hP (iv (Fin.last m)) (goodExcursionSet I E)ᶜ :=
                measure_union_le _ _
            _ = excursionLawFrom hP (iv (Fin.last m))
                  (goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) := by
                rw [hex_null, add_zero]
        rw [hcongr, excursionLawFrom_def]
        exact chainPathLaw_inr_prefix_eq hP hpi hH1
          (entranceOrDefaultDist_nonneg hP.1 _) (entranceOrDefaultDist_sum_eq_one P _) M d
      have hterm : ∀ j : I,
          stageStepMeasure hP pi (iv (Fin.last m))
            {τ | τ.1 = iv (Fin.last m) ∧ τ.2.1 = j ∧ τ.2.2.1 ∈ ({false} : Set Bool) ∧
              τ.2.2.2 ∈ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}} =
            ENNReal.ofReal ((inducedVisibleMatrix P pi (iv (Fin.last m)) j *
              (1 - switchingProb P pi (iv (Fin.last m)) j)) *
              (entranceOrDefaultDist P (iv (Fin.last m)) (d 0) *
                ∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ))) := by
        intro j
        rw [stageStepMeasure_apply_dirac hP hpi.1 _ j (measurableSet_singleton false) hZ_meas]
        have hbern := bernoulliMeasure_singleton_false
          (switchingProb P pi (iv (Fin.last m)) j)
        rw [hbern, hexc]
        have hnn1 : 0 ≤ inducedVisibleMatrix P pi (iv (Fin.last m)) j :=
          inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) _ _
        have hnn2 : 0 ≤ 1 - switchingProb P pi (iv (Fin.last m)) j :=
          sub_nonneg.mpr (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) _ _)
        rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2)]
      simp_rw [hterm]
      have hnn_j : ∀ j ∈ (Finset.univ : Finset I),
          0 ≤ (inducedVisibleMatrix P pi (iv (Fin.last m)) j *
            (1 - switchingProb P pi (iv (Fin.last m)) j)) *
            (entranceOrDefaultDist P (iv (Fin.last m)) (d 0) *
              ∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) := fun j _ ↦
        mul_nonneg (mul_nonneg (inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) _ _)
          (sub_nonneg.mpr (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) _ _)))
          (mul_nonneg (entranceOrDefaultDist_nonneg hP.1 _ _)
            (Finset.prod_nonneg fun k _ ↦ hP.1 _ _))
      rw [← ENNReal.ofReal_sum_of_nonneg hnn_j, ← Finset.sum_mul]
      have hsum_j : ∑ j : I, inducedVisibleMatrix P pi (iv (Fin.last m)) j *
          (1 - switchingProb P pi (iv (Fin.last m)) j) =
          ∑ e : E, blockIE P (iv (Fin.last m)) e := by
        simp_rw [inducedVisibleMatrix_mul_one_sub_switchingProb hP.1 (fun a ↦ (hpi.1 a).le)]
        rw [← Finset.mul_sum, (piHatI_isPositiveDist hpi.1).2, mul_one]
      rw [hsum_j, ← mul_assoc, sum_blockIE_mul_entranceOrDefaultDist hP.1 _ (d 0),
        pathProd_segment_tail P w d (by omega) hd_eq, hw_at_s (Fin.last m), blockIE_apply]
  simp_rw [hmid_val]
  rw [hlast_val]
  have hprod_seg :
      (∏ r : Fin m, ENNReal.ofReal (pathProd P w (s r.castSucc).1 (s r.succ).1)) *
        ENNReal.ofReal (pathProd P w (s (Fin.last m)).1 R) =
      ENNReal.ofReal (pathProd P w 0 R) := by
    have hnn_r : ∀ r ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ pathProd P w (s r.castSucc).1 (s r.succ).1 := fun r _ ↦
      Finset.prod_nonneg fun k _ ↦ by
        split_ifs
        · exact hP.1 _ _
        · exact zero_le_one
    rw [← ENNReal.ofReal_prod_of_nonneg hnn_r, ← ENNReal.ofReal_mul (Finset.prod_nonneg hnn_r)]
    congr 1
    have htel : ∀ k : ℕ, (hk : k ≤ m) →
        (∏ r : Fin k, pathProd P w
          (s ⟨r.1, by omega⟩).1 (s ⟨r.1 + 1, by omega⟩).1) =
        pathProd P w 0 (s ⟨k, by omega⟩).1 := by
      intro k hk
      induction k with
      | zero =>
        simp only [Fin.prod_univ_zero]
        have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0, hs0, Fin.val_zero, pathProd_self]
      | succ k ih =>
        simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), pathProd_mul_consecutive P w
          (Nat.zero_le _) (Fin.le_def.mp (hs_mono.monotone (Fin.mk_le_mk.mpr (by omega))))]
    have htel_m := htel m le_rfl
    have hfin_m : (∏ r : Fin m, pathProd P w (s r.castSucc).1 (s r.succ).1) =
        ∏ r : Fin m, pathProd P w (s ⟨r.1, by omega⟩).1 (s ⟨r.1 + 1, by omega⟩).1 := rfl
    have hlast_m : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hfin_m, htel_m, hlast_m, pathProd_mul_consecutive P w (Nat.zero_le _) (Fin.is_le _)]
  rw [hprod_seg, ← ENNReal.ofReal_mul ((piHatI_isPositiveDist hpi.1).1 i0).le,
    pathProd_zero_eq_finProd]

end StageEvaluation

end Papers.arxiv_2402_14019
