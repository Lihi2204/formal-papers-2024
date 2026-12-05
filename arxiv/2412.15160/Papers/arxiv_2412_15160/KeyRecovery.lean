module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.KeyRecoverySteps
public import Papers.arxiv_2412_15160.KeyRecoveryRegime

/-!
# Key-Recovery Steps 1–3, Parameter Regimes, and End-to-End Witness

This module formalizes the remaining cryptanalytic key-recovery steps, parameter comparisons,
small-twist structural bounds, and end-to-end witness from Section 5 of Couvreur, Pratihar,
Tanısalı, and Zappatore, "On the structure of the Schur squares of Twisted Generalized
Reed-Solomon codes and application to cryptanalysis" (`arXiv:2412.15160`, v2), under standard
Lean axioms:

1. **Step 1 Case 2 reconstruction (`step1_case2_reconstruct_from_shortenings`)**: for any
   codimension-one subspace `E ≤ Polynomial.degreeLT F k` with `3 ≤ k ≤ Fintype.card ι` and
   any `a ≤ k - 2`, there exists a `(k - 1)`-member family of `a`-element coordinate sets
   `J : Fin (k - 1) → Finset ι` with empty intersection `⋂ j, (J j : Set ι) = ∅` whose
   shortened subspaces reconstruct `E` at the polynomial level and `E.map ev` in the ambient
   code space.
2. **Step 2 (`squareSubspace_monomialOmit_singleton_eq_iff`, `step2_square_monomial_subcode_eq`,
   `step2_recover_eval_multiplier`, `step2_hook_pred_grs`, `step2_hook_zero_grs`)**: exact
   equivalence between `schurSquare (M.map ev) = grsCode α (v * v) (2 * k - 1)` and
   `2 ≤ (h : ℕ) ∧ (h : ℕ) + 3 ≤ k`, Möbius and multiplier recovery via
   `CodingTheory.mobius_of_eq_grsCode`, and recovery in the pathological cases `h = k - 1` and
   `h = 0` (`∀ i, α i ≠ 0`) via `grsCode ... (2 * k - 3)`.
3. **Step 3 (`step3_recover_hook`, `step3_recover_twist_and_coeff`,
   `tgrsCode_smul_multiplier`)**:
   membership characterization of monomial evaluations `ev (X ^ i)` recovering the hook `h`,
   interpolation recovery of `t` and `η` from any codeword outside `M.map ev`, and invariance of
   `tgrsCode` under unit multiplier scaling.
4. **Table 1 `[LR] ⊆ [CPTZ]` and Section 5.4 small `t`**: predicates `IsLavauzelleRennerRegime`,
   `lrHook`, and `lrTwist`, the embedding `[LR] ⊆ [CPTZ]` for `78 ≤ n` (`lr_in_cptz_range`), and
   the Section 5.4 Schur-square containment and Euclidean dual codimension `≤ 1` structure
   (`small_t_schurSquare_codim_le_one`).
5. **End-to-end `[51, 17]_{53}` witness over `ZMod 53`**: joint instantiation of Step 1 Case 1,
   Step 2 Sidelnikov–Shestakov recovery, and Step 3 parameter recovery on `[51, 17]_{53}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### Section 5.5: Concrete end-to-end `[51, 17]_{53}` key-recovery witness over `ZMod 53` -/

section EndToEndWitnessZMod53

local instance instFactPrime53KeyRecovery : Fact (Nat.Prime 53) := ⟨by decide⟩

/-- Canonical evaluation vector `i ↦ (i : ZMod 53)` on `Fin 51` for the `[51, 17]_{53}`
key-recovery witness. -/
def zmod53Eval (i : Fin 51) : ZMod 53 := (i.1 : ZMod 53)

/-- Defining formula for `zmod53Eval`. -/
theorem zmod53Eval_apply (i : Fin 51) : zmod53Eval i = (i.1 : ZMod 53) := (rfl)

/-- `zmod53Eval : Fin 51 → ZMod 53` is injective. -/
theorem zmod53Eval_injective : Function.Injective zmod53Eval := by
  intro i j hij
  have hval := congrArg ZMod.val hij
  simp only [zmod53Eval_apply, ZMod.val_natCast] at hval
  rw [Nat.mod_eq_of_lt (by omega : i.1 < 53), Nat.mod_eq_of_lt (by omega : j.1 < 53)] at hval
  exact Fin.ext hval

/-- Joint parameter and code verification for the `[51, 17]_{53}` single-twist TGRS code
(`n = 51, k = 17, t = 17, h = 2, η = 1`). -/
theorem key_recovery_witness_zmod53_params (v : Fin 51 → (ZMod 53)ˣ) :
    let h : Fin 17 := 2
    let C := tgrsCode zmod53Eval v (![h] : Fin 1 → Fin 17) ![17] ![1]
    17 ≤ (17 : ℕ) ∧ 17 ≤ (17 : ℕ) ∧
      2 * 17 - 2 + 17 < Fintype.card (Fin 51) ∧
      2 ≤ (h : ℕ) ∧ (h : ℕ) + 3 ≤ 17 ∧
      2 * 17 + 1 ≤ Fintype.card (Fin 51) ∧
      17 + 17 ≤ Fintype.card (Fin 51) ∧
      Module.finrank (ZMod 53) C = 17 ∧
      IsQuasiGRS zmod53Eval v 17 1 C := by
  intro h C
  have hcard : Fintype.card (Fin 51) = 51 := Fintype.card_fin 51
  have hdim : Module.finrank (ZMod 53) C = 17 :=
    finrank_tgrsCode zmod53Eval_injective v (by omega)
      (fun r ↦ by fin_cases r; decide) (fun r ↦ by fin_cases r; simp [hcard]) ![1]
  have hq : IsQuasiGRS zmod53Eval v 17 1 C := by
    have := isQuasiGRS_tgrsCode_of_injective zmod53Eval_injective v (k := 17) (by omega)
      (h := ![h]) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (t := ![17]) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun r ↦ by fin_cases r; decide) (fun r ↦ by fin_cases r; simp [hcard])
      (η := ![1]) (fun r ↦ by fin_cases r; decide)
    simpa [C] using this
  exact ⟨le_rfl, le_rfl, by rw [hcard]; decide, by decide, by decide, by rw [hcard]; decide,
    by rw [hcard]; decide, hdim, hq⟩

/-- **End-to-end `[51, 17]_{53}` key-recovery witness**: over `ZMod 53` with `n = 51`, `k = 17`,
`t = 17`, `h = 2`, `η = 1`, and any unit multipliers `v : Fin 51 → (ZMod 53)ˣ`, Steps 1–3
compose jointly:
1. **Step 1 (`step1_case1_code_transfer`)**: code-level Algorithm 1 transfers directly in Case 1
   (`2 * k - 2 + t = 49 < 51`) and recovers `C₀ = (monomialOmit (ZMod 53) 17 {2}).map ev` with
   `14`-round success probability `≥ 1 - 14 / 53 ^ 2`.
2. **Step 2 (`step2_square_monomial_subcode_eq`, `eq_grsCode_iff_mobius`)**:
   `schurSquare C₀ = grsCode zmod53Eval (v * v) 33`, so any GRS presentation
   `grsCode α' w' 33 = schurSquare C₀` (`α'` injective) is Möbius-equivalent to `zmod53Eval` with
   rescaled multipliers, exemplified concretely by `α' i = 1 / (zmod53Eval i + 2)`.
3. **Step 3 (`step3_recover_hook`, `step3_recover_twist_and_coeff`)**: testing
   `ev (X ^ i) ∈ C` uniquely identifies the hook `h = 2`, and interpolating the non-monomial
   codeword `ev (X ^ 2 + X ^ 33) ∈ C \ C₀` recovers `t = 17` and `η = 1`. -/
theorem key_recovery_witness_zmod53_end_to_end (v : Fin 51 → (ZMod 53)ˣ) :
    let h : Fin 17 := 2
    let ev := grsFullEvalLinearMap zmod53Eval v
    let C₀ := (Polynomial.monomialOmit (ZMod 53) 17 {(h : ℕ)}).map ev
    let C := tgrsCode zmod53Eval v (![h] : Fin 1 → Fin 17) ![17] ![1]
    let Ω := { x // x ∈ codeAcceptedInitialSet (ZMod 53) (Fin 51) 17 C } ×
      (Fin 13 → { x // x ∈ codeAcceptedAppendSet (ZMod 53) (Fin 51) 17 C₀ C })
    let goodEvent : Finset Ω := @Finset.filter _
      (fun ω : Ω ↦ ω.1.1 ∈ codeTripleSet (ZMod 53) (Fin 51) C₀ ∧
        ∀ i : Fin 13, (ω.2 i).1 ∈ codeTripleSet (ZMod 53) (Fin 51) C₀)
      (Classical.decPred _) Finset.univ
    -- Step 1: Case 1 transfer
    (codeTripleSet (ZMod 53) (Fin 51) C₀ ⊆ codeAcceptedInitialSet (ZMod 53) (Fin 51) 17 C) ∧
    (1 - (14 : ℝ) / (53 : ℝ) ^ 2 ≤ (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) ∧
    -- Step 2: Schur square GRS identification and nontrivial Möbius characterization
    schurSquare C₀ = grsCode zmod53Eval (v * v) 33 ∧
    (∀ (α' : Fin 51 → ZMod 53) (w' : Fin 51 → (ZMod 53)ˣ),
      Function.Injective α' → grsCode α' w' 33 = schurSquare C₀ →
      IsMobiusEquivalent zmod53Eval α' ∧
        ∃ (a b c d : ZMod 53) (lam : (ZMod 53)ˣ), a * d - b * c ≠ 0 ∧
          ∀ i : Fin 51, c * zmod53Eval i + d ≠ 0 ∧
            α' i = (a * zmod53Eval i + b) / (c * zmod53Eval i + d) ∧
            (w' i : ZMod 53) = (lam : ZMod 53) * (v i : ZMod 53) ^ 2 *
              (c * zmod53Eval i + d) ^ 32) ∧
    (∃ (α' : Fin 51 → ZMod 53) (w' : Fin 51 → (ZMod 53)ˣ),
      Function.Injective α' ∧ IsMobiusEquivalent zmod53Eval α' ∧
      grsCode α' w' 33 = schurSquare C₀) ∧
    -- Step 3: Hook, twist, and twist coefficient recovery
    (∀ i : Fin 17, ev (Polynomial.X ^ (i : ℕ)) ∈ C ↔ i ≠ h) ∧
    (let cw := ev (Polynomial.X ^ 2 + Polynomial.X ^ 33);
      cw ∈ C ∧ cw ∉ C₀ ∧
      ∀ f : (ZMod 53)[X], f ∈ Polynomial.degreeLT (ZMod 53) 51 → ev f = cw →
        f ≠ 0 ∧ f.natDegree = 33 ∧ f.coeff 2 ≠ 0 ∧ (1 : ZMod 53) = f.coeff 33 / f.coeff 2) := by
  intro h ev C₀ C Ω goodEvent
  have hcard : Fintype.card (Fin 51) = 51 := Fintype.card_fin 51
  have hstep1 := step1_case1_code_transfer (ZMod 53) zmod53Eval_injective v
    (k := 17) (t := 17) (by decide) (by decide) (by rw [hcard]; decide) h (η := 1) (by decide)
  have hq53 : Fintype.card (ZMod 53) = 53 := ZMod.card 53
  have hs1_init : codeTripleSet (ZMod 53) (Fin 51) C₀ ⊆
      codeAcceptedInitialSet (ZMod 53) (Fin 51) 17 C := hstep1.1
  have hs1_prob : 1 - (14 : ℝ) / (53 : ℝ) ^ 2 ≤ (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have hprob := hstep1.2.2.2.2.1
    rw [hq53, show ((17 - 3 : ℕ) : ℝ) = (14 : ℝ) by norm_num,
      show ((53 : ℕ) : ℝ) = (53 : ℝ) by norm_num] at hprob
    exact hprob
  have hstep2_sq : schurSquare C₀ = grsCode zmod53Eval (v * v) 33 := by
    have heq := (step2_square_monomial_subcode_eq zmod53Eval_injective v (k := 17) (by decide)
      (by rw [hcard]; decide) h).mpr ⟨by decide, by decide⟩
    simpa only [show 2 * 17 - 1 = 33 by decide] using heq
  have hstep2_rec :
      ∀ (α' : Fin 51 → ZMod 53) (w' : Fin 51 → (ZMod 53)ˣ),
        Function.Injective α' → grsCode α' w' 33 = schurSquare C₀ →
        IsMobiusEquivalent zmod53Eval α' ∧
          ∃ (a b c d : ZMod 53) (lam : (ZMod 53)ˣ), a * d - b * c ≠ 0 ∧
            ∀ i : Fin 51, c * zmod53Eval i + d ≠ 0 ∧
              α' i = (a * zmod53Eval i + b) / (c * zmod53Eval i + d) ∧
              (w' i : ZMod 53) = (lam : ZMod 53) * (v i : ZMod 53) ^ 2 *
                (c * zmod53Eval i + d) ^ 32 := by
    intro α' w' hα' heq
    have heq' : schurSquare C₀ = grsCode α' w' (2 * 17 - 1) := by
      simpa only [show 2 * 17 - 1 = 33 by decide] using heq.symm
    have hrec := step2_recover_eval_multiplier zmod53Eval_injective hα' v w' (k := 17)
      (by decide) (by rw [hcard]; decide) (by decide) (by decide) heq'
    simpa only [show 2 * 17 - 2 = 32 by decide] using hrec
  have hmob_ex :
      ∃ (α' : Fin 51 → ZMod 53) (w' : Fin 51 → (ZMod 53)ˣ),
        Function.Injective α' ∧ IsMobiusEquivalent zmod53Eval α' ∧
        grsCode α' w' 33 = schurSquare C₀ := by
    have hden : ∀ i : Fin 51, (1 : ZMod 53) * zmod53Eval i + 2 ≠ 0 := by
      intro i h0
      have hcast : ((i.1 + 2 : ℕ) : ZMod 53) = 0 := by
        push_cast; simpa [zmod53Eval_apply] using h0
      rw [ZMod.natCast_eq_zero_iff] at hcast
      have hlt : i.1 + 2 < 53 := by omega
      have hle : 53 ≤ i.1 + 2 := Nat.le_of_dvd (by omega) hcast
      omega
    let α' : Fin 51 → ZMod 53 := fun i ↦ ((0 : ZMod 53) * zmod53Eval i + 1) /
      ((1 : ZMod 53) * zmod53Eval i + 2)
    let w' : Fin 51 → (ZMod 53)ˣ := fun i ↦
      (v i * v i) * (Units.mk0 (1 * zmod53Eval i + 2) (hden i)) ^ 32
    have hmob : IsMobiusEquivalent zmod53Eval α' :=
      (isMobiusEquivalent_def zmod53Eval α').mpr ⟨0, 1, 1, 2, by decide, fun i ↦ ⟨hden i, rfl⟩⟩
    have hα' : Function.Injective α' := hmob.injective zmod53Eval_injective
    have heq_grs : grsCode α' w' 33 = grsCode zmod53Eval (v * v) 33 := by
      rw [eq_grsCode_iff_mobius zmod53Eval_injective hα' (v * v) w' (m := 33)
        (by decide) (by rw [hcard]; decide)]
      refine ⟨0, 1, 1, 2, 1, by decide, fun i ↦ ⟨hden i, rfl, ?_⟩⟩
      simp [w']
    exact ⟨α', w', hα', hmob, heq_grs.trans hstep2_sq.symm⟩
  have hstep3_hook : ∀ i : Fin 17, ev (Polynomial.X ^ (i : ℕ)) ∈ C ↔ i ≠ h :=
    step3_recover_hook zmod53Eval_injective v (k := 17) (t := 17) (by rw [hcard]; decide)
      (by decide) (by rw [hcard]; decide) h (η := 1) (by decide)
  have hcw_mem : ev (Polynomial.X ^ 2 + Polynomial.X ^ 33) ∈ C := by
    dsimp only [C]
    rw [mem_tgrsCode]
    refine ⟨Pi.single h (1 : ZMod 53), ?_⟩
    congr 1
    rw [tgrsTwistedPoly_apply, Fin.sum_univ_one]
    have hh2 : (h : ℕ) = 2 := by decide
    have h1 : (∑ j : Fin 17, Polynomial.monomial (j : ℕ) (Pi.single h (1 : ZMod 53) j)) =
        Polynomial.X ^ 2 := by
      rw [Finset.sum_eq_single h]
      · simp [hh2, Pi.single_eq_same, Polynomial.monomial_one_right_eq_X_pow]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hh; exact absurd (Finset.mem_univ h) hh
    simp [h1, Pi.single_eq_same, Polynomial.monomial_one_right_eq_X_pow]
  have hcw_not : ev (Polynomial.X ^ 2 + Polynomial.X ^ 33) ∉ C₀ := by
    intro hmem
    obtain ⟨p, hpM, hpeq⟩ := Submodule.mem_map.mp hmem
    have hinj := injectiveOn_degreeLT_grsFullEvalLinearMap zmod53Eval_injective v
    have hp_deg : p ∈ Polynomial.degreeLT (ZMod 53) 51 :=
      (Polynomial.monomialOmit_le_degreeLT 17 _).trans (Polynomial.degreeLT_mono (by decide)) hpM
    have hq_deg : (Polynomial.X ^ 2 + Polynomial.X ^ 33 : (ZMod 53)[X]) ∈
        Polynomial.degreeLT (ZMod 53) 51 := by
      rw [Polynomial.mem_degreeLT]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
        (by rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by decide))
        (by rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by decide)))
    have hpeq' : p = Polynomial.X ^ 2 + Polynomial.X ^ 33 := hinj hp_deg hq_deg hpeq
    have hcoeff33 : p.coeff 33 = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp (Polynomial.monomialOmit_le_degreeLT 17 _ hpM)).trans_le
          (Nat.cast_le.mpr (by decide)))
    rw [hpeq'] at hcoeff33
    simp [Polynomial.coeff_X_pow] at hcoeff33
  have hstep3_rec := step3_recover_twist_and_coeff zmod53Eval_injective v (k := 17) (t := 17)
    (by rw [hcard]; decide) (by decide) (by rw [hcard]; decide) h (η := 1) (by decide)
    hcw_mem hcw_not
  refine ⟨hs1_init, hs1_prob, hstep2_sq, hstep2_rec, hmob_ex, hstep3_hook,
    hcw_mem, hcw_not, fun f hf_deg hfev ↦ ?_⟩
  have hres := hstep3_rec.2 f (by simpa [hcard] using hf_deg) hfev
  exact ⟨hres.2.1, by simpa using hres.2.2.1, by simpa [h] using hres.2.2.2.1,
    by simpa [h] using hres.2.2.2.2⟩

end EndToEndWitnessZMod53

end Papers.arxiv_2412_15160

end
