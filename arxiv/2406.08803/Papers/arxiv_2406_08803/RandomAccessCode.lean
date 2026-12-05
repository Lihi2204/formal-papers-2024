module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Chakraborty, Sahil Gopalkrishna
   Naik, Samrat Sen, Ram Krishna Patra, Pratik Ghosal, Mir Alimuddin, Manik Banik, "Asymptotic
   Birkhoff-Violation in Operational Theories: Thermodynamic Implications and Information
   Processing", arXiv:2406.08803 (v1), https://arxiv.org/abs/2406.08803. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08803.ClassicalQuantumGPT
public import Papers.arxiv_2406_08803.SquareBit
public import Papers.arxiv_2406_08803.SquareBitChannels

import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# `2 ↦ 1` Random Access Codes and Operational Birkhoff-Violation Advantage

Formalizes the `2 ↦ 1` random access code (RAC) task in general probabilistic theories
(`GPT.racSuccessProb`, `GPT.racOptimalValue`, `GPT.channelRACValue`), the unrestricted single-copy
hierarchy `1 / 2 < (1 + 1 / √2) / 2 < 1` across the classical bit, the qubit, and the square-bit
(Appendix D.1, lines 1273--1298), and the repaired channel-restricted square-bit RAC formulas
  (`Theorem 3` and Appendix D.2, lines 193--212, 1299--1336) separating `RaRe_□` from `BiSto_□`
whenever `|2p - 1| ≠ |2q - 1|`, plus bias forms and a genuine-carrier counterexample
(`theorem3_literal_false_at_mixedState`) to the unshifted display in `Theorem 3`. -/
public noncomputable section
namespace Papers.arxiv_2406_08803
open scoped ComplexOrder Matrix
/-! ### Part 1: General `2 ↦ 1` Random Access Code Definitions -/
/-- Worst-case `2 ↦ 1` RAC success probability `min_{x ∈ {0,1}², y ∈ {0,1}} dec y (x y) (enc x)`. -/
def GPT.racSuccessProb {V : Type*} [AddCommGroup V] [Module ℝ V]
    (enc : (Fin 2 → Fin 2) → V) (dec : Fin 2 → Fin 2 → Module.Dual ℝ V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : (Fin 2 → Fin 2) × Fin 2 ↦ dec p.2 (p.1 p.2) (enc p.1))
lemma GPT.le_racSuccessProb_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {enc : (Fin 2 → Fin 2) → V} {dec : Fin 2 → Fin 2 → Module.Dual ℝ V} {c : ℝ} :
    c ≤ GPT.racSuccessProb enc dec ↔
      ∀ (x : Fin 2 → Fin 2) (y : Fin 2), c ≤ dec y (x y) (enc x) := by
  simp [GPT.racSuccessProb, Prod.forall]
lemma GPT.racSuccessProb_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (enc : (Fin 2 → Fin 2) → V) (dec : Fin 2 → Fin 2 → Module.Dual ℝ V)
    (x : Fin 2 → Fin 2) (y : Fin 2) : GPT.racSuccessProb enc dec ≤ dec y (x y) (enc x) :=
  Finset.inf'_le _ (Finset.mem_univ (x, y))
lemma GPT.racSuccessProb_mem_Icc {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (G : GPT V) {enc : (Fin 2 → Fin 2) → V} {dec : Fin 2 → Fin 2 → Module.Dual ℝ V}
    (henc : ∀ x, enc x ∈ G.states) (hdec : ∀ y, G.IsMeasurement (dec y)) :
    GPT.racSuccessProb enc dec ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨GPT.le_racSuccessProb_iff.mpr fun x y ↦
    (G.effect_mem_Icc _ ((G.isMeasurement_iff.mp (hdec y)).1 (x y)) _ (henc x)).1,
    (GPT.racSuccessProb_le enc dec 0 0).trans
      (G.effect_mem_Icc _ ((G.isMeasurement_iff.mp (hdec 0)).1 0) _ (henc 0)).2⟩
/-- Unrestricted optimal worst-case success probability of a `2 ↦ 1` RAC in `G`. -/
def GPT.racOptimalValue {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (G : GPT V) : ℝ :=
  sSup {GPT.racSuccessProb enc dec | (enc : (Fin 2 → Fin 2) → V)
    (dec : Fin 2 → Fin 2 → Module.Dual ℝ V)
    (_ : (∀ x, enc x ∈ G.states) ∧ ∀ y, G.IsMeasurement (dec y))}
theorem GPT.racOptimalValue_def {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (G : GPT V) : G.racOptimalValue = sSup {GPT.racSuccessProb enc dec | (enc : (Fin 2 → Fin 2) → V)
      (dec : Fin 2 → Fin 2 → Module.Dual ℝ V)
      (_ : (∀ x, enc x ∈ G.states) ∧ ∀ y, G.IsMeasurement (dec y))} := by rfl
/-- Channel-restricted optimal worst-case success probability `(P_RAC)_{(C, ω)}` of a `2 ↦ 1` RAC
in `G` when Alice encodes `x` by applying `T_x ∈ C` to a fixed initial state `ω`. -/
def GPT.channelRACValue {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (G : GPT V) (C : Set (V →ₗ[ℝ] V)) (ω : V) : ℝ :=
  sSup {GPT.racSuccessProb (fun x ↦ T x ω) dec | (T : (Fin 2 → Fin 2) → (V →ₗ[ℝ] V))
    (dec : Fin 2 → Fin 2 → Module.Dual ℝ V) (_ : (∀ x, T x ∈ C) ∧ ∀ y, G.IsMeasurement (dec y))}
theorem GPT.channelRACValue_def {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (G : GPT V) (C : Set (V →ₗ[ℝ] V)) (ω : V) :
    G.channelRACValue C ω = sSup {GPT.racSuccessProb (fun x ↦ T x ω) dec |
      (T : (Fin 2 → Fin 2) → (V →ₗ[ℝ] V)) (dec : Fin 2 → Fin 2 → Module.Dual ℝ V)
      (_ : (∀ x, T x ∈ C) ∧ ∀ y, G.IsMeasurement (dec y))} := by rfl
/-- Fixed binary decoding measurements `0 ↦ M₁₃`, `1 ↦ M₂₄` on the square-bit (Figure `fig2`). -/
def squareBitFixedDecoder : Fin 2 → Fin 2 → Module.Dual ℝ (Fin 3 → ℝ)
  | 0 => squareBitM13
  | 1 => squareBitM24
@[simp] lemma squareBitFixedDecoder_zero : squareBitFixedDecoder 0 = squareBitM13 := by rfl
@[simp] lemma squareBitFixedDecoder_one : squareBitFixedDecoder 1 = squareBitM24 := by rfl
lemma squareBitFixedDecoder_isMeasurement (y : Fin 2) :
    squareBitGPT.IsMeasurement (squareBitFixedDecoder y) := by
  fin_cases y <;> [exact squareBitM13_isMeasurement; exact squareBitM24_isMeasurement]
/-- Channel-restricted `2 ↦ 1` RAC optimal value on `squareBitGPT` with fixed decoder `M₁₃, M₂₄`. -/
def squareBitChannelRACFixedValue
    (C : Set ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) (ω : Fin 3 → ℝ) : ℝ :=
  sSup {GPT.racSuccessProb (fun x ↦ T x ω) squareBitFixedDecoder |
    (T : (Fin 2 → Fin 2) → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) (_ : ∀ x, T x ∈ C)}
theorem squareBitChannelRACFixedValue_def
    (C : Set ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) (ω : Fin 3 → ℝ) :
    squareBitChannelRACFixedValue C ω =
      sSup {GPT.racSuccessProb (fun x ↦ T x ω) squareBitFixedDecoder |
        (T : (Fin 2 → Fin 2) → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) (_ : ∀ x, T x ∈ C)} := by rfl
private lemma racOptimalValue_eq_of_bounds {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (G : GPT V) {v : ℝ}
    (hach : ∃ (enc : (Fin 2 → Fin 2) → V) (dec : Fin 2 → Fin 2 → Module.Dual ℝ V),
      (∀ x, enc x ∈ G.states) ∧ (∀ y, G.IsMeasurement (dec y)) ∧ v ≤ GPT.racSuccessProb enc dec)
    (hub : ∀ (enc : (Fin 2 → Fin 2) → V) (dec : Fin 2 → Fin 2 → Module.Dual ℝ V),
      (∀ x, enc x ∈ G.states) → (∀ y, G.IsMeasurement (dec y)) →
        GPT.racSuccessProb enc dec ≤ v) : G.racOptimalValue = v := by
  rcases hach with ⟨enc₀, dec₀, henc₀, hdec₀, hv⟩
  let S := {GPT.racSuccessProb enc dec | (enc : (Fin 2 → Fin 2) → V)
    (dec : Fin 2 → Fin 2 → Module.Dual ℝ V)
    (_ : (∀ x, enc x ∈ G.states) ∧ ∀ y, G.IsMeasurement (dec y))}
  have hmem₀ : GPT.racSuccessProb enc₀ dec₀ ∈ S := ⟨enc₀, dec₀, ⟨henc₀, hdec₀⟩, rfl⟩
  have hbdd : BddAbove S :=
    ⟨1, by rintro _ ⟨enc, dec, ⟨henc, hdec⟩, rfl⟩; exact (G.racSuccessProb_mem_Icc henc hdec).2⟩
  rw [GPT.racOptimalValue_def]
  exact le_antisymm
    (csSup_le ⟨_, hmem₀⟩ (by rintro _ ⟨enc, dec, ⟨henc, hdec⟩, rfl⟩; exact hub enc dec henc hdec))
    (hv.trans (le_csSup hbdd hmem₀))
private lemma channelRAC_and_fixed_eq_of_bounds {C : Set ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))}
    (hC : C ⊆ squareBitGPT.channels) {ω : Fin 3 → ℝ} (hω : ω ∈ squareBitGPT.states) {v : ℝ}
    (hach : ∃ T : (Fin 2 → Fin 2) → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      (∀ x, T x ∈ C) ∧ v ≤ GPT.racSuccessProb (fun x ↦ T x ω) squareBitFixedDecoder)
    (hub : ∀ (T : (Fin 2 → Fin 2) → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))
        (dec : Fin 2 → Fin 2 → Module.Dual ℝ (Fin 3 → ℝ)),
      (∀ x, T x ∈ C) → (∀ y, squareBitGPT.IsMeasurement (dec y)) →
        GPT.racSuccessProb (fun x ↦ T x ω) dec ≤ v) :
    squareBitGPT.channelRACValue C ω = v ∧ squareBitChannelRACFixedValue C ω = v := by
  rcases hach with ⟨T₀, hT₀, hv⟩
  let Sfull := {GPT.racSuccessProb (fun x ↦ T x ω) dec |
    (T : (Fin 2 → Fin 2) → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))
    (dec : Fin 2 → Fin 2 → Module.Dual ℝ (Fin 3 → ℝ))
    (_ : (∀ x, T x ∈ C) ∧ ∀ y, squareBitGPT.IsMeasurement (dec y))}
  let Sfix := {GPT.racSuccessProb (fun x ↦ T x ω) squareBitFixedDecoder |
    (T : (Fin 2 → Fin 2) → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) (_ : ∀ x, T x ∈ C)}
  have hmem_fix : GPT.racSuccessProb (fun x ↦ T₀ x ω) squareBitFixedDecoder ∈ Sfix := ⟨T₀, hT₀, rfl⟩
  have hsub : Sfix ⊆ Sfull := by
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨T, squareBitFixedDecoder, ⟨hT, squareBitFixedDecoder_isMeasurement⟩, rfl⟩
  have hbdd_full : BddAbove Sfull := ⟨1, by
    rintro _ ⟨T, dec, ⟨hT, hdec⟩, rfl⟩
    exact (squareBitGPT.racSuccessProb_mem_Icc
      (fun x ↦ (GPT.mem_channels_iff _).mp (hC (hT x)) hω) hdec).2⟩
  have hfull_le : sSup Sfull ≤ v := csSup_le ⟨_, hsub hmem_fix⟩
    (by rintro _ ⟨T, dec, ⟨hT, hdec⟩, rfl⟩; exact hub T dec hT hdec)
  have hfix_ge : v ≤ sSup Sfix := hv.trans (le_csSup (hbdd_full.mono hsub) hmem_fix)
  have hfix_le_full : sSup Sfix ≤ sSup Sfull := csSup_le_csSup hbdd_full ⟨_, hmem_fix⟩ hsub
  rw [GPT.channelRACValue_def, squareBitChannelRACFixedValue_def]
  exact ⟨le_antisymm hfull_le (hfix_ge.trans hfix_le_full),
    le_antisymm (hfix_le_full.trans hfull_le) hfix_ge⟩
private lemma fin2_eq_or (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
private lemma forall_fin2_fun {P : (Fin 2 → Fin 2) → Prop}
    (h00 : P ![0, 0]) (h01 : P ![0, 1]) (h10 : P ![1, 0]) (h11 : P ![1, 1]) :
    ∀ x : Fin 2 → Fin 2, P x := fun x ↦ by
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]; rcases fin2_eq_or (x 0) with h0 | h0 <;> rcases fin2_eq_or (x 1) with h1 | h1 <;>
    simpa [h0, h1]
/-! ### Part 2: Appendix D.1 — Unrestricted `2 ↦ 1` RAC Hierarchy -/
/-- Optimal worst-case `2 ↦ 1` RAC success probability of a classical bit (`1 / 2`, line 1273). -/
theorem classicalBit_racOptimalValue : (classicalGPT 2).racOptimalValue = 1 / 2 := by
  refine racOptimalValue_eq_of_bounds (classicalGPT 2) ?_ ?_
  · let enc : (Fin 2 → Fin 2) → (Fin 2 → ℝ) := fun x ↦ Pi.single (x 0) 1
    let dec : Fin 2 → Fin 2 → Module.Dual ℝ (Fin 2 → ℝ)
      | 0 => classicalFiducialMeasurement 2
      | 1 => fun _ ↦ (1 / 2 : ℝ) • classicalUnitEffect 2
    refine ⟨enc, dec, fun x ↦ by simpa [enc] using TauCeti.pi_single_one_mem_probVecSet (x 0),
      fun y ↦ ?_, GPT.le_racSuccessProb_iff.mpr fun x y ↦ ?_⟩
    · fin_cases y
      · exact ((classicalGPT 2).isFineGrained_iff.mp
          (classicalFiducialMeasurement_isFineGrained 2)).1
      · rw [GPT.isMeasurement_iff]
        refine ⟨fun _ ↦ (mem_classicalEffects_iff 2).mpr fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp [dec] <;> norm_num
        · apply LinearMap.ext; intro ω; simp [dec, Fin.sum_univ_two]
    · fin_cases y
      · rcases fin2_eq_or (x 0) with hx | hx <;> simp [enc, dec, hx] <;> norm_num
      · rcases fin2_eq_or (x 0) with hx | hx <;> simp [enc, dec, hx]
  · intro enc dec henc hdec; by_contra! hgt
    have hall : ∀ (x : Fin 2 → Fin 2) (y : Fin 2), 1 / 2 < dec y (x y) (enc x) :=
      fun x y ↦ hgt.trans_le (GPT.racSuccessProb_le enc dec x y)
    have hprob : ∀ x, enc x ∈ TauCeti.probVecSet 2 := fun x ↦ by simpa using henc x
    have hstate : ∀ x : Fin 2 → Fin 2,
        enc x = enc x 0 • Pi.single 0 (1 : ℝ) + (1 - enc x 0) • Pi.single 1 (1 : ℝ) := fun x ↦ by
      have hsum := (TauCeti.mem_probVecSet_iff.mp (hprob x)).2; rw [Fin.sum_univ_two] at hsum
      ext i; fin_cases i <;> simp; linarith
    have hdec_form : ∀ (y : Fin 2) (x : Fin 2 → Fin 2),
        dec y 0 (enc x) = dec y 0 (Pi.single 1 1) +
            (dec y 0 (Pi.single 0 1) - dec y 0 (Pi.single 1 1)) * enc x 0 ∧
          dec y 1 (enc x) = 1 - (dec y 0 (Pi.single 1 1) +
            (dec y 0 (Pi.single 0 1) - dec y 0 (Pi.single 1 1)) * enc x 0) := fun y x ↦ by
      have h := LinearMap.congr_fun ((classicalGPT 2).isMeasurement_iff.mp (hdec y)).2 (enc x)
      rw [Fin.sum_univ_two, LinearMap.add_apply, (classicalGPT 2).unitEffect_eq_one _ (henc x)] at h
      have h0 : dec y 0 (enc x) = dec y 0 (Pi.single 1 1) +
          (dec y 0 (Pi.single 0 1) - dec y 0 (Pi.single 1 1)) * enc x 0 := by
        conv_lhs => rw [hstate x]
        simp only [map_add, map_smul, smul_eq_mul]; ring
      exact ⟨h0, by linarith⟩
    let s₀ := dec 0 0 (Pi.single 0 1) - dec 0 0 (Pi.single 1 1)
    let s₁ := dec 1 0 (Pi.single 0 1) - dec 1 0 (Pi.single 1 1)
    have h00_0 := (hdec_form 0 ![0, 0]).1 ▸ hall ![0, 0] 0
    have h01_0 := (hdec_form 0 ![0, 1]).1 ▸ hall ![0, 1] 0
    have h10_0 := (hdec_form 0 ![1, 0]).2 ▸ hall ![1, 0] 0
    have h11_0 := (hdec_form 0 ![1, 1]).2 ▸ hall ![1, 1] 0
    have h00_1 := (hdec_form 1 ![0, 0]).1 ▸ hall ![0, 0] 1
    have h01_1 := (hdec_form 1 ![0, 1]).2 ▸ hall ![0, 1] 1
    have h10_1 := (hdec_form 1 ![1, 0]).1 ▸ hall ![1, 0] 1
    have h11_1 := (hdec_form 1 ![1, 1]).2 ▸ hall ![1, 1] 1
    have hd0_a : 0 < s₀ * (enc ![0, 0] 0 - enc ![1, 1] 0) := by dsimp [s₀]; linarith
    have hd0_b : 0 < s₀ * (enc ![0, 1] 0 - enc ![1, 0] 0) := by dsimp [s₀]; linarith
    have hd1_a : 0 < s₁ * (enc ![0, 0] 0 - enc ![1, 1] 0) := by dsimp [s₁]; linarith
    have hd1_b : 0 < s₁ * (enc ![1, 0] 0 - enc ![0, 1] 0) := by dsimp [s₁]; linarith
    rcases lt_trichotomy s₀ 0 with hs₀ | hs₀ | hs₀
    · have hp1 : enc ![0, 0] 0 - enc ![1, 1] 0 < 0 := by nlinarith
      have hp2 : enc ![0, 1] 0 - enc ![1, 0] 0 < 0 := by nlinarith
      rcases le_or_gt 0 s₁ with hs₁ | hs₁ <;> nlinarith
    · simp [hs₀] at hd0_a
    · have hp1 : 0 < enc ![0, 0] 0 - enc ![1, 1] 0 := by nlinarith
      have hp2 : 0 < enc ![0, 1] 0 - enc ![1, 0] 0 := by nlinarith
      rcases le_or_gt 0 s₁ with hs₁ | hs₁ <;> nlinarith
private def blochVec (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![2 * (A 0 1).re, -2 * (A 0 1).im, (A 0 0).re - (A 1 1).re]
private lemma hermitian_fin2_det_re {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (A 0 0).im = 0 ∧ (A 1 1).im = 0 ∧ A 1 0 = star (A 0 1) ∧
      (A.det).re = (A 0 0).re * (A 1 1).re - ((A 0 1).re ^ 2 + (A 0 1).im ^ 2) := by
  have h00 : star (A 0 0) = A 0 0 := congrFun (congrFun hA.eq 0) 0
  have h11 : star (A 1 1) = A 1 1 := congrFun (congrFun hA.eq 1) 1
  have h10 : star (A 0 1) = A 1 0 := congrFun (congrFun hA.eq 1) 0
  have him0 := Complex.conj_eq_iff_im.mp h00; have him1 := Complex.conj_eq_iff_im.mp h11
  refine ⟨him0, him1, h10.symm, ?_⟩
  rw [Matrix.det_fin_two, ← h10]; simp [Complex.mul_re, him0, him1]; ring
private def qubitRealBloch (sx sz : ℝ) : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨!![(((1 + sz) / 2 : ℝ) : ℂ), (((sx / 2 : ℝ)) : ℂ);
      (((sx / 2 : ℝ)) : ℂ), (((1 - sz) / 2 : ℝ) : ℂ)], by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩
private lemma qubitRealBloch_posSemidef {sx sz : ℝ} (h : sx ^ 2 + sz ^ 2 ≤ 1) :
    (qubitRealBloch sx sz : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  have hH : (qubitRealBloch sx sz : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (qubitRealBloch sx sz).2
  rw [hH.posSemidef_iff_trace_nonneg_and_det_nonneg]
  refine ⟨Complex.nonneg_iff.mpr ⟨?_, ?_⟩, Complex.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · simp [qubitRealBloch, Matrix.trace, Fin.sum_univ_two]; linarith
  · simp [qubitRealBloch, Matrix.trace, Fin.sum_univ_two]
  · simp [qubitRealBloch, Matrix.det_fin_two]; nlinarith
  · simp [qubitRealBloch, Matrix.det_fin_two]
private lemma qubitRealBloch_mem_states {sx sz : ℝ} (h : sx ^ 2 + sz ^ 2 ≤ 1) :
    qubitRealBloch sx sz ∈ (quantumGPT 2).states := by
  rw [quantumGPT_states, Set.mem_ofPred_eq, Matrix.isDensityMatrix_iff]
  refine ⟨qubitRealBloch_posSemidef h, ?_⟩
  simp [qubitRealBloch, Matrix.trace, Fin.sum_univ_two]; ring
private lemma qubitRealBloch_effect_mem {ux uz : ℝ} (h : ux ^ 2 + uz ^ 2 ≤ 1) :
    quantumEffect (qubitRealBloch ux uz) ∈ (quantumGPT 2).effects := by
  rw [mem_quantumEffects_iff_posSemidef]; refine ⟨qubitRealBloch_posSemidef h, ?_⟩
  have hsub : (1 : Matrix (Fin 2) (Fin 2) ℂ) - (qubitRealBloch ux uz : Matrix (Fin 2) (Fin 2) ℂ) =
      (qubitRealBloch (-ux) (-uz) : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qubitRealBloch] <;> ring
  rw [hsub]; exact qubitRealBloch_posSemidef (by nlinarith)
@[simp] private lemma qubitRealBloch_trace_re (ux uz sx sz : ℝ) :
    (((qubitRealBloch ux uz : Matrix (Fin 2) (Fin 2) ℂ) *
      (qubitRealBloch sx sz : Matrix (Fin 2) (Fin 2) ℂ)).trace).re =
      (1 + ux * sx + uz * sz) / 2 := by
  simp [qubitRealBloch, Matrix.trace, Fin.sum_univ_two]; ring
private lemma blochVec_norm_sq_le_one {ρ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (hρ : ρ ∈ (quantumGPT 2).states) :
    blochVec (ρ : Matrix (Fin 2) (Fin 2) ℂ) 0 ^ 2 +
      blochVec (ρ : Matrix (Fin 2) (Fin 2) ℂ) 1 ^ 2 +
      blochVec (ρ : Matrix (Fin 2) (Fin 2) ℂ) 2 ^ 2 ≤ 1 := by
  have hρ' : (ρ : Matrix (Fin 2) (Fin 2) ℂ).IsDensityMatrix := by simpa using hρ
  obtain ⟨_, _, _, hdet_re⟩ := hermitian_fin2_det_re hρ'.isHermitian
  have hpsd := (hρ'.isHermitian.posSemidef_iff_trace_nonneg_and_det_nonneg).mp hρ'.posSemidef
  have hdet_nn : 0 ≤ ((ρ : Matrix (Fin 2) (Fin 2) ℂ).det).re := (Complex.nonneg_iff.mp hpsd.2).1
  have htr : ((ρ : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re + ((ρ : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re =
      1 := by simpa [Matrix.trace, Fin.sum_univ_two] using hρ'.re_trace
  simp [blochVec]; nlinarith
private lemma effect_bloch_decomp {e : Module.Dual ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))}
    (he : e ∈ (quantumGPT 2).effects) :
    ∃ (c : ℝ) (v : Fin 3 → ℝ), v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 ∧
      ∀ ρ ∈ (quantumGPT 2).states,
        e ρ = (1 + c + v ⬝ᵥ blochVec (ρ : Matrix (Fin 2) (Fin 2) ℂ)) / 2 := by
  let E := (quantumDualEquiv 2).symm e
  have he_eq : e = quantumEffect E :=
    (((quantumDualEquiv 2).apply_symm_apply e).symm).trans (quantumDualEquiv_apply 2 E)
  obtain ⟨hpos, hsub⟩ := (mem_quantumEffects_iff_posSemidef 2).mp (he_eq ▸ he)
  let M : Matrix (Fin 2) (Fin 2) ℂ := E
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr E.2
  obtain ⟨hM00, hM11, hM10, hMdet⟩ := hermitian_fin2_det_re hM
  have h1M : (1 - M).IsHermitian := hsub.isHermitian
  obtain ⟨_, _, _, h1Mdet⟩ := hermitian_fin2_det_re h1M
  have hp1 := (hM.posSemidef_iff_trace_nonneg_and_det_nonneg).mp hpos
  have hp2 := (h1M.posSemidef_iff_trace_nonneg_and_det_nonneg).mp hsub
  have htr1 : 0 ≤ (M 0 0).re + (M 1 1).re := by
    simpa [Matrix.trace, Fin.sum_univ_two] using (Complex.nonneg_iff.mp hp1.1).1
  have htr2 : 0 ≤ 2 - ((M 0 0).re + (M 1 1).re) := by
    have h := (Complex.nonneg_iff.mp hp2.1).1
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.sub_apply,
      Matrix.one_apply_eq, Complex.add_re, Complex.sub_re, Complex.one_re] at h; linarith
  have hd1 : 0 ≤ (M 0 0).re * (M 1 1).re - ((M 0 1).re ^ 2 + (M 0 1).im ^ 2) :=
    hMdet ▸ (Complex.nonneg_iff.mp hp1.2).1
  have hd2 : 0 ≤ (1 - (M 0 0).re) * (1 - (M 1 1).re) - ((M 0 1).re ^ 2 + (M 0 1).im ^ 2) := by
    have h := (Complex.nonneg_iff.mp hp2.2).1; rw [h1Mdet] at h
    simpa [Matrix.sub_apply, Matrix.one_apply] using h
  let c : ℝ := (M 0 0).re + (M 1 1).re - 1
  refine ⟨c, blochVec M, ?_, fun ρ hρ ↦ ?_⟩
  · suffices (2 * (M 0 1).re) ^ 2 + (-2 * (M 0 1).im) ^ 2 + ((M 0 0).re - (M 1 1).re) ^ 2 ≤ 1 by
      simpa [blochVec] using this
    rcases le_total 0 c with hc | hc
    · have hc_le : (1 - c) ^ 2 ≤ 1 := by dsimp [c] at hc ⊢; nlinarith
      dsimp [c] at hc_le; nlinarith
    · have hc_le : (1 + c) ^ 2 ≤ 1 := by dsimp [c] at hc ⊢; nlinarith
      dsimp [c] at hc_le; nlinarith
  · have hρ' : (ρ : Matrix (Fin 2) (Fin 2) ℂ).IsDensityMatrix := by simpa using hρ
    obtain ⟨hA00, hA11, hA10, _⟩ := hermitian_fin2_det_re hρ'.isHermitian
    have hAtr : ((ρ : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re +
        ((ρ : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re = 1 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hρ'.re_trace
    have hA11_eq : ((ρ : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re =
        1 - ((ρ : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re := by linarith
    rw [he_eq, quantumEffect_apply]
    change ((M * (ρ : Matrix (Fin 2) (Fin 2) ℂ)).trace).re =
      (1 + c + blochVec M ⬝ᵥ blochVec (ρ : Matrix (Fin 2) (Fin 2) ℂ)) / 2
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hM10, hA10, hM00, hM11, hA00, hA11,
      blochVec, dotProduct, Fin.sum_univ_three, c, hA11_eq]; ring
/-- Optimal worst-case `2 ↦ 1` Quantum RAC success probability of a qubit (`(1 + 1 / √2) / 2`,
Ambainis-Nayak-Ta-Shma-Vazirani bound, Appendix D.1, lines 1273--1286). -/
theorem qubit_racOptimalValue :
    (quantumGPT 2).racOptimalValue = (1 + 1 / Real.sqrt 2) / 2 := by
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine racOptimalValue_eq_of_bounds (quantumGPT 2) ?_ ?_
  · let t : ℝ := 1 / Real.sqrt 2
    have ht_sq : t ^ 2 = 1 / 2 := by dsimp [t]; rw [div_pow, one_pow, hs_sq]
    let enc : (Fin 2 → Fin 2) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := fun x ↦
      if x 0 = 0 then (if x 1 = 0 then qubitRealBloch 1 0 else qubitRealBloch 0 1)
      else (if x 1 = 0 then qubitRealBloch 0 (-1) else qubitRealBloch (-1) 0)
    let dec : Fin 2 → Fin 2 → Module.Dual ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
      | 0, 0 => quantumEffect (qubitRealBloch t t)
      | 0, 1 => quantumEffect (qubitRealBloch (-t) (-t))
      | 1, 0 => quantumEffect (qubitRealBloch t (-t))
      | 1, 1 => quantumEffect (qubitRealBloch (-t) t)
    refine ⟨enc, dec, forall_fin2_fun (qubitRealBloch_mem_states (by norm_num))
      (qubitRealBloch_mem_states (by norm_num)) (qubitRealBloch_mem_states (by norm_num))
      (qubitRealBloch_mem_states (by norm_num)), fun y ↦ ?_,
      GPT.le_racSuccessProb_iff.mpr (forall_fin2_fun ?_ ?_ ?_ ?_)⟩
    · rw [GPT.isMeasurement_iff]; fin_cases y
      · refine ⟨fun b ↦ by fin_cases b <;> exact qubitRealBloch_effect_mem (by nlinarith), ?_⟩
        have h1 : qubitRealBloch t t + qubitRealBloch (-t) (-t) = 1 := by
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [qubitRealBloch] <;> ring
        apply LinearMap.ext; intro ρ; rw [Fin.sum_univ_two]; simp [dec, ← quantumEffect_add, h1]
      · refine ⟨fun b ↦ by fin_cases b <;> exact qubitRealBloch_effect_mem (by nlinarith), ?_⟩
        have h1 : qubitRealBloch t (-t) + qubitRealBloch (-t) t = 1 := by
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [qubitRealBloch] <;> ring
        apply LinearMap.ext; intro ρ; rw [Fin.sum_univ_two]; simp [dec, ← quantumEffect_add, h1]
    · intro y; fin_cases y <;> simp [enc, dec, t]
    · intro y; fin_cases y <;> simp [enc, dec, t]
    · intro y; fin_cases y <;> simp [enc, dec, t]
    · intro y; fin_cases y <;> simp [enc, dec, t]
  · intro enc dec henc hdec
    let P := GPT.racSuccessProb enc dec
    obtain ⟨c₀, v₀, hv₀, he₀⟩ :=
      effect_bloch_decomp (((quantumGPT 2).isMeasurement_iff.mp (hdec 0)).1 0)
    obtain ⟨c₁, v₁, hv₁, he₁⟩ :=
      effect_bloch_decomp (((quantumGPT 2).isMeasurement_iff.mp (hdec 1)).1 0)
    have hcomp : ∀ (y : Fin 2) (x : Fin 2 → Fin 2), dec y 1 (enc x) = 1 - dec y 0 (enc x) :=
      fun y x ↦ by
        have hm := LinearMap.congr_fun (((quantumGPT 2).isMeasurement_iff.mp (hdec y)).2) (enc x)
        rw [Fin.sum_univ_two, LinearMap.add_apply,
          (quantumGPT 2).unitEffect_eq_one _ (henc x)] at hm
        linarith
    let r : (Fin 2 → Fin 2) → (Fin 3 → ℝ) := fun x ↦ blochVec (enc x : Matrix (Fin 2) (Fin 2) ℂ)
    have hr : ∀ x, r x 0 ^ 2 + r x 1 ^ 2 + r x 2 ^ 2 ≤ 1 := fun x ↦ blochVec_norm_sq_le_one (henc x)
    have hcs : ∀ (w u : Fin 3 → ℝ), u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ 1 →
        2 * Real.sqrt 2 * (w ⬝ᵥ u) ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + 2 := fun w u hu ↦ by
      simp only [dotProduct, Fin.sum_univ_three]
      have hsq : 0 ≤ (w 0 - Real.sqrt 2 * u 0) ^ 2 + (w 1 - Real.sqrt 2 * u 1) ^ 2 +
          (w 2 - Real.sqrt 2 * u 2) ^ 2 := by positivity
      nlinarith
    have hb00_0 : P ≤ (1 + c₀ + v₀ ⬝ᵥ r ![0, 0]) / 2 :=
      he₀ _ (henc _) ▸ GPT.racSuccessProb_le enc dec ![0, 0] 0
    have hb00_1 : P ≤ (1 + c₁ + v₁ ⬝ᵥ r ![0, 0]) / 2 :=
      he₁ _ (henc _) ▸ GPT.racSuccessProb_le enc dec ![0, 0] 1
    have hb11_0 : P ≤ 1 - (1 + c₀ + v₀ ⬝ᵥ r ![1, 1]) / 2 := by
      simpa [hcomp 0 ![1, 1], he₀ _ (henc _)] using GPT.racSuccessProb_le enc dec ![1, 1] 0
    have hb11_1 : P ≤ 1 - (1 + c₁ + v₁ ⬝ᵥ r ![1, 1]) / 2 := by
      simpa [hcomp 1 ![1, 1], he₁ _ (henc _)] using GPT.racSuccessProb_le enc dec ![1, 1] 1
    have hb01_0 : P ≤ (1 + c₀ + v₀ ⬝ᵥ r ![0, 1]) / 2 :=
      he₀ _ (henc _) ▸ GPT.racSuccessProb_le enc dec ![0, 1] 0
    have hb01_1 : P ≤ 1 - (1 + c₁ + v₁ ⬝ᵥ r ![0, 1]) / 2 := by
      simpa [hcomp 1 ![0, 1], he₁ _ (henc _)] using GPT.racSuccessProb_le enc dec ![0, 1] 1
    have hb10_0 : P ≤ 1 - (1 + c₀ + v₀ ⬝ᵥ r ![1, 0]) / 2 := by
      simpa [hcomp 0 ![1, 0], he₀ _ (henc _)] using GPT.racSuccessProb_le enc dec ![1, 0] 0
    have hb10_1 : P ≤ (1 + c₁ + v₁ ⬝ᵥ r ![1, 0]) / 2 :=
      he₁ _ (henc _) ▸ GPT.racSuccessProb_le enc dec ![1, 0] 1
    have hsum16 : 16 * P ≤ 8 + (v₀ + v₁) ⬝ᵥ r ![0, 0] + (-(v₀ + v₁)) ⬝ᵥ r ![1, 1] +
        (v₀ - v₁) ⬝ᵥ r ![0, 1] + (-(v₀ - v₁)) ⬝ᵥ r ![1, 0] := by
      simp only [add_dotProduct, sub_dotProduct, neg_dotProduct]; linarith
    have hc1 := hcs (v₀ + v₁) (r ![0, 0]) (hr ![0, 0])
    have hc2 := hcs (-(v₀ + v₁)) (r ![1, 1]) (hr ![1, 1])
    have hc3 := hcs (v₀ - v₁) (r ![0, 1]) (hr ![0, 1])
    have hc4 := hcs (-(v₀ - v₁)) (r ![1, 0]) (hr ![1, 0])
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hc1 hc2 hc3 hc4
    have hmul : 32 * Real.sqrt 2 * P ≤ 16 * Real.sqrt 2 + 16 := by nlinarith
    rw [le_div_iff₀ (by norm_num), ← mul_le_mul_iff_right₀ hs_pos]
    calc Real.sqrt 2 * (P * 2) = (32 * Real.sqrt 2 * P) / 16 := by ring
      _ ≤ (16 * Real.sqrt 2 + 16) / 16 := by linarith
      _ = Real.sqrt 2 * (1 + 1 / Real.sqrt 2) := by
          rw [mul_add, mul_one, mul_one_div_cancel (ne_of_gt hs_pos)]; ring
/-- Optimal worst-case `2 ↦ 1` RAC success probability of the square-bit (`1`, lines 1287--1298). -/
theorem squareBit_racOptimalValue : squareBitGPT.racOptimalValue = 1 := by
  refine racOptimalValue_eq_of_bounds squareBitGPT ?_
    (fun enc dec henc hdec ↦ (squareBitGPT.racSuccessProb_mem_Icc henc hdec).2)
  let enc : (Fin 2 → Fin 2) → (Fin 3 → ℝ) := fun x ↦
    ![if x 1 = 0 then 1 else -1, if x 0 = 0 then 1 else -1, 1]
  refine ⟨enc, squareBitFixedDecoder, fun x ↦ ?_, squareBitFixedDecoder_isMeasurement,
    GPT.le_racSuccessProb_iff.mpr fun x y ↦ ?_⟩
  · rw [squareBitGPT_states, mem_squareBitStates_iff]
    refine ⟨?_, ?_, rfl⟩ <;> (dsimp [enc]; split_ifs <;> norm_num)
  · fin_cases y
    · rcases fin2_eq_or (x 0) with hx | hx <;> simp [enc, hx] <;> norm_num
    · rcases fin2_eq_or (x 1) with hx | hx <;> simp [enc, hx] <;> norm_num
/-- Strict separation `1 / 2 < (1 + 1 / √2) / 2 < 1` across bit, qubit, square-bit (App. D.1). -/
theorem racOptimalValue_strict_hierarchy :
    (classicalGPT 2).racOptimalValue < (quantumGPT 2).racOptimalValue ∧
      (quantumGPT 2).racOptimalValue < squareBitGPT.racOptimalValue := by
  rw [classicalBit_racOptimalValue, qubit_racOptimalValue, squareBit_racOptimalValue]
  have hs_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (zero_lt_one.trans hs_gt)
  have hinv_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one (zero_lt_one.trans hs_gt)).mpr hs_gt
  exact ⟨by linarith, by linarith⟩
/-! ### Part 3: Theorem 3 & Appendix D.2 — Channel-Restricted `2 ↦ 1` RAC on `squareBitGPT` -/
private lemma raRe_apply_bounds {L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hL : L ∈ squareBitGPT.raReChannels) (ω : Fin 3 → ℝ) :
    L ω 2 = ω 2 ∧ |L ω 0| + |L ω 1| ≤ |ω 0| + |ω 1| := by
  let S : Set ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :=
    {M | M ω 2 = ω 2 ∧ |M ω 0| + |M ω 1| ≤ |ω 0| + |ω 1|}
  have hconv : Convex ℝ S := by
    intro M₁ hM₁ M₂ hM₂ a b ha hb hab; dsimp [S] at hM₁ hM₂
    refine ⟨by change a * M₁ ω 2 + b * M₂ ω 2 = ω 2; rw [hM₁.1, hM₂.1, ← add_mul, hab, one_mul], ?_⟩
    have h0 := abs_add_le (a * M₁ ω 0) (b * M₂ ω 0); have h1 := abs_add_le (a * M₁ ω 1) (b * M₂ ω 1)
    simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1
    have hc1 := mul_le_mul_of_nonneg_left hM₁.2 ha; have hc2 := mul_le_mul_of_nonneg_left hM₂.2 hb
    change |a * M₁ ω 0 + b * M₂ ω 0| + |a * M₁ ω 1 + b * M₂ ω 1| ≤ |ω 0| + |ω 1|
    linarith [show a * (|ω 0| + |ω 1|) + b * (|ω 0| + |ω 1|) = |ω 0| + |ω 1| by
      rw [← add_mul, hab, one_mul]]
  have hsub : squareBitExtremeChannel '' {p | IsReversibleChannelIdx p} ⊆ S := by
    rintro _ ⟨⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩, hp, rfl⟩
    obtain ⟨hi2, hj2, hij⟩ := isReversibleChannelIdx_iff.mp hp
    fin_cases i <;> fin_cases j <;> try contradiction
    · cases b₁ <;> cases b₂ <;> (dsimp [S]; simp only [squareBitExtremeChannel_def, dotProduct,
        Fin.sum_univ_three, squareBitChannel_apply_zero, squareBitChannel_apply_one,
        squareBitChannel_apply_two, gammaVec_apply, ite_true]; norm_num)
    · cases b₁ <;> cases b₂ <;> (dsimp [S]; simp only [squareBitExtremeChannel_def, dotProduct,
        Fin.sum_univ_three, squareBitChannel_apply_zero, squareBitChannel_apply_one,
        squareBitChannel_apply_two, gammaVec_apply, ite_true]; norm_num; rw [add_comm |ω 1|])
  rw [squareBit_raReChannels_eq] at hL; exact convexHull_min hsub hconv hL
private lemma biSto_apply_bounds {L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hL : L ∈ squareBitGPT.biStoChannels squareBitMixedState) (ω : Fin 3 → ℝ) :
    L ω 2 = ω 2 ∧ |L ω 0| ≤ max |ω 0| |ω 1| ∧ |L ω 1| ≤ max |ω 0| |ω 1| := by
  obtain ⟨r, s, rfl, hr2, hs2, hr, hs⟩ := mem_squareBitBiSto_iff.mp hL
  have hdot : ∀ u : Fin 3 → ℝ, u 2 = 0 → |u 0| + |u 1| ≤ 1 →
      |(squareBitChannel u s ω) 0| ≤ max |ω 0| |ω 1| := fun u hu2 hu ↦ by
    simp only [squareBitChannel_apply_zero, dotProduct, Fin.sum_univ_three, hu2, zero_mul, add_zero]
    calc |u 0 * ω 0 + u 1 * ω 1|
        ≤ |u 0| * |ω 0| + |u 1| * |ω 1| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |u 0| * max |ω 0| |ω 1| + |u 1| * max |ω 0| |ω 1| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ ≤ 1 * max |ω 0| |ω 1| := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right hu (le_max_of_le_left (abs_nonneg _))
      _ = max |ω 0| |ω 1| := one_mul _
  exact ⟨by simp, hdot r hr2 hr,
    by simpa [squareBitChannel_apply_one, squareBitChannel_apply_zero] using hdot s hs2 hs⟩
private lemma squareBit_eight_sum_bound {z : (Fin 2 → Fin 2) → (Fin 3 → ℝ)}
    (hz2 : ∀ x, z x 2 = 1) {dec : Fin 2 → Fin 2 → Module.Dual ℝ (Fin 3 → ℝ)}
    (hdec : ∀ y, squareBitGPT.IsMeasurement (dec y)) :
    ∃ u₀ u₁ : Fin 3 → ℝ, |u₀ 0| + |u₀ 1| ≤ 1 / 2 ∧ |u₁ 0| + |u₁ 1| ≤ 1 / 2 ∧
      8 * GPT.racSuccessProb z dec ≤ 4 +
        ((u₀ 0 + u₁ 0) * z ![0, 0] 0 + (u₀ 1 + u₁ 1) * z ![0, 0] 1) +
        (-(u₀ 0 + u₁ 0) * z ![1, 1] 0 + -(u₀ 1 + u₁ 1) * z ![1, 1] 1) +
        ((u₀ 0 - u₁ 0) * z ![0, 1] 0 + (u₀ 1 - u₁ 1) * z ![0, 1] 1) +
        (-(u₀ 0 - u₁ 0) * z ![1, 0] 0 + -(u₀ 1 - u₁ 1) * z ![1, 0] 1) := by
  let u₀ := dualFin3Equiv.symm (dec 0 0); let u₁ := dualFin3Equiv.symm (dec 1 0)
  have hu₀_eq : dec 0 0 = dotEffect u₀ :=
    ((dualFin3Equiv.apply_symm_apply (dec 0 0)).symm).trans (dualFin3Equiv_apply u₀)
  have hu₁_eq : dec 1 0 = dotEffect u₁ :=
    ((dualFin3Equiv.apply_symm_apply (dec 1 0)).symm).trans (dualFin3Equiv_apply u₁)
  have hu₀_eff : dotEffect u₀ ∈ squareBitEffects := by
    have h := (squareBitGPT.isMeasurement_iff.mp (hdec 0)).1 0
    rwa [squareBitGPT_effects, hu₀_eq] at h
  have hu₁_eff : dotEffect u₁ ∈ squareBitEffects := by
    have h := (squareBitGPT.isMeasurement_iff.mp (hdec 1)).1 0
    rwa [squareBitGPT_effects, hu₁_eq] at h
  refine ⟨u₀, u₁, dotEffect_l1_le_half_of_mem_squareBitEffects hu₀_eff,
    dotEffect_l1_le_half_of_mem_squareBitEffects hu₁_eff, ?_⟩
  have happ0 : ∀ x, dec 0 0 (z x) = u₀ 0 * z x 0 + u₀ 1 * z x 1 + u₀ 2 := fun x ↦ by
    rw [hu₀_eq, dotEffect_apply, dotProduct, Fin.sum_univ_three, hz2 x, mul_one]
  have happ1 : ∀ x, dec 1 0 (z x) = u₁ 0 * z x 0 + u₁ 1 * z x 1 + u₁ 2 := fun x ↦ by
    rw [hu₁_eq, dotEffect_apply, dotProduct, Fin.sum_univ_three, hz2 x, mul_one]
  have hcomp : ∀ (y : Fin 2) (x : Fin 2 → Fin 2), dec y 1 (z x) = 1 - dec y 0 (z x) := fun y x ↦ by
    have hm := LinearMap.congr_fun ((squareBitGPT.isMeasurement_iff.mp (hdec y)).2) (z x)
    have hu : squareBitGPT.unitEffect (z x) = 1 := by simp [hz2 x]
    rw [Fin.sum_univ_two, LinearMap.add_apply, hu] at hm; linarith
  have h00_0 := happ0 ![0, 0] ▸ GPT.racSuccessProb_le z dec ![0, 0] 0
  have h00_1 := happ1 ![0, 0] ▸ GPT.racSuccessProb_le z dec ![0, 0] 1
  have h11_0 : GPT.racSuccessProb z dec ≤ 1 - (u₀ 0 * z ![1, 1] 0 + u₀ 1 * z ![1, 1] 1 + u₀ 2) := by
    simpa [hcomp 0 ![1, 1], happ0 ![1, 1]] using GPT.racSuccessProb_le z dec ![1, 1] 0
  have h11_1 : GPT.racSuccessProb z dec ≤ 1 - (u₁ 0 * z ![1, 1] 0 + u₁ 1 * z ![1, 1] 1 + u₁ 2) := by
    simpa [hcomp 1 ![1, 1], happ1 ![1, 1]] using GPT.racSuccessProb_le z dec ![1, 1] 1
  have h01_0 := happ0 ![0, 1] ▸ GPT.racSuccessProb_le z dec ![0, 1] 0
  have h01_1 : GPT.racSuccessProb z dec ≤ 1 - (u₁ 0 * z ![0, 1] 0 + u₁ 1 * z ![0, 1] 1 + u₁ 2) := by
    simpa [hcomp 1 ![0, 1], happ1 ![0, 1]] using GPT.racSuccessProb_le z dec ![0, 1] 1
  have h10_0 : GPT.racSuccessProb z dec ≤ 1 - (u₀ 0 * z ![1, 0] 0 + u₀ 1 * z ![1, 0] 1 + u₀ 2) := by
    simpa [hcomp 0 ![1, 0], happ0 ![1, 0]] using GPT.racSuccessProb_le z dec ![1, 0] 0
  have h10_1 := happ1 ![1, 0] ▸ GPT.racSuccessProb_le z dec ![1, 0] 1
  linarith
private lemma abs_add_abs_sub_le {x y : ℝ} : |x + y| + |x - y| ≤ 2 * max |x| |y| := by
  have hx := le_abs_self x; have hx' := neg_le_abs x
  have hy := le_abs_self y; have hy' := neg_le_abs y
  have hm1 := le_max_left |x| |y|; have hm2 := le_max_right |x| |y|
  rcases le_total 0 (x + y) with h1 | h1 <;> rcases le_total 0 (x - y) with h2 | h2 <;>
    simp [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
private lemma decide_sign_mul_eq_abs (x : ℝ) :
    (if decide (0 ≤ x) then (1 : ℝ) else -1) * x = |x| := by
  simp only [decide_eq_true_eq]; split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_nonpos (le_of_not_ge h)]
private lemma raRe_sign_eval (ε s : Bool) (val : ℝ)
    (hs : (if s then (1 : ℝ) else -1) * val = |val|) :
    (if (ε == s) = true then (1 : ℝ) else -1) * val = (if ε = true then 1 else -1) * |val| := by
  cases ε <;> cases s <;> simp at hs ⊢ <;> linarith
private lemma squareBit_raRe_both_eq {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitGPT.channelRACValue squareBitGPT.raReChannels (squareBitState p q) =
        (1 + (|2 * p - 1| + |2 * q - 1|) / 2) / 2 ∧
      squareBitChannelRACFixedValue squareBitGPT.raReChannels (squareBitState p q) =
        (1 + (|2 * p - 1| + |2 * q - 1|) / 2) / 2 := by
  let a := 2 * p - 1; let b := 2 * q - 1
  refine channelRAC_and_fixed_eq_of_bounds squareBitGPT.raReChannels_subset_channels
    (by simpa using squareBitState_mem_states hp hq) ?_ ?_
  · let sa : Bool := decide (0 ≤ a); let sb : Bool := decide (0 ≤ b)
    have hsa : (if sa then (1 : ℝ) else -1) * a = |a| := decide_sign_mul_eq_abs a
    have hsb : (if sb then (1 : ℝ) else -1) * b = |b| := decide_sign_mul_eq_abs b
    let R₁ : Bool → Bool → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := fun ε₁ ε₂ ↦
      squareBitExtremeChannel ((0, ε₁ == sa), (1, ε₂ == sb))
    let R₂ : Bool → Bool → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := fun ε₁ ε₂ ↦
      squareBitExtremeChannel ((1, ε₁ == sb), (0, ε₂ == sa))
    have hR₁ : ∀ ε₁ ε₂, R₁ ε₁ ε₂ ∈ squareBitGPT.raReChannels := fun _ _ ↦ by
      rw [squareBit_raReChannels_eq]; exact subset_convexHull ℝ _ ⟨_, by simp, rfl⟩
    have hR₂ : ∀ ε₁ ε₂, R₂ ε₁ ε₂ ∈ squareBitGPT.raReChannels := fun _ _ ↦ by
      rw [squareBit_raReChannels_eq]; exact subset_convexHull ℝ _ ⟨_, by simp, rfl⟩
    have hconv_ra : Convex ℝ squareBitGPT.raReChannels := by
      rw [GPT.raReChannels_def]; exact convex_convexHull ℝ _
    let T : (Fin 2 → Fin 2) → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := fun x ↦
      (1 / 2 : ℝ) • R₁ (decide (x 1 = 0)) (decide (x 0 = 0)) +
        (1 / 2 : ℝ) • R₂ (decide (x 1 = 0)) (decide (x 0 = 0))
    refine ⟨T, fun x ↦ hconv_ra (hR₁ _ _) (hR₂ _ _) (by norm_num) (by norm_num) (by norm_num),
      GPT.le_racSuccessProb_iff.mpr fun x y ↦ ?_⟩
    have hTx0 : T x (squareBitState p q) 0 =
        (if x 1 = 0 then (1 : ℝ) else -1) * ((|a| + |b|) / 2) := by
      dsimp only [T, R₁, R₂]
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, squareBitExtremeChannel_def,
        squareBitExtremeChannel_def, squareBitChannel_apply_zero, squareBitChannel_apply_zero,
        dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [gammaVec_apply, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add,
        squareBitState_zero, squareBitState_one, squareBitState_two]
      have h1 := raRe_sign_eval (decide (x 1 = 0)) sa a hsa
      have h2 := raRe_sign_eval (decide (x 1 = 0)) sb b hsb
      rcases Bool.dichotomy (decide (x 1 = 0)) with h | h
      · have hx : x 1 ≠ 0 := by simpa using h
        rw [h] at h1 h2 ⊢; simp only [hx, ↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte]
          at h1 h2; dsimp [a, b] at h1 h2 ⊢; linarith
      · have hx : x 1 = 0 := by simpa using h
        rw [h] at h1 h2 ⊢; simp only [hx, ↓reduceIte] at h1 h2 ⊢; dsimp [a, b] at h1 h2 ⊢; linarith
    have hTx1 : T x (squareBitState p q) 1 =
        (if x 0 = 0 then (1 : ℝ) else -1) * ((|a| + |b|) / 2) := by
      dsimp only [T, R₁, R₂]
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, squareBitExtremeChannel_def,
        squareBitExtremeChannel_def, squareBitChannel_apply_one, squareBitChannel_apply_one,
        dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [gammaVec_apply, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add,
        squareBitState_zero, squareBitState_one, squareBitState_two]
      have h1 := raRe_sign_eval (decide (x 0 = 0)) sb b hsb
      have h2 := raRe_sign_eval (decide (x 0 = 0)) sa a hsa
      rcases Bool.dichotomy (decide (x 0 = 0)) with h | h
      · have hx : x 0 ≠ 0 := by simpa using h
        rw [h] at h1 h2 ⊢; simp only [hx, ↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte]
          at h1 h2; dsimp [a, b] at h1 h2 ⊢; linarith
      · have hx : x 0 = 0 := by simpa using h
        rw [h] at h1 h2 ⊢; simp only [hx, ↓reduceIte] at h1 h2 ⊢; dsimp [a, b] at h1 h2 ⊢; linarith
    have hTx2 : T x (squareBitState p q) 2 = 1 := by
      simp [T, R₁, R₂, squareBitExtremeChannel_def]; norm_num
    fin_cases y
    · rcases fin2_eq_or (x 0) with hx | hx <;> simp [hx, hTx1, hTx2, a, b] <;> linarith
    · rcases fin2_eq_or (x 1) with hx | hx <;> simp [hx, hTx0, hTx2, a, b] <;> linarith
  · intro T dec hT hdec
    let z : (Fin 2 → Fin 2) → (Fin 3 → ℝ) := fun x ↦ T x (squareBitState p q)
    have hz : ∀ x, z x 2 = 1 ∧ |z x 0| + |z x 1| ≤ |a| + |b| := fun x ↦ by
      simpa [z, a, b] using raRe_apply_bounds (hT x) (squareBitState p q)
    obtain ⟨u₀, u₁, hu₀, hu₁, h8⟩ := squareBit_eight_sum_bound (fun x ↦ (hz x).1) hdec
    have hlinf : ∀ (w₀ w₁ : ℝ) (x : Fin 2 → Fin 2),
        w₀ * z x 0 + w₁ * z x 1 ≤ max |w₀| |w₁| * (|a| + |b|) := fun w₀ w₁ x ↦ by
      calc w₀ * z x 0 + w₁ * z x 1
          ≤ |w₀| * |z x 0| + |w₁| * |z x 1| := by
            rw [← abs_mul, ← abs_mul]; exact (le_abs_self _).trans (abs_add_le _ _)
        _ ≤ max |w₀| |w₁| * |z x 0| + max |w₀| |w₁| * |z x 1| :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
        _ ≤ max |w₀| |w₁| * (|a| + |b|) := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hz x).2 (le_max_of_le_left (abs_nonneg _))
    let mPos := max |u₀ 0 + u₁ 0| |u₀ 1 + u₁ 1|; let mNeg := max |u₀ 0 - u₁ 0| |u₀ 1 - u₁ 1|
    have hm_le : mPos + mNeg ≤ 1 := by
      have h00 : |u₀ 0 + u₁ 0| + |u₀ 0 - u₁ 0| ≤ 1 := by
        have hm : max |u₀ 0| |u₁ 0| ≤ 1 / 2 := max_le
          (by linarith [abs_nonneg (u₀ 1)]) (by linarith [abs_nonneg (u₁ 1)])
        linarith [abs_add_abs_sub_le (x := u₀ 0) (y := u₁ 0)]
      have h11 : |u₀ 1 + u₁ 1| + |u₀ 1 - u₁ 1| ≤ 1 := by
        have hm : max |u₀ 1| |u₁ 1| ≤ 1 / 2 := max_le
          (by linarith [abs_nonneg (u₀ 0)]) (by linarith [abs_nonneg (u₁ 0)])
        linarith [abs_add_abs_sub_le (x := u₀ 1) (y := u₁ 1)]
      have h01 : |u₀ 0 + u₁ 0| + |u₀ 1 - u₁ 1| ≤ 1 := by
        linarith [abs_add_le (u₀ 0) (u₁ 0), abs_sub (u₀ 1) (u₁ 1)]
      have h10 : |u₀ 1 + u₁ 1| + |u₀ 0 - u₁ 0| ≤ 1 := by
        linarith [abs_add_le (u₀ 1) (u₁ 1), abs_sub (u₀ 0) (u₁ 0)]
      dsimp [mPos, mNeg]; rw [add_max, max_add, max_add]
      exact max_le (max_le h00 h10) (max_le h01 h11)
    have hb1 := hlinf (u₀ 0 + u₁ 0) (u₀ 1 + u₁ 1) ![0, 0]
    have hb2 := hlinf (-(u₀ 0 + u₁ 0)) (-(u₀ 1 + u₁ 1)) ![1, 1]
    rw [abs_neg, abs_neg] at hb2
    have hb3 := hlinf (u₀ 0 - u₁ 0) (u₀ 1 - u₁ 1) ![0, 1]
    have hb4 := hlinf (-(u₀ 0 - u₁ 0)) (-(u₀ 1 - u₁ 1)) ![1, 0]
    rw [abs_neg, abs_neg] at hb4
    have hab_nn : 0 ≤ |a| + |b| := by positivity
    have hsum_le : 8 * GPT.racSuccessProb z dec ≤ 4 + 2 * (|a| + |b|) := by
      dsimp [mPos, mNeg] at hm_le; nlinarith
    dsimp [a, b] at hsum_le; linarith
/-- Repaired `RaRe_□` channel-restricted `2 ↦ 1` RAC optimal success probability on the square-bit
(`Theorem 3` and Appendix D.2, line 1320). -/
theorem squareBit_channelRAC_raRe {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitGPT.channelRACValue squareBitGPT.raReChannels (squareBitState p q) =
      (1 + (|2 * p - 1| + |2 * q - 1|) / 2) / 2 :=
  (squareBit_raRe_both_eq hp hq).1
/-- Fixing Bob's decoder to `M₁₃, M₂₄` achieves the full `RaRe_□` channel-restricted RAC value. -/
theorem squareBit_channelRACFixed_eq_raRe {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitChannelRACFixedValue squareBitGPT.raReChannels (squareBitState p q) =
      squareBitGPT.channelRACValue squareBitGPT.raReChannels (squareBitState p q) :=
  (squareBit_raRe_both_eq hp hq).2.trans (squareBit_raRe_both_eq hp hq).1.symm
private lemma squareBit_biSto_ach {p q : ℝ} (i : Fin 2) :
    ∃ T : (Fin 2 → Fin 2) → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      (∀ x, T x ∈ squareBitGPT.biStoChannels squareBitMixedState) ∧
      (1 + |squareBitState p q i.castSucc|) / 2 ≤
        GPT.racSuccessProb (fun x ↦ T x (squareBitState p q)) squareBitFixedDecoder := by
  let s : ℝ := if 0 ≤ squareBitState p q i.castSucc then 1 else -1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul : s * squareBitState p q i.castSucc = |squareBitState p q i.castSucc| := by
    dsimp [s]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos (le_of_not_ge h)]
  let row : ℝ → (Fin 3 → ℝ) := fun c ↦ if i = 0 then ![c, 0, 0] else ![0, c, 0]
  let T : (Fin 2 → Fin 2) → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := fun x ↦
    squareBitChannel (row ((if x 1 = 0 then (1 : ℝ) else -1) * s))
      (row ((if x 0 = 0 then (1 : ℝ) else -1) * s))
  refine ⟨T, fun x ↦ mem_squareBitBiSto_iff.mpr ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩,
    GPT.le_racSuccessProb_iff.mpr fun x y ↦ ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rcases fin2_eq_or (x 1) with hx | hx <;> simp [row, hx, hs_abs]
  · fin_cases i <;> rcases fin2_eq_or (x 0) with hx | hx <;> simp [row, hx, hs_abs]
  · fin_cases i
    · have hs0 : s * (2 * p - 1) = |2 * p - 1| := by simpa using hs_mul
      fin_cases y <;>
        [ rcases fin2_eq_or (x 0) with hx | hx; rcases fin2_eq_or (x 1) with hx | hx ] <;>
        (simp [T, row, hx, dotProduct, Fin.sum_univ_three]; linarith [hs0])
    · have hs1 : s * (2 * q - 1) = |2 * q - 1| := by simpa using hs_mul
      fin_cases y <;>
        [ rcases fin2_eq_or (x 0) with hx | hx; rcases fin2_eq_or (x 1) with hx | hx ] <;>
        (simp [T, row, hx, dotProduct, Fin.sum_univ_three]; linarith [hs1])
private lemma squareBit_biSto_both_eq {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
        (squareBitState p q) = (1 + max |2 * p - 1| |2 * q - 1|) / 2 ∧
      squareBitChannelRACFixedValue (squareBitGPT.biStoChannels squareBitMixedState)
        (squareBitState p q) = (1 + max |2 * p - 1| |2 * q - 1|) / 2 := by
  let a := 2 * p - 1; let b := 2 * q - 1
  have hbi_sub : squareBitGPT.biStoChannels squareBitMixedState ⊆ squareBitGPT.channels :=
    fun _ h ↦ ((GPT.mem_biStoChannels_iff _).mp h).1
  refine channelRAC_and_fixed_eq_of_bounds hbi_sub (by simpa using squareBitState_mem_states hp hq)
    ?_ ?_
  · rcases le_total |b| |a| with hba | hab
    · rw [max_eq_left hba]; simpa using squareBit_biSto_ach (p := p) (q := q) 0
    · rw [max_eq_right hab]; simpa using squareBit_biSto_ach (p := p) (q := q) 1
  · intro T dec hT hdec
    let z : (Fin 2 → Fin 2) → (Fin 3 → ℝ) := fun x ↦ T x (squareBitState p q)
    let M := max |a| |b|
    have hz : ∀ x, z x 2 = 1 ∧ |z x 0| ≤ M ∧ |z x 1| ≤ M := fun x ↦ by
      simpa [z, a, b, M] using biSto_apply_bounds (hT x) (squareBitState p q)
    obtain ⟨u₀, u₁, hu₀, hu₁, h8⟩ := squareBit_eight_sum_bound (fun x ↦ (hz x).1) hdec
    have hl1 : ∀ (w₀ w₁ : ℝ) (x : Fin 2 → Fin 2),
        w₀ * z x 0 + w₁ * z x 1 ≤ (|w₀| + |w₁|) * M := fun w₀ w₁ x ↦ by
      calc w₀ * z x 0 + w₁ * z x 1
          ≤ |w₀| * |z x 0| + |w₁| * |z x 1| := by
            rw [← abs_mul, ← abs_mul]; exact (le_abs_self _).trans (abs_add_le _ _)
        _ ≤ |w₀| * M + |w₁| * M :=
            add_le_add (mul_le_mul_of_nonneg_left (hz x).2.1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hz x).2.2 (abs_nonneg _))
        _ = (|w₀| + |w₁|) * M := (add_mul _ _ _).symm
    have hM_nn : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
    have hw_sum : (|u₀ 0 + u₁ 0| + |u₀ 1 + u₁ 1|) + (|u₀ 0 - u₁ 0| + |u₀ 1 - u₁ 1|) ≤ 2 := by
      linarith [abs_add_le (u₀ 0) (u₁ 0), abs_add_le (u₀ 1) (u₁ 1),
        abs_sub (u₀ 0) (u₁ 0), abs_sub (u₀ 1) (u₁ 1)]
    have hb1 := hl1 (u₀ 0 + u₁ 0) (u₀ 1 + u₁ 1) ![0, 0]
    have hb2 := hl1 (-(u₀ 0 + u₁ 0)) (-(u₀ 1 + u₁ 1)) ![1, 1]
    rw [abs_neg, abs_neg] at hb2
    have hb3 := hl1 (u₀ 0 - u₁ 0) (u₀ 1 - u₁ 1) ![0, 1]
    have hb4 := hl1 (-(u₀ 0 - u₁ 0)) (-(u₀ 1 - u₁ 1)) ![1, 0]
    rw [abs_neg, abs_neg] at hb4
    have hsum_le : 8 * GPT.racSuccessProb z dec ≤ 4 + 4 * M := by nlinarith
    dsimp [M, a, b] at hsum_le; linarith
/-- Repaired `BiSto_□` channel-restricted `2 ↦ 1` RAC optimal success probability on the square-bit
(`Theorem 3` and Appendix D.2, line 1333). -/
theorem squareBit_channelRAC_biSto {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
      (squareBitState p q) = (1 + max |2 * p - 1| |2 * q - 1|) / 2 :=
  (squareBit_biSto_both_eq hp hq).1
/-- Fixing Bob's decoder to `M₁₃, M₂₄` achieves the full `BiSto_□` channel-restricted RAC value. -/
theorem squareBit_channelRACFixed_eq_biSto {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitChannelRACFixedValue (squareBitGPT.biStoChannels squareBitMixedState)
        (squareBitState p q) =
      squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
        (squareBitState p q) :=
  (squareBit_biSto_both_eq hp hq).2.trans (squareBit_biSto_both_eq hp hq).1.symm
/-- Bistochastic encodings always achieve at least the random-reversible `2 ↦ 1` RAC value on the
square-bit (`Theorem 3`, Appendix D.2, line 1335). -/
theorem squareBit_channelRAC_raRe_le_biSto {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitGPT.channelRACValue squareBitGPT.raReChannels (squareBitState p q) ≤
      squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
        (squareBitState p q) := by
  rw [squareBit_channelRAC_raRe hp hq, squareBit_channelRAC_biSto hp hq]
  linarith [le_max_left |2 * p - 1| |2 * q - 1|, le_max_right |2 * p - 1| |2 * q - 1|]
/-- Equality between `(P_RAC)_{(RaRe_□, ω)}` and `(P_RAC)_{(BiSto_□, ω)}` holds iff
`|2p - 1| = |2q - 1|` (`Theorem 3`, Appendix D.2, line 1335). -/
theorem squareBit_channelRAC_raRe_eq_biSto_iff {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitGPT.channelRACValue squareBitGPT.raReChannels (squareBitState p q) =
        squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
          (squareBitState p q) ↔
      |2 * p - 1| = |2 * q - 1| := by
  rw [squareBit_channelRAC_raRe hp hq, squareBit_channelRAC_biSto hp hq]
  rcases le_total |2 * p - 1| |2 * q - 1| with h | h
  · rw [max_eq_right h]; constructor <;> intro heq <;> linarith
  · rw [max_eq_left h]; constructor <;> intro heq <;> linarith
/-- Strict operational advantage `(P_RAC)_{(RaRe_□, ω)} < (P_RAC)_{(BiSto_□, ω)}` holds iff
`|2p - 1| ≠ |2q - 1|` (`Theorem 3`, line 211). -/
theorem squareBit_channelRAC_raRe_lt_biSto_iff {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitGPT.channelRACValue squareBitGPT.raReChannels (squareBitState p q) <
        squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
          (squareBitState p q) ↔
      |2 * p - 1| ≠ |2 * q - 1| := by
  rw [lt_iff_le_and_ne, and_iff_right (squareBit_channelRAC_raRe_le_biSto hp hq),
    not_iff_not, squareBit_channelRAC_raRe_eq_biSto_iff hp hq]
/-- Bias form `2 P - 1` of the `RaRe_□` channel-restricted RAC value (`Theorem 3`). -/
theorem squareBit_channelRAC_raRe_bias {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    2 * squareBitGPT.channelRACValue squareBitGPT.raReChannels (squareBitState p q) - 1 =
      (|2 * p - 1| + |2 * q - 1|) / 2 := by
  rw [squareBit_channelRAC_raRe hp hq]; ring
/-- Bias form `2 P - 1` of the `BiSto_□` channel-restricted RAC value (`Theorem 3`). -/
theorem squareBit_channelRAC_biSto_bias {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    2 * squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
        (squareBitState p q) - 1 = max |2 * p - 1| |2 * q - 1| := by
  rw [squareBit_channelRAC_biSto hp hq]; ring
/-- Genuine-carrier counterexample to the literal unshifted display in `Theorem 3` (line 208):
at `ωₘ = squareBitMixedState = squareBitState (1 / 2) (1 / 2)`, both channel values equal `1 / 2`
while the unshifted formulas evaluate to `0 ≠ 1 / 2`. -/
theorem theorem3_literal_false_at_mixedState :
    squareBitMixedState = squareBitState (1 / 2) (1 / 2) ∧
      squareBitGPT.channelRACValue squareBitGPT.raReChannels squareBitMixedState = 1 / 2 ∧
      squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
        squareBitMixedState = 1 / 2 ∧
      squareBitGPT.channelRACValue squareBitGPT.raReChannels squareBitMixedState ≠
        (|2 * (1 / 2 : ℝ) - 1| + |2 * (1 / 2 : ℝ) - 1|) / 2 ∧
      squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
        squareBitMixedState ≠ max |2 * (1 / 2 : ℝ) - 1| |2 * (1 / 2 : ℝ) - 1| := by
  have hm : squareBitMixedState = squareBitState (1 / 2) (1 / 2) := by
    ext i; fin_cases i <;> simp
  have hp : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hra : squareBitGPT.channelRACValue squareBitGPT.raReChannels squareBitMixedState =
      1 / 2 := by
    rw [hm, squareBit_channelRAC_raRe hp hp]; norm_num
  have hbi : squareBitGPT.channelRACValue (squareBitGPT.biStoChannels squareBitMixedState)
      squareBitMixedState = 1 / 2 := by
    nth_rw 2 [hm]; rw [squareBit_channelRAC_biSto hp hp]; norm_num
  exact ⟨hm, hra, hbi, by rw [hra]; norm_num, by rw [hbi]; norm_num⟩

end Papers.arxiv_2406_08803
