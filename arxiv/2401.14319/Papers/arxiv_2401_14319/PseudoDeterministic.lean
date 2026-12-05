module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Katz, Ben Sela, "A Quantum
   "Lifting Theorem" for Constructions of Pseudorandom Generators from Random Oracles",
   arXiv:2401.14319, https://arxiv.org/abs/2401.14319. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14319.QuantumPrelims
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Classical Simulation of Pseudo-Deterministic Quantum Algorithms (`arXiv:2401.14319`, §4.1–4.2)

This module formalizes Sections 4.1 and 4.2 of Jonathan Katz and Ben Sela,
*"A Quantum 'Lifting Theorem' for Constructions of Pseudorandom Generators from Random Oracles"*
(`arXiv:2401.14319`, `main.tex:714–876`):

## Main definitions

* `Papers.arxiv_2401_14319.defaultOracle`, `extFunc`: default all-ones oracle `1` and default
  extension `1^{(f)}` of a partial function `f` (`main.tex:154`).
* `Papers.arxiv_2401_14319.simQueryThreshold`, `simIterBound`: repaired heavy-query threshold
  `(1 - 2δ)^4 / (16 Q^3)` and iteration bound `⌈16 Q^4 / (1 - 2δ)^4⌉` (`main.tex:771, 788`).
* `Papers.arxiv_2401_14319.updateTree`, `getPointTree`, `simOracleTree`: repaired classical
  query trees for Algorithms `update`, `getPoint`, and `simOracle` (`main.tex:769–814`).

## Main results

* `Papers.arxiv_2401_14319.exists_critical_set` (repaired `lemma:oracleDependance`,
  `main.tex:720–757`): every `δ`-deterministic `Q`-query quantum algorithm depends on a critical
  set `S` of size `≤ 16 Q^4 / (1 - 2δ)^4` whose points have query magnitude
  `≥ (1 - 2δ)^4 / (16 Q^3)`.
* `Papers.arxiv_2401_14319.oracleDependance_literal_counterexample`: Deutsch's 1-query exact
  (`Q = 1, δ = 0`) algorithm disproving the literal factor-1 bounds in `main.tex:724, 726`.
* `Papers.arxiv_2401_14319.addingPoints_spec` (repaired `lemma:addingPoints1`,
  `main.tex:834–857`): all three progress/termination properties of `getPoint`.
* `Papers.arxiv_2401_14319.update_floor_counterexample`,
  `Papers.arxiv_2401_14319.addingPoints_literal_off_by_one_counterexample`: compiling witnesses
  for the floor bug (`main.tex:771`) and `j < k` off-by-one (`main.tex:843`).
* `Papers.arxiv_2401_14319.oracle_simulation` (repaired `lemma:OracleSimulation`,
  `main.tex:861–876`) and `simulate_pseudo_deterministic`: classical simulation of any
  `δ`-deterministic quantum oracle algorithm in at most `2 * ⌈16 Q^4 / (1 - 2δ)^4⌉^3` queries.
-/

public section

namespace Papers.arxiv_2401_14319

open Cslib Cslib.Quantum Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Section 4.1: Critical oracle dependence set (`lemma:oracleDependance`) -/

section OracleDependence

/-- If two `δ`-deterministic runs of a quantum oracle algorithm `A` are not `δ`-equivalent, then
their final quantum states have Euclidean distance at least `1 - 2δ` (`main.tex:742–744`). -/
theorem one_sub_two_mul_le_norm_finalState_sub {n m : ℕ} {In Out W : Type*} [Fintype W]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ}
    {F H : Oracle n m} {x : In}
    (hF : IsDeltaDetDist (A.run F x) δ) (hH : IsDeltaDetDist (A.run H x) δ)
    (hne : ¬ DeltaEquiv (A.run F x) (A.run H x) δ) :
    1 - 2 * δ ≤ ‖A.finalState F x - A.finalState H x‖ := by
  classical
  obtain ⟨y₁, hy₁⟩ := isDeltaDetDist_iff.mp hF
  obtain ⟨y₂, hy₂⟩ := isDeltaDetDist_iff.mp hH
  have hy_ne : y₁ ≠ y₂ := by
    intro heq
    exact hne (deltaEquiv_iff.mpr ⟨y₁, hy₁, heq ▸ hy₂⟩)
  have hsum_le : (A.run H x y₁).toReal + (A.run H x y₂).toReal ≤ 1 := by
    have h1 : A.run H x y₁ + A.run H x y₂ ≤ 1 := by
      calc
        A.run H x y₁ + A.run H x y₂ = ∑ y ∈ ({y₁, y₂} : Finset Out), A.run H x y :=
          (Finset.sum_pair hy_ne).symm
        _ ≤ ∑' y, A.run H x y := sum_le_tsum _
        _ = 1 := (A.run H x).tsum_coe
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rw [ENNReal.toReal_add ((A.run H x).apply_ne_top y₁) ((A.run H x).apply_ne_top y₂),
      ENNReal.toReal_one] at h2
    exact h2
  have hHy₁ : (A.run H x y₁).toReal ≤ δ := by linarith
  have hdiff : 1 - 2 * δ ≤ |(A.run F x y₁).toReal - (A.run H x y₁).toReal| := by
    have h1 : 1 - 2 * δ ≤ (A.run F x y₁).toReal - (A.run H x y₁).toReal := by linarith
    exact h1.trans (le_abs_self _)
  have hmeas := abs_measureProb_sub_le_norm_sub (A.norm_finalState F x) (A.norm_finalState H x)
    (Finset.univ.filter fun p ↦ A.readout p = y₁)
  rw [← A.run_apply_toReal F x y₁, ← A.run_apply_toReal H x y₁] at hmeas
  exact hdiff.trans hmeas

/-- Points where two oracles `F` and `H` disagree. -/
private def diffSet {n m : ℕ} (F H : Oracle n m) : Finset (BitString n) :=
  Finset.univ.filter fun z ↦ H z ≠ F z

private theorem mem_diffSet {n m : ℕ} {F H : Oracle n m} {z : BitString n} :
    z ∈ diffSet F H ↔ H z ≠ F z := by
  simp [diffSet]

/-- **Lemma 8 (Critical set for pseudo-deterministic quantum algorithms, repaired)**
(`lemma:oracleDependance`, `main.tex:720–757`): for any `δ`-deterministic `Q`-query quantum
algorithm `A` (`0 ≤ δ < 1/2`, `Q ≥ 1`), any oracle `F`, and any input `x`, there exists a finite
set `S ⊆ {0,1}^n` such that:
1. `|S| ≤ 16 Q^4 / (1 - 2δ)^4`,
2. `A^{|F⟩}(x) ≃_δ A^{|H⟩}(x)` for every oracle `H` agreeing with `F` on `S`, and
3. `q_z^F ≥ (1 - 2δ)^4 / (16 Q^3)` for every `z ∈ S`.

The factor `16` is inherited from the sharp factor `2` in Lemma 2 (`swapping_lemma`) and is
necessary (see `oracleDependance_literal_counterexample`). -/
theorem exists_critical_set {n m : ℕ} {In Out W : Type*} [Fintype W]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hQ : 1 ≤ A.queries) (hdet : IsDeltaDeterministic A δ) (F : Oracle n m) (x : In) :
    ∃ S : Finset (BitString n),
      (S.card : ℝ) ≤ 16 * (A.queries : ℝ) ^ 4 / (1 - 2 * δ) ^ 4 ∧
      (∀ H : Oracle n m, (∀ z ∈ S, H z = F z) → DeltaEquiv (A.run F x) (A.run H x) δ) ∧
      (∀ z ∈ S, (1 - 2 * δ) ^ 4 / (16 * (A.queries : ℝ) ^ 3) ≤ A.queryMag F x z) := by
  classical
  have h1m2d_pos : 0 < 1 - 2 * δ := by linarith
  have hQ_pos : (0 : ℝ) < (A.queries : ℝ) := by exact_mod_cast hQ
  have hstep_ind : ∀ k : ℕ, ∀ S : Finset (BitString n), Sᶜ.card = k →
      (∀ z ∈ S, (1 - 2 * δ) ^ 4 / (16 * (A.queries : ℝ) ^ 3) ≤ A.queryMag F x z) →
      ∃ S' : Finset (BitString n),
        (∀ H : Oracle n m, (∀ z ∈ S', H z = F z) → DeltaEquiv (A.run F x) (A.run H x) δ) ∧
        (∀ z ∈ S', (1 - 2 * δ) ^ 4 / (16 * (A.queries : ℝ) ^ 3) ≤ A.queryMag F x z) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard hS_mag
      by_cases hdone :
          ∀ H : Oracle n m, (∀ z ∈ S, H z = F z) → DeltaEquiv (A.run F x) (A.run H x) δ
      · exact ⟨S, hdone, hS_mag⟩
      · push Not at hdone
        let bad : Finset (Oracle n m) :=
          Finset.univ.filter fun H ↦
            (∀ z ∈ S, H z = F z) ∧ ¬ DeltaEquiv (A.run F x) (A.run H x) δ
        have hbad_ne : bad.Nonempty := by
          obtain ⟨H, hH1, hH2⟩ := hdone
          exact ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH1, hH2⟩⟩
        obtain ⟨H₀, hH₀_mem, hH₀_min⟩ :=
          Finset.exists_min_image bad (fun H ↦ (diffSet F H).card) hbad_ne
        have hH₀_agree : ∀ z ∈ S, H₀ z = F z := (Finset.mem_filter.mp hH₀_mem).2.1
        have hH₀_neq : ¬ DeltaEquiv (A.run F x) (A.run H₀ x) δ :=
          (Finset.mem_filter.mp hH₀_mem).2.2
        let D : Finset (BitString n) := diffSet F H₀
        have hD_sub : D ⊆ Sᶜ := by
          intro z hz
          rw [Finset.mem_compl]
          intro hzS
          exact (mem_diffSet.mp hz) (hH₀_agree z hzS)
        have hD_ne : D.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hHF : H₀ = F := by
            funext z
            by_contra hne
            have hz : z ∈ D := mem_diffSet.mpr hne
            rw [hempty] at hz
            exact Finset.notMem_empty z hz
          rw [hHF] at hH₀_neq
          exact hH₀_neq (DeltaEquiv.refl_of_isDeltaDetDist (hdet.apply F x))
        have hmag_H₀ : ∀ z ∈ D,
            (1 - 2 * δ) ^ 2 / (4 * (A.queries : ℝ)) ≤ A.queryMag H₀ x z := by
          intro z hzD
          let Fz : Oracle n m := Function.update H₀ z (F z)
          have hFz_agree : ∀ w ∈ S, Fz w = F w := by
            intro w hwS
            by_cases hwz : w = z
            · subst hwz; simp [Fz]
            · simp [Fz, hwz, hH₀_agree w hwS]
          have hdiff_Fz : diffSet F Fz = D.erase z := by
            ext w
            by_cases hwz : w = z
            · subst hwz; simp [mem_diffSet, Fz]
            · simp [mem_diffSet, D, Fz, hwz]
          have hcard_lt : (diffSet F Fz).card < D.card := by
            rw [hdiff_Fz]
            exact Finset.card_erase_lt_of_mem hzD
          have hFz_eq : DeltaEquiv (A.run F x) (A.run Fz x) δ := by
            by_contra hnot
            have hmem : Fz ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ Fz, hFz_agree, hnot⟩
            have hle : D.card ≤ (diffSet F Fz).card := hH₀_min Fz hmem
            omega
          have hFz_H₀_neq : ¬ DeltaEquiv (A.run H₀ x) (A.run Fz x) δ := by
            intro heq
            exact hH₀_neq (hFz_eq.trans hδ_lt heq.symm)
          have hdist := one_sub_two_mul_le_norm_finalState_sub A
            (hdet.apply H₀ x) (hdet.apply Fz x) hFz_H₀_neq
          have hswap := swapping_lemma A H₀ Fz x
          have hfilt : (Finset.univ.filter fun w : BitString n ↦ H₀ w ≠ Fz w) = {z} := by
            ext w
            by_cases hwz : w = z
            · subst hwz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                iff_true, Fz, Function.update_self]
              exact mem_diffSet.mp hzD
            · simp [Fz, hwz]
          rw [hfilt, Finset.sum_singleton] at hswap
          have hle : 1 - 2 * δ ≤ 2 * Real.sqrt ((A.queries : ℝ) * A.queryMag H₀ x z) :=
            hdist.trans hswap
          have hsq :
              (1 - 2 * δ) ^ 2 ≤ (2 * Real.sqrt ((A.queries : ℝ) * A.queryMag H₀ x z)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt h1m2d_pos) hle 2
          rw [mul_pow,
            Real.sq_sqrt (mul_nonneg (le_of_lt hQ_pos) (A.queryMag_nonneg H₀ x z))] at hsq
          have h4Q : 0 < 4 * (A.queries : ℝ) := by positivity
          rw [div_le_iff₀ h4Q]
          linarith
        have hD_card_le : (D.card : ℝ) ≤ 4 * (A.queries : ℝ) ^ 2 / (1 - 2 * δ) ^ 2 := by
          have hsum_ge :
              (D.card : ℝ) * ((1 - 2 * δ) ^ 2 / (4 * (A.queries : ℝ))) ≤
                ∑ z ∈ D, A.queryMag H₀ x z := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun z hz ↦ hmag_H₀ z hz
          have hsum_le : ∑ z ∈ D, A.queryMag H₀ x z ≤ (A.queries : ℝ) := by
            calc
              ∑ z ∈ D, A.queryMag H₀ x z ≤ ∑ z : BitString n, A.queryMag H₀ x z :=
                Finset.sum_le_univ_sum_of_nonneg fun z ↦ A.queryMag_nonneg H₀ x z
              _ = (A.queries : ℝ) := A.sum_queryMag H₀ x
          have hcomb := hsum_ge.trans hsum_le
          have hpos : 0 < (1 - 2 * δ) ^ 2 / (4 * (A.queries : ℝ)) := by positivity
          have h1 : (D.card : ℝ) ≤ (A.queries : ℝ) / ((1 - 2 * δ) ^ 2 / (4 * (A.queries : ℝ))) :=
            (le_div_iff₀ hpos).mpr hcomb
          refine h1.trans_eq ?_
          field_simp
        have hsum_F_ge :
            (1 - 2 * δ) ^ 2 / (4 * (A.queries : ℝ)) ≤ ∑ z ∈ D, A.queryMag F x z := by
          have hdist := one_sub_two_mul_le_norm_finalState_sub A
            (hdet.apply F x) (hdet.apply H₀ x) hH₀_neq
          have hswap := swapping_lemma A F H₀ x
          have hfilt : (Finset.univ.filter fun z : BitString n ↦ F z ≠ H₀ z) = D := by
            ext z
            simp [D, mem_diffSet, ne_comm]
          rw [hfilt] at hswap
          have hle : 1 - 2 * δ ≤ 2 * Real.sqrt ((A.queries : ℝ) * ∑ z ∈ D, A.queryMag F x z) :=
            hdist.trans hswap
          have hsq : (1 - 2 * δ) ^ 2 ≤
              (2 * Real.sqrt ((A.queries : ℝ) * ∑ z ∈ D, A.queryMag F x z)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt h1m2d_pos) hle 2
          have hsum_nn : 0 ≤ ∑ z ∈ D, A.queryMag F x z :=
            Finset.sum_nonneg fun z _ ↦ A.queryMag_nonneg F x z
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hQ_pos) hsum_nn)] at hsq
          have h4Q : 0 < 4 * (A.queries : ℝ) := by positivity
          rw [div_le_iff₀ h4Q]
          linarith
        obtain ⟨xm, hxm_mem, hxm_max⟩ :=
          Finset.exists_max_image D (fun z ↦ A.queryMag F x z) hD_ne
        have hxm_mag :
            (1 - 2 * δ) ^ 4 / (16 * (A.queries : ℝ) ^ 3) ≤ A.queryMag F x xm := by
          have hsum_le_max : ∑ z ∈ D, A.queryMag F x z ≤ (D.card : ℝ) * A.queryMag F x xm := by
            calc
              ∑ z ∈ D, A.queryMag F x z ≤ ∑ _z ∈ D, A.queryMag F x xm :=
                Finset.sum_le_sum fun z hz ↦ hxm_max z hz
              _ = (D.card : ℝ) * A.queryMag F x xm := by rw [Finset.sum_const, nsmul_eq_mul]
          have h1 :
              (1 - 2 * δ) ^ 2 / (4 * (A.queries : ℝ)) ≤
                (4 * (A.queries : ℝ) ^ 2 / (1 - 2 * δ) ^ 2) * A.queryMag F x xm := by
            calc
              (1 - 2 * δ) ^ 2 / (4 * (A.queries : ℝ)) ≤ ∑ z ∈ D, A.queryMag F x z := hsum_F_ge
              _ ≤ (D.card : ℝ) * A.queryMag F x xm := hsum_le_max
              _ ≤ (4 * (A.queries : ℝ) ^ 2 / (1 - 2 * δ) ^ 2) * A.queryMag F x xm :=
                mul_le_mul_of_nonneg_right hD_card_le (A.queryMag_nonneg F x xm)
          have hfac_pos : 0 < 4 * (A.queries : ℝ) ^ 2 / (1 - 2 * δ) ^ 2 := by positivity
          have h2 :
              ((1 - 2 * δ) ^ 2 / (4 * (A.queries : ℝ))) /
                  (4 * (A.queries : ℝ) ^ 2 / (1 - 2 * δ) ^ 2) ≤ A.queryMag F x xm :=
            (div_le_iff₀' hfac_pos).mpr h1
          refine le_trans ?_ h2
          apply le_of_eq
          field_simp
          ring
        have hxm_compl : xm ∈ Sᶜ := hD_sub hxm_mem
        have hcompl_eq : (insert xm S)ᶜ = Sᶜ.erase xm := by
          ext z
          by_cases hz : z = xm <;> simp [hz]
        have hcard_lt : (insert xm S)ᶜ.card < k := by
          rw [← hcard, hcompl_eq]
          exact Finset.card_erase_lt_of_mem hxm_compl
        have hS'_mag : ∀ z ∈ insert xm S,
            (1 - 2 * δ) ^ 4 / (16 * (A.queries : ℝ) ^ 3) ≤ A.queryMag F x z := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzS
          · exact hxm_mag
          · exact hS_mag z hzS
        exact ih (insert xm S)ᶜ.card hcard_lt (insert xm S) rfl hS'_mag
  obtain ⟨S, hS_agree, hS_mag⟩ := hstep_ind (∅ : Finset (BitString n))ᶜ.card ∅ rfl (by simp)
  have hS_card : (S.card : ℝ) ≤ 16 * (A.queries : ℝ) ^ 4 / (1 - 2 * δ) ^ 4 := by
    have hsum_ge :
        (S.card : ℝ) * ((1 - 2 * δ) ^ 4 / (16 * (A.queries : ℝ) ^ 3)) ≤
          ∑ z ∈ S, A.queryMag F x z := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun z hz ↦ hS_mag z hz
    have hsum_le : ∑ z ∈ S, A.queryMag F x z ≤ (A.queries : ℝ) := by
      calc
        ∑ z ∈ S, A.queryMag F x z ≤ ∑ z : BitString n, A.queryMag F x z :=
          Finset.sum_le_univ_sum_of_nonneg fun z ↦ A.queryMag_nonneg F x z
        _ = (A.queries : ℝ) := A.sum_queryMag F x
    have hpos : 0 < (1 - 2 * δ) ^ 4 / (16 * (A.queries : ℝ) ^ 3) := by positivity
    have h1 : (S.card : ℝ) ≤ (A.queries : ℝ) / ((1 - 2 * δ) ^ 4 / (16 * (A.queries : ℝ) ^ 3)) :=
      (le_div_iff₀ hpos).mpr (hsum_ge.trans hsum_le)
    refine h1.trans_eq ?_
    field_simp
  exact ⟨S, hS_card, hS_agree, hS_mag⟩

/-- Hadamard linear isometry acting on the 1-bit query register of `ValueState (BitString 1)
(BitString 1) Unit`, used in Deutsch's 1-query algorithm. -/
private noncomputable def deutschHadamard :
    ValueState (BitString 1) (BitString 1) Unit →ₗᵢ[ℂ]
      ValueState (BitString 1) (BitString 1) Unit :=
  let b0 : BitString 1 := 0
  let b1 : BitString 1 := fun _ ↦ true
  let f : ValueState (BitString 1) (BitString 1) Unit →ₗ[ℂ]
      ValueState (BitString 1) (BitString 1) Unit :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (ψ.ofLp (b0, p.2.1, p.2.2) +
            (if p.1 0 then (-1 : ℂ) else (1 : ℂ)) * ψ.ofLp (b1, p.2.1, p.2.2))
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext p
        simp only [PiLp.add_apply]
        ring
      map_smul' := fun c ψ ↦ by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  f.isometryOfInner fun ψ₁ ψ₂ ↦ by
    have hbit : ∀ (g : BitString 1 → ℂ), ∑ x : BitString 1, g x = g b0 + g b1 := by
      intro g
      have huniv : (Finset.univ : Finset (BitString 1)) = {b0, b1} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hx : x 0
        · left; funext i; fin_cases i; exact hx
        · right; funext i; fin_cases i; exact hx
      have hne : b0 ≠ b1 := fun h ↦ by
        have h0 := congrFun h 0
        simp [b0, b1] at h0
      rw [huniv, Finset.sum_pair hne]
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_unique, RCLike.inner_apply',
      f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hbit, hbit]
    have hb0 : b0 0 = false := rfl
    have hb1 : b1 0 = true := rfl
    have hsq : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [hr]
      norm_num
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, map_mul,
      Complex.conj_ofReal, map_add]
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ (ψ₁.ofLp (b0, y, default)) +
          starRingEnd ℂ (ψ₁.ofLp (b1, y, default))) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (ψ₂.ofLp (b0, y, default) + ψ₂.ofLp (b1, y, default))) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ (ψ₁.ofLp (b0, y, default)) +
          -starRingEnd ℂ (ψ₁.ofLp (b1, y, default))) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (ψ₂.ofLp (b0, y, default) + -ψ₂.ofLp (b1, y, default)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            (2 * (starRingEnd ℂ (ψ₁.ofLp (b0, y, default)) * ψ₂.ofLp (b0, y, default) +
              starRingEnd ℂ (ψ₁.ofLp (b1, y, default)) * ψ₂.ofLp (b1, y, default))) := by ring
      _ = starRingEnd ℂ (ψ₁.ofLp (b0, y, default)) * ψ₂.ofLp (b0, y, default) +
            starRingEnd ℂ (ψ₁.ofLp (b1, y, default)) * ψ₂.ofLp (b1, y, default) := by
          rw [hsq]; ring

/-- **Counterexample to the literal bounds of Lemma 8 (`lemma:oracleDependance`,
`main.tex:724, 726`)**: Deutsch's 1-query exact (`Q = 1, δ = 0`) quantum algorithm computes
`F(0) ⊕ F(1)` with probability `1` for every oracle `F : {0,1}^1 → {0,1}^1`. It depends on BOTH
oracle points (`|S| = 2 > 1 = Q^4 / (1 - 2δ)^4`) and has query magnitude `q_z^F = 1/2 < 1 =
(1 - 2δ)^4 / Q^3` at every point `z`, refuting both literal items (1) and (3). -/
theorem oracleDependance_literal_counterexample :
    ∃ (A : QuantumOracleAlg 1 1 Unit Bool Unit) (F : Oracle 1 1),
      A.queries = 1 ∧
      IsDeltaDeterministic A 0 ∧
      (¬ ∃ S : Finset (BitString 1),
        (S.card : ℝ) ≤ (A.queries : ℝ) ^ 4 / (1 - 2 * (0 : ℝ)) ^ 4 ∧
        (∀ H : Oracle 1 1, (∀ z ∈ S, H z = F z) → DeltaEquiv (A.run F ()) (A.run H ()) 0)) ∧
      (∀ z : BitString 1, A.queryMag F () z < (1 - 2 * (0 : ℝ)) ^ 4 / (A.queries : ℝ) ^ 3) := by
  let b0 : BitString 1 := 0
  let b1 : BitString 1 := fun _ ↦ true
  have hb0 : b0 0 = false := rfl
  have hb1 : b1 0 = true := rfl
  have hbit_sum (g : BitString 1 → ℝ) : ∑ x : BitString 1, g x = g b0 + g b1 := by
    have huniv : (Finset.univ : Finset (BitString 1)) = {b0, b1} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · left; funext i; fin_cases i; exact hx
      · right; funext i; fin_cases i; exact hx
    have hne : b0 ≠ b1 := fun h ↦ by
      have h0 := congrFun h 0
      simp [hb0, hb1] at h0
    rw [huniv, Finset.sum_pair hne]
  let ψ₀ : ValueState (BitString 1) (BitString 1) Unit :=
    WithLp.toLp 2 fun p ↦ if p.2.1 0 then (-1 / 2 : ℂ) else (1 / 2 : ℂ)
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, ψ₀]
      simp only [hbit_sum, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      norm_num
    nlinarith [norm_nonneg ψ₀]
  let A : QuantumOracleAlg 1 1 Unit Bool Unit :=
    { queries := 1
      initState := fun _ ↦ ψ₀
      norm_initState := fun _ ↦ hψ₀_norm
      unitary := fun _ t ↦ if t = 0 then LinearIsometry.id else deutschHadamard
      readout := fun p ↦ p.1 0 }
  have hrun_eq (H : Oracle 1 1) :
      (A.run H () (xor (H b0 0) (H b1 0))).toReal = 1 := by
    rw [A.run_apply_toReal, measureProb]
    have hfinal (x y : BitString 1) :
        (A.finalState H ()).ofLp (x, y, ()) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((if xor (y 0) (H b0 0) then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) +
              (if x 0 then (-1 : ℂ) else (1 : ℂ)) *
                (if xor (y 0) (H b1 0) then (-1 / 2 : ℂ) else (1 / 2 : ℂ))) := by
      rw [A.finalState_eq_runValue]
      have hsub (z : BitString 1) : (y - H z) 0 = xor (y 0) (H z 0) := by
        change (y + H z) 0 = xor (y 0) (H z 0)
        rfl
      have hstep : A.unitary () 1 = deutschHadamard := by simp [A]
      have hstep0 : A.unitary () 0 = LinearIsometry.id := by simp [A]
      rw [show A.queries = 1 from rfl, runValue, runValue, hstep, hstep0,
        LinearIsometry.id_apply]
      change ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((valueOracle addStep H ψ₀).ofLp (b0, y, ()) +
            (if x 0 then (-1 : ℂ) else (1 : ℂ)) *
              (valueOracle addStep H ψ₀).ofLp (b1, y, ())) = _
      simp only [valueOracle_apply, addStep_apply, ψ₀, hsub]
    have hfilt :
        (Finset.univ.filter fun p : BitString 1 × BitString 1 × Unit ↦ A.readout p =
            xor (H b0 0) (H b1 0)) =
          {((if xor (H b0 0) (H b1 0) then b1 else b0), b0, ()),
            ((if xor (H b0 0) (H b1 0) then b1 else b0), b1, ())} := by
      ext ⟨x, y, w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, A]
      constructor
      · intro hx
        have hx' : x = if xor (H b0 0) (H b1 0) then b1 else b0 := by
          funext i; fin_cases i
          cases hxr : xor (H b0 0) (H b1 0)
          · rw [hxr] at hx
            simpa only [Fin.zero_eta, Fin.isValue, Bool.false_eq_true, ↓reduceIte, hb0] using hx
          · rw [hxr] at hx
            simpa only [Fin.zero_eta, Fin.isValue, ↓reduceIte, hb1] using hx
        cases hy : y 0
        · left
          refine ⟨hx', ?_, trivial⟩
          funext i; fin_cases i; exact hy
        · right
          refine ⟨hx', ?_, trivial⟩
          funext i; fin_cases i; exact hy
      · rintro (⟨rfl, _, _⟩ | ⟨rfl, _, _⟩) <;> cases hxr : xor (H b0 0) (H b1 0) <;>
          simp [hb0, hb1]
    rw [hfilt]
    have hpne :
        ((if xor (H b0 0) (H b1 0) then b1 else b0), b0, ()) ≠
          ((if xor (H b0 0) (H b1 0) then b1 else b0), b1, ()) := by
      intro h
      have hy : b0 = b1 := congrArg (fun p ↦ p.2.1) h
      have h0 := congrFun hy 0
      simp [hb0, hb1] at h0
    rw [Finset.sum_pair hpne, hfinal, hfinal]
    have hnorm_inv : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    cases h0 : H b0 0 <;> cases h1 : H b1 0 <;>
      simp only [hb0, hb1, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, norm_mul, mul_pow, hnorm_inv] <;>
      norm_num
  have hdet : IsDeltaDeterministic A 0 := by
    rw [isDeltaDeterministic_iff]
    intro H _
    rw [isDeltaDetDist_iff]
    refine ⟨xor (H b0 0) (H b1 0), ?_⟩
    rw [hrun_eq H]
    norm_num
  let F : Oracle 1 1 := fun _ ↦ b0
  refine ⟨A, F, rfl, hdet, ?_, ?_⟩
  · rintro ⟨S, hS_card, hS_agree⟩
    have hcard_le1 : S.card ≤ 1 := by
      simpa [A] using hS_card
    have hnot_all : ∃ z₀ : BitString 1, z₀ ∉ S := by
      by_contra hall
      push Not at hall
      have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have h2 : S.card = 2 := by rw [huniv, Finset.card_univ, BitString.card]; norm_num
      omega
    obtain ⟨z₀, hz₀⟩ := hnot_all
    let H : Oracle 1 1 := Function.update F z₀ b1
    have hagree : ∀ z ∈ S, H z = F z := by
      intro z hz
      have hne : z ≠ z₀ := fun h ↦ hz₀ (h ▸ hz)
      simp [H, hne]
    have heq := hS_agree H hagree
    have hxorF : xor (F b0 0) (F b1 0) = false := by simp [F, hb0]
    have hxorH : xor (H b0 0) (H b1 0) = true := by
      have hne01 : b0 ≠ b1 := fun h ↦ by
        have h0 := congrFun h 0
        simp [hb0, hb1] at h0
      cases hz0 : z₀ 0
      · have hz : z₀ = b0 := by funext i; fin_cases i; exact hz0
        subst hz
        simp [H, F, hb0, hb1, hne01.symm]
      · have hz : z₀ = b1 := by funext i; fin_cases i; exact hz0
        subst hz
        simp [H, F, hb0, hb1, hne01]
    have huniq : xor (F b0 0) (F b1 0) = xor (H b0 0) (H b1 0) := by
      obtain ⟨y, hyF, hyH⟩ := deltaEquiv_iff.mp heq
      have hy1 := unique_of_isDeltaDetDist (by norm_num : (0 : ℝ) < 1 / 2)
        (by rw [hrun_eq F]; norm_num) hyF
      have hy2 := unique_of_isDeltaDetDist (by norm_num : (0 : ℝ) < 1 / 2)
        (by rw [hrun_eq H]; norm_num) hyH
      exact hy1.trans hy2.symm
    rw [hxorF, hxorH] at huniq
    exact Bool.false_ne_true huniq
  · intro z
    have hmag : A.queryMag F () z = 1 / 2 := by
      rw [A.queryMag_eq_sum]
      simp only [A, Finset.range_one, Finset.sum_singleton, runValue, ↓reduceIte,
        LinearIsometry.id_apply]
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, querySlice_apply, ψ₀]
      rw [hbit_sum]
      simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      norm_num
    rw [hmag]
    simp [A]
    norm_num

end OracleDependence

/-! ### Section 4.2: Classical simulation algorithms and analysis (`main.tex:760–876`) -/

section SimulationAlgorithms

variable {n m : ℕ} {In Out W : Type*} [Fintype W]

/-- The default all-ones oracle `1 : {0,1}^n → {0,1}^m` (`main.tex:154`). -/
def defaultOracle (n m : ℕ) : Oracle n m :=
  fun _ _ ↦ true

/-- Default extension `1^{(f)}` of a partial function `f` (`main.tex:154`), returning `f(x)` on
`dom f` and the all-ones bitstring outside `dom f`. -/
def extFunc (f : PartialFunc n m) : Oracle n m :=
  reprogram (defaultOracle n m) f

/-- `extFunc f` agrees with `F` at every point in `dom f` whenever `F` is consistent with `f`. -/
theorem extFunc_eq_of_mem_dom {F : Oracle n m} {f : PartialFunc n m} (hcons : Consistent F f)
    {z : BitString n} (hz : z ∈ dom f) : extFunc f z = F z := by
  obtain ⟨y, hy⟩ := mem_dom_iff_exists.mp hz
  rw [extFunc, reprogram_of_some _ hy, hcons.apply hy]

/-- Repaired heavy-query threshold `q_min = (1 - 2δ)^4 / (16 Q^3)` for `update` (`main.tex:771`,
removing the erroneous floor and incorporating the sharp factor `16` from Lemma 8). -/
noncomputable def simQueryThreshold (Q : ℕ) (δ : ℝ) : ℝ :=
  (1 - 2 * δ) ^ 4 / (16 * (Q : ℝ) ^ 3)

/-- Repaired iteration and critical-set size bound `k = ⌈16 Q^4 / (1 - 2δ)^4⌉`
(`main.tex:788, 803`). -/
noncomputable def simIterBound (Q : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (16 * (Q : ℝ) ^ 4 / (1 - 2 * δ) ^ 4)

/-- `simIterBound Q δ ≥ 1` whenever `1 ≤ Q` and `δ < 1/2`. -/
theorem simIterBound_pos {Q : ℕ} {δ : ℝ} (hQ : 1 ≤ Q) (hδ_lt : δ < 1 / 2) :
    1 ≤ simIterBound Q δ := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have h1m2d_pos : 0 < 1 - 2 * δ := by linarith
  have hpos : (0 : ℝ) < 16 * (Q : ℝ) ^ 4 / (1 - 2 * δ) ^ 4 := by positivity
  exact Nat.ceil_pos.mpr hpos

/-- Sequential classical query tree reading every point in `xs` from the oracle and recording the
answers into partial function `f`. -/
def queryListTree : List (BitString n) → PartialFunc n m →
    ClassicalQueryTree (BitString n) (BitString m) (PartialFunc n m)
  | [], f => .leaf f
  | z :: zs, f => .query z fun y ↦ queryListTree zs (updatePartial f z y)

/-- Worst-case depth of `queryListTree xs f` equals `xs.length`. -/
@[simp] theorem depth_queryListTree (xs : List (BitString n)) (f : PartialFunc n m) :
    (queryListTree xs f).depth = xs.length := by
  induction xs generalizing f with
  | nil => simp [queryListTree]
  | cons z zs ih =>
    simp only [queryListTree, ClassicalQueryTree.depth_query, ih, List.length_cons]
    have hsup : Finset.univ.sup (fun (_ : BitString m) ↦ zs.length) = zs.length := by
      refine le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) ?_
      exact Finset.le_sup (f := fun (_ : BitString m) ↦ zs.length)
        (Finset.mem_univ (0 : BitString m))
    rw [hsup]
    omega

/-- Pointwise evaluation of `queryListTree xs f` on oracle `H`. -/
theorem eval_queryListTree_apply (xs : List (BitString n)) (f : PartialFunc n m)
    (H : Oracle n m) (z : BitString n) :
    (queryListTree xs f).eval H z = if z ∈ xs then some (H z) else f z := by
  induction xs generalizing f with
  | nil => simp [queryListTree]
  | cons a as ih =>
    simp only [queryListTree, ClassicalQueryTree.eval_query, ih, List.mem_cons]
    by_cases hzas : z ∈ as
    · simp [hzas]
    · by_cases hza : z = a
      · subst hza; simp [hzas]
      · simp [hzas, hza, updatePartial_of_ne f hza]

/-- `queryListTree` preserves oracle consistency. -/
theorem consistent_eval_queryListTree (xs : List (BitString n)) {f : PartialFunc n m}
    {H : Oracle n m} (hcons : Consistent H f) :
    Consistent H ((queryListTree xs f).eval H) := by
  rw [consistent_iff]
  intro z y hzy
  rw [eval_queryListTree_apply] at hzy
  split_ifs at hzy with hz
  · exact Option.some.inj hzy
  · exact hcons.apply hzy

/-- Domain of `(queryListTree xs f).eval H` is `dom f ∪ xs.toFinset`. -/
theorem dom_eval_queryListTree (xs : List (BitString n)) (f : PartialFunc n m)
    (H : Oracle n m) :
    dom ((queryListTree xs f).eval H) = dom f ∪ xs.toFinset := by
  ext z
  simp only [mem_dom_iff, eval_queryListTree_apply, Finset.mem_union, List.mem_toFinset]
  by_cases hz : z ∈ xs <;> simp [hz]

/-- Unqueried points whose query magnitude under `extFunc f` reaches `simQueryThreshold`. -/
noncomputable def heavyNewPoints (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In)
    (f : PartialFunc n m) : Finset (BitString n) :=
  Finset.univ.filter fun z ↦
    simQueryThreshold A.queries δ ≤ A.queryMag (extFunc f) x z ∧ z ∉ dom f

/-- Cardinality of `heavyNewPoints A δ x f` is at most `simIterBound A.queries δ`. -/
theorem card_heavyNewPoints_le (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hQ : 1 ≤ A.queries) (x : In) (f : PartialFunc n m) :
    (heavyNewPoints A δ x f).card ≤ simIterBound A.queries δ := by
  have h1m2d_pos : 0 < 1 - 2 * δ := by linarith
  have hQ_pos : (0 : ℝ) < (A.queries : ℝ) := by exact_mod_cast hQ
  have hthr_pos : 0 < simQueryThreshold A.queries δ := by
    rw [simQueryThreshold]; positivity
  have hsum_ge :
      ((heavyNewPoints A δ x f).card : ℝ) * simQueryThreshold A.queries δ ≤
        ∑ z ∈ heavyNewPoints A δ x f, A.queryMag (extFunc f) x z := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz ↦ (Finset.mem_filter.mp hz).2.1
  have hsum_le : ∑ z ∈ heavyNewPoints A δ x f, A.queryMag (extFunc f) x z ≤ (A.queries : ℝ) := by
    calc
      ∑ z ∈ heavyNewPoints A δ x f, A.queryMag (extFunc f) x z
          ≤ ∑ z : BitString n, A.queryMag (extFunc f) x z :=
        Finset.sum_le_univ_sum_of_nonneg fun z ↦ A.queryMag_nonneg _ x z
      _ = (A.queries : ℝ) := A.sum_queryMag (extFunc f) x
  have hreal :
      ((heavyNewPoints A δ x f).card : ℝ) ≤ 16 * (A.queries : ℝ) ^ 4 / (1 - 2 * δ) ^ 4 := by
    have h1 : ((heavyNewPoints A δ x f).card : ℝ) ≤
        (A.queries : ℝ) / simQueryThreshold A.queries δ :=
      (le_div_iff₀ hthr_pos).mpr (hsum_ge.trans hsum_le)
    refine h1.trans_eq ?_
    rw [simQueryThreshold]
    field_simp
  exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))

/-- Repaired Algorithm `update^F(A, f)` (`alg:lazySamp1sub1`, `main.tex:769–781`). -/
noncomputable def updateTree (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In)
    (f : PartialFunc n m) : ClassicalQueryTree (BitString n) (BitString m) (PartialFunc n m) :=
  queryListTree (heavyNewPoints A δ x f).toList f

/-- Worst-case query depth of `updateTree` is at most `simIterBound A.queries δ`. -/
theorem depth_updateTree_le (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hQ : 1 ≤ A.queries) (x : In) (f : PartialFunc n m) :
    (updateTree A δ x f).depth ≤ simIterBound A.queries δ := by
  rw [updateTree, depth_queryListTree, Finset.length_toList]
  exact card_heavyNewPoints_le A hδ_lt hQ x f

/-- `updateTree` preserves oracle consistency. -/
theorem consistent_eval_updateTree (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In)
    {f : PartialFunc n m} {F : Oracle n m} (hcons : Consistent F f) :
    Consistent F ((updateTree A δ x f).eval F) :=
  consistent_eval_queryListTree _ hcons

/-- `updateTree` never shrinks the domain of `f`. -/
theorem dom_subset_eval_updateTree (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In)
    (f : PartialFunc n m) (F : Oracle n m) :
    dom f ⊆ dom ((updateTree A δ x f).eval F) := by
  rw [updateTree, dom_eval_queryListTree]
  exact Finset.subset_union_left

/-- Any point with query magnitude at least `simQueryThreshold A.queries δ` under `extFunc f`
belongs to the domain of `(updateTree A δ x f).eval F`. -/
theorem mem_dom_eval_updateTree_of_heavy (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In)
    (f : PartialFunc n m) (F : Oracle n m) {z : BitString n}
    (hheavy : simQueryThreshold A.queries δ ≤ A.queryMag (extFunc f) x z) :
    z ∈ dom ((updateTree A δ x f).eval F) := by
  rw [updateTree, dom_eval_queryListTree, Finset.mem_union]
  by_cases hdom : z ∈ dom f
  · exact Or.inl hdom
  · right
    rw [List.mem_toFinset, Finset.mem_toList]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hheavy, hdom⟩

/-- One-step progress lemma (`main.tex:848–854`): if `A^{|F⟩}(x) ≄_δ A^{|1^{(f)}⟩}(x)` and
`Consistent F f`, then running `updateTree` learns at least one new element of any critical set
`S_F` for `(A, F, x)`. -/
theorem update_learns_critical_point (A : QuantumOracleAlg n m In Out W) {δ : ℝ}
    (hδ_lt : δ < 1 / 2) (hQ : 1 ≤ A.queries)
    (hdet : IsDeltaDeterministic A δ) (F : Oracle n m) (x : In)
    {S_F : Finset (BitString n)}
    (hSF : ∀ H : Oracle n m, (∀ z ∈ S_F, H z = F z) → DeltaEquiv (A.run F x) (A.run H x) δ)
    {f : PartialFunc n m} (hcons : Consistent F f)
    (hne : ¬ DeltaEquiv (A.run F x) (A.run (extFunc f) x) δ) :
    ∃ z ∈ S_F, z ∈ dom ((updateTree A δ x f).eval F) ∧ z ∉ dom f := by
  obtain ⟨S_f, _, hSf_agree, hSf_mag⟩ :=
    exists_critical_set A hδ_lt hQ hdet (extFunc f) x
  have hex : ∃ z ∈ S_F ∩ S_f, F z ≠ extFunc f z := by
    by_contra hnone
    push Not at hnone
    let F' : Oracle n m := fun z ↦ if z ∈ S_F then F z else extFunc f z
    have h1 : DeltaEquiv (A.run F x) (A.run F' x) δ :=
      hSF F' fun z hz ↦ by simp [F', hz]
    have h2 : DeltaEquiv (A.run (extFunc f) x) (A.run F' x) δ :=
      hSf_agree F' fun z hz ↦ by
        by_cases hzF : z ∈ S_F
        · simp only [F', hzF, ↓reduceIte]
          exact hnone z (Finset.mem_inter.mpr ⟨hzF, hz⟩)
        · simp [F', hzF]
    exact hne (h1.trans hδ_lt h2.symm)
  obtain ⟨z, hz_inter, hz_neq⟩ := hex
  obtain ⟨hzF, hzf⟩ := Finset.mem_inter.mp hz_inter
  have hz_not_dom : z ∉ dom f := by
    intro hdom
    exact hz_neq (extFunc_eq_of_mem_dom hcons hdom).symm
  have hz_in_upd : z ∈ dom ((updateTree A δ x f).eval F) :=
    mem_dom_eval_updateTree_of_heavy A δ x f F (hSf_mag z hzf)
  exact ⟨z, hzF, hz_in_upd, hz_not_dom⟩

/-- `j`-fold iteration of `updateTree` evaluated on oracle `F` starting from `f₀`. -/
noncomputable def updateIter (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In)
    (F : Oracle n m) (f₀ : PartialFunc n m) : ℕ → PartialFunc n m
  | 0 => f₀
  | j + 1 => (updateTree A δ x (updateIter A δ x F f₀ j)).eval F

private theorem consistent_updateIter (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In)
    {F : Oracle n m} {f₀ : PartialFunc n m} (hcons : Consistent F f₀) (j : ℕ) :
    Consistent F (updateIter A δ x F f₀ j) := by
  induction j with
  | zero => exact hcons
  | succ j ih => exact consistent_eval_updateTree A δ x ih

private theorem dom_updateIter_mono (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In)
    (F : Oracle n m) (f₀ : PartialFunc n m) {i j : ℕ} (hij : i ≤ j) :
    dom (updateIter A δ x F f₀ i) ⊆ dom (updateIter A δ x F f₀ j) := by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (dom_subset_eval_updateTree A δ x _ F)

/-- Fuel-indexed loop for repaired `getPoint^F(A, f₀)` (`alg:lazysamp1sub2`, `main.tex:784–797`). -/
noncomputable def getPointAux [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In) (y_old : Out) :
    ℕ → ℕ → PartialFunc n m →
      ClassicalQueryTree (BitString n) (BitString m) (PartialFunc n m × ℕ)
  | 0, c, f => .leaf (f, c)
  | rem + 1, c, f =>
    if majorityValue (A.run (extFunc f) x) = y_old then
      (updateTree A δ x f).bind fun f' ↦ getPointAux A δ x y_old rem (c + 1) f'
    else
      .leaf (f, c)

/-- Repaired Algorithm `getPoint^F(A, f₀)` (`alg:lazysamp1sub2`, `main.tex:784–797`), executing
at most `k = ⌈16 Q^4 / (1 - 2δ)^4⌉` updates while `majorityValue` stays equal to the initial
majority output `y_old`. -/
noncomputable def getPointTree [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In) (f₀ : PartialFunc n m) :
    ClassicalQueryTree (BitString n) (BitString m) (PartialFunc n m × ℕ) :=
  getPointAux A δ x (majorityValue (A.run (extFunc f₀) x)) (simIterBound A.queries δ) 0 f₀

/-- Worst-case depth of `getPointAux` is at most `rem * simIterBound A.queries δ`. -/
private theorem depth_getPointAux_le [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2) (hQ : 1 ≤ A.queries)
    (x : In) (y_old : Out) (rem c : ℕ) (f : PartialFunc n m) :
    (getPointAux A δ x y_old rem c f).depth ≤ rem * simIterBound A.queries δ := by
  induction rem generalizing c f with
  | zero => simp [getPointAux]
  | succ rem ih =>
    simp only [getPointAux]
    split_ifs
    · have h1 := ClassicalQueryTree.depth_bind_le (updateTree A δ x f)
        (fun f' ↦ getPointAux A δ x y_old rem (c + 1) f') (fun f' ↦ ih (c + 1) f')
      have h2 := depth_updateTree_le A hδ_lt hQ x f
      have h3 : (rem + 1) * simIterBound A.queries δ =
          simIterBound A.queries δ + rem * simIterBound A.queries δ := by ring
      omega
    · simp

/-- Worst-case depth of `getPointTree` is at most `(simIterBound A.queries δ) ^ 2`. -/
theorem depth_getPointTree_le [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2) (hQ : 1 ≤ A.queries)
    (x : In) (f₀ : PartialFunc n m) :
    (getPointTree A δ x f₀).depth ≤ (simIterBound A.queries δ) ^ 2 := by
  rw [getPointTree, sq]
  exact depth_getPointAux_le A hδ_lt hQ x _ _ 0 f₀

/-- Structural characterization of `getPointAux` execution on oracle `F`. -/
private theorem eval_getPointAux_spec [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In) (y_old : Out)
    (F : Oracle n m) (f₀ : PartialFunc n m) (rem c : ℕ) :
    let res := (getPointAux A δ x y_old rem c (updateIter A δ x F f₀ c)).eval F
    c ≤ res.2 ∧ res.2 ≤ c + rem ∧
      res.1 = updateIter A δ x F f₀ res.2 ∧
      (∀ j, c ≤ j → j < res.2 → majorityValue (A.run (extFunc (updateIter A δ x F f₀ j)) x) =
        y_old) ∧
      (res.2 < c + rem → majorityValue (A.run (extFunc res.1) x) ≠ y_old) := by
  induction rem generalizing c with
  | zero =>
    dsimp only [getPointAux]
    rw [ClassicalQueryTree.eval_leaf]
    exact ⟨le_rfl, by omega, rfl, fun j h1 h2 ↦ by omega, fun h ↦ by omega⟩
  | succ rem ih =>
    dsimp only [getPointAux]
    split_ifs with hmode
    · rw [ClassicalQueryTree.eval_bind]
      have hstep : (updateTree A δ x (updateIter A δ x F f₀ c)).eval F =
          updateIter A δ x F f₀ (c + 1) := rfl
      rw [hstep]
      obtain ⟨hge, hle, hfst, hprev, hstop⟩ := ih (c + 1)
      refine ⟨by omega, by omega, hfst, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjc : j = c
        · subst hjc; exact hmode
        · exact hprev j (by omega) hj2
      · intro hlt
        exact hstop (by omega)
    · rw [ClassicalQueryTree.eval_leaf]
      exact ⟨le_rfl, by omega, rfl, fun j h1 h2 ↦ by omega, fun _ ↦ hmode⟩

/-- Structural characterization of `getPointTree` execution on oracle `F`. -/
theorem eval_getPointTree_spec [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In)
    (F : Oracle n m) (f₀ : PartialFunc n m) :
    let res := (getPointTree A δ x f₀).eval F
    res.2 ≤ simIterBound A.queries δ ∧
      res.1 = updateIter A δ x F f₀ res.2 ∧
      (∀ j < res.2, majorityValue (A.run (extFunc (updateIter A δ x F f₀ j)) x) =
        majorityValue (A.run (extFunc f₀) x)) ∧
      (res.2 < simIterBound A.queries δ →
        majorityValue (A.run (extFunc res.1) x) ≠ majorityValue (A.run (extFunc f₀) x)) := by
  obtain ⟨_, hle, hfst, hprev, hstop⟩ :=
    eval_getPointAux_spec A δ x (majorityValue (A.run (extFunc f₀) x)) F f₀
      (simIterBound A.queries δ) 0
  simp only [zero_add, Nat.zero_le, forall_const] at hle hfst hprev hstop
  exact ⟨hle, hfst, hprev, hstop⟩

/-- **Lemma 9 (`lemma:addingPoints1`, repaired)** (`main.tex:834–857`):
For a `δ`-deterministic `Q`-query quantum algorithm `A` (`0 ≤ δ < 1/2`, `Q ≥ 1`), critical set
`S_F`, and partial function `f₀` consistent with `F`, letting `(f_c, c) := (getPointTree A δ x
f₀).eval F` and `k := ⌈16 Q^4 / (1 - 2δ)^4⌉`:
1. If `A^{|F⟩}(x) ≄_δ A^{|1^{(f₀)}⟩}(x)`, then `∃ z ∈ S_F, z ∈ dom f_c ∧ z ∉ dom f₀`.
2. If `A^{|F⟩}(x) ≄_δ A^{|1^{(f₀)}⟩}(x)`, then `∃ j ≤ k, A^{|1^{(f_j)}⟩}(x) ≄_δ A^{|1^{(f₀)}⟩}(x)`.
3. If `majorityValue (A^{|1^{(f_c)}⟩}(x)) = majorityValue (A^{|1^{(f₀)}⟩}(x))` (equivalently
   `c = k` and the `k`-th iterate retains the initial majority value), then
   `A^{|1^{(f₀)}⟩}(x) ≃_δ A^{|F⟩}(x)` and `A^{|1^{(f_c)}⟩}(x) ≃_δ A^{|F⟩}(x)`. -/
theorem addingPoints_spec [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hQ : 1 ≤ A.queries) (hdet : IsDeltaDeterministic A δ) (F : Oracle n m) (x : In)
    {S_F : Finset (BitString n)}
    (hSF : ∀ H : Oracle n m, (∀ z ∈ S_F, H z = F z) → DeltaEquiv (A.run F x) (A.run H x) δ)
    {f₀ : PartialFunc n m} (hcons : Consistent F f₀) :
    let res := (getPointTree A δ x f₀).eval F
    (¬ DeltaEquiv (A.run F x) (A.run (extFunc f₀) x) δ →
      ∃ z ∈ S_F, z ∈ dom res.1 ∧ z ∉ dom f₀) ∧
    (¬ DeltaEquiv (A.run F x) (A.run (extFunc f₀) x) δ →
      ∃ j ≤ simIterBound A.queries δ,
        ¬ DeltaEquiv (A.run (extFunc (updateIter A δ x F f₀ j)) x)
          (A.run (extFunc f₀) x) δ) ∧
    (majorityValue (A.run (extFunc res.1) x) = majorityValue (A.run (extFunc f₀) x) →
      res.2 = simIterBound A.queries δ ∧
      DeltaEquiv (A.run (extFunc f₀) x) (A.run F x) δ ∧
      DeltaEquiv (A.run (extFunc res.1) x) (A.run F x) δ) := by
  dsimp only
  set res := (getPointTree A δ x f₀).eval F
  obtain ⟨hc_le, hfst, hprev, hstop⟩ := eval_getPointTree_spec A δ x F f₀
  change res.2 ≤ simIterBound A.queries δ at hc_le
  change res.1 = updateIter A δ x F f₀ res.2 at hfst
  change ∀ j < res.2, majorityValue (A.run (extFunc (updateIter A δ x F f₀ j)) x) =
    majorityValue (A.run (extFunc f₀) x) at hprev
  change res.2 < simIterBound A.queries δ →
    majorityValue (A.run (extFunc res.1) x) ≠ majorityValue (A.run (extFunc f₀) x) at hstop
  have hitem1 :
      ¬ DeltaEquiv (A.run F x) (A.run (extFunc f₀) x) δ →
        ∃ z ∈ S_F, z ∈ dom res.1 ∧ z ∉ dom f₀ := by
    intro hne
    have hk_pos : 1 ≤ simIterBound A.queries δ := simIterBound_pos hQ hδ_lt
    have hc_ge1 : 1 ≤ res.2 := by
      by_contra hc0
      have h0 : res.2 = 0 := by omega
      have hlt : res.2 < simIterBound A.queries δ := by omega
      have hne_mode := hstop hlt
      rw [hfst, h0] at hne_mode
      exact hne_mode rfl
    obtain ⟨z, hzF, hz_in1, hz_not0⟩ :=
      update_learns_critical_point A hδ_lt hQ hdet F x hSF hcons hne
    have hsub : dom (updateIter A δ x F f₀ 1) ⊆ dom res.1 := by
      rw [hfst]
      exact dom_updateIter_mono A δ x F f₀ hc_ge1
    exact ⟨z, hzF, hsub hz_in1, hz_not0⟩
  have hitem2 :
      ¬ DeltaEquiv (A.run F x) (A.run (extFunc f₀) x) δ →
        ∃ j ≤ simIterBound A.queries δ,
          ¬ DeltaEquiv (A.run (extFunc (updateIter A δ x F f₀ j)) x)
            (A.run (extFunc f₀) x) δ := by
    intro hne
    by_contra hall
    push Not at hall
    obtain ⟨S₀, hS₀_card_r, hS₀_agree, _⟩ :=
      exists_critical_set A hδ_lt hQ hdet F x
    have hS₀_card : S₀.card ≤ simIterBound A.queries δ :=
      Nat.cast_le.mp (hS₀_card_r.trans (Nat.le_ceil _))
    have hgrow : ∀ j ≤ simIterBound A.queries δ,
        j ≤ (dom (updateIter A δ x F f₀ j) ∩ S₀).card := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have hj_lt : j < simIterBound A.queries δ := by omega
        have hih := ih (by omega)
        have hcons_j : Consistent F (updateIter A δ x F f₀ j) :=
          consistent_updateIter A δ x hcons j
        have hne_j : ¬ DeltaEquiv (A.run F x) (A.run (extFunc (updateIter A δ x F f₀ j)) x) δ := by
          intro heq
          exact hne (heq.trans hδ_lt (hall j (by omega)))
        obtain ⟨z, hzS₀, hz_in, hz_not⟩ :=
          update_learns_critical_point A hδ_lt hQ hdet F x hS₀_agree hcons_j hne_j
        have hsub :
            insert z (dom (updateIter A δ x F f₀ j) ∩ S₀) ⊆
              dom (updateIter A δ x F f₀ (j + 1)) ∩ S₀ := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_inter.mpr ⟨hz_in, hzS₀⟩
          · obtain ⟨hw_dom, hw_S⟩ := Finset.mem_inter.mp hw'
            exact Finset.mem_inter.mpr
              ⟨dom_subset_eval_updateTree A δ x _ F hw_dom, hw_S⟩
        have hz_not_inter : z ∉ dom (updateIter A δ x F f₀ j) ∩ S₀ := fun h ↦
          hz_not (Finset.mem_inter.mp h).1
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hz_not_inter] at hcard
        omega
    have hk_le := hgrow (simIterBound A.queries δ) le_rfl
    have hsub_S₀ : dom (updateIter A δ x F f₀ (simIterBound A.queries δ)) ∩ S₀ ⊆ S₀ :=
      Finset.inter_subset_right
    have heq_inter : dom (updateIter A δ x F f₀ (simIterBound A.queries δ)) ∩ S₀ = S₀ :=
      Finset.eq_of_subset_of_card_le hsub_S₀ (hS₀_card.trans hk_le)
    have hS₀_in : S₀ ⊆ dom (updateIter A δ x F f₀ (simIterBound A.queries δ)) := by
      rw [← heq_inter]
      exact Finset.inter_subset_left
    have hcons_k := consistent_updateIter A δ x hcons (simIterBound A.queries δ)
    have heq_k :
        DeltaEquiv (A.run F x)
          (A.run (extFunc (updateIter A δ x F f₀ (simIterBound A.queries δ))) x) δ :=
      hS₀_agree _ fun z hz ↦ extFunc_eq_of_mem_dom hcons_k (hS₀_in hz)
    exact hne (heq_k.trans hδ_lt (hall (simIterBound A.queries δ) le_rfl))
  have hitem3 :
      majorityValue (A.run (extFunc res.1) x) = majorityValue (A.run (extFunc f₀) x) →
        res.2 = simIterBound A.queries δ ∧
        DeltaEquiv (A.run (extFunc f₀) x) (A.run F x) δ ∧
        DeltaEquiv (A.run (extFunc res.1) x) (A.run F x) δ := by
    intro hmode
    have hc_eq : res.2 = simIterBound A.queries δ := by
      by_contra hne_c
      exact hstop (by omega) hmode
    have hall : ∀ j ≤ simIterBound A.queries δ,
        DeltaEquiv (A.run (extFunc (updateIter A δ x F f₀ j)) x) (A.run (extFunc f₀) x) δ := by
      intro j hj
      rw [deltaEquiv_iff_majorityValue_eq hδ_lt (hdet.apply _ x) (hdet.apply _ x)]
      by_cases hjk : j = simIterBound A.queries δ
      · subst hjk
        rw [← hc_eq, ← hfst]
        exact hmode
      · exact hprev j (by omega)
    have hF0 : DeltaEquiv (A.run F x) (A.run (extFunc f₀) x) δ := by
      by_contra hnot
      obtain ⟨j, hj, hnej⟩ := hitem2 hnot
      exact hnej (hall j hj)
    have h0c : DeltaEquiv (A.run (extFunc res.1) x) (A.run (extFunc f₀) x) δ :=
      (deltaEquiv_iff_majorityValue_eq hδ_lt (hdet.apply _ x) (hdet.apply _ x)).mpr hmode
    exact ⟨hc_eq, hF0.symm, h0c.trans hδ_lt hF0.symm⟩
  exact ⟨hitem1, hitem2, hitem3⟩

/-- **Counterexample to the literal floor threshold in `alg:lazySamp1sub1` (`main.tex:771`)**:
For every `Q ≥ 2` and `δ ∈ [0, 1/2]`, `⌊(1 - 2δ)^4 / Q^3⌋ = 0`, so the literal threshold
`q_z ≥ ⌊(1 - 2δ)^4 / Q^3⌋` holds vacuously for all `2^n` points of `{0,1}^n`. In particular,
at `Q = 2, δ = 0, n = 14`, literal `update` queries `2^14 = 16384 > 2 * 2^12 / (1 - 2*0)^12`
points in a single call. -/
theorem update_floor_counterexample :
    (∀ Q : ℕ, 2 ≤ Q → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 →
      Nat.floor ((1 - 2 * δ) ^ 4 / (Q : ℝ) ^ 3) = 0) ∧
    (∃ (A : QuantumOracleAlg 14 1 Unit Unit Unit),
      A.queries = 2 ∧
      (Finset.univ.filter fun z : BitString 14 ↦
        (Nat.floor ((1 - 2 * (0 : ℝ)) ^ 4 / (A.queries : ℝ) ^ 3) : ℝ) ≤
          A.queryMag (extFunc emptyPartial) () z).card = 2 ^ 14 ∧
      2 * (A.queries : ℝ) ^ 12 / (1 - 2 * (0 : ℝ)) ^ 12 < (2 ^ 14 : ℝ)) := by
  constructor
  · intro Q hQ δ hδ0 hδ1
    apply Nat.floor_eq_zero.mpr
    have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hnum_le : (1 - 2 * δ) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hden_ge : (8 : ℝ) ≤ (Q : ℝ) ^ 3 := by
      have hpow : (2 : ℝ) ^ 3 ≤ (Q : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hQ2 3
      linarith
    rw [div_lt_one (by positivity)]
    linarith
  · let A : QuantumOracleAlg 14 1 Unit Unit Unit :=
      { queries := 2
        initState := fun _ ↦ ket (0, 0, ())
        norm_initState := fun _ ↦ norm_ket _
        unitary := fun _ _ ↦ LinearIsometry.id
        readout := fun _ ↦ () }
    refine ⟨A, rfl, ?_, ?_⟩
    · have hfl : Nat.floor ((1 - 2 * (0 : ℝ)) ^ 4 / (A.queries : ℝ) ^ 3) = 0 := by
        apply Nat.floor_eq_zero.mpr
        simp [A]
        norm_num
      have hfilt : (Finset.univ.filter fun z : BitString 14 ↦
          (Nat.floor ((1 - 2 * (0 : ℝ)) ^ 4 / (A.queries : ℝ) ^ 3) : ℝ) ≤
            A.queryMag (extFunc emptyPartial) () z) = Finset.univ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hfl, Nat.cast_zero]
        exact A.queryMag_nonneg _ _ _
      rw [hfilt, Finset.card_univ, BitString.card]
    · simp [A]
      norm_num

/-- **Counterexample to the literal `j < ⌈Q^4 / (1 - 2δ)^4⌉` bound in `lemma:addingPoints1`
item (2) (`main.tex:843`)**: for the 1-query `0`-deterministic algorithm `A^H() = H(0)`,
oracle `F(0) = 0`, and empty partial function `f₀ = ∅`, we have `A^{|F⟩} ≄_0 A^{|1^{(f₀)}⟩}`,
yet `⌈1^4 / (1 - 0)^4⌉ = 1` leaves only `j = 0`, where `A^{|1^{(f₀)}⟩} ≃_0 A^{|1^{(f₀)}⟩}` holds
reflexively. -/
theorem addingPoints_literal_off_by_one_counterexample :
    ∃ (A : QuantumOracleAlg 1 1 Unit (BitString 1) Unit) (F : Oracle 1 1),
      A.queries = 1 ∧
      IsDeltaDeterministic A 0 ∧
      ¬ DeltaEquiv (A.run F ()) (A.run (extFunc emptyPartial) ()) 0 ∧
      ∀ j < Nat.ceil ((A.queries : ℝ) ^ 4 / (1 - 2 * (0 : ℝ)) ^ 4),
        DeltaEquiv (A.run (extFunc (updateIter A 0 () F emptyPartial j)) ())
          (A.run (extFunc emptyPartial) ()) 0 := by
  let A : QuantumOracleAlg 1 1 Unit (BitString 1) Unit :=
    { queries := 1
      initState := fun _ ↦ ket ((0 : BitString 1), (0 : BitString 1), ())
      norm_initState := fun _ ↦ norm_ket _
      unitary := fun _ _ ↦ LinearIsometry.id
      readout := fun p ↦ p.2.1 }
  have hrun (H : Oracle 1 1) : A.run H () = PMF.pure (H 0) := by
    rw [A.run_eq]
    have hfinal : A.finalState H () = ket ((0 : BitString 1), H 0, ()) := by
      ext ⟨a, b, w⟩
      rw [A.finalState_eq_runValue]
      simp only [A, runValue, LinearIsometry.id_apply, valueOracle_apply, addStep_apply, ket_apply]
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = H 0
        · subst hb; simp
        · have hsub : b - H 0 ≠ 0 := sub_ne_zero.mpr hb
          simp [hb, hsub]
      · simp [ha]
    simpa only [hfinal] using measureOut_ket ((0 : BitString 1), H 0, ()) (fun p ↦ p.2.1)
  have hdet : IsDeltaDeterministic A 0 := by
    rw [isDeltaDeterministic_iff]
    intro H _
    rw [isDeltaDetDist_iff]
    refine ⟨H 0, ?_⟩
    rw [hrun H]
    simp
  let F : Oracle 1 1 := fun _ ↦ 0
  refine ⟨A, F, rfl, hdet, ?_, ?_⟩
  · intro heq
    obtain ⟨y, hF, hE⟩ := deltaEquiv_iff.mp heq
    rw [hrun F] at hF
    rw [hrun (extFunc emptyPartial)] at hE
    have h1 : y = F 0 := by
      by_contra hne
      simp [PMF.pure_apply, hne] at hF
      linarith
    have h2 : y = extFunc (emptyPartial : PartialFunc 1 1) (0 : BitString 1) := by
      by_contra hne
      simp [PMF.pure_apply, hne] at hE
      linarith
    have heq' : F 0 = extFunc (emptyPartial : PartialFunc 1 1) (0 : BitString 1) := h1.symm.trans h2
    have h0 := congrFun heq' 0
    simp [F, extFunc, defaultOracle] at h0
  · intro j hj
    have hceil : Nat.ceil ((A.queries : ℝ) ^ 4 / (1 - 2 * (0 : ℝ)) ^ 4) = 1 := by
      simp [A]
    rw [hceil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact DeltaEquiv.refl_of_isDeltaDetDist (hdet.apply (extFunc emptyPartial) ())

/-- Outer loop of repaired `simOracle^F(A)` (`alg:lazySamp1`, `main.tex:800–814`), performing at
most `rem` iterations of two `getPoint` invocations and returning early whenever `getPoint`
preserves the initial majority output. -/
noncomputable def simOracleAux [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In) :
    ℕ → PartialFunc n m → ClassicalQueryTree (BitString n) (BitString m) (Oracle n m)
  | 0, f => .leaf (extFunc f)
  | rem + 1, f =>
    (getPointTree A δ x f).bind fun p₁ ↦
      if majorityValue (A.run (extFunc p₁.1) x) = majorityValue (A.run (extFunc f) x) then
        .leaf (extFunc p₁.1)
      else
        (getPointTree A δ x p₁.1).bind fun p₂ ↦
          if majorityValue (A.run (extFunc p₂.1) x) = majorityValue (A.run (extFunc p₁.1) x) then
            .leaf (extFunc p₂.1)
          else
            simOracleAux A δ x rem p₂.1

/-- Repaired Algorithm `simOracle^F(A)` (`alg:lazySamp1`, `main.tex:800–814`). -/
noncomputable def simOracleTree [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) (δ : ℝ) (x : In) :
    ClassicalQueryTree (BitString n) (BitString m) (Oracle n m) :=
  if A.queries = 0 then .leaf (defaultOracle n m)
  else simOracleAux A δ x (simIterBound A.queries δ) emptyPartial

/-- Worst-case depth of `simOracleAux` is at most `2 * rem * (simIterBound A.queries δ) ^ 2`. -/
private theorem depth_simOracleAux_le [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2) (hQ : 1 ≤ A.queries)
    (x : In) (rem : ℕ) (f : PartialFunc n m) :
    (simOracleAux A δ x rem f).depth ≤ 2 * rem * (simIterBound A.queries δ) ^ 2 := by
  induction rem generalizing f with
  | zero => simp [simOracleAux]
  | succ rem ih =>
    simp only [simOracleAux]
    set k := simIterBound A.queries δ
    have hinner : ∀ p₁ : PartialFunc n m × ℕ,
        (if majorityValue (A.run (extFunc p₁.1) x) = majorityValue (A.run (extFunc f) x) then
          ClassicalQueryTree.leaf (extFunc p₁.1)
        else
          (getPointTree A δ x p₁.1).bind fun p₂ ↦
            if majorityValue (A.run (extFunc p₂.1) x) =
                majorityValue (A.run (extFunc p₁.1) x) then
              .leaf (extFunc p₂.1)
            else
              simOracleAux A δ x rem p₂.1).depth ≤
          k ^ 2 + 2 * rem * k ^ 2 := by
      intro p₁
      split_ifs
      · simp
      · have h2 : ∀ p₂ : PartialFunc n m × ℕ,
            (if majorityValue (A.run (extFunc p₂.1) x) =
                majorityValue (A.run (extFunc p₁.1) x) then
              ClassicalQueryTree.leaf (extFunc p₂.1)
            else
              simOracleAux A δ x rem p₂.1).depth ≤ 2 * rem * k ^ 2 := by
          intro p₂
          split_ifs
          · simp
          · exact ih p₂.1
        have hbind := ClassicalQueryTree.depth_bind_le (getPointTree A δ x p₁.1) _ h2
        have hgp : (getPointTree A δ x p₁.1).depth ≤ k ^ 2 :=
          depth_getPointTree_le A hδ_lt hQ x p₁.1
        exact hbind.trans (Nat.add_le_add_right hgp _)
    have hbind1 := ClassicalQueryTree.depth_bind_le (getPointTree A δ x f) _ hinner
    have hgp1 : (getPointTree A δ x f).depth ≤ k ^ 2 :=
      depth_getPointTree_le A hδ_lt hQ x f
    have halg : k ^ 2 + (k ^ 2 + 2 * rem * k ^ 2) = 2 * (rem + 1) * k ^ 2 := by ring
    exact hbind1.trans ((Nat.add_le_add_right hgp1 _).trans_eq halg)

/-- Worst-case depth of `simOracleTree` is `0` when `Q = 0` and at most
`2 * ⌈16 Q^4 / (1 - 2δ)^4⌉^3` when `Q ≥ 1`. -/
theorem depth_simOracleTree_le [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2) (x : In) :
    (simOracleTree A δ x).depth ≤
      (if A.queries = 0 then 0 else 2 * (simIterBound A.queries δ) ^ 3) := by
  by_cases hQ0 : A.queries = 0
  · simp [simOracleTree, hQ0]
  · have hQ1 : 1 ≤ A.queries := Nat.one_le_iff_ne_zero.mpr hQ0
    simp only [simOracleTree, hQ0, ↓reduceIte]
    have h := depth_simOracleAux_le A hδ_lt hQ1 x (simIterBound A.queries δ) emptyPartial
    refine h.trans_eq ?_
    ring

/-- Correctness invariant for `simOracleAux`: whenever `rem` suffices to cover the remaining
unlearned points of a critical set `S_F`, `simOracleAux` returns an oracle `H` satisfying
`A^{|F⟩}(x) ≃_δ A^{|H⟩}(x)`. -/
private theorem simOracleAux_correct [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hQ : 1 ≤ A.queries) (hdet : IsDeltaDeterministic A δ) (F : Oracle n m) (x : In)
    {S_F : Finset (BitString n)}
    (hSF : ∀ H : Oracle n m, (∀ z ∈ S_F, H z = F z) → DeltaEquiv (A.run F x) (A.run H x) δ)
    (rem : ℕ) (f : PartialFunc n m) (hcons : Consistent F f)
    (hrem : S_F.card ≤ (dom f ∩ S_F).card + rem) :
    DeltaEquiv (A.run F x) (A.run ((simOracleAux A δ x rem f).eval F) x) δ := by
  induction rem generalizing f with
  | zero =>
    simp only [simOracleAux, ClassicalQueryTree.eval_leaf]
    have heq : dom f ∩ S_F = S_F :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hsub : S_F ⊆ dom f := by
      rw [← heq]
      exact Finset.inter_subset_left
    exact hSF (extFunc f) fun z hz ↦ extFunc_eq_of_mem_dom hcons (hsub hz)
  | succ rem ih =>
    simp only [simOracleAux, ClassicalQueryTree.eval_bind]
    set p₁ := (getPointTree A δ x f).eval F
    obtain ⟨_, hfst₁, _, _⟩ := eval_getPointTree_spec A δ x F f
    obtain ⟨h1_1, _, h1_3⟩ := addingPoints_spec A hδ_lt hQ hdet F x hSF hcons
    have hcons₁ : Consistent F p₁.1 := by
      rw [hfst₁]
      exact consistent_updateIter A δ x hcons p₁.2
    have hdom_f_p₁ : dom f ⊆ dom p₁.1 := by
      rw [hfst₁]
      exact dom_updateIter_mono A δ x F f (Nat.zero_le p₁.2)
    split_ifs with hmode₁
    · simp only [ClassicalQueryTree.eval_leaf]
      exact (h1_3 hmode₁).2.2.symm
    · simp only [ClassicalQueryTree.eval_bind]
      set p₂ := (getPointTree A δ x p₁.1).eval F
      obtain ⟨_, hfst₂, _, _⟩ := eval_getPointTree_spec A δ x F p₁.1
      obtain ⟨h2_1, _, h2_3⟩ := addingPoints_spec A hδ_lt hQ hdet F x hSF hcons₁
      have hcons₂ : Consistent F p₂.1 := by
        rw [hfst₂]
        exact consistent_updateIter A δ x hcons₁ p₂.2
      have hdom_p₁_p₂ : dom p₁.1 ⊆ dom p₂.1 := by
        rw [hfst₂]
        exact dom_updateIter_mono A δ x F p₁.1 (Nat.zero_le p₂.2)
      split_ifs with hmode₂
      · simp only [ClassicalQueryTree.eval_leaf]
        exact (h2_3 hmode₂).2.2.symm
      · have hnew : ∃ z ∈ S_F, z ∈ dom p₂.1 ∧ z ∉ dom f := by
          by_cases hF_f : DeltaEquiv (A.run F x) (A.run (extFunc f) x) δ
          · have hnot_p₁ : ¬ DeltaEquiv (A.run F x) (A.run (extFunc p₁.1) x) δ := by
              intro hF_p₁
              have hfp₁ : DeltaEquiv (A.run (extFunc p₁.1) x) (A.run (extFunc f) x) δ :=
                hF_p₁.symm.trans hδ_lt hF_f
              exact hmode₁
                ((deltaEquiv_iff_majorityValue_eq hδ_lt (hdet.apply _ x)
                  (hdet.apply _ x)).mp hfp₁)
            obtain ⟨z, hzF, hz_in2, hz_not1⟩ := h2_1 hnot_p₁
            exact ⟨z, hzF, hz_in2, fun h ↦ hz_not1 (hdom_f_p₁ h)⟩
          · obtain ⟨z, hzF, hz_in1, hz_not0⟩ := h1_1 hF_f
            exact ⟨z, hzF, hdom_p₁_p₂ hz_in1, hz_not0⟩
        obtain ⟨z, hzF, hz_in2, hz_not0⟩ := hnew
        have hsub : insert z (dom f ∩ S_F) ⊆ dom p₂.1 ∩ S_F := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_inter.mpr ⟨hz_in2, hzF⟩
          · obtain ⟨hw_dom, hw_S⟩ := Finset.mem_inter.mp hw'
            exact Finset.mem_inter.mpr ⟨hdom_p₁_p₂ (hdom_f_p₁ hw_dom), hw_S⟩
        have hz_not_inter : z ∉ dom f ∩ S_F := fun h ↦ hz_not0 (Finset.mem_inter.mp h).1
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hz_not_inter] at hcard
        exact ih p₂.1 hcons₂ (by omega)

/-- Correctness of `simOracleTree` for every oracle `F` and input `x`. -/
theorem eval_simOracleTree_correct [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hdet : IsDeltaDeterministic A δ) (F : Oracle n m) (x : In) :
    DeltaEquiv (A.run F x) (A.run ((simOracleTree A δ x).eval F) x) δ := by
  by_cases hQ0 : A.queries = 0
  · simp only [simOracleTree, hQ0, ↓reduceIte, ClassicalQueryTree.eval_leaf]
    have hrun : A.run (defaultOracle n m) x = A.run F x := by
      rw [A.run_eq, A.run_eq]
      have hst := A.finalState_eq_of_queries_zero hQ0 (defaultOracle n m) F x
      congr 1
    rw [hrun]
    exact DeltaEquiv.refl_of_isDeltaDetDist (hdet.apply F x)
  · have hQ1 : 1 ≤ A.queries := Nat.one_le_iff_ne_zero.mpr hQ0
    simp only [simOracleTree, hQ0, ↓reduceIte]
    obtain ⟨S_F, hSF_card_r, hSF_agree, _⟩ :=
      exists_critical_set A hδ_lt hQ1 hdet F x
    have hSF_card : S_F.card ≤ simIterBound A.queries δ :=
      Nat.cast_le.mp (hSF_card_r.trans (Nat.le_ceil _))
    exact simOracleAux_correct A hδ_lt hQ1 hdet F x hSF_agree
      (simIterBound A.queries δ) emptyPartial (consistent_emptyPartial F) (by omega)

/-- **Lemma 10 (Oracle simulation, repaired)** (`lemma:OracleSimulation`, `main.tex:861–876`):
For any `δ`-deterministic `Q`-query quantum algorithm `A` (`δ < 1/2`), there exists a
deterministic classical query algorithm `B` making at most `2 * ⌈16 Q^4 / (1 - 2δ)^4⌉^3` classical
queries to `F` (and `0` queries when `Q = 0`) and returning an oracle `H` such that
`A^{|F⟩}(x) ≃_δ A^{|H⟩}(x)` for every `F` and `x`. -/
theorem oracle_simulation [Finite Out] [Nonempty Out]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hdet : IsDeltaDeterministic A δ) :
    ∃ B : ClassicalDetAlg n m In (Oracle n m),
      B.queries ≤ (if A.queries = 0 then 0 else 2 * (simIterBound A.queries δ) ^ 3) ∧
      ∀ (F : Oracle n m) (x : In), DeltaEquiv (A.run F x) (A.run (B.eval F x) x) δ := by
  classical
  have : Fintype Out := Fintype.ofFinite Out
  let B : ClassicalDetAlg n m In (Oracle n m) :=
    { queries := if A.queries = 0 then 0 else 2 * (simIterBound A.queries δ) ^ 3
      tree := fun x ↦ simOracleTree A δ x
      depth_le := fun x ↦ depth_simOracleTree_le A hδ_lt x }
  refine ⟨B, le_rfl, fun F x ↦ ?_⟩
  rw [B.eval_eq]
  exact eval_simOracleTree_correct A hδ_lt hdet F x

/-- **Classical simulation of pseudo-deterministic quantum algorithms (`main.tex:880, 912`)**:
Corollary of Lemma 10 producing a deterministic classical algorithm `G₂` making at most
`2 * ⌈16 Q^4 / (1 - 2δ)^4⌉^3` classical queries (and `0` when `Q = 0`) whose output equals the
unique majority value `arg max_y Pr[y ← A^{|F⟩}(x)]`, hence satisfying `A^{|F⟩}(x) ≃_δ G₂^F(x)`
for every oracle `F` and input `x`. -/
theorem simulate_pseudo_deterministic [Fintype Out] [Nonempty Out]
    (A : QuantumOracleAlg n m In Out W) {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_lt : δ < 1 / 2)
    (hdet : IsDeltaDeterministic A δ) :
    ∃ G₂ : ClassicalDetAlg n m In Out,
      G₂.queries ≤ (if A.queries = 0 then 0 else 2 * (simIterBound A.queries δ) ^ 3) ∧
      ∀ (F : Oracle n m) (x : In),
        DeltaEquiv (A.run F x) (G₂.run F x) δ ∧
        G₂.eval F x = majorityValue (A.run F x) := by
  obtain ⟨B, hBq, hB_corr⟩ := oracle_simulation A hδ_lt hdet
  let G₂ : ClassicalDetAlg n m In Out :=
    { queries := B.queries
      tree := fun x ↦ (B.tree x).map fun H ↦ majorityValue (A.run H x)
      depth_le := fun x ↦ by
        rw [ClassicalQueryTree.depth_map]
        exact B.depth_le x }
  refine ⟨G₂, hBq, fun F x ↦ ?_⟩
  have heval : G₂.eval F x = majorityValue (A.run F x) := by
    rw [G₂.eval_eq]
    simp only [G₂, ClassicalQueryTree.eval_map]
    rw [← B.eval_eq]
    exact ((deltaEquiv_iff_majorityValue_eq hδ_lt (hdet.apply F x)
      (hdet.apply (B.eval F x) x)).mp (hB_corr F x)).symm
  refine ⟨?_, heval⟩
  rw [G₂.run_eq, heval, deltaEquiv_pure_iff hδ_nonneg]
  exact one_sub_le_majorityValue (hdet.apply F x)

end SimulationAlgorithms

end Papers.arxiv_2401_14319
