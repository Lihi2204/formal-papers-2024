/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Fabio Pasqualetti, Danielle S.
   Bassett, Marcel van Gerven, "Vibrational Control of Complex Networks", arXiv:2408.08263v2,
   https://arxiv.org/abs/2408.08263v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08263.IndividualEdges

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Simultaneous Modification of Multiple Edges (Section V)

Formalization of Section V and Appendix B–C of *Vibrational Control of Complex Networks*
(`arXiv:2408.08263v2`):

1. **Corollary 3 (`corollary_single_edge_realizable`)**:
   single-edge realizability under either direct sign compatibility or joint trail conditions
   with `a_{ji} = 0` and driver edges outside `G_uni`.
2. **Lemma 4 (`lemma_multi_direct`)**:
   simultaneous realizability of multiple directly modifiable edges forming no trail of length
   `> 1`.
3. **Repaired Lemma 5 (`lemma_multi_joint_repaired`)**:
   simultaneous realizability of multiple jointly modifiable edges under the repaired hypotheses
   `E_Δ ⊆ E(A)` and homogeneity (all edges in `E_Δ` enter `i₀` or all leave `j₀`).
4. **Erratum 2 counterexamples**:
   - `erratum_2_missing_support_counterexample`: without `E_Δ ⊆ E(A)`, **no** admissible
     vibrational control can realize `A + Δ` even though literal `muti_indir`(i),(iii) hold.
   - `erratum_2_mixed_enter_leave_counterexample`: when `E_Δ ⊆ E(A)` contains both an edge
     entering `i₀` and an edge leaving `j₀`, literal `muti_indir`(i),(iii) hold yet formula
     (14)–(15) creates an unintended edge `(2, 3)` (`Abar 3 2 = -1 ≠ 0`, and `V` does not realize
     `A + Δ`).

## Source correspondence

- `main.tex:542–619` (Section V) and `main.tex:843–967` (Appendix B–C).

## Formalization Notes

See `README.md#formalization-notes` (Erratum 2).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2408_08263

/-! ### 1. Single-Edge Realizability -/

section SingleEdgeRealizable

variable {n : ℕ}

/-- **Single-edge perturbation realizability**:
Let `Δ` be a perturbation matrix whose only edge in `G(Δ)` is `(j, i)` (so `j ≠ i`, `Δ i j ≠ 0`,
and `Δ a b = 0` for `(a, b) ≠ (i, j)`). Then `Δ` is vibrationally realizable if either:
(i) `(j, i) ∈ E_uni(A)` and `sgn(Δ i j) = c^uni_{ij}`; or
(ii) `(j, i) ∈ E_bid(A)`, `(i, j) ∉ E(A)` (`A j i = 0`), and `(j, i)` admits a 3-edge trail
     `{(j, p), (p, q), (q, i)}` whose two driver edges `(j, p), (q, i)` do not lie in `E_uni(A)`. -/
theorem corollary_single_edge_realizable {A Δ : Matrix (Fin n) (Fin n) ℝ} {j i : Fin n}
    (hne : j ≠ i) (hΔ_nz : Δ i j ≠ 0) (hΔ_other : ∀ a b, (a ≠ i ∨ b ≠ j) → Δ a b = 0)
    (hcond :
      ((j, i) ∈ unidirectionalEdges A ∧ Real.sign (Δ i j) = unidirectionalMatrix A i j) ∨
      ((j, i) ∈ bidirectionalEdges A ∧ ¬ (networkDigraph A).Adj i j ∧
        ∃ p q : Fin n, IsTrailThree A j p q i ∧
          (j, p) ∉ unidirectionalEdges A ∧ (q, i) ∉ unidirectionalEdges A)) :
    IsVibrationallyRealizable A Δ := by
  classical
  have hΔ_eq : Δ = Δ i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    by_cases hab : a = i ∧ b = j
    · rcases hab with ⟨rfl, rfl⟩; simp [Matrix.single_apply_same]
    · have h1 : a ≠ i ∨ b ≠ j := not_and_or.mp hab
      rw [hΔ_other a b h1]
      rcases h1 with h | h <;> simp [Ne.symm h]
  rcases hcond with ⟨huni, hsgn⟩ | ⟨_, hnot_opp, p, q, ht, hjp_not, hqi_not⟩
  · rw [unidirectionalMatrix_apply_eq_sign huni] at hsgn
    have hopp : (networkDigraph A).Adj i j := ⟨hne.symm, (mem_unidirectionalEdges.mp huni).2⟩
    rcases huni with ⟨hji, hneg⟩ | ⟨hji, hpos⟩
    · have hΔpos : 0 < Δ i j := by
        rw [Real.sign_of_neg hneg] at hsgn
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Real.sign_of_neg hlt] at hsgn; norm_num at hsgn
        · exact hΔ_nz heq
      obtain ⟨hVad, hreal⟩ := lemma_direct_design hji hopp hΔpos one_pos
        (u := Real.sqrt (2 * Δ i j / |A j i|)) (β := 1)
        (by rw [div_one, Real.sq_sqrt (div_nonneg (by positivity) (abs_nonneg _))])
      refine ⟨_, hVad, ?_⟩
      have hmat : A + Δ =
          A + (if A j i < 0 then Δ i j else -Δ i j) • Matrix.single i j (1 : ℝ) := by
        simp only [hneg, ↓reduceIte]
        exact congrArg (A + ·) hΔ_eq
      rwa [hmat]
    · have hΔneg : Δ i j < 0 := by
        rw [Real.sign_of_pos hpos] at hsgn
        by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hlt | heq
        · rw [Real.sign_of_pos hlt] at hsgn; norm_num at hsgn
        · exact hΔ_nz heq.symm
      obtain ⟨hVad, hreal⟩ := lemma_direct_design hji hopp (neg_pos.mpr hΔneg) one_pos
        (u := Real.sqrt (2 * (-Δ i j) / |A j i|)) (β := 1)
        (by
          rw [div_one]
          exact Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity) (neg_pos.mpr hΔneg).le)
            (abs_nonneg _)))
      refine ⟨_, hVad, ?_⟩
      have hmat : A + Δ =
          A + (if A j i < 0 then -Δ i j else -(-Δ i j)) • Matrix.single i j (1 : ℝ) := by
        simp only [hpos.not_gt, ↓reduceIte, neg_neg]
        exact congrArg (A + ·) hΔ_eq
      rwa [hmat]
  · have hAji0 : A j i = 0 := by
      by_contra hne0
      exact hnot_opp ⟨hne.symm, hne0⟩
    have hAjp0 : A j p = 0 := by
      by_contra hne0
      exact hjp_not (mem_unidirectionalEdges.mpr ⟨ht.1, hne0⟩)
    have hAqi0 : A q i = 0 := by
      by_contra hne0
      exact hqi_not (mem_unidirectionalEdges.mpr ⟨ht.2.2.1, hne0⟩)
    let u_pj : ℝ := 1
    let u_iq : ℝ := -2 * Δ i j / A q p
    let U : Matrix (Fin n) (Fin n) ℝ := Matrix.single p j u_pj + Matrix.single i q u_iq
    let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
    let S : Set (Fin n × Fin n) := {(p, j), (i, q)}
    have hpj_ne_iq : (p, j) ≠ (i, q) := fun heq ↦
      ht.2.2.2.2.2 (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    have hUpj : U p j = u_pj := by
      rcases not_and_or.mp (fun ⟨hp, hj⟩ ↦ hpj_ne_iq (Prod.ext hp hj)) with h | h <;>
        simp [U, Ne.symm h]
    have hUiq : U i q = u_iq := by
      rcases not_and_or.mp (fun ⟨hi, hq⟩ ↦ hpj_ne_iq (Prod.ext hi hq).symm) with h | h <;>
        simp [U, Ne.symm h]
    have hA_supp : ∀ e ∈ S, A e.1 e.2 ≠ 0 := by
      rintro e (rfl | rfl)
      · exact ht.1.2
      · exact ht.2.2.1.2
    have hU_supp : ∀ a b, (a, b) ∉ S → U a b = 0 := by
      intro a b hab
      have h1 : a ≠ p ∨ b ≠ j := not_and_or.mp fun h ↦ hab (Or.inl (Prod.ext h.1 h.2))
      have h2 : a ≠ i ∨ b ≠ q := not_and_or.mp fun h ↦ hab (Or.inr (Prod.ext h.1 h.2))
      rcases h1 with h | h <;> rcases h2 with h2 | h2 <;>
        simp [U, Ne.symm h, Ne.symm h2]
    have hno2 : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.2 ≠ e₂.1 := by
      rintro e₁ (rfl | rfl) e₂ (rfl | rfl)
      · exact ht.1.1
      · exact hne
      · exact ht.2.1.1.symm
      · exact ht.2.2.1.1
    obtain ⟨hVad, hreal⟩ :=
      realizesAveragedMatrix_of_no_two_step (A := A) (U := U) (β := freq) (S := S)
        hA_supp hU_supp (fun _ _ ↦ one_pos) hno2
    refine ⟨_, hVad, ?_⟩
    convert hreal using 1
    ext a b
    have hterm_simp : ∀ c d : Fin n,
        (if (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b then
          (U a c / freq a c) * A c d * (U d b / freq d b) else 0) =
        if (a = i ∧ c = q) ∧ (d = p ∧ b = j) then u_iq * A q p * u_pj else 0 := by
      intro c d
      by_cases hmem : (a, c) ∈ S ∧ (d, b) ∈ S
      · rcases hmem with ⟨hac, hdb⟩
        rcases hac with hac | hac <;> rcases hdb with hdb | hdb
        · have r1 : a = p := congrArg Prod.fst hac
          have r2 : c = j := congrArg Prod.snd hac
          have r3 : d = p := congrArg Prod.fst hdb
          have hne_pair : ¬ ((a = i ∧ c = q) ∧ (d = p ∧ b = j)) := by
            rintro ⟨⟨hai, hcq⟩, _⟩
            exact hpj_ne_iq (Prod.ext (r1.symm.trans hai) (r2.symm.trans hcq))
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne_pair), r2, r3, hAjp0, mul_zero, zero_mul,
            ite_self]
        · have r1 : a = p := congrArg Prod.fst hac
          have r2 : c = j := congrArg Prod.snd hac
          have r3 : d = i := congrArg Prod.fst hdb
          have hne_pair : ¬ ((a = i ∧ c = q) ∧ (d = p ∧ b = j)) := by
            rintro ⟨⟨hai, hcq⟩, _⟩
            exact hpj_ne_iq (Prod.ext (r1.symm.trans hai) (r2.symm.trans hcq))
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne_pair), r2, r3, hAji0, mul_zero, zero_mul,
            ite_self]
        · have r1 : a = i := congrArg Prod.fst hac
          have r2 : c = q := congrArg Prod.snd hac
          have r3 : d = p := congrArg Prod.fst hdb
          have r4 : b = j := congrArg Prod.snd hdb
          have hcond_left : (i, q) ∈ S ∧ (p, j) ∈ S ∧ freq i q = freq p j :=
            ⟨Or.inr rfl, Or.inl rfl, rfl⟩
          rw [r1, r2, r3, r4, hUpj, hUiq]
          simp only [hcond_left, freq, Matrix.of_apply, div_one, true_and, ↓reduceIte]
        · have r2 : c = q := congrArg Prod.snd hac
          have r3 : d = i := congrArg Prod.fst hdb
          have r4 : b = q := congrArg Prod.snd hdb
          have hne_pair : ¬ ((a = i ∧ c = q) ∧ (d = p ∧ b = j)) := by
            rintro ⟨_, ⟨hdp, hbj⟩⟩
            exact hpj_ne_iq (Prod.ext (hdp.symm.trans r3) (hbj.symm.trans r4))
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne_pair), r2, r3, hAqi0, mul_zero, zero_mul,
            ite_self]
      · have hnot : ¬ ((a = i ∧ c = q) ∧ (d = p ∧ b = j)) := by
          rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          exact hmem ⟨Or.inr rfl, Or.inl rfl⟩
        have hmem' : ¬ ((a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b) :=
          fun h ↦ hmem ⟨h.1, h.2.1⟩
        simp only [hmem', ↓reduceIte, hnot]
    simp only [sinusoidalAveragedMatrix_apply, Matrix.add_apply]
    simp_rw [hterm_simp]
    by_cases hab : a = i ∧ b = j
    · rcases hab with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single q (fun c _ hcq ↦ Finset.sum_eq_zero fun d _ ↦ by
        simp [hcq]) (by simp)]
      rw [Finset.sum_eq_single p (fun d _ hdp ↦ by simp [hdp]) (by simp)]
      have haqp : A q p ≠ 0 := ht.2.1.2
      simp only [true_and, ↓reduceIte]
      dsimp only [u_iq, u_pj]
      field_simp [haqp]
      ring
    · have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
          if (a = i ∧ c = q) ∧ (d = p ∧ b = j) then u_iq * A q p * u_pj else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          split_ifs with h
          · exact False.elim (hab ⟨h.1.1, h.2.2⟩)
          · rfl
      rw [hsum0, mul_zero, sub_zero, hΔ_other a b (not_and_or.mp hab), add_zero]

end SingleEdgeRealizable

/-! ### 2. Simultaneous Modification of Multiple Directly Modifiable Edges -/

section MultiDirect

variable {n : ℕ}

/-- **Simultaneous modification of multiple directly modifiable edges**:
Suppose `Δ` satisfies `G_sgn(Δ) ⊆ G_uni(A)` and its longest directed trail has length at most `1`.
Then:
1. For any positive frequencies `β` that are pairwise distinct on `E_Δ` (in particular,
   incommensurable), the sinusoidal vibration `v_{ij}(s) = u_{ij} sin (β_{ij} s)` with
   `u_{ij} / β_{ij} = √(-2 Δ i j / A j i)` on `Δ i j ≠ 0` and `0` elsewhere is an admissible
   vibration realizing `A + Δ`;
2. Consequently, `Δ` is vibrationally realizable (`IsVibrationallyRealizable A Δ`). -/
theorem lemma_multi_direct {A Δ : Matrix (Fin n) (Fin n) ℝ}
    (hsub : SignGraphSubset Δ (unidirectionalMatrix A))
    (htrail : LongestTrailLeOne (networkDigraph Δ).arcSet) :
    IsVibrationallyRealizable A Δ ∧
      ∀ {u β : Matrix (Fin n) (Fin n) ℝ},
        (∀ i j, 0 < β i j) →
        (∀ a₁ b₁ a₂ b₂, Δ a₁ b₁ ≠ 0 → Δ a₂ b₂ ≠ 0 → (a₁, b₁) ≠ (a₂, b₂) →
          β a₁ b₁ ≠ β a₂ b₂) →
        (∀ i j, Δ i j ≠ 0 → u i j / β i j = Real.sqrt (-2 * Δ i j / A j i)) →
        (∀ i j, Δ i j = 0 → u i j = 0) →
        IsAdmissibleVibration A (mkSinMatrix u β) ∧
          RealizesAveragedMatrix A (mkSinMatrix u β) (A + Δ) := by
  classical
  have hdiag : ∀ i, Δ i i = 0 := hsub.diag_eq_zero_of_unidirectional
  let S : Set (Fin n × Fin n) := {e | Δ e.1 e.2 ≠ 0}
  have hmem_S : ∀ i j, (i, j) ∈ S ↔ Δ i j ≠ 0 := fun _ _ ↦ Iff.rfl
  have hS_ne : ∀ e ∈ S, e.1 ≠ e.2 := by
    intro e he heq
    apply he
    rw [← heq]
    exact hdiag e.1
  have hS_uni : ∀ e ∈ S, (e.2, e.1) ∈ unidirectionalEdges A := by
    intro e he
    have hadj : (networkDigraph Δ).Adj e.2 e.1 := ⟨(hS_ne e he).symm, he⟩
    have huni := (hsub.adj hadj).1
    have hnz : unidirectionalMatrix A e.1 e.2 ≠ 0 := huni.2
    rw [unidirectionalMatrix_apply] at hnz
    by_cases h1 : (e.2, e.1) ∈ directlyIncreasableEdges A
    · exact Or.inl h1
    · by_cases h2 : (e.2, e.1) ∈ directlyDecreasableEdges A
      · exact Or.inr h2
      · simp [h1, h2] at hnz
  have hA_supp : ∀ e ∈ S, A e.1 e.2 ≠ 0 := fun e he ↦ (mem_unidirectionalEdges.mp (hS_uni e he)).1.2
  have hA_opp_nz : ∀ e ∈ S, A e.2 e.1 ≠ 0 := fun e he ↦
    (mem_unidirectionalEdges.mp (hS_uni e he)).2
  have hno2 : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.2 ≠ e₂.1 := by
    intro e₁ he₁ e₂ he₂ heq
    have ha₁ : (e₁.2, e₁.1) ∈ (networkDigraph Δ).arcSet := ⟨(hS_ne e₁ he₁).symm, he₁⟩
    have ha₂ : (e₂.2, e₂.1) ∈ (networkDigraph Δ).arcSet := ⟨(hS_ne e₂ he₂).symm, he₂⟩
    rw [heq] at ha₁
    exact htrail ⟨e₂.2, e₂.1, e₁.1, ha₂, ha₁⟩
  have hneg_div_nn : ∀ i j, Δ i j ≠ 0 → 0 ≤ -2 * Δ i j / A j i := by
    intro i j hnz
    have he : (i, j) ∈ S := hnz
    have hadj : (networkDigraph Δ).Adj j i := ⟨(hS_ne (i, j) he).symm, hnz⟩
    have hsgn := (hsub.adj hadj).2
    rw [unidirectionalMatrix_apply_eq_sign (hS_uni (i, j) he)] at hsgn
    have hAji : A j i ≠ 0 := hA_opp_nz (i, j) he
    have hneg_mul : 0 < -(Δ i j * A j i) := by
      have hm : Real.sign (Δ i j) = Real.sign (-A j i) := by
        rw [hsgn, Real.sign_neg, Real.sign_neg]
        rcases lt_or_gt_of_ne hAji with hAneg | hApos
        · simp [Real.sign_of_neg hAneg, Real.sign_neg]
        · simp [Real.sign_of_pos hApos]
      have hpos : 0 < Δ i j * (-A j i) :=
        (sign_eq_iff_mul_pos hnz (neg_ne_zero.mpr hAji)).mp hm
      linarith
    have hdiv : 0 < (-2 * Δ i j) / A j i := by
      rcases lt_or_gt_of_ne hAji with hAneg | hApos
      · exact div_pos_of_neg_of_neg (by nlinarith) hAneg
      · exact div_pos (by nlinarith) hApos
    exact hdiv.le
  have hdesign : ∀ {u β : Matrix (Fin n) (Fin n) ℝ},
      (∀ i j, 0 < β i j) →
      (∀ a₁ b₁ a₂ b₂, Δ a₁ b₁ ≠ 0 → Δ a₂ b₂ ≠ 0 → (a₁, b₁) ≠ (a₂, b₂) → β a₁ b₁ ≠ β a₂ b₂) →
      (∀ i j, Δ i j ≠ 0 → u i j / β i j = Real.sqrt (-2 * Δ i j / A j i)) →
      (∀ i j, Δ i j = 0 → u i j = 0) →
      IsAdmissibleVibration A (mkSinMatrix u β) ∧
        RealizesAveragedMatrix A (mkSinMatrix u β) (A + Δ) := by
    intro u β hβ_pos hβ_dist hu_ratio hu_zero
    have hU_supp : ∀ i j, (i, j) ∉ S → u i j = 0 := fun i j hij ↦
      hu_zero i j (not_not.mp hij)
    obtain ⟨hVad, hreal⟩ :=
      realizesAveragedMatrix_of_no_two_step (A := A) (U := u) (β := β) (S := S)
        hA_supp hU_supp hβ_pos hno2
    refine ⟨hVad, ?_⟩
    convert hreal using 1
    ext a b
    have hterm : ∀ c d : Fin n,
        (if (a, c) ∈ S ∧ (d, b) ∈ S ∧ β a c = β d b then
          (u a c / β a c) * A c d * (u d b / β d b) else 0) =
        if Δ a b ≠ 0 ∧ c = b ∧ d = a then -2 * Δ a b else 0 := by
      intro c d
      by_cases hcond : (a, c) ∈ S ∧ (d, b) ∈ S ∧ β a c = β d b
      · have heq : (a, c) = (d, b) := by
          by_contra hne
          exact hβ_dist a c d b hcond.1 hcond.2.1 hne hcond.2.2
        have had : a = d := congrArg Prod.fst heq
        have hcb : c = b := congrArg Prod.snd heq
        subst had; subst hcb
        have hnz : Δ a c ≠ 0 := hcond.1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hnz, rfl, rfl⟩)]
        have hur := hu_ratio a c hnz
        have hsq : (u a c / β a c) ^ 2 = -2 * Δ a c / A c a := by
          rw [hur, Real.sq_sqrt (hneg_div_nn a c hnz)]
        have hAca : A c a ≠ 0 := hA_opp_nz (a, c) hcond.1
        calc (u a c / β a c) * A c a * (u a c / β a c)
            = (u a c / β a c) ^ 2 * A c a := by ring
          _ = (-2 * Δ a c / A c a) * A c a := by rw [hsq]
          _ = -2 * Δ a c := by field_simp [hAca]
      · have hnot : ¬ (Δ a b ≠ 0 ∧ c = b ∧ d = a) := by
          rintro ⟨hnz, rfl, rfl⟩
          exact hcond ⟨hnz, hnz, rfl⟩
        simp only [hcond, hnot, ↓reduceIte]
    simp only [sinusoidalAveragedMatrix_apply, Matrix.add_apply]
    simp_rw [hterm]
    by_cases hnz : Δ a b ≠ 0
    · rw [Finset.sum_eq_single b (fun c _ hcb ↦ Finset.sum_eq_zero fun d _ ↦ by
        simp [hcb]) (by simp)]
      rw [Finset.sum_eq_single a (fun d _ hda ↦ by simp [hda]) (by simp)]
      simp only [hnz, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      ring
    · have h0 : Δ a b = 0 := not_not.mp hnz
      have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
          if Δ a b ≠ 0 ∧ c = b ∧ d = a then -2 * Δ a b else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hnz]
      rw [hsum0, mul_zero, sub_zero, h0, add_zero]
  refine ⟨?_, hdesign⟩
  let β : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (1 + i.1 * n + j.1 : ℕ)
  let u : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if Δ i j ≠ 0 then β i j * Real.sqrt (-2 * Δ i j / A j i) else 0
  have hβ_pos : ∀ i j, 0 < β i j := fun i j ↦ by
    simp only [β, Matrix.of_apply]
    exact_mod_cast show 0 < 1 + i.1 * n + j.1 by omega
  have hβ_dist : ∀ a₁ b₁ a₂ b₂, Δ a₁ b₁ ≠ 0 → Δ a₂ b₂ ≠ 0 → (a₁, b₁) ≠ (a₂, b₂) →
      β a₁ b₁ ≠ β a₂ b₂ := fun a₁ b₁ a₂ b₂ _ _ hne heq ↦ by
    simp only [β, Matrix.of_apply, Nat.cast_inj] at heq
    have hb1 : b₁.1 < n := b₁.isLt
    have hb2 : b₂.1 < n := b₂.isLt
    have hq : a₁.1 = a₂.1 ∧ b₁.1 = b₂.1 := by
      have hid : n * a₁.1 + b₁.1 = n * a₂.1 + b₂.1 := by nlinarith
      constructor
      · have hdiv := congrArg (· / n) hid
        have hn : 0 < n := Fin.pos a₁
        rwa [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hb1,
          Nat.div_eq_of_lt hb2, add_zero, add_zero] at hdiv
      · have hmod := congrArg (· % n) hid
        simpa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] using hmod
    exact hne (Prod.ext (Fin.ext hq.1) (Fin.ext hq.2))
  have hu_ratio : ∀ i j, Δ i j ≠ 0 → u i j / β i j = Real.sqrt (-2 * Δ i j / A j i) :=
    fun i j hij ↦ by
      simp only [u, Matrix.of_apply, hij, ne_eq, not_false_eq_true, ↓reduceIte]
      have hβne : β i j ≠ 0 := (hβ_pos i j).ne'
      field_simp [hβne]
  have hu_zero : ∀ i j, Δ i j = 0 → u i j = 0 := fun i j hij ↦ by
    simp [u, hij]
  obtain ⟨hVad, hreal⟩ := hdesign hβ_pos hβ_dist hu_ratio hu_zero
  exact ⟨_, hVad, hreal⟩

end MultiDirect

/-! ### 3. Simultaneous Modification of Multiple Jointly Modifiable Edges -/

section MultiJoint

variable {n : ℕ}

/-- **Simultaneous modification of multiple jointly modifiable edges (repaired)**:
Under the repaired hypotheses that `Δ` is off-diagonal (`∀ i, Δ i i = 0`), supported on existing
edges `E_Δ ⊆ E(A)`, has a unique edge `(j₀, i₀) ∈ E_Δ` belonging to a 2-cycle in `G(A)` with
`sgn(Δ i₀ j₀) = c^uni_{i₀ j₀}`, and all edges in `E_Δ` homogeneously either enter `i₀` or leave
`j₀`, the single-frequency sinusoidal vibration `v_{ij}(s) = u_{ij} sin (β s)` is admissible and
realizes `A + Δ` (for any `β > 0`). -/
theorem lemma_multi_joint_repaired {A Δ : Matrix (Fin n) (Fin n) ℝ} {j₀ i₀ : Fin n}
    (hdiag : ∀ i, Δ i i = 0)
    (hsupp : (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet)
    (h2cyc : HasTwoCycle A j₀ i₀)
    (hmem0 : (networkDigraph Δ).Adj j₀ i₀)
    (hsgn : Real.sign (Δ i₀ j₀) = unidirectionalMatrix A i₀ j₀)
    (huniq : ∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (j₀, i₀) → ¬ HasTwoCycle A j i)
    (hhom : (∀ j i, (networkDigraph Δ).Adj j i → i = i₀) ∨
            (∀ j i, (networkDigraph Δ).Adj j i → j = j₀)) :
    IsVibrationallyRealizable A Δ ∧
      ∀ {u : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}, 0 < β →
        u i₀ j₀ / β = Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) →
        (∀ i j, Δ i j ≠ 0 → (i, j) ≠ (i₀, j₀) →
          u i j / β = -(Δ i j / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀)) →
        (∀ i j, Δ i j = 0 → u i j = 0) →
        IsAdmissibleVibration A (mkSinMatrix u (Matrix.of fun _ _ ↦ β)) ∧
          RealizesAveragedMatrix A (mkSinMatrix u (Matrix.of fun _ _ ↦ β)) (A + Δ) := by
  classical
  let S : Set (Fin n × Fin n) := {e | Δ e.1 e.2 ≠ 0}
  have hS_ne : ∀ e ∈ S, e.1 ≠ e.2 := by
    intro e he heq
    apply he; rw [← heq]; exact hdiag e.1
  have hA_supp : ∀ e ∈ S, A e.1 e.2 ≠ 0 := by
    intro e he
    have hadj : (networkDigraph Δ).Adj e.2 e.1 := ⟨(hS_ne e he).symm, he⟩
    exact (hsupp (show (e.2, e.1) ∈ (networkDigraph Δ).arcSet from hadj)).2
  have hA_j₀i₀ : A j₀ i₀ ≠ 0 := h2cyc.2.2
  have hΔ_i₀j₀ : Δ i₀ j₀ ≠ 0 := hmem0.2
  have huni0 : (j₀, i₀) ∈ unidirectionalEdges A :=
    mem_unidirectionalEdges.mpr ⟨h2cyc.1, hA_j₀i₀⟩
  have hneg_ratio : 0 < -2 * Δ i₀ j₀ / A j₀ i₀ := by
    have hs := hsgn
    rw [unidirectionalMatrix_apply_eq_sign huni0] at hs
    have hpos_mul : 0 < Δ i₀ j₀ * (-A j₀ i₀) :=
      (sign_eq_iff_mul_pos hΔ_i₀j₀ (neg_ne_zero.mpr hA_j₀i₀)).mp
        (by rw [hs, Real.sign_neg])
    rcases lt_or_gt_of_ne hA_j₀i₀ with hAneg | hApos
    · exact div_pos_of_neg_of_neg (by nlinarith) hAneg
    · exact div_pos (by nlinarith) hApos
  have hneg_inv_ratio : 0 < -2 * A j₀ i₀ / Δ i₀ j₀ := by
    have hs := hsgn
    rw [unidirectionalMatrix_apply_eq_sign huni0] at hs
    have hpos_mul : 0 < (-A j₀ i₀) * Δ i₀ j₀ :=
      (sign_eq_iff_mul_pos (neg_ne_zero.mpr hA_j₀i₀) hΔ_i₀j₀).mp
        (by rw [hs, Real.sign_neg])
    rcases lt_or_gt_of_ne hΔ_i₀j₀ with hΔneg | hΔpos
    · exact div_pos_of_neg_of_neg (by nlinarith) hΔneg
    · exact div_pos (by nlinarith) hΔpos
  have hprod_sqrt :
      Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀) = 2 := by
    rw [← Real.sqrt_mul hneg_ratio.le]
    have hmul : (-2 * Δ i₀ j₀ / A j₀ i₀) * (-2 * A j₀ i₀ / Δ i₀ j₀) = 4 := by
      field_simp [hA_j₀i₀, hΔ_i₀j₀]; ring
    rw [hmul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hno2 : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.2 ≠ e₂.1 := by
    intro e₁ he₁ e₂ he₂ heq
    have ha₁ : (networkDigraph Δ).Adj e₁.2 e₁.1 := ⟨(hS_ne e₁ he₁).symm, he₁⟩
    have ha₂ : (networkDigraph Δ).Adj e₂.2 e₂.1 := ⟨(hS_ne e₂ he₂).symm, he₂⟩
    rcases hhom with h_in | h_out
    · have hi1 : e₁.1 = i₀ := h_in e₁.2 e₁.1 ha₁
      have hi2 : e₂.1 = i₀ := h_in e₂.2 e₂.1 ha₂
      exact (hS_ne e₁ he₁) (hi1.trans (hi2.symm.trans heq.symm))
    · have hj1 : e₁.2 = j₀ := h_out e₁.2 e₁.1 ha₁
      have hj2 : e₂.2 = j₀ := h_out e₂.2 e₂.1 ha₂
      exact (hS_ne e₂ he₂) (heq.symm.trans (hj1.trans hj2.symm))
  have hdesign : ∀ {u : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}, 0 < β →
      u i₀ j₀ / β = Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) →
      (∀ i j, Δ i j ≠ 0 → (i, j) ≠ (i₀, j₀) →
        u i j / β = -(Δ i j / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀)) →
      (∀ i j, Δ i j = 0 → u i j = 0) →
      IsAdmissibleVibration A (mkSinMatrix u (Matrix.of fun _ _ ↦ β)) ∧
        RealizesAveragedMatrix A (mkSinMatrix u (Matrix.of fun _ _ ↦ β)) (A + Δ) := by
    intro u β hβ hu0 hu_other hu_zero
    let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ β
    have hU_supp : ∀ i j, (i, j) ∉ S → u i j = 0 := fun i j hij ↦
      hu_zero i j (not_not.mp hij)
    obtain ⟨hVad, hreal⟩ :=
      realizesAveragedMatrix_of_no_two_step (A := A) (U := u) (β := freq) (S := S)
        hA_supp hU_supp (fun _ _ ↦ hβ) hno2
    refine ⟨hVad, ?_⟩
    convert hreal using 1
    ext a b
    have hsum_eq : (∑ c : Fin n, ∑ d : Fin n,
        if (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b then
          (u a c / freq a c) * A c d * (u d b / freq d b) else 0) = -2 * Δ a b := by
      rcases hhom with h_in | h_out
      · have hac_eq : ∀ c, (a, c) ∈ S → a = i₀ := fun c hc ↦
          h_in c a ⟨(hS_ne (a, c) hc).symm, hc⟩
        have hdb_eq : ∀ d, (d, b) ∈ S → d = i₀ := fun d hd ↦
          h_in b d ⟨(hS_ne (d, b) hd).symm, hd⟩
        have hAc_zero : ∀ c, (a, c) ∈ S → c ≠ j₀ → A c a = 0 := by
          intro c hc hcj
          have hadj_ca : (networkDigraph Δ).Adj c a := ⟨(hS_ne (a, c) hc).symm, hc⟩
          have hne_pair : (c, a) ≠ (j₀, i₀) := fun heq ↦ hcj (congrArg Prod.fst heq)
          have hnot2 : ¬ HasTwoCycle A c a := huniq c a hadj_ca hne_pair
          by_contra hAca_nz
          apply hnot2
          refine ⟨hsupp (show (c, a) ∈ (networkDigraph Δ).arcSet from hadj_ca), ?_⟩
          exact ⟨(hS_ne (a, c) hc), hAca_nz⟩
        by_cases hab : (a, b) ∈ S
        · have ha_eq : a = i₀ := hac_eq b hab
          have hterm : ∀ c d : Fin n,
              (if (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b then
                (u a c / freq a c) * A c d * (u d b / freq d b) else 0) =
              if c = j₀ ∧ d = i₀ then -2 * Δ a b else 0 := by
            intro c d
            by_cases hmem : (a, c) ∈ S ∧ (d, b) ∈ S
            · have hd_eq : d = i₀ := hdb_eq d hmem.2
              by_cases hcj : c = j₀
              · have hc1 : (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b :=
                  ⟨hmem.1, hmem.2, rfl⟩
                have hc2 : c = j₀ ∧ d = i₀ := ⟨hcj, hd_eq⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true hc1),
                  ite_eq_left_of_eq_true _ _ (eq_true hc2), ha_eq, hcj, hd_eq]
                simp only [freq, Matrix.of_apply]
                by_cases hbj : b = j₀
                · rw [hbj, hu0]
                  have hsq : Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) ^ 2 = -2 * Δ i₀ j₀ / A j₀ i₀ :=
                    Real.sq_sqrt hneg_ratio.le
                  calc Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ *
                        Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀)
                      = Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) ^ 2 * A j₀ i₀ := by ring
                    _ = (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ := by rw [hsq]
                    _ = -2 * Δ i₀ j₀ := by field_simp [hA_j₀i₀]
                · have hne_pair : (i₀, b) ≠ (i₀, j₀) := fun heq ↦ hbj (congrArg Prod.snd heq)
                  have hab' : Δ i₀ b ≠ 0 := ha_eq ▸ hab
                  rw [hu0, hu_other i₀ b hab' hne_pair]
                  calc Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ *
                        (-(Δ i₀ b / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀))
                      = -(Δ i₀ b / A j₀ i₀) * A j₀ i₀ *
                          (Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) *
                            Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀)) := by ring
                    _ = -(Δ i₀ b / A j₀ i₀) * A j₀ i₀ * 2 := by rw [hprod_sqrt]
                    _ = -2 * Δ i₀ b := by field_simp [hA_j₀i₀]
              · have hA0 := hAc_zero c hmem.1 hcj
                rw [ha_eq] at hA0
                have hc1 : (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b :=
                  ⟨hmem.1, hmem.2, rfl⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true hc1),
                  ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hcj h.1)), hd_eq, hA0, mul_zero,
                  zero_mul]
            · have hnot : ¬ (c = j₀ ∧ d = i₀) := by
                rintro ⟨rfl, rfl⟩
                exact hmem ⟨ha_eq.symm ▸ hΔ_i₀j₀, ha_eq ▸ hab⟩
              have hnot1 : ¬ ((a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b) :=
                fun h ↦ hmem ⟨h.1, h.2.1⟩
              simp only [hnot1, hnot, ↓reduceIte]
          simp_rw [hterm]
          rw [Finset.sum_eq_single j₀ (fun c _ hcj ↦ Finset.sum_eq_zero fun d _ ↦ by
            simp [hcj]) (by simp)]
          rw [Finset.sum_eq_single i₀ (fun d _ hdi ↦ by simp [hdi]) (by simp)]
          simp
        · have hΔ0 : Δ a b = 0 := not_not.mp hab
          have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
              if (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b then
                (u a c / freq a c) * A c d * (u d b / freq d b) else 0) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
              split_ifs with h
              · have ha_i0 : a = i₀ := hac_eq c h.1
                have hd_i0 : d = i₀ := hdb_eq d h.2.1
                rw [ha_i0] at hab
                rw [← hd_i0] at hab
                exact False.elim (hab h.2.1)
              · rfl
          rw [hsum0, hΔ0, mul_zero]
      · have hac_eq : ∀ c, (a, c) ∈ S → c = j₀ := fun c hc ↦
          h_out c a ⟨(hS_ne (a, c) hc).symm, hc⟩
        have hdb_eq : ∀ d, (d, b) ∈ S → b = j₀ := fun d hd ↦
          h_out b d ⟨(hS_ne (d, b) hd).symm, hd⟩
        have hAd_zero : ∀ d, (d, b) ∈ S → d ≠ i₀ → A b d = 0 := by
          intro d hdb hdi
          have hadj_bd : (networkDigraph Δ).Adj b d := ⟨(hS_ne (d, b) hdb).symm, hdb⟩
          have hne_pair : (b, d) ≠ (j₀, i₀) := fun heq ↦ hdi (congrArg Prod.snd heq)
          have hnot2 : ¬ HasTwoCycle A b d := huniq b d hadj_bd hne_pair
          by_contra hAbd_nz
          apply hnot2
          have ha_bd : (networkDigraph A).Adj b d :=
            hsupp (show (b, d) ∈ (networkDigraph Δ).arcSet from hadj_bd)
          exact ⟨ha_bd, ⟨(hS_ne (d, b) hdb), hAbd_nz⟩⟩
        by_cases hab : (a, b) ∈ S
        · have hb_eq : b = j₀ := hdb_eq a hab
          have hterm : ∀ c d : Fin n,
              (if (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b then
                (u a c / freq a c) * A c d * (u d b / freq d b) else 0) =
              if c = j₀ ∧ d = i₀ then -2 * Δ a b else 0 := by
            intro c d
            by_cases hmem : (a, c) ∈ S ∧ (d, b) ∈ S
            · have hc_eq : c = j₀ := hac_eq c hmem.1
              by_cases hdi : d = i₀
              · have hc1 : (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b :=
                  ⟨hmem.1, hmem.2, rfl⟩
                have hc2 : c = j₀ ∧ d = i₀ := ⟨hc_eq, hdi⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true hc1),
                  ite_eq_left_of_eq_true _ _ (eq_true hc2), hb_eq, hc_eq, hdi]
                simp only [freq, Matrix.of_apply]
                by_cases hai : a = i₀
                · rw [hai, hu0]
                  have hsq : Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) ^ 2 = -2 * Δ i₀ j₀ / A j₀ i₀ :=
                    Real.sq_sqrt hneg_ratio.le
                  calc Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ *
                        Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀)
                      = Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) ^ 2 * A j₀ i₀ := by ring
                    _ = (-2 * Δ i₀ j₀ / A j₀ i₀) * A j₀ i₀ := by rw [hsq]
                    _ = -2 * Δ i₀ j₀ := by field_simp [hA_j₀i₀]
                · have hne_pair : (a, j₀) ≠ (i₀, j₀) := fun heq ↦ hai (congrArg Prod.fst heq)
                  have hab' : Δ a j₀ ≠ 0 := hb_eq ▸ hab
                  rw [hu_other a j₀ hab' hne_pair, hu0]
                  calc (-(Δ a j₀ / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀)) * A j₀ i₀ *
                        Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀)
                      = -(Δ a j₀ / A j₀ i₀) * A j₀ i₀ *
                          (Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) *
                            Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀)) := by ring
                    _ = -(Δ a j₀ / A j₀ i₀) * A j₀ i₀ * 2 := by rw [hprod_sqrt]
                    _ = -2 * Δ a j₀ := by field_simp [hA_j₀i₀]
              · have hA0 := hAd_zero d hmem.2 hdi
                rw [hb_eq] at hA0
                have hc1 : (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b :=
                  ⟨hmem.1, hmem.2, rfl⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true hc1),
                  ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hdi h.2)), hc_eq, hA0, mul_zero,
                  zero_mul]
            · have hnot : ¬ (c = j₀ ∧ d = i₀) := by
                rintro ⟨rfl, rfl⟩
                exact hmem ⟨hb_eq ▸ hab, hb_eq.symm ▸ hΔ_i₀j₀⟩
              have hnot1 : ¬ ((a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b) :=
                fun h ↦ hmem ⟨h.1, h.2.1⟩
              simp only [hnot1, hnot, ↓reduceIte]
          simp_rw [hterm]
          rw [Finset.sum_eq_single j₀ (fun c _ hcj ↦ Finset.sum_eq_zero fun d _ ↦ by
            simp [hcj]) (by simp)]
          rw [Finset.sum_eq_single i₀ (fun d _ hdi ↦ by simp [hdi]) (by simp)]
          simp
        · have hΔ0 : Δ a b = 0 := not_not.mp hab
          have hsum0 : (∑ c : Fin n, ∑ d : Fin n,
              if (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b then
                (u a c / freq a c) * A c d * (u d b / freq d b) else 0) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
              split_ifs with h
              · have hc_j0 : c = j₀ := hac_eq c h.1
                have hb_j0 : b = j₀ := hdb_eq d h.2.1
                rw [hb_j0] at hab
                rw [← hc_j0] at hab
                exact False.elim (hab h.1)
              · rfl
          rw [hsum0, hΔ0, mul_zero]
    simp only [sinusoidalAveragedMatrix_apply, Matrix.add_apply, hsum_eq]
    ring
  refine ⟨?_, hdesign⟩
  let u : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if (i, j) = (i₀, j₀) then Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀)
    else if Δ i j ≠ 0 then -(Δ i j / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀)
    else 0
  have hu0 : u i₀ j₀ / 1 = Real.sqrt (-2 * Δ i₀ j₀ / A j₀ i₀) := by simp [u]
  have hu_other : ∀ i j, Δ i j ≠ 0 → (i, j) ≠ (i₀, j₀) →
      u i j / 1 = -(Δ i j / A j₀ i₀) * Real.sqrt (-2 * A j₀ i₀ / Δ i₀ j₀) := fun i j hnz hne ↦ by
    simp only [u, Matrix.of_apply, hne, ↓reduceIte, ne_eq, hnz, not_false_eq_true, div_one]
  have hu_zero : ∀ i j, Δ i j = 0 → u i j = 0 := fun i j hz ↦ by
    have hne : (i, j) ≠ (i₀, j₀) := fun heq ↦ by
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      exact hΔ_i₀j₀ hz
    simp only [u, Matrix.of_apply, hne, ↓reduceIte, hz, ne_eq, not_true_eq_false]
  obtain ⟨hVad, hreal⟩ := hdesign one_pos hu0 hu_other hu_zero
  exact ⟨_, hVad, hreal⟩

end MultiJoint

/-! ### 4. Erratum 2 Counterexamples -/

section ErratumTwo

/-- Counterexample showing necessity of support inclusion `E_Δ ⊆ E(A)`: without `E_Δ ⊆ E(A)`,
the 3-node system `A` and perturbation `Δ` satisfy `(0, 1) ∈ E_Δ` is the unique 2-cycle edge of
`G(A)` in `E_Δ`, `sgn(Δ 1 0) = c^uni_{10} = -1`, and all edges in `E_Δ` enter `i₀ = 1`. Yet
`(2, 1) ∉ E(A)` and **no** admissible vibrational control `V` of any form can realize `A + Δ`. -/
theorem erratum_2_missing_support_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
    let Δ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![-1, 0, 1], ![0, 0, 0]]
    (networkDigraph Δ).Adj 0 1 ∧ HasTwoCycle A 0 1 ∧
      (∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (0, 1) → ¬ HasTwoCycle A j i) ∧
      Real.sign (Δ 1 0) = unidirectionalMatrix A 1 0 ∧
      (∀ j i, (networkDigraph Δ).Adj j i → i = 1) ∧
      ¬ (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet ∧
      ¬ IsVibrationallyRealizable A Δ := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
  set Δ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![-1, 0, 1], ![0, 0, 0]]
  have hadj01 : (networkDigraph Δ).Adj 0 1 := ⟨by decide, by simp [Δ]⟩
  have h2cyc01 : HasTwoCycle A 0 1 := hasTwoCycle_iff.mpr ⟨by decide, by simp [A], by simp [A]⟩
  have huniq : ∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (0, 1) → ¬ HasTwoCycle A j i := by
    intro j i hji hne h2
    fin_cases j <;> fin_cases i <;> simp [networkDigraph_adj, Δ] at hji <;>
      simp [hasTwoCycle_iff, A] at h2; exact hne rfl
  have hsgn : Real.sign (Δ 1 0) = unidirectionalMatrix A 1 0 := by
    have h01_uni : (0, 1) ∈ unidirectionalEdges A :=
      mem_unidirectionalEdges.mpr ⟨⟨by decide, by simp [A]⟩, by simp [A]⟩
    rw [unidirectionalMatrix_apply_eq_sign h01_uni]
    simp [A, Δ, Real.sign_neg]
  have hhom : ∀ j i, (networkDigraph Δ).Adj j i → i = 1 := by
    intro j i hji
    fin_cases j <;> fin_cases i <;> simp [networkDigraph_adj, Δ] at hji ⊢
  have hnot_sub : ¬ (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet := by
    intro hsub
    have h21 : (2, 1) ∈ (networkDigraph Δ).arcSet := ⟨by decide, by simp [Δ]⟩
    have hA21 := hsub h21
    simp [networkDigraph_adj, A] at hA21
  refine ⟨hadj01, h2cyc01, huniq, hsgn, hhom, hnot_sub, ?_⟩
  rintro ⟨V, hVad, Ψ, Ψinv, MΨ, MΨinv, hΨc, hΨinvc, hΨd, h1, h2, _, _, _, havg⟩
  have hV_col2 : ∀ s k, V s k 2 = 0 := fun s k ↦ by
    apply hVad.2 k 2
    fin_cases k <;> simp [A]
  have hV_row2 : ∀ s k, V s 2 k = 0 := fun s k ↦ by
    apply hVad.2 2 k
    fin_cases k <;> simp [A]
  have hΨ_row2_deriv : ∀ j s, HasDerivAt (fun r ↦ Ψ r 2 j) 0 s := fun j s ↦ by
    have hz : (V s * Ψ s) 2 j = 0 := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hV_row2 s k, zero_mul]
    simpa [hz] using hΨd s 2 j
  have hΨ_row2_const : ∀ s j, Ψ s 2 j = Ψ 0 2 j := fun s j ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hΨ_row2_deriv j r).differentiableAt)
      (fun r ↦ (hΨ_row2_deriv j r).deriv) s 0
  have hΨinv_deriv := hasDerivAt_inv_of_mul_eq_one hΨinvc hΨd h1 h2
  have hΨinv_col2_deriv : ∀ i s, HasDerivAt (fun r ↦ Ψinv r i 2) 0 s := fun i s ↦ by
    have hz : -(Ψinv s * V s) i 2 = 0 := by
      simp only [Matrix.mul_apply, neg_eq_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hV_col2 s k, mul_zero]
    simpa [hz] using hΨinv_deriv s i 2
  have hΨinv_col2_const : ∀ s i, Ψinv s i 2 = Ψinv 0 i 2 := fun s i ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hΨinv_col2_deriv i r).differentiableAt)
      (fun r ↦ (hΨinv_col2_deriv i r).deriv) s 0
  let c : Fin 3 → ℝ := fun j ↦ Ψ 0 2 j
  let d : Fin 3 → ℝ := fun i ↦ Ψinv 0 i 2
  have hcd : (∑ j : Fin 3, c j * d j) = 1 := by
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 2) (h1 0)
    simpa [c, d, Matrix.mul_apply] using h22
  have havg_tendsto : ∀ i j,
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψinv s * A * Ψ s) i j)
        atTop (𝓝 ((A + Δ) i j)) := fun i j ↦ by
    have hcont : Continuous fun s ↦ (Ψinv s * A * Ψ s) i j :=
      (continuous_apply_apply i j).comp ((hΨinvc.mul continuous_const).mul hΨc)
    exact (havg i j).tendsto_cesaroAverage hcont.continuousOn
  have hmul_d_zero : ∀ s i, ∑ j : Fin 3, (Ψinv s * A * Ψ s) i j * d j = 0 := fun s i ↦ by
    have hcol : ∀ a, ∑ j : Fin 3, (A * Ψ s) a j * d j = 0 := fun a ↦ by
      have hΨd_eq : ∀ b, ∑ j : Fin 3, Ψ s b j * d j = if b = 2 then 1 else 0 := fun b ↦ by
        have hb2 : ∑ j : Fin 3, Ψ s b j * Ψinv s j 2 = if b = 2 then 1 else 0 := by
          have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M b 2) (h1 s)
          simpa only [Matrix.mul_apply, Matrix.one_apply] using this
        calc ∑ j : Fin 3, Ψ s b j * d j
            = ∑ j : Fin 3, Ψ s b j * Ψinv s j 2 :=
              Finset.sum_congr rfl fun j _ ↦ congrArg (Ψ s b j * ·) (hΨinv_col2_const s j).symm
          _ = if b = 2 then 1 else 0 := hb2
      calc ∑ j : Fin 3, (A * Ψ s) a j * d j
          = ∑ j : Fin 3, (∑ b : Fin 3, A a b * Ψ s b j) * d j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.mul_apply]
        _ = ∑ b : Fin 3, A a b * ∑ j : Fin 3, Ψ s b j * d j := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ b : Fin 3, A a b * (if b = 2 then 1 else 0) := by simp_rw [hΨd_eq]
        _ = A a 2 := by simp
        _ = 0 := by fin_cases a <;> simp [A]
    calc ∑ j : Fin 3, (Ψinv s * A * Ψ s) i j * d j
        = ∑ j : Fin 3, (∑ a : Fin 3, Ψinv s i a * (A * Ψ s) a j) * d j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.mul_assoc, Matrix.mul_apply]
      _ = ∑ a : Fin 3, Ψinv s i a * ∑ j : Fin 3, (A * Ψ s) a j * d j := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun a _ ↦ by rw [hcol a, mul_zero]
  have hΔd : ∀ i, ∑ j : Fin 3, (A + Δ) i j * d j = 0 := fun i ↦ by
    have hlim1 : Tendsto (fun T : ℝ ↦ ∑ j : Fin 3,
        (T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψinv s * A * Ψ s) i j) * d j)
        atTop (𝓝 (∑ j : Fin 3, (A + Δ) i j * d j)) := by
      simp only [Fin.sum_univ_three]
      exact (((havg_tendsto i 0).mul_const (d 0)).add
        ((havg_tendsto i 1).mul_const (d 1))).add ((havg_tendsto i 2).mul_const (d 2))
    have hzero_fun : (fun T : ℝ ↦ ∑ j : Fin 3,
        (T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψinv s * A * Ψ s) i j) * d j) = fun _ ↦ 0 := by
      ext T
      have hcont : ∀ j, Continuous fun s ↦ (Ψinv s * A * Ψ s) i j := fun j ↦
        (continuous_apply_apply i j).comp ((hΨinvc.mul continuous_const).mul hΨc)
      have hint : ∀ j, IntervalIntegrable (fun s ↦ (Ψinv s * A * Ψ s) i j * d j) volume 0 T :=
        fun j ↦ ((hcont j).mul continuous_const).intervalIntegrable 0 T
      calc ∑ j : Fin 3, (T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψinv s * A * Ψ s) i j) * d j
          = T⁻¹ * ∑ j : Fin 3, ∫ s in (0 : ℝ)..T, (Ψinv s * A * Ψ s) i j * d j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [intervalIntegral.integral_mul_const]
            ring
        _ = T⁻¹ * ∫ s in (0 : ℝ)..T, ∑ j : Fin 3, (Ψinv s * A * Ψ s) i j * d j := by
            simp only [Fin.sum_univ_three]
            rw [intervalIntegral.integral_add ((hint 0).add (hint 1)) (hint 2),
              intervalIntegral.integral_add (hint 0) (hint 1)]
        _ = 0 := by simp_rw [hmul_d_zero]; simp
    rw [hzero_fun] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  have hc_mul_zero : ∀ s j, ∑ i : Fin 3, c i * (Ψinv s * A * Ψ s) i j = 0 := fun s j ↦ by
    have hrow : ∀ b, ∑ i : Fin 3, c i * (Ψinv s * A) i b = 0 := fun b ↦ by
      have hcΨ_eq : ∀ a, ∑ i : Fin 3, c i * Ψinv s i a = if a = 2 then 1 else 0 := fun a ↦ by
        have h2a : ∑ i : Fin 3, Ψ s 2 i * Ψinv s i a = if a = 2 then 1 else 0 := by
          have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 a) (h1 s)
          simpa only [Matrix.mul_apply, Matrix.one_apply, eq_comm] using this
        calc ∑ i : Fin 3, c i * Ψinv s i a
            = ∑ i : Fin 3, Ψ s 2 i * Ψinv s i a :=
              Finset.sum_congr rfl fun i _ ↦ congrArg (· * Ψinv s i a) (hΨ_row2_const s i).symm
          _ = if a = 2 then 1 else 0 := h2a
      calc ∑ i : Fin 3, c i * (Ψinv s * A) i b
          = ∑ i : Fin 3, c i * ∑ a : Fin 3, Ψinv s i a * A a b := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply]
        _ = ∑ a : Fin 3, (∑ i : Fin 3, c i * Ψinv s i a) * A a b := by
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ a : Fin 3, (if a = 2 then 1 else 0) * A a b := by simp_rw [hcΨ_eq]
        _ = A 2 b := by simp
        _ = 0 := by fin_cases b <;> simp [A]
    calc ∑ i : Fin 3, c i * (Ψinv s * A * Ψ s) i j
        = ∑ i : Fin 3, c i * ∑ b : Fin 3, (Ψinv s * A) i b * Ψ s b j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply]
      _ = ∑ b : Fin 3, (∑ i : Fin 3, c i * (Ψinv s * A) i b) * Ψ s b j := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun b _ ↦ by rw [hrow b, zero_mul]
  have hcΔ : ∀ j, ∑ i : Fin 3, c i * (A + Δ) i j = 0 := fun j ↦ by
    have hlim1 : Tendsto (fun T : ℝ ↦ ∑ i : Fin 3,
        c i * (T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψinv s * A * Ψ s) i j))
        atTop (𝓝 (∑ i : Fin 3, c i * (A + Δ) i j)) := by
      simp only [Fin.sum_univ_three]
      exact ((tendsto_const_nhds.mul (havg_tendsto 0 j)).add
        (tendsto_const_nhds.mul (havg_tendsto 1 j))).add
        (tendsto_const_nhds.mul (havg_tendsto 2 j))
    have hzero_fun : (fun T : ℝ ↦ ∑ i : Fin 3,
        c i * (T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψinv s * A * Ψ s) i j)) = fun _ ↦ 0 := by
      ext T
      have hcont : ∀ i, Continuous fun s ↦ (Ψinv s * A * Ψ s) i j := fun i ↦
        (continuous_apply_apply i j).comp ((hΨinvc.mul continuous_const).mul hΨc)
      have hint : ∀ i, IntervalIntegrable (fun s ↦ c i * (Ψinv s * A * Ψ s) i j) volume 0 T :=
        fun i ↦ (continuous_const.mul (hcont i)).intervalIntegrable 0 T
      calc ∑ i : Fin 3, c i * (T⁻¹ * ∫ s in (0 : ℝ)..T, (Ψinv s * A * Ψ s) i j)
          = T⁻¹ * ∑ i : Fin 3, ∫ s in (0 : ℝ)..T, c i * (Ψinv s * A * Ψ s) i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [intervalIntegral.integral_const_mul]
            ring
        _ = T⁻¹ * ∫ s in (0 : ℝ)..T, ∑ i : Fin 3, c i * (Ψinv s * A * Ψ s) i j := by
            simp only [Fin.sum_univ_three]
            rw [intervalIntegral.integral_add ((hint 0).add (hint 1)) (hint 2),
              intervalIntegral.integral_add (hint 0) (hint 1)]
        _ = 0 := by simp_rw [hc_mul_zero]; simp
    rw [hzero_fun] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  have hd1 : d 1 = 0 := by simpa [A, Δ, Fin.sum_univ_three] using hΔd 0
  have hd2 : d 2 = 0 := by simpa [A, Δ, Fin.sum_univ_three] using hΔd 1
  have hc0 : c 0 = 0 := by simpa [A, Δ, Fin.sum_univ_three] using hcΔ 1
  have hc1 : c 1 = 0 := by simpa [A, Δ, Fin.sum_univ_three] using hcΔ 2
  rw [Fin.sum_univ_three, hd1, hd2, hc0, hc1] at hcd
  norm_num at hcd

/-- Counterexample showing necessity of enter-`i₀` vs leave-`j₀` homogeneity: when `E_Δ ⊆ E(A)`
contains both an edge `(2, 1)` entering `i₀ = 1` and an edge `(0, 3)` leaving `j₀ = 0`, the
same-frequency amplitude design at `β = 1` realizes a unique averaged matrix `Abar` with
`Abar 3 2 = -1 ≠ 0 = (A + Δ) 3 2` (creating an unintended edge `(2, 3)` and failing to realize
`A + Δ`). -/
theorem erratum_2_mixed_enter_leave_counterexample :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![![0, 1, 0, 0],
        ![1, 0, 1, 0],
        ![0, 0, 0, 0],
        ![1, 0, 0, 0]]
    let Δ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![![0, 0, 0, 0],
        ![-1, 0, 1, 0],
        ![0, 0, 0, 0],
        ![1, 0, 0, 0]]
    let U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![![0, 0, 0, 0],
        ![Real.sqrt 2, 0, -Real.sqrt 2, 0],
        ![0, 0, 0, 0],
        ![-Real.sqrt 2, 0, 0, 0]]
    let V : ℝ → Matrix (Fin 4) (Fin 4) ℝ := mkSinMatrix U (Matrix.of fun _ _ ↦ 1)
    (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet ∧
      (networkDigraph Δ).Adj 0 1 ∧ HasTwoCycle A 0 1 ∧
      (∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (0, 1) → ¬ HasTwoCycle A j i) ∧
      Real.sign (Δ 1 0) = unidirectionalMatrix A 1 0 ∧
      (∀ j i, (networkDigraph Δ).Adj j i → i = 1 ∨ j = 0) ∧
      U 1 0 / 1 = Real.sqrt (-2 * Δ 1 0 / A 0 1) ∧
      U 1 2 / 1 = -(Δ 1 2 / A 0 1) * Real.sqrt (-2 * A 0 1 / Δ 1 0) ∧
      U 3 0 / 1 = -(Δ 3 0 / A 0 1) * Real.sqrt (-2 * A 0 1 / Δ 1 0) ∧
      IsAdmissibleVibration A V ∧
      ¬ RealizesAveragedMatrix A V (A + Δ) ∧
      ∃ Abar : Matrix (Fin 4) (Fin 4) ℝ,
        RealizesAveragedMatrix A V Abar ∧ Abar 3 2 = -1 ∧ (A + Δ) 3 2 = 0 := by
  classical
  dsimp only
  set A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, 1, 0, 0],
      ![1, 0, 1, 0],
      ![0, 0, 0, 0],
      ![1, 0, 0, 0]]
  set Δ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, 0, 0, 0],
      ![-1, 0, 1, 0],
      ![0, 0, 0, 0],
      ![1, 0, 0, 0]]
  set U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, 0, 0, 0],
      ![Real.sqrt 2, 0, -Real.sqrt 2, 0],
      ![0, 0, 0, 0],
      ![-Real.sqrt 2, 0, 0, 0]]
  set V : ℝ → Matrix (Fin 4) (Fin 4) ℝ := mkSinMatrix U (Matrix.of fun _ _ ↦ 1)
  have hsub : (networkDigraph Δ).arcSet ⊆ (networkDigraph A).arcSet := by
    intro e he
    rcases e with ⟨j, i⟩
    fin_cases j <;> fin_cases i <;> simp [networkDigraph_adj, A, Δ] at he ⊢
  have hadj01 : (networkDigraph Δ).Adj 0 1 := ⟨by decide, by simp [Δ]⟩
  have h2cyc01 : HasTwoCycle A 0 1 := hasTwoCycle_iff.mpr ⟨by decide, by simp [A], by simp [A]⟩
  have huniq : ∀ j i, (networkDigraph Δ).Adj j i → (j, i) ≠ (0, 1) → ¬ HasTwoCycle A j i := by
    intro j i hji hne h2
    fin_cases j <;> fin_cases i <;> simp [networkDigraph_adj, Δ] at hji <;>
      simp [hasTwoCycle_iff, A] at h2; exact hne rfl
  have hsgn : Real.sign (Δ 1 0) = unidirectionalMatrix A 1 0 := by
    have h01_uni : (0, 1) ∈ unidirectionalEdges A :=
      mem_unidirectionalEdges.mpr ⟨⟨by decide, by simp [A]⟩, by simp [A]⟩
    rw [unidirectionalMatrix_apply_eq_sign h01_uni]
    simp [A, Δ, Real.sign_neg]
  have hhom : ∀ j i, (networkDigraph Δ).Adj j i → i = 1 ∨ j = 0 := by
    intro j i hji
    fin_cases j <;> fin_cases i <;> simp [networkDigraph_adj, Δ] at hji <;> decide
  have hu10 : U 1 0 / 1 = Real.sqrt (-2 * Δ 1 0 / A 0 1) := by simp [U, Δ, A]
  have hu12 : U 1 2 / 1 = -(Δ 1 2 / A 0 1) * Real.sqrt (-2 * A 0 1 / Δ 1 0) := by
    simp [U, Δ, A]
  have hu30 : U 3 0 / 1 = -(Δ 3 0 / A 0 1) * Real.sqrt (-2 * A 0 1 / Δ 1 0) := by
    simp [U, Δ, A]
  let S : Set (Fin 4 × Fin 4) := {(1, 0), (1, 2), (3, 0)}
  have hAs : ∀ e ∈ S, A e.1 e.2 ≠ 0 := by
    rintro e (rfl | rfl | rfl) <;> simp [A]
  have hUs : ∀ a b, (a, b) ∉ S → U a b = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [S, U] at hab ⊢
  have hno2 : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.2 ≠ e₂.1 := by
    rintro e₁ (rfl | rfl | rfl) e₂ (rfl | rfl | rfl) <;> decide
  obtain ⟨hVad, hreal⟩ :=
    realizesAveragedMatrix_of_no_two_step (A := A) (U := U)
      (β := Matrix.of fun _ _ ↦ (1 : ℝ)) (S := S) hAs hUs (fun _ _ ↦ one_pos) hno2
  let Abar := sinusoidalAveragedMatrix A U (Matrix.of fun _ _ ↦ 1) S
  have hAbar32 : Abar 3 2 = -1 := by
    have hmul_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    simp only [Abar, sinusoidalAveragedMatrix_apply, A, U, S, Fin.sum_univ_four]
    norm_num [hmul_sq]
  have hAD32 : (A + Δ) 3 2 = 0 := by simp [A, Δ]
  have hnot_real : ¬ RealizesAveragedMatrix A V (A + Δ) := fun h ↦ by
    have heq := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 3 2) (hreal.unique h)
    linarith [hAbar32, hAD32]
  exact ⟨hsub, hadj01, h2cyc01, huniq, hsgn, hhom, hu10, hu12, hu30, hVad, hnot_real,
    Abar, hreal, hAbar32, hAD32⟩

end ErratumTwo

end Papers.arxiv_2408_08263
