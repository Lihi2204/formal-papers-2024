module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Han, Keli Pu, "The characterization of
   hyper-bent function with multiple trace terms in the extension field", arXiv:2407.01946 (v1),
   https://arxiv.org/abs/2407.01946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01946.Witnesses
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Non-Vacuity, Case-1 Counterexamples, and Case-2 Disproofs

This module formalizes:
1. Counterexamples on `GaloisField 2 2` ($m = 1$, $n = 2$) for the repairable Case-1 omissions
   in Section 2.1 (lines 286 and 292).
2. Joint satisfiability (`standing_hypotheses_nonempty`) of all standing and local hypotheses of
   Han and Pu (`arXiv:2407.01946v1`) on `GaloisField 2 6` ($m = 3$, $n = 6$).
3. Counterexamples on `GaloisField 2 6` ($R = \{1, 3\}$, $a_1 = t^2 u_0 \notin \mathbb{F}_8$,
   $a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$) for the repairable Case-1 omission of the $u = 1$
   contribution $\chi(f_{a_r}(1))$ in Theorem 3.2, Corollary 3.1, Remark 3.1, and Theorem 3.3.
4. Explicit disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
   for the irreparably false Case-2 biconditionals: Theorems 3.1, 3.4, 3.5, 3.6, Remark 3.2
   (second sentence), and Examples 3.1 and 3.2.

## Main declarations

* `Papers.arxiv_2407_01946.standing_hypotheses_nonempty`: joint non-vacuity witness on
  `GaloisField 2 6`.
* `Papers.arxiv_2407_01946.not_isHyperBent_iff_hyperBentSum_eq_one_m_one`,
  `Papers.arxiv_2407_01946.not_isHyperBent_iff_primitive_vector_weight_m_one`,
  `Papers.arxiv_2407_01946.not_theorem_3_2`, `Papers.arxiv_2407_01946.not_corollary_3_1`,
  `Papers.arxiv_2407_01946.not_remark_3_1_partialExpSumT1`,
  `Papers.arxiv_2407_01946.not_theorem_3_3`: Case-1 counterexamples.
* `Papers.arxiv_2407_01946.not_theorem_3_1`, `Papers.arxiv_2407_01946.not_remark_3_2`,
  `Papers.arxiv_2407_01946.not_theorem_3_4`, `Papers.arxiv_2407_01946.not_example_3_1`,
  `Papers.arxiv_2407_01946.not_example_3_2`, `Papers.arxiv_2407_01946.not_theorem_3_5`,
  `Papers.arxiv_2407_01946.not_theorem_3_6`: Case-2 disproofs.

## Source correspondence

Corresponds to `cas-sc-template.tex` Section 2.1 (lines 286,
292) and Section 3 (Theorems 3.1--3.6, Corollary 3.1, Remarks 3.1--3.2, Examples 3.1--3.2,
lines 337--489).
-/

public section

namespace Papers.arxiv_2407_01946

/-! ### 1. Case-1 Counterexamples at $m = 1$ on `GaloisField 2 2` -/

section Witnesses22

private lemma galoisField22_natCard : Nat.card (GaloisField 2 2) = 2 ^ (2 * 1) := by
  simpa using GaloisField.card 2 2 (by decide)

private noncomputable instance instFiniteGaloisField22 : Finite (GaloisField 2 2) :=
  Nat.finite_of_card_ne_zero (by rw [galoisField22_natCard]; decide)

private noncomputable def nzIndicator22 : GaloisField 2 2 → ZMod 2 :=
  let _ := Classical.decEq (GaloisField 2 2)
  fun x ↦ if x = 0 then 0 else 1

private lemma nzIndicator22_zero : nzIndicator22 0 = 0 := by
  classical
  unfold nzIndicator22
  simp

private lemma nzIndicator22_ne_zero {x : GaloisField 2 2} (hx : x ≠ 0) :
    nzIndicator22 x = 1 := by
  classical
  unfold nzIndicator22
  simp [hx]

private lemma nzIndicator22_mul_ne_zero {c : GaloisField 2 2} (hc : c ≠ 0) (x : GaloisField 2 2) :
    nzIndicator22 (c * x) = nzIndicator22 x := by
  by_cases hx : x = 0
  · subst hx
    simp [nzIndicator22_zero]
  · exact (nzIndicator22_ne_zero (mul_ne_zero hc hx)).trans (nzIndicator22_ne_zero hx).symm

private lemma hyperBentSum_nzIndicator22 :
    let _ := Fintype.ofFinite (GaloisField 2 2)
    hyperBentSum 1 nzIndicator22 = -3 := by
  intro _
  let _ := Fintype.ofFinite (unitSubgroup (GaloisField 2 2) 1)
  rw [hyperBentSum_def]
  have hterm : ∀ u : unitSubgroup (GaloisField 2 2) 1,
      signChar (nzIndicator22 ((u : (GaloisField 2 2)ˣ) : GaloisField 2 2)) = -1 := by
    intro u
    rw [nzIndicator22_ne_zero u.1.ne_zero, signChar_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_unitSubgroup galoisField22_natCard, nsmul_eq_mul, mul_neg_one]
  norm_num

private lemma isHyperBent_nzIndicator22 :
    let _ := Fintype.ofFinite (GaloisField 2 2)
    IsHyperBent 1 nzIndicator22 := by
  intro _
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ (2 * 1) :=
    (Nat.card_eq_fintype_card).symm.trans galoisField22_natCard
  have hfinv : ∀ (y : (subFieldM (GaloisField 2 2) 1)ˣ) (x : GaloisField 2 2),
      nzIndicator22 ((y : GaloisField 2 2) * x) = nzIndicator22 x :=
    fun y x ↦ nzIndicator22_mul_ne_zero (Subtype.coe_ne_coe.mpr y.ne_zero) x
  rw [isHyperBent_iff]
  intro ω k hk
  by_cases hω : ω = 0
  · subst hω
    have hs := hyperBentSum_nzIndicator22
    dsimp only at hs
    rw [extendedWalshTransform_zero_eq (by decide) hcard nzIndicator22_zero hfinv k, hs]
    norm_num
  · obtain ⟨u₁, hu₁⟩ := extendedWalshTransform_eq_of_ne_zero (by decide) hcard
      nzIndicator22_zero hfinv hω hk
    have hs := hyperBentSum_nzIndicator22
    dsimp only at hs
    rw [hu₁, nzIndicator22_ne_zero u₁.1.ne_zero, signChar_one, hs]
    norm_num

/-- **Counterexample to Section 2.1 ($\Lambda(f)$ equivalence at $m = 1$)**
(`cas-sc-template.tex`, line 292): on `GaloisField 2 2` ($m = 1$, $n = 2$), the indicator
of $\mathbb{F}_4^\times$ is subfield-invariant and hyper-bent, yet $\Lambda(f) = -3 \ne 1$. -/
theorem not_isHyperBent_iff_hyperBentSum_eq_one_m_one :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm1 : 1 ≤ m) (_hcard : Fintype.card F = 2 ^ (2 * m))
      {f : F → ZMod 2} (_hf0 : f 0 = 0)
      (_hfinv : ∀ (y : (subFieldM F m)ˣ) (x : F), f ((y : F) * x) = f x),
      IsHyperBent m f ↔ hyperBentSum m f = 1) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ (2 * 1) :=
    (Nat.card_eq_fintype_card).symm.trans galoisField22_natCard
  have hspec := hall (GaloisField 2 2) 1 (by decide) le_rfl hcard nzIndicator22_zero
    (fun y x ↦ nzIndicator22_mul_ne_zero (Subtype.coe_ne_coe.mpr y.ne_zero) x)
  have hhb := isHyperBent_nzIndicator22
  dsimp only at hhb
  have hsum := hspec.mp hhb
  have hs := hyperBentSum_nzIndicator22
  dsimp only at hs
  rw [hs] at hsum
  omega

/-- **Counterexample to Section 2.1 (vector-weight criterion at $m = 1$)**
(`cas-sc-template.tex`, line 286): on `GaloisField 2 2`, the indicator of $\mathbb{F}_4^\times$ is
hyper-bent while its primitive-coset vector $(f(1), f(\alpha), f(\alpha^2)) = (1, 1, 1)$ has
weight $3 \ne 2^{1 - 1}$. -/
theorem not_isHyperBent_iff_primitive_vector_weight_m_one :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm1 : 1 ≤ m) (_hcard : Fintype.card F = 2 ^ (2 * m))
      {α : F} (_hα : IsPrimitiveRoot α (2 ^ (2 * m) - 1))
      {f : F → ZMod 2} (_hf0 : f 0 = 0)
      (_hfinv : ∀ x : F, f (α ^ (2 ^ m + 1) * x) = f x),
      IsHyperBent m f ↔
        Finset.card ((Finset.range (2 ^ m + 1)).filter fun i ↦ f (α ^ i) = 1) = 2 ^ (m - 1)) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 2)
  let _ := Classical.decEq (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ (2 * 1) :=
    (Nat.card_eq_fintype_card).symm.trans galoisField22_natCard
  obtain ⟨αu, hαu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hord : orderOf αu = 2 ^ (2 * 1) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hαu, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  have hα : IsPrimitiveRoot (αu : GaloisField 2 2) (2 ^ (2 * 1) - 1) := by
    refine ⟨?_, fun l hl ↦ ?_⟩
    · have h1 : αu ^ (2 ^ (2 * 1) - 1) = 1 := hord ▸ pow_orderOf_eq_one αu
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
    · rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [Units.val_pow_eq_pow_val] using hl))
  have hspec := hall (GaloisField 2 2) 1 (by decide) le_rfl hcard hα nzIndicator22_zero
    (fun x ↦ nzIndicator22_mul_ne_zero (pow_ne_zero _ αu.ne_zero) x)
  have hhb := isHyperBent_nzIndicator22
  dsimp only at hhb
  have hwt := hspec.mp hhb
  have hfilt : ((Finset.range (2 ^ 1 + 1)).filter fun i ↦
      nzIndicator22 ((αu : GaloisField 2 2) ^ i) = 1) = Finset.range (2 ^ 1 + 1) := by
    rw [Finset.filter_eq_self]
    intro i _
    exact nzIndicator22_ne_zero (pow_ne_zero i αu.ne_zero)
  rw [hfilt, Finset.card_range] at hwt
  omega

end Witnesses22

/-! ### 2. Shared `GaloisField 2 6` Witness Setup and Standing-Hypothesis Non-Vacuity -/

section NonVacuity

private lemma galoisField26_natCard : Nat.card (GaloisField 2 6) = 2 ^ (2 * 3) := by
  simpa using GaloisField.card 2 6 (by decide)

private noncomputable instance instFiniteGaloisField26 : Finite (GaloisField 2 6) :=
  Nat.finite_of_card_ne_zero (by rw [galoisField26_natCard]; decide)

private lemma galoisField26_fintypeCard :
    let _ := Fintype.ofFinite (GaloisField 2 6)
    Fintype.card (GaloisField 2 6) = 2 ^ (2 * 3) := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  exact (Nat.card_eq_fintype_card).symm.trans galoisField26_natCard

private lemma one_three_no_dvd : ∀ r ∈ ({1, 3} : Finset ℕ), ¬ 2 ^ 3 + 1 ∣ r := by
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr3
  · decide
  · rw [Finset.mem_singleton.mp hr3]; decide

private lemma one_three_disj :
    ∀ r₁ ∈ ({1, 3} : Finset ℕ), ∀ r₂ ∈ ({1, 3} : Finset ℕ), r₁ ≠ r₂ →
      ∀ j₁ j₂ : ℕ, (r₁ * 2 ^ j₁) % (2 ^ 3 + 1) ≠ (r₂ * 2 ^ j₂) % (2 ^ 3 + 1) := by
  intro r₁ hr₁ r₂ hr₂ hne j₁ j₂
  rcases Finset.mem_insert.mp hr₁ with rfl | hr13 <;>
    rcases Finset.mem_insert.mp hr₂ with rfl | hr23
  · exact absurd rfl hne
  · rw [Finset.mem_singleton.mp hr23]
    exact one_three_cyclotomic_reps.2 j₁ j₂
  · rw [Finset.mem_singleton.mp hr13]
    exact (one_three_cyclotomic_reps.2 j₂ j₁).symm
  · rw [Finset.mem_singleton.mp hr13, Finset.mem_singleton.mp hr23] at hne
    exact absurd rfl hne

/-- **Non-vacuity of standing and local hypotheses**: on `F = GaloisField 2 6` ($m = 3$, $n = 6$),
the concrete parameters $u_0 = \mathrm{witnessU0}$, $\omega_4 = \mathrm{witnessOmega4}$,
$R = \{1, 3\}$ (a complete set of nonzero $2$-cyclotomic coset representatives modulo $9$),
$a_1 = u_0 \notin \mathbb{F}_8$, $a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$, $b = 1$, and
$(a', b', c') = (1, 1, t) \in (\mathbb{F}_8^\times)^3$ jointly satisfy every standing and local
hypothesis of Han and Pu (`arXiv:2407.01946v1`). -/
theorem standing_hypotheses_nonempty :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Algebra (ZMod 2) F) (_ : CharP F 2)
      (m : ℕ) (hm : Odd m) (hm3 : 3 ≤ m) (hcard : Nat.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (ω₄ : subFieldFour F)
      (R : Finset ℕ) (a : ℕ → F) (b : subFieldFour F) (a' b' c' : subFieldM F m),
      orderOf u₀ = 2 ^ m + 1 ∧ u₀ ≠ 1 ∧
      0 ∉ R ∧ R.Nonempty ∧ (∀ r ∈ R, ¬ 2 ^ m + 1 ∣ r) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ m →
        ∃ r ∈ R, ∃ j : ℕ, k % (2 ^ m + 1) = (r * 2 ^ j) % (2 ^ m + 1)) ∧
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        ∀ j₁ j₂ : ℕ, (r₁ * 2 ^ j₁) % (2 ^ m + 1) ≠ (r₂ * 2 ^ j₂) % (2 ^ m + 1)) ∧
      (∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) ∧
      (∀ r ∈ R, a r ≠ 0) ∧ (∀ r ∈ R, a r ∉ subFieldM F m) ∧
      ω₄ ≠ 0 ∧ ω₄ ≠ 1 ∧ fourTrace ω₄ = 1 ∧
      b ≠ 0 ∧ fourTrace b = 0 ∧ subTrace m (1 : subFieldM F m) = 1 ∧
      a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 ∧ subTrace m b' = 1 ∧ subTrace m c' = 0 ∧
      multiTraceFourFun (by omega) hcard R a b 0 = 0 ∧
      specialTrinomialFun m ω₄ a' b' c' 0 = 0 := by
  refine ⟨GaloisField 2 6, inferInstance, instFiniteGaloisField26, inferInstance, inferInstance,
    3, by decide, le_rfl, galoisField26_natCard, witnessU0, witnessOmega4, {1, 3}, witnessPair,
    1, 1, 1, witnessT, witnessU0_orderOf, witnessU0_ne_one, by decide, ⟨1, by decide⟩,
    one_three_no_dvd, one_three_cyclotomic_reps.1, one_three_disj, witnessU0_one_three_hden,
    witnessPair_spec.1, witnessPair_spec.2, witnessOmega4_ne_zero, witnessOmega4_ne_one,
    fourTrace_witnessOmega4, one_ne_zero, fourTrace_one_galoisField26,
    subTrace_one_of_odd (by decide : Odd 3) galoisField26_natCard, one_ne_zero, one_ne_zero,
    witnessT_ne_zero, subTrace_one_of_odd (by decide : Odd 3) galoisField26_natCard,
    subTrace_witnessT, multiTraceFourFun_zero (by decide) galoisField26_natCard (by decide) _ 1, ?_⟩
  rw [specialTrinomialFun_def]
  simp [absTrace_zero]

end NonVacuity

/-! ### 3. Case-1 Counterexamples for Theorem 3.2, Corollary 3.1, Remark 3.1, Theorem 3.3 -/

section Case1Disproofs

/-- **Counterexample to Theorem 3.2 without $f_{a_r}(1) = 0$** (`cas-sc-template.tex`, line 365):
on `GaloisField 2 6` ($m = 3$, $R = \{1, 3\}$, $a_1 = t^2 u_0 \notin \mathbb{F}_8$,
$a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$, $p = 1$), $f_{a_r}(1) = 1$, so
LHS $= 1 \ne 3 = 1 + T_1$. -/
theorem not_theorem_3_2 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (_hu₀ : orderOf u₀ = 2 ^ m + 1)
      (R : Finset ℕ) (_h0R : 0 ∉ R) (_hRne : R.Nonempty)
      (_hrdvd : ∀ r ∈ R, ¬ 2 ^ m + 1 ∣ r)
      (_hRrep : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ m →
        ∃ r ∈ R, ∃ j : ℕ, k % (2 ^ m + 1) = (r * 2 ^ j) % (2 ^ m + 1))
      (_hRdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        ∀ j₁ j₂ : ℕ, (r₁ * 2 ^ j₁) % (2 ^ m + 1) ≠ (r₂ * 2 ^ j₂) % (2 ^ m + 1))
      (_hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
      (a : ℕ → F) (_hane : ∀ r ∈ R, a r ≠ 0) (_ha_ext : ∀ r ∈ R, a r ∉ subFieldM F m)
      (p : ℕ) (_hp : Nat.Coprime p (2 ^ m + 1))
      (w₀ : unitSubgroup F m) (_hw₀ : w₀ ^ p = u₀),
      let hcard' : Nat.card F = 2 ^ (2 * m) := (Nat.card_eq_fintype_card).trans hcard
      let _ := Fintype.ofFinite (unitSubgroup F m)
      ∑ u : unitSubgroup F m, signChar (multiTraceFun m R a (((u : Fˣ) : F) ^ p)) =
        1 + partialExpSumTp (p := p) hcard' R a u₀ w₀) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ := Fintype.ofFinite (unitSubgroup (GaloisField 2 6) 3)
  let _ := Classical.decEq (unitSubgroup (GaloisField 2 6) 3)
  have heq := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessU0 witnessU0_orderOf {1, 3} (by decide) ⟨1, by decide⟩ one_three_no_dvd
    one_three_cyclotomic_reps.1 one_three_disj witnessU0_one_three_hden witnessCase1Pair
    witnessCase1Pair_spec.1 witnessCase1Pair_spec.2 1 (Nat.coprime_one_left _) witnessU0
    (pow_one witnessU0)
  dsimp only at heq
  rw [partialExpSumTp_def] at heq
  simp only [pow_one, dicksonEval_one] at heq
  have hlhs : ∑ u : unitSubgroup (GaloisField 2 6) 3,
      signChar (multiTraceFun 3 {1, 3} witnessCase1Pair
        ((u : (GaloisField 2 6)ˣ) : GaloisField 2 6)) = 1 := by
    have hs := hyperBentSum_galoisField26_eq_sum_range (multiTraceFun 3 {1, 3} witnessCase1Pair)
    dsimp only at hs
    rw [← hyperBentSum_def, hs, sum_range_multiTraceFun_witnessCase1Pair]
  have ht1 := (witnessCase1Pair_evals ((Nat.card_eq_fintype_card).trans
    galoisField26_fintypeCard)).2
  rw [hlhs, ← partialExpSumT1_def ((Nat.card_eq_fintype_card).trans galoisField26_fintypeCard),
    ht1] at heq
  omega

/-- **Counterexample to Corollary 3.1 without $f_{a_r}(1) = 0$** (`cas-sc-template.tex`, line 384):
on `GaloisField 2 6` ($m = 3$, $R = \{1, 3\}$, $a_1 = t^2 u_0 \notin \mathbb{F}_8$,
$a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$), $f_{a_r}$ is hyper-bent while $T_1 = 2 \ne 0$. -/
theorem not_corollary_3_1 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (_hu₀ : orderOf u₀ = 2 ^ m + 1)
      (R : Finset ℕ) (_h0R : 0 ∉ R) (_hRne : R.Nonempty)
      (_hrdvd : ∀ r ∈ R, ¬ 2 ^ m + 1 ∣ r)
      (_hRrep : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ m →
        ∃ r ∈ R, ∃ j : ℕ, k % (2 ^ m + 1) = (r * 2 ^ j) % (2 ^ m + 1))
      (_hRdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        ∀ j₁ j₂ : ℕ, (r₁ * 2 ^ j₁) % (2 ^ m + 1) ≠ (r₂ * 2 ^ j₂) % (2 ^ m + 1))
      (_hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
      (a : ℕ → F) (_hane : ∀ r ∈ R, a r ≠ 0) (_ha_ext : ∀ r ∈ R, a r ∉ subFieldM F m),
      let hcard' : Nat.card F = 2 ^ (2 * m) := (Nat.card_eq_fintype_card).trans hcard
      IsHyperBent m (multiTraceFun m R a) ↔ partialExpSumT1 hcard' R a u₀ = 0) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  have hspec := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessU0 witnessU0_orderOf {1, 3} (by decide) ⟨1, by decide⟩ one_three_no_dvd
    one_three_cyclotomic_reps.1 one_three_disj witnessU0_one_three_hden witnessCase1Pair
    witnessCase1Pair_spec.1 witnessCase1Pair_spec.2
  have hhb := isHyperBent_multiTraceFun_witness (R := {1, 3}) (by decide)
    sum_range_multiTraceFun_witnessCase1Pair
  dsimp only at hhb
  have ht1 := hspec.mp hhb
  rw [(witnessCase1Pair_evals ((Nat.card_eq_fintype_card).trans
    galoisField26_fintypeCard)).2] at ht1
  omega

/-- **Counterexample to Remark 3.1 ($T_1 = 0$ equivalence) without $f_{a_r}(1) = 0$**
(`cas-sc-template.tex`, line 398): on the same witness, $f_{a_r}$ is hyper-bent yet
$T_1 = 2 \ne 0$. -/
theorem not_remark_3_1_partialExpSumT1 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (_hu₀ : orderOf u₀ = 2 ^ m + 1)
      (R : Finset ℕ) (_h0R : 0 ∉ R) (_hRne : R.Nonempty)
      (_hrdvd : ∀ r ∈ R, ¬ 2 ^ m + 1 ∣ r)
      (_hRrep : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ m →
        ∃ r ∈ R, ∃ j : ℕ, k % (2 ^ m + 1) = (r * 2 ^ j) % (2 ^ m + 1))
      (_hRdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        ∀ j₁ j₂ : ℕ, (r₁ * 2 ^ j₁) % (2 ^ m + 1) ≠ (r₂ * 2 ^ j₂) % (2 ^ m + 1))
      (_hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
      (a : ℕ → F) (_hane : ∀ r ∈ R, a r ≠ 0) (_ha_ext : ∀ r ∈ R, a r ∉ subFieldM F m),
      let hcard' : Nat.card F = 2 ^ (2 * m) := (Nat.card_eq_fintype_card).trans hcard
      IsHyperBent m (multiTraceFun m R a) ↔ partialExpSumT1 hcard' R a u₀ = 0) :=
  not_corollary_3_1

/-- **Counterexample to Theorem 3.3 without $f_{a_r}(1) = 0$** (`cas-sc-template.tex`, line 403):
on `GaloisField 2 6` ($m = 3$, $R = \{1, 3\}$, $a_1 = t^2 u_0 \notin \mathbb{F}_8$,
$a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$), $f_{a_r}$ is hyper-bent yet
$\mathrm{wt}(g_{a_r, 1}) = 3 \ne 4 = 2^{3 - 1}$. -/
theorem not_theorem_3_3 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (_hu₀ : orderOf u₀ = 2 ^ m + 1)
      (R : Finset ℕ) (_h0R : 0 ∉ R) (_hRne : R.Nonempty)
      (_hrdvd : ∀ r ∈ R, ¬ 2 ^ m + 1 ∣ r)
      (_hRrep : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ m →
        ∃ r ∈ R, ∃ j : ℕ, k % (2 ^ m + 1) = (r * 2 ^ j) % (2 ^ m + 1))
      (_hRdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        ∀ j₁ j₂ : ℕ, (r₁ * 2 ^ j₁) % (2 ^ m + 1) ≠ (r₂ * 2 ^ j₂) % (2 ^ m + 1))
      (_hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
      (a : ℕ → F) (_hane : ∀ r ∈ R, a r ≠ 0) (_ha_ext : ∀ r ∈ R, a r ∉ subFieldM F m),
      let hcard' : Nat.card F = 2 ^ (2 * m) := (Nat.card_eq_fintype_card).trans hcard
      let _ := Fintype.ofFinite (subFieldM F m)
      IsHyperBent m (multiTraceFun m R a) ↔
        hammingWeight (auxTraceOneFun hcard' R a u₀) = 2 ^ (m - 1)) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
  have hspec := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessU0 witnessU0_orderOf {1, 3} (by decide) ⟨1, by decide⟩ one_three_no_dvd
    one_three_cyclotomic_reps.1 one_three_disj witnessU0_one_three_hden witnessCase1Pair
    witnessCase1Pair_spec.1 witnessCase1Pair_spec.2
  have hhb := isHyperBent_multiTraceFun_witness (R := {1, 3}) (by decide)
    sum_range_multiTraceFun_witnessCase1Pair
  dsimp only at hhb
  have hwt := hspec.mp hhb
  have hsharp := (theorem_3_3_sharp (by decide : 3 ≤ 3) galoisField26_fintypeCard {1, 3}
    (by decide) witnessCase1Pair witnessU0_ne_one witnessU0_one_three_hden).mp hhb
  have hf1 := (witnessCase1Pair_evals ((Nat.card_eq_fintype_card).trans
    galoisField26_fintypeCard)).1
  rw [hf1] at hsharp
  simp only [one_ne_zero, ↓reduceIte] at hsharp
  rw [hsharp] at hwt
  norm_num at hwt

end Case1Disproofs

/-! ### 4. Case-2 Disproofs for Theorems 3.1, 3.4, 3.5, 3.6, Remark 3.2, Examples 3.1, 3.2 -/

section Case2Disproofs

private lemma u0_hden_one :
    ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6) +
      ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)⁻¹ ≠ 0 := by
  simpa only [pow_one] using witnessU0_add_inv_ne_zero

private lemma isHyperBent_specialTrinomial_witness :
    let _ := Fintype.ofFinite (GaloisField 2 6)
    IsHyperBent 3
      (specialTrinomialFun 3 witnessOmega4 (1 : subFieldM (GaloisField 2 6) 3) 1 witnessT) := by
  let _ := Fintype.ofFinite (GaloisField 2 6)
  rw [specialTrinomialFun_one_eq_multiTraceFourFun (by decide : Odd 3) galoisField26_natCard]
  exact isHyperBent_multiTraceFourFun_witness (R := {1}) (by decide) galoisField26_natCard
    (sum_range_multiTraceFourFun_one_add_t_omega4 galoisField26_natCard)

/-- **Disproof of Theorem 3.1** (`cas-sc-template.tex`, line 337): on `GaloisField 2 6`
($m = 3$, $R = \{1, 3\}$, $a_1 = u_0 \notin \mathbb{F}_8$, $a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$,
$b = 1$), $f^{(r)}_{a_r, 1}$ is hyper-bent ($\Lambda = 1$), yet
$\sum_{x \in \mathbb{F}_8} (-1)^{g_{a_r, 1}(x)} = 4 \ne 0 = 1 - (-1)^{f^{(r)}_{a_r, 1}(1)}$. -/
theorem not_theorem_3_1 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (_hu₀ : orderOf u₀ = 2 ^ m + 1)
      (R : Finset ℕ) (_h0R : 0 ∉ R) (_hRne : R.Nonempty)
      (_hrdvd : ∀ r ∈ R, ¬ 2 ^ m + 1 ∣ r)
      (_hRrep : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ m →
        ∃ r ∈ R, ∃ j : ℕ, k % (2 ^ m + 1) = (r * 2 ^ j) % (2 ^ m + 1))
      (_hRdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        ∀ j₁ j₂ : ℕ, (r₁ * 2 ^ j₁) % (2 ^ m + 1) ≠ (r₂ * 2 ^ j₂) % (2 ^ m + 1))
      (_hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
      (a : ℕ → F) (_hane : ∀ r ∈ R, a r ≠ 0) (_ha_ext : ∀ r ∈ R, a r ∉ subFieldM F m)
      (b : subFieldFour F) (_hb : b ≠ 0),
      let hcard' : Nat.card F = 2 ^ (2 * m) := (Nat.card_eq_fintype_card).trans hcard
      let _ := Fintype.ofFinite (subFieldM F m)
      IsHyperBent m (multiTraceFourFun (by omega) hcard' R a b) ↔
        ∑ x : subFieldM F m, signChar (auxTraceFun hcard' R a b u₀ x) =
          1 - signChar (multiTraceFourFun (by omega) hcard' R a b 1)) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
  have hspec := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessU0 witnessU0_orderOf {1, 3} (by decide) ⟨1, by decide⟩ one_three_no_dvd
    one_three_cyclotomic_reps.1 one_three_disj witnessU0_one_three_hden witnessPair
    witnessPair_spec.1 witnessPair_spec.2 1 one_ne_zero
  have hhb := isHyperBent_multiTraceFourFun_witness (R := {1, 3}) (by decide)
    ((Nat.card_eq_fintype_card).trans galoisField26_fintypeCard)
    (sum_range_multiTraceFourFun_witnessPair _)
  dsimp only at hhb
  have hrhs := hspec.mp hhb
  simp_rw [auxTraceFun_one_eq] at hrhs
  have hw := sum_auxTraceOneFun_witnessPair_eq ((Nat.card_eq_fintype_card).trans
    galoisField26_fintypeCard)
  dsimp only at hw
  rcases hw with ⟨hs, hf1⟩
  rw [hs, hf1, signChar_zero] at hrhs
  omega

/-- **Disproof of Remark 3.2 (second sentence)** (`cas-sc-template.tex`, lines 419--420):
even when $a_r \in \mathbb{F}_{2^m}$ for all $r \in R$, the claimed biconditional fails on
`GaloisField 2 6` ($m = 3$, $R = \{1, 3\}$, $a_1 = 1 + t \in \mathbb{F}_8^\times$,
$a_3 = t \in \mathbb{F}_8^\times$, $b = 1$), where $f^{(r)}_{a_r, 1}$ is hyper-bent while
$\sum_{x \in \mathbb{F}_8} (-1)^{g_{a_r, 1}(x)} = -4 \ne 0$. -/
theorem not_remark_3_2 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (_hu₀ : orderOf u₀ = 2 ^ m + 1)
      (R : Finset ℕ) (_h0R : 0 ∉ R) (_hRne : R.Nonempty)
      (_hrdvd : ∀ r ∈ R, ¬ 2 ^ m + 1 ∣ r)
      (_hRrep : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ m →
        ∃ r ∈ R, ∃ j : ℕ, k % (2 ^ m + 1) = (r * 2 ^ j) % (2 ^ m + 1))
      (_hRdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        ∀ j₁ j₂ : ℕ, (r₁ * 2 ^ j₁) % (2 ^ m + 1) ≠ (r₂ * 2 ^ j₂) % (2 ^ m + 1))
      (_hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
      (a : ℕ → F) (_hane : ∀ r ∈ R, a r ≠ 0) (_ha : ∀ r ∈ R, a r ∈ subFieldM F m)
      (b : subFieldFour F) (_hb : b ≠ 0),
      let hcard' : Nat.card F = 2 ^ (2 * m) := (Nat.card_eq_fintype_card).trans hcard
      let _ := Fintype.ofFinite (subFieldM F m)
      IsHyperBent m (multiTraceFourFun (by omega) hcard' R a b) ↔
        ∑ x : subFieldM F m, signChar (auxTraceOneFun hcard' R a u₀ x) =
          1 - signChar (fourTrace b)) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
  have hspec := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessU0 witnessU0_orderOf {1, 3} (by decide) ⟨1, by decide⟩ one_three_no_dvd
    one_three_cyclotomic_reps.1 one_three_disj witnessU0_one_three_hden witnessRem32Pair
    witnessRem32Pair_spec.1 witnessRem32Pair_spec.2 1 one_ne_zero
  have hhb := isHyperBent_multiTraceFourFun_witness (R := {1, 3}) (by decide)
    ((Nat.card_eq_fintype_card).trans galoisField26_fintypeCard)
    (sum_range_multiTraceFourFun_witnessRem32Pair _)
  dsimp only at hhb
  have hrhs := hspec.mp hhb
  have hs := sum_auxTraceOneFun_witnessRem32Pair_eq
    ((Nat.card_eq_fintype_card).trans galoisField26_fintypeCard)
  dsimp only at hs
  rw [hs, fourTrace_one_galoisField26, signChar_zero] at hrhs
  omega

/-- **Disproof of Theorem 3.4** (`cas-sc-template.tex`, line 421): the $b = 1$ specialization
of Theorem 3.1 fails on the same witness (`GaloisField 2 6`, $m = 3$, $R = \{1, 3\}$,
$a_1 = u_0 \notin \mathbb{F}_8$, $a_3 = u_0 + u_0^4 \notin \mathbb{F}_8$). -/
theorem not_theorem_3_4 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (_hu₀ : orderOf u₀ = 2 ^ m + 1)
      (R : Finset ℕ) (_h0R : 0 ∉ R) (_hRne : R.Nonempty)
      (_hrdvd : ∀ r ∈ R, ¬ 2 ^ m + 1 ∣ r)
      (_hRrep : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ m →
        ∃ r ∈ R, ∃ j : ℕ, k % (2 ^ m + 1) = (r * 2 ^ j) % (2 ^ m + 1))
      (_hRdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        ∀ j₁ j₂ : ℕ, (r₁ * 2 ^ j₁) % (2 ^ m + 1) ≠ (r₂ * 2 ^ j₂) % (2 ^ m + 1))
      (_hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
      (a : ℕ → F) (_hane : ∀ r ∈ R, a r ≠ 0) (_ha_ext : ∀ r ∈ R, a r ∉ subFieldM F m),
      let hcard' : Nat.card F = 2 ^ (2 * m) := (Nat.card_eq_fintype_card).trans hcard
      let _ := Fintype.ofFinite (subFieldM F m)
      IsHyperBent m (multiTraceFourFun (by omega) hcard' R a 1) ↔
        ∑ x : subFieldM F m, signChar (auxTraceOneFun hcard' R a u₀ x) =
          1 - signChar (multiTraceFourFun (by omega) hcard' R a 1 1)) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
  have hspec := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessU0 witnessU0_orderOf {1, 3} (by decide) ⟨1, by decide⟩ one_three_no_dvd
    one_three_cyclotomic_reps.1 one_three_disj witnessU0_one_three_hden witnessPair
    witnessPair_spec.1 witnessPair_spec.2
  have hhb := isHyperBent_multiTraceFourFun_witness (R := {1, 3}) (by decide)
    ((Nat.card_eq_fintype_card).trans galoisField26_fintypeCard)
    (sum_range_multiTraceFourFun_witnessPair _)
  dsimp only at hhb
  have hrhs := hspec.mp hhb
  have hw := sum_auxTraceOneFun_witnessPair_eq ((Nat.card_eq_fintype_card).trans
    galoisField26_fintypeCard)
  dsimp only at hw
  rcases hw with ⟨hs, hf1⟩
  rw [hs, hf1, signChar_zero] at hrhs
  omega

/-- **Disproof of Example 3.1** (`cas-sc-template.tex`, line 480): the single-term $R = \{1\}$
specialization fails on `GaloisField 2 6` ($m = 3$, $a_1 = u_0 \notin \mathbb{F}_8$, $b = 1$). -/
theorem not_example_3_1 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (_hu₀ : orderOf u₀ = 2 ^ m + 1)
      (_hden : ((u₀ : Fˣ) : F) + ((u₀ : Fˣ) : F)⁻¹ ≠ 0)
      (a₁ : F) (_ha₁ : a₁ ≠ 0) (_ha₁_ext : a₁ ∉ subFieldM F m) (b : subFieldFour F) (_hb : b ≠ 0),
      let hcard' : Nat.card F = 2 ^ (2 * m) := (Nat.card_eq_fintype_card).trans hcard
      let _ := Fintype.ofFinite (subFieldM F m)
      IsHyperBent m (multiTraceFourFun (by omega) hcard' {1} (fun _ ↦ a₁) b) ↔
        ∑ x : subFieldM F m, signChar (auxTraceFun hcard' {1} (fun _ ↦ a₁) b u₀ x) =
          1 - signChar (multiTraceFourFun (by omega) hcard' {1} (fun _ ↦ a₁) b 1)) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
  have hspec := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessU0 witnessU0_orderOf u0_hden_one ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
    witnessU0.1.ne_zero witnessU0_val_not_mem_subFieldM 1 one_ne_zero
  have hhb := isHyperBent_multiTraceFourFun_witness (R := {1}) (by decide)
    ((Nat.card_eq_fintype_card).trans galoisField26_fintypeCard)
    (sum_range_multiTraceFourFun_u0 _)
  dsimp only at hhb
  have hrhs := hspec.mp hhb
  simp_rw [auxTraceFun_one_eq] at hrhs
  have hw := sum_auxTraceOneFun_u0_eq ((Nat.card_eq_fintype_card).trans
    galoisField26_fintypeCard)
  dsimp only at hw
  rcases hw with ⟨hs, hf1⟩
  rw [hs, hf1, signChar_zero] at hrhs
  omega

/-- **Disproof of Example 3.2** (`cas-sc-template.tex`, line 484): the $b = 1$ specialization
fails on `GaloisField 2 6` ($m = 3$, $R = \{1\}$, $a_1 = u_0 \notin \mathbb{F}_8$). -/
theorem not_example_3_2 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : unitSubgroup F m) (_hu₀ : orderOf u₀ = 2 ^ m + 1)
      (_hden : ((u₀ : Fˣ) : F) + ((u₀ : Fˣ) : F)⁻¹ ≠ 0)
      (a₁ : F) (_ha₁ : a₁ ≠ 0) (_ha₁_ext : a₁ ∉ subFieldM F m),
      let hcard' : Nat.card F = 2 ^ (2 * m) := (Nat.card_eq_fintype_card).trans hcard
      let _ := Fintype.ofFinite (subFieldM F m)
      IsHyperBent m (multiTraceFourFun (by omega) hcard' {1} (fun _ ↦ a₁) 1) ↔
        ∑ x : subFieldM F m, signChar (auxTraceOneFun hcard' {1} (fun _ ↦ a₁) u₀ x) =
          1 - signChar (multiTraceFourFun (by omega) hcard' {1} (fun _ ↦ a₁) 1 1)) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
  have hspec := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessU0 witnessU0_orderOf u0_hden_one ((witnessU0 : (GaloisField 2 6)ˣ) : GaloisField 2 6)
    witnessU0.1.ne_zero witnessU0_val_not_mem_subFieldM
  have hhb := isHyperBent_multiTraceFourFun_witness (R := {1}) (by decide)
    ((Nat.card_eq_fintype_card).trans galoisField26_fintypeCard)
    (sum_range_multiTraceFourFun_u0 _)
  dsimp only at hhb
  have hrhs := hspec.mp hhb
  have hw := sum_auxTraceOneFun_u0_eq ((Nat.card_eq_fintype_card).trans
    galoisField26_fintypeCard)
  dsimp only at hw
  rcases hw with ⟨hs, hf1⟩
  rw [hs, hf1, signChar_zero] at hrhs
  omega

/-- **Disproof of Theorem 3.5** (`cas-sc-template.tex`, line 445): on `GaloisField 2 6`
($m = 3$, $u_0 = \omega_4 \in \mathbb{F}_4 \setminus \mathbb{F}_2$, $a = 1$, $b = 1$, $c = t$),
$f_{1, 1, t}$ is hyper-bent ($\Lambda = 1$) while
$\sum_{x \in \mathbb{F}_8} \chi(\mathrm{Tr}^3_1((tx^2 + 1)/(x^2 + x + 1))) = -4 \ne 0 =
1 - (-1)^{\mathrm{Tr}^3_1(t)}$. -/
theorem not_theorem_3_5 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (_hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : subFieldFour F) (_hu₀0 : u₀ ≠ 0) (_hu₀1 : u₀ ≠ 1) (_hu₀tr : fourTrace u₀ = 1)
      (a b c : subFieldM F m) (_ha : a ≠ 0) (_hb : b ≠ 0) (_hc : c ≠ 0)
      (_hbtr : subTrace m b = 1),
      let _ := Fintype.ofFinite (subFieldM F m)
      IsHyperBent m (specialTrinomialFun m u₀ a b c) ↔
        ∑ x : subFieldM F m, signChar (subTrace m ((c * x ^ 2 + a) / (x ^ 2 + x + 1))) =
          1 - signChar (subTrace m c)) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
  have hspec := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessOmega4 witnessOmega4_ne_zero witnessOmega4_ne_one fourTrace_witnessOmega4
    1 1 witnessT one_ne_zero one_ne_zero witnessT_ne_zero
    (subTrace_one_of_odd (by decide : Odd 3) galoisField26_natCard)
  have hhb := isHyperBent_specialTrinomial_witness
  dsimp only at hhb
  have hrhs := hspec.mp hhb
  have hs := sum_signChar_trinomial_witness_eq
  dsimp only at hs
  rw [hs, subTrace_witnessT, signChar_zero] at hrhs
  omega

/-- **Disproof of Theorem 3.6** (`cas-sc-template.tex`, line 460): on `GaloisField 2 6`
($m = 3$, $u_0 = \omega_4 \in \mathbb{F}_4 \setminus \mathbb{F}_2$, $a = 1$, $b = 1$, $c = t$),
$f_{1, 1, t}$ is hyper-bent while $\#\mathcal{C}(\mathbb{F}_8) = 5 \ne 9 =
2^3 + 2 - (-1)^{\mathrm{Tr}^3_1(t)}$. -/
theorem not_theorem_3_6 :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
      (m : ℕ) (_hm : Odd m) (_hm3 : 3 ≤ m) (_hcard : Fintype.card F = 2 ^ (2 * m))
      (u₀ : subFieldFour F) (_hu₀0 : u₀ ≠ 0) (_hu₀1 : u₀ ≠ 1) (_hu₀tr : fourTrace u₀ = 1)
      (a b c : subFieldM F m) (_ha : a ≠ 0) (_hb : b ≠ 0) (_hc : c ≠ 0)
      (_hbtr : subTrace m b = 1),
      IsHyperBent m (specialTrinomialFun m u₀ a b c) ↔
        (hyperellipticCurveCard a c : ℤ) = (2 : ℤ) ^ m + 2 - signChar (subTrace m c)) := by
  intro hall
  let _ := Fintype.ofFinite (GaloisField 2 6)
  let _ := Fintype.ofFinite (subFieldM (GaloisField 2 6) 3)
  have hspec := hall (GaloisField 2 6) 3 (by decide) le_rfl galoisField26_fintypeCard
    witnessOmega4 witnessOmega4_ne_zero witnessOmega4_ne_one fourTrace_witnessOmega4
    1 1 witnessT one_ne_zero one_ne_zero witnessT_ne_zero
    (subTrace_one_of_odd (by decide : Odd 3) galoisField26_natCard)
  have hhb := isHyperBent_specialTrinomial_witness
  dsimp only at hhb
  have hrhs := hspec.mp hhb
  rw [hyperellipticCurveCard_witness_eq, subTrace_witnessT, signChar_zero] at hrhs
  omega

end Case2Disproofs

end Papers.arxiv_2407_01946
