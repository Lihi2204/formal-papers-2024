module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.InvariantEmbedding
public import Papers.arxiv_2401_08137.GlobalSignVariation
public import Papers.arxiv_2401_08137.DissipativeTrapping
public import Papers.arxiv_2401_08137.TridiagonalReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Defs.Basic

/-!
# Genuine-Carrier Counterexamples for Source Statement Discrepancies

This module constructs explicit genuine-carrier counterexamples on `Fin n → ℝ`, `Matrix (Fin n)
(Fin n) ℝ`, and concrete Baire spaces under standard Lean axioms, documenting why each hypothesis
adjustment recorded in `Papers/arxiv_2401_08137/README.md` for `arXiv:2401.08137v1` is
mathematically necessary:

1. `counterexample_omitted_superdiag_gauge` (`main.tex` Sec 1 L159 & Sec 5.1 L1398–1428):
   omitting `i = 0` from the superdiagonal sign condition breaks sign-gauge reduction.
2. `counterexample_inverse_omegaTransitive_baire` (`main.tex` Sec 2.1 L304–306):
   a non-second-countable Baire space with `IsOmegaTransitive ⇑T` and `¬ IsOmegaTransitive ⇑T.symm`.
3. `counterexample_cor3_2_constant_bound` (`main.tex` Sec 3 L421):
   distinct bounded solutions on `Fin 3 → ℝ` with constant `sigma = 3 = tildeN 3 > 3 - 1`.
4. `counterexample_lemma3_6_q_zero`, `counterexample_lemma3_6_printedStratum_q_one`
   (`main.tex` Sec 3 L549–616): `activeZeroSet = ∅` when `q = 0`, and disjoint active zero sets
   `{1}`, `{2}` for arbitrarily close vectors in `printedStratum 1 1` on `Fin 6 → ℝ`.
5. `counterexample_prop3_3_single_zero_wrap_sign`, `counterexample_prop3_3_converse_literal`
   (`main.tex` Sec 3 L436–448, L789, L858–861): wrap-around sign at `i = 0`, and an irreducible
   `2`-positive `3 × 3` matrix with `∏ prev + ∏ next = 0` satisfying sign-variation finiteness and
   strict drop on `(-1, 1)` while escaping `zeroCountStratum 1 2` immediately.
6. `counterexample_thm5_1_unbalanced_domain` (`main.tex` Sec 5.2 L1442–1448):
   finite-time forward exit from an unbalanced open convex half-space containing `closedBall 0 1`.
7. `counterexample_tridiagonal_distinct_edges` (`main.tex` Sec 5.3 L1457):
   a `4 × 4` `2`-cooperative matrix with two distinct-edge superdiagonal zeros that admits no
   permutation and nonzero diagonal scaling to `IsTridiagonalMetzlerMatrix`.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Matrix Set Topology

section Helpers

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
private lemma fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
private lemma fin6_cases :
    ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide

private lemma cprev3 : ODE.cyclicPrev (0 : Fin 3) = 2 ∧ ODE.cyclicPrev (1 : Fin 3) = 0 ∧
    ODE.cyclicPrev (2 : Fin 3) = 1 := by decide

private lemma cnext3 : ODE.cyclicNext (0 : Fin 3) = 1 ∧ ODE.cyclicNext (1 : Fin 3) = 2 ∧
    ODE.cyclicNext (2 : Fin 3) = 0 := by decide

private lemma cprev6 :
    ODE.cyclicPrev (0 : Fin 6) = 5 ∧ ODE.cyclicPrev (1 : Fin 6) = 0 ∧
    ODE.cyclicPrev (2 : Fin 6) = 1 ∧ ODE.cyclicPrev (3 : Fin 6) = 2 ∧
    ODE.cyclicPrev (4 : Fin 6) = 3 ∧ ODE.cyclicPrev (5 : Fin 6) = 4 := by decide

private lemma partialDeriv_constMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    partialDeriv (fun _ y ↦ A.mulVec y) t x i j = A i j := by
  let ℓ : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin n, A i k • ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) k
  have hfd : HasFDerivAt (fun y : Fin n → ℝ ↦ A.mulVec y i) ℓ x := by
    simp only [Matrix.mulVec, dotProduct, ℓ]
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) k).hasFDerivAt
        (x := x)).const_mul (A i k)
  rw [partialDeriv_eq_of_hasFDerivAt_coord hfd j]; simp [ℓ, Pi.single_apply]

private lemma contDiff_uncurry_constMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 1 (Function.uncurry fun (_ : ℝ) (y : Fin n → ℝ) ↦ A.mulVec y) := by
  rw [contDiff_pi]; intro i; simp only [Function.uncurry, Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).comp contDiff_snd)

private lemma differentiableAt_constMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ A.mulVec y) x := by
  rw [differentiableAt_pi]; intro i; simp only [Matrix.mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_apply k x).const_mul (A i k)

private lemma tildeN_three : tildeN 3 = 3 := by
  rw [tildeN_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨1, rfl⟩ h]

private lemma tildeN_six : tildeN 6 = 5 := by
  rw [tildeN_def, ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega]

end Helpers

/-! ### 1. Omitted superdiagonal sign condition and sign-gauge reduction -/

section OmittedSuperdiagGauge

/-- On `Fin 3 → ℝ`, omitting `i = 0` from the superdiagonal sign condition allows `δ = ![1, -1, 1]`
and `f(t, x) = A x` whose gauge transform has `partialDeriv (gaugeTransformField δ f) 0 0 0 1 < 0`
and fails `IsSimpleCyclicFeedbackField` on `Set.univ`. -/
theorem counterexample_omitted_superdiag_gauge :
    let δ : Fin 3 → ℝ := ![1, -1, 1]
    let A : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 1], ![-1, 0, 0], ![0, 1, 0]]
    let f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ x ↦ A.mulVec x
    (∀ i : Fin 3, δ i = 1 ∨ δ i = -1) ∧
    ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Set.univ) ∧
    (∀ t : ℝ, ∀ x : Fin 3 → ℝ, f (t + 1) x = f t x) ∧
    (∀ t : ℝ, ∀ x : Fin 3 → ℝ, ∀ i j : Fin 3,
      j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i → partialDeriv f t x i j = 0) ∧
    (∀ t : ℝ, ∀ x : Fin 3 → ℝ, ∀ i : Fin 3, 0 < δ i * partialDeriv f t x i (ODE.cyclicPrev i)) ∧
    (∀ t : ℝ, ∀ x : Fin 3 → ℝ, ∀ i : Fin 3, i ≠ 0 →
      0 ≤ δ (ODE.cyclicNext i) * partialDeriv f t x i (ODE.cyclicNext i)) ∧
    partialDeriv (gaugeTransformField δ f) 0 0 0 1 < 0 ∧
    ¬ IsSimpleCyclicFeedbackField Set.univ 1 (feedbackProduct δ) (gaugeTransformField δ f) := by
  intro δ A f
  have hδ : ∀ i : Fin 3, δ i = 1 ∨ δ i = -1 := fun i ↦ by fin_cases i <;> simp [δ]
  have hpd_g : partialDeriv (gaugeTransformField δ f) 0 0 0 1 = -1 := by
    rw [partialDeriv_gaugeTransformField hδ (differentiableAt_constMatrix A _),
      partialDeriv_constMatrix, gaugeWeight_zero,
      gaugeWeight_eq_mul_prev δ (i := 1) (by decide), cprev3.2.1, gaugeWeight_zero]
    norm_num [δ, A]
  refine ⟨hδ, (contDiff_uncurry_constMatrix A).contDiffOn, fun _ _ ↦ rfl, ?_, ?_, ?_,
    by linarith [hpd_g], ?_⟩
  · intro t x i j hij hprev hnext
    fin_cases i <;> fin_cases j <;> simp_all [ODE.cyclicPrev_def, ODE.cyclicNext_def]
  · intro t x i; rw [partialDeriv_constMatrix]
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [δ, A, cprev3.1, cprev3.2.1, cprev3.2.2]
  · intro t x i hi0; rw [partialDeriv_constMatrix]
    rcases fin3_cases i with rfl | rfl | rfl
    · exact absurd rfl hi0
    · simp [δ, A, cnext3.2.1]
    · simp [δ, A, cnext3.2.2]
  · intro hsimple
    have hcyc := (isSimpleCyclicFeedbackField_iff.mp hsimple).2
    have hnext := (isCyclicFeedbackField_iff.mp hcyc).2.2.2.2.2.2.2.2.2 0 0 (Set.mem_univ _) 0
    rw [cnext3.1, simpleSign_of_ne_zero _ (by decide), one_mul, hpd_g] at hnext; linarith

end OmittedSuperdiagGauge

/-! ### 2. Inverse omega-transitivity failure on non-second-countable Baire spaces -/

section BaireOmegaCounterexample

private structure BaireOmegaSpace where
  val : ℤ ⊕ Set ℕ

private def baireInl (k : ℤ) : BaireOmegaSpace := ⟨Sum.inl k⟩
private def baireInr (A : Set ℕ) : BaireOmegaSpace := ⟨Sum.inr A⟩

private lemma exists_set_nat_notMem_of_countable {C : Set (Set ℕ)} (hC : C.Countable) :
    ∃ A : Set ℕ, A ∉ C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Set.notMem_empty ∅⟩
  · obtain ⟨e, he⟩ := (Set.countable_iff_exists_surjective hne).mp hC
    refine ⟨{n : ℕ | n ∉ (e n).1}, fun hD ↦ ?_⟩
    obtain ⟨n, hn⟩ := he ⟨{n : ℕ | n ∉ (e n).1}, hD⟩
    have hiff : n ∈ {m : ℕ | m ∉ (e m).1} ↔ n ∉ (e n).1 := Iff.rfl
    rw [congrArg Subtype.val hn] at hiff; tauto

private def baireIsOpen (U : Set BaireOmegaSpace) : Prop :=
  U = ∅ ∨ ((∃ M : ℤ, ∀ k ≥ M, baireInl k ∈ U) ∧ {A : Set ℕ | baireInr A ∉ U}.Countable)

private instance instTopologicalSpaceBaireOmegaSpace : TopologicalSpace BaireOmegaSpace where
  IsOpen := baireIsOpen
  isOpen_univ := Or.inr ⟨⟨0, fun _ _ ↦ Set.mem_univ _⟩, by simp⟩
  isOpen_inter U V hU hV := by
    rcases hU with rfl | ⟨⟨M₁, hM₁⟩, hC₁⟩
    · exact Or.inl (Set.empty_inter V)
    · rcases hV with rfl | ⟨⟨M₂, hM₂⟩, hC₂⟩
      · exact Or.inl (Set.inter_empty U)
      · refine Or.inr ⟨⟨max M₁ M₂, fun k hk ↦ ⟨hM₁ k (le_of_max_le_left hk),
          hM₂ k (le_of_max_le_right hk)⟩⟩, (hC₁.union hC₂).mono fun A hA ↦ ?_⟩
        change baireInr A ∉ U ∩ V at hA; rwa [Set.mem_inter_iff, not_and_or] at hA
  isOpen_sUnion S hS := by
    by_cases hne : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U₀, hU₀S, hU₀_ne⟩ := hne
      rcases (hS U₀ hU₀S).resolve_left hU₀_ne with ⟨⟨M, hM⟩, hC₀⟩
      refine Or.inr ⟨⟨M, fun k hk ↦ Set.mem_sUnion_of_mem (hM k hk) hU₀S⟩,
        hC₀.mono fun A hA ↦ ?_⟩
      intro hAU₀; exact hA (Set.mem_sUnion_of_mem hAU₀ hU₀S)
    · push Not at hne
      refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
      rcases Set.mem_sUnion.mp hx with ⟨U, hUS, hxU⟩
      exact Set.notMem_empty x (hne U hUS ▸ hxU)

private lemma isOpen_baireOmegaSpace_iff {U : Set BaireOmegaSpace} :
    IsOpen U ↔
      U = ∅ ∨ ((∃ M : ℤ, ∀ k ≥ M, baireInl k ∈ U) ∧ {A : Set ℕ | baireInr A ∉ U}.Countable) :=
  Iff.rfl

private instance instBaireSpaceBaireOmegaSpace : BaireSpace BaireOmegaSpace where
  baire_property f hf_open hf_dense := by
    rw [dense_iff_inter_open]; intro V hV_open hV_ne
    rcases (isOpen_baireOmegaSpace_iff.mp hV_open).resolve_left hV_ne.ne_empty with ⟨_, hCV⟩
    have hCf : ∀ n : ℕ, {A : Set ℕ | baireInr A ∉ f n}.Countable := fun n ↦ by
      have hfn_ne : (f n).Nonempty := by
        simpa using dense_iff_inter_open.mp (hf_dense n) Set.univ isOpen_univ ⟨baireInl 0, trivial⟩
      exact ((isOpen_baireOmegaSpace_iff.mp (hf_open n)).resolve_left hfn_ne.ne_empty).2
    obtain ⟨A, hA⟩ := exists_set_nat_notMem_of_countable (hCV.union (Set.countable_iUnion hCf))
    refine ⟨baireInr A, by by_contra hnot; exact hA (Or.inl hnot), Set.mem_iInter.mpr fun n ↦ ?_⟩
    by_contra hnot; exact hA (Or.inr (Set.mem_iUnion.mpr ⟨n, hnot⟩))

private def baireShiftFun : BaireOmegaSpace → BaireOmegaSpace
  | ⟨Sum.inl k⟩ => baireInl (k + 1) | ⟨Sum.inr A⟩ => baireInr A

private def baireUnshiftFun : BaireOmegaSpace → BaireOmegaSpace
  | ⟨Sum.inl k⟩ => baireInl (k - 1) | ⟨Sum.inr A⟩ => baireInr A

private def baireShiftHomeomorph : BaireOmegaSpace ≃ₜ BaireOmegaSpace where
  toFun := baireShiftFun
  invFun := baireUnshiftFun
  left_inv := fun ⟨x⟩ ↦ by cases x <;> simp [baireShiftFun, baireUnshiftFun, baireInl, baireInr]
  right_inv := fun ⟨x⟩ ↦ by cases x <;> simp [baireShiftFun, baireUnshiftFun, baireInl, baireInr]
  continuous_toFun := continuous_def.mpr fun U hU ↦ by
    rcases isOpen_baireOmegaSpace_iff.mp hU with rfl | ⟨⟨M, hM⟩, hC⟩
    · exact isOpen_empty
    · exact isOpen_baireOmegaSpace_iff.mpr
        (Or.inr ⟨⟨M - 1, fun k hk ↦ hM (k + 1) (by omega)⟩, by simpa [baireShiftFun, baireInr]⟩)
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    rcases isOpen_baireOmegaSpace_iff.mp hU with rfl | ⟨⟨M, hM⟩, hC⟩
    · exact isOpen_empty
    · exact isOpen_baireOmegaSpace_iff.mpr
        (Or.inr ⟨⟨M + 1, fun k hk ↦ hM (k - 1) (by omega)⟩, by simpa [baireUnshiftFun, baireInr]⟩)

private lemma baireShift_iterate_inl (n : ℕ) :
    (⇑baireShiftHomeomorph)^[n] (baireInl 0) = baireInl (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change baireInl ((n : ℤ) + 1) = baireInl ((n + 1 : ℕ) : ℤ); push_cast; rfl

private lemma baireUnshift_iterate_inl (k₀ : ℤ) (n : ℕ) :
    (⇑baireShiftHomeomorph.symm)^[n] (baireInl k₀) = baireInl (k₀ - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change baireInl (k₀ - (n : ℤ) - 1) = baireInl (k₀ - ((n + 1 : ℕ) : ℤ)); congr 1; omega

private lemma baireUnshift_iterate_inr (A₀ : Set ℕ) (n : ℕ) :
    (⇑baireShiftHomeomorph.symm)^[n] (baireInr A₀) = baireInr A₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- There exists a topological Baire space `X` and a self-homeomorphism `T : X ≃ₜ X` such that
`IsOmegaTransitive ⇑T` holds whereas `¬ IsOmegaTransitive ⇑T.symm`, showing that
`[SecondCountableTopology X]` cannot be omitted from `isOmegaTransitive_symm_iff`. -/
theorem counterexample_inverse_omegaTransitive_baire :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : BaireSpace X) (T : X ≃ₜ X),
      IsOmegaTransitive ⇑T ∧ ¬ IsOmegaTransitive ⇑T.symm := by
  refine ⟨BaireOmegaSpace, instTopologicalSpaceBaireOmegaSpace, instBaireSpaceBaireOmegaSpace,
    baireShiftHomeomorph, ?_, ?_⟩
  · rw [isOmegaTransitive_iff]; refine ⟨baireInl 0, ?_⟩
    rw [Dynamics.discreteOmegaLimit_eq_iInter_closure]
    refine Set.eq_univ_iff_forall.mpr fun y ↦ Set.mem_iInter.mpr fun N ↦ mem_closure_iff.mpr ?_
    intro U hU hyU
    have hU_ne : U ≠ ∅ := fun h ↦ Set.notMem_empty y (h ▸ hyU)
    obtain ⟨M, hM⟩ := ((isOpen_baireOmegaSpace_iff.mp hU).resolve_left hU_ne).1
    let m : ℕ := max N (Int.toNat M)
    exact ⟨baireInl (m : ℤ), hM (m : ℤ) (by omega), m, le_max_left N _, baireShift_iterate_inl m⟩
  · rw [isOmegaTransitive_iff]; rintro ⟨⟨k₀ | A₀⟩, hx⟩
    · let U₀ : Set BaireOmegaSpace := {z | ∀ k : ℤ, z = baireInl k → k₀ + 1 ≤ k}
      have hU₀_open : IsOpen U₀ := isOpen_baireOmegaSpace_iff.mpr
        (Or.inr ⟨⟨k₀ + 1, fun k hk j hj ↦ by
          have := Sum.inl.inj (congrArg BaireOmegaSpace.val hj); omega⟩,
          Set.countable_empty.mono fun A hnot ↦
            (hnot fun k hk ↦ by cases congrArg BaireOmegaSpace.val hk).elim⟩)
      have huniv : baireInl (k₀ + 1) ∈
          Dynamics.discreteOmegaLimit (⇑baireShiftHomeomorph.symm) ⟨Sum.inl k₀⟩ := by
        rw [hx]; trivial
      rw [Dynamics.discreteOmegaLimit_eq_iInter_closure] at huniv
      obtain ⟨z, hzU₀, n, _, hzn⟩ := mem_closure_iff.mp (Set.mem_iInter.mp huniv 0) U₀ hU₀_open
        (fun k hk ↦ by have := Sum.inl.inj (congrArg BaireOmegaSpace.val hk); omega)
      change (⇑baireShiftHomeomorph.symm)^[n] (baireInl k₀) = z at hzn
      rw [baireUnshift_iterate_inl] at hzn; have := hzU₀ (k₀ - n) hzn.symm; omega
    · let A₁ : Set ℕ := {m : ℕ | m ∉ A₀}
      have hA₁_ne : A₁ ≠ A₀ := fun h ↦ by
        have h0 : (0 ∉ A₀) ↔ (0 ∈ A₀) := by change 0 ∈ A₁ ↔ 0 ∈ A₀; rw [h]
        tauto
      let U₁ : Set BaireOmegaSpace := {baireInr A₀}ᶜ
      have hU₁_open : IsOpen U₁ := isOpen_baireOmegaSpace_iff.mpr
        (Or.inr ⟨⟨0, fun k _ hk ↦ by cases congrArg BaireOmegaSpace.val hk⟩,
          (Set.countable_singleton A₀).mono fun A hA ↦ by
            have heq : baireInr A = baireInr A₀ := by by_contra hne; exact hA hne
            exact Sum.inr.inj (congrArg BaireOmegaSpace.val heq)⟩)
      have huniv : baireInr A₁ ∈
          Dynamics.discreteOmegaLimit (⇑baireShiftHomeomorph.symm) ⟨Sum.inr A₀⟩ := by
        rw [hx]; trivial
      rw [Dynamics.discreteOmegaLimit_eq_iInter_closure] at huniv
      obtain ⟨z, hzU₁, n, _, hzn⟩ := mem_closure_iff.mp (Set.mem_iInter.mp huniv 0) U₁ hU₁_open
        (fun h ↦ hA₁_ne (Sum.inr.inj (congrArg BaireOmegaSpace.val h)))
      change (⇑baireShiftHomeomorph.symm)^[n] (baireInr A₀) = z at hzn
      rw [baireUnshift_iterate_inr] at hzn; exact hzU₁ hzn.symm

end BaireOmegaCounterexample

/-! ### 3. Asymptotic sign-variation upper bound in `n = 3` -/

section Cor32ConstantBound

private lemma alternating_finThree_mem_nonZeroSet :
    (![1, -1, 1] : Fin 3 → ℝ) ∈ nonZeroSet :=
  mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num

private lemma sigma_alternating_finThree : sigma (![1, -1, 1] : Fin 3 → ℝ) = 3 := by
  rw [sigma_eq_card_le_zero_of_mem_nonZeroSet alternating_finThree_mem_nonZeroSet]
  have huniv : (Finset.univ.filter fun i : Fin 3 ↦ feedbackSign i * (![1, -1, 1] : Fin 3 → ℝ) i *
      (![1, -1, 1] : Fin 3 → ℝ) (ODE.cyclicPrev i) ≤ 0) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [feedbackSign_def, cprev3.1, cprev3.2.1, cprev3.2.2]
  rw [huniv]; decide

/-- On `Fin 3 → ℝ`, the `1`-periodic negative cyclic feedback field `f(t, x) = A x` with
`A = ![![1, 0, -1], ![1, 1, 0], ![0, 1, 1]]` admits distinct bounded equilibrium solutions
`φ₁(t) = ![1, -1, 1]` and `φ₂(t) = 0` with `sigma (φ₁ t - φ₂ t) = 3 = tildeN 3 > 3 - 1`. -/
theorem counterexample_cor3_2_constant_bound :
    let A : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, -1], ![1, 1, 0], ![0, 1, 1]]
    let f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ x ↦ A.mulVec x
    let φ₁ : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, -1, 1]
    let φ₂ : ℝ → Fin 3 → ℝ := fun _ ↦ 0
    IsSimpleCyclicFeedbackField Set.univ 1 (-1) f ∧ φ₁ ≠ φ₂ ∧
    Bornology.IsBounded (Set.range φ₁) ∧ Bornology.IsBounded (Set.range φ₂) ∧
    (∀ t : ℝ, HasDerivAt φ₁ (f t (φ₁ t)) t) ∧ (∀ t : ℝ, HasDerivAt φ₂ (f t (φ₂ t)) t) ∧
    (∀ t : ℝ, φ₁ t - φ₂ t ∈ lambdaSet) ∧ (∀ t : ℝ, sigma (φ₁ t - φ₂ t) = 3) ∧
    tildeN 3 = 3 := by
  intro A f φ₁ φ₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tildeN_three⟩
  · refine isSimpleCyclicFeedbackField_iff.mpr ⟨Or.inr rfl, isCyclicFeedbackField_iff.mpr
      ⟨one_pos, isOpen_univ, convex_univ, Set.univ_nonempty,
        fun i ↦ by fin_cases i <;> simp [simpleSign_def],
        (contDiff_uncurry_constMatrix A).contDiffOn, fun _ _ _ ↦ rfl, ?_, ?_, ?_⟩⟩
    · intro t x _ i j hij hprev hnext
      fin_cases i <;> fin_cases j <;> simp_all [ODE.cyclicPrev_def, ODE.cyclicNext_def]
    · intro t x _ i; rw [partialDeriv_constMatrix]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [simpleSign_def, A, cprev3.1, cprev3.2.1, cprev3.2.2]
    · intro t x _ i; rw [partialDeriv_constMatrix]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [simpleSign_def, A, cnext3.1, cnext3.2.1, cnext3.2.2]
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [φ₁, φ₂] at h0
  · exact (Set.finite_singleton (![1, -1, 1] : Fin 3 → ℝ)).isBounded.subset
      fun _ ⟨_, ht⟩ ↦ ht ▸ rfl
  · exact (Set.finite_singleton (0 : Fin 3 → ℝ)).isBounded.subset fun _ ⟨_, ht⟩ ↦ ht ▸ rfl
  · intro t
    have hker : A.mulVec (![1, -1, 1] : Fin 3 → ℝ) = 0 := by
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simpa [f, φ₁, hker] using hasDerivAt_const t (![1, -1, 1] : Fin 3 → ℝ)
  · intro t; simpa [f, φ₂] using hasDerivAt_const t (0 : Fin 3 → ℝ)
  · intro t; simpa [φ₁, φ₂] using nonZeroSet_subset_lambdaSet alternating_finThree_mem_nonZeroSet
  · intro t; simpa [φ₁, φ₂] using sigma_alternating_finThree

end Cor32ConstantBound

/-! ### 4. Active zero-set counterexamples for `q = 0` and `printedStratum 1 1` -/

section ActiveZeroCounterexamples

/-- On `Fin 3 → ℝ`, `h = 1` lies in the section range `{1, ..., tildeN 3 - 2}`, `q = 0` lies
in `{0, ..., tildeN 3 - 1 - 1}`, and `x = ![1, 1, 1]` lies in `zeroCountStratum 1 0` and
`printedStratum 1 0`, yet `activeZeroSet x = ∅`, so `activeZeroSet x ∩ activeZeroSet x'` is
empty for every `x'`. -/
theorem counterexample_lemma3_6_q_zero :
    let x : Fin 3 → ℝ := ![1, 1, 1]
    Odd (1 : ℕ) ∧ 1 ≤ tildeN 3 - 2 ∧ 0 ≤ tildeN 3 - 1 - 1 ∧
    x ∈ zeroCountStratum 1 0 ∧ x ∈ printedStratum 1 0 ∧ activeZeroSet x = ∅ ∧
    ∀ x' : Fin 3 → ℝ, ¬ (activeZeroSet x ∩ activeZeroSet x').Nonempty := by
  intro x
  have hx_O : x ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_lam : x ∈ lambdaSet := nonZeroSet_subset_lambdaSet hx_O
  have hx_min : x ∈ minStratum 1 := mem_minStratum_iff.mpr ⟨ne_zero_of_mem_lambdaSet hx_lam, by
    rw [sigmaMin_eq_sigma_of_mem_lambdaSet hx_lam]; exact sigma_ones_finThree⟩
  have hx_int : x ∈ interior (minStratum 1) := (mem_interior_minStratum_iff hx_min).mpr hx_lam
  have hact_empty : activeZeroSet x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦
    (mem_nonZeroSet_iff.mp hx_O i) (mem_activeZeroSet_iff.mp hi).2.1
  refine ⟨odd_one, by rw [tildeN_three], Nat.zero_le _, ?_, ?_, hact_empty, fun x' hne ↦ ?_⟩
  · rwa [zeroCountStratum_zero]
  · rwa [printedStratum_zero]
  · rw [hact_empty, Set.empty_inter] at hne; exact Set.not_nonempty_empty hne

private lemma sigma_finSix_witness_one : sigma (![1, 1, 1, -1, -1, -1] : Fin 6 → ℝ) = 1 := by
  let y : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]
  have hy_O : y ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [y]
  rw [sigma_eq_card_le_zero_of_mem_nonZeroSet hy_O]
  have hfilt : (Finset.univ.filter fun i : Fin 6 ↦
      feedbackSign i * y i * y (ODE.cyclicPrev i) ≤ 0) = {3} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [y, feedbackSign_def, cprev6.1, cprev6.2.1, cprev6.2.2.1, cprev6.2.2.2.1,
        cprev6.2.2.2.2.1, cprev6.2.2.2.2.2]
  rw [hfilt, Finset.card_singleton]

private lemma sigma_finSix_witness_three : sigma (![1, -1, 1, -1, -1, -1] : Fin 6 → ℝ) = 3 := by
  let y : Fin 6 → ℝ := ![1, -1, 1, -1, -1, -1]
  have hy_O : y ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [y]
  rw [sigma_eq_card_le_zero_of_mem_nonZeroSet hy_O]
  have hfilt : (Finset.univ.filter fun i : Fin 6 ↦
      feedbackSign i * y i * y (ODE.cyclicPrev i) ≤ 0) = {1, 2, 3} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [y, feedbackSign_def, cprev6.1, cprev6.2.1, cprev6.2.2.1, cprev6.2.2.2.1,
        cprev6.2.2.2.2.1, cprev6.2.2.2.2.2]
  rw [hfilt]; decide

private lemma printedStratum_finSix_one_one :
    printedStratum (n := 6) 1 1 =
      {x ∈ minStratum 1 | (∀ p < 1, x ∉ printedStratum 1 p) ∧
        ∀ i : Fin 6, (∀ m ≤ 1, x (cyclicAdd i m) = 0) →
          if i.val + 1 + 2 ≤ 6 then x (ODE.cyclicPrev i) * x (cyclicAdd i (1 + 1)) < 0
          else 0 < x (ODE.cyclicPrev i) * x (cyclicAdd i (1 + 1))} := by
  rw [printedStratum_def, tildeN_six]; simp

/-- On `Fin 6 → ℝ`, `x = ![1, 0, 0, -1, -1, -1]` satisfies `x ∈ printedStratum 1 1`
(`sigmaMin x = 1`, `sigmaMax x = 3`, `zeroCount x = 2`, hence `x ∉ zeroCountStratum 1 1`) with
`activeZeroSet x = {1}`, yet every open ball `Metric.ball x r` (`r > 0`) contains a point
`x' ∈ printedStratum 1 1` with `activeZeroSet x' = {2}` and disjoint active zero sets. -/
theorem counterexample_lemma3_6_printedStratum_q_one :
    let x : Fin 6 → ℝ := ![1, 0, 0, -1, -1, -1]
    x ∈ printedStratum 1 1 ∧ sigmaMin x = 1 ∧ sigmaMax x = 3 ∧ zeroCount x = 2 ∧
    x ∉ zeroCountStratum 1 1 ∧ activeZeroSet x = {1} ∧
    ∀ r > 0, ∃ x' ∈ Metric.ball x r ∩ printedStratum 1 1,
      activeZeroSet x' = {2} ∧ activeZeroSet x ∩ activeZeroSet x' = ∅ := by
  intro x
  have hx_nz : x ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [x] at h0
  let y₁ : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]
  have hy₁_O : y₁ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [y₁]
  have hy₁_pres : PreservesNonzeroSigns x y₁ :=
    preservesNonzeroSigns_iff.mpr fun j hj ↦ by fin_cases j <;> simp_all [x, y₁]
  have hmin_x : sigmaMin x = 1 := le_antisymm
    (sigmaMin_eq_sInf_preservesNonzeroSigns x ▸
      Nat.sInf_le ⟨y₁, ⟨hy₁_O, hy₁_pres⟩, sigma_finSix_witness_one⟩)
    (one_le_sigmaMin x)
  let y₂ : Fin 6 → ℝ := ![1, -1, 1, -1, -1, -1]
  have hy₂_O : y₂ ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [y₂]
  have hy₂_pres : PreservesNonzeroSigns x y₂ :=
    preservesNonzeroSigns_iff.mpr fun j hj ↦ by fin_cases j <;> simp_all [x, y₂]
  have hle3 : ∀ k ∈ ((fun y ↦ sigma y) '' {y ∈ nonZeroSet | PreservesNonzeroSigns x y}),
      k ≤ 3 := by
    rintro _ ⟨y, ⟨hy_O, hy_p⟩, rfl⟩; dsimp only; rw [sigma_eq_card_le_zero_of_mem_nonZeroSet hy_O]
    have hp0 : 0 < y 0 := by simpa [x] using hy_p.apply (j := 0) (by norm_num [x])
    have hp3 : y 3 < 0 := by
      have := hy_p.apply (j := 3) (by norm_num [x]); norm_num [x] at this; linarith
    have hp4 : y 4 < 0 := by
      have := hy_p.apply (j := 4) (by norm_num [x]); norm_num [x] at this; linarith
    have hp5 : y 5 < 0 := by
      have := hy_p.apply (j := 5) (by norm_num [x]); norm_num [x] at this; linarith
    have hsub : (Finset.univ.filter fun i : Fin 6 ↦
        feedbackSign i * y i * y (ODE.cyclicPrev i) ≤ 0) ⊆ {1, 2, 3} := by
      intro i hi; rw [Finset.mem_filter] at hi
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; rw [feedbackSign_zero, cprev6.1] at hi; nlinarith [hi.2]
      · decide
      · decide
      · decide
      · exfalso; rw [feedbackSign_of_ne_zero (by decide), cprev6.2.2.2.2.1] at hi; nlinarith [hi.2]
      · exfalso; rw [feedbackSign_of_ne_zero (by decide), cprev6.2.2.2.2.2] at hi; nlinarith [hi.2]
    exact (Finset.card_le_card hsub).trans (by decide)
  have hmax_x : sigmaMax x = 3 := by
    rw [sigmaMax_eq_sSup_preservesNonzeroSigns]
    have hmem3 : (3 : ℕ) ∈ (fun y ↦ sigma y) '' {y ∈ nonZeroSet | PreservesNonzeroSigns x y} :=
      ⟨y₂, ⟨hy₂_O, hy₂_pres⟩, sigma_finSix_witness_three⟩
    exact le_antisymm (csSup_le ⟨3, hmem3⟩ hle3) (le_csSup ⟨3, hle3⟩ hmem3)
  have hx_min : x ∈ minStratum 1 := mem_minStratum_iff.mpr ⟨hx_nz, hmin_x⟩
  have hx_not_lam : x ∉ lambdaSet := fun h ↦ by
    have := (mem_lambdaSet_iff_sigmaMin_eq_sigmaMax hx_nz).mp h; omega
  have hx_zc : zeroCount x = 2 := by
    rw [zeroCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 6 ↦ x i = 0) = {1, 2} := by
      ext i; fin_cases i <;> simp [x]
    rw [hfilt]; decide
  have hc12 : cyclicAdd (1 : Fin 6) 2 = 3 := by ext; simp
  have hc21 : cyclicAdd (2 : Fin 6) 1 = 3 := by ext; simp
  have hx_printed : x ∈ printedStratum 1 1 := by
    rw [printedStratum_finSix_one_one]
    refine ⟨hx_min, ⟨fun p hp hint ↦ ?_, fun i hm ↦ ?_⟩⟩
    · obtain rfl : p = 0 := by omega
      rw [printedStratum_zero] at hint
      exact hx_not_lam ((mem_interior_minStratum_iff hx_min).mp hint)
    · have hi0 := hm 0 (Nat.zero_le 1); have hi1 := hm 1 le_rfl
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [x, cyclicAdd_zero] at hi0
      · simp only [Fin.val_one, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, hc12, cprev6.2.1]
        norm_num [x]
      · rw [hc21] at hi1; norm_num [x] at hi1
      · simp [x, cyclicAdd_zero] at hi0
      · simp [x, cyclicAdd_zero] at hi0
      · simp [x, cyclicAdd_zero] at hi0
  have hx_act : activeZeroSet x = {1} := by
    ext i; rw [mem_activeZeroSet_iff, Set.mem_singleton_iff]
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [x, feedbackSign_def, cprev6.1, cprev6.2.1, cprev6.2.2.1, cprev6.2.2.2.1,
        cprev6.2.2.2.2.1, cprev6.2.2.2.2.2, show ODE.cyclicNext (1 : Fin 6) = 2 by decide]
  refine ⟨hx_printed, hmin_x, hmax_x, hx_zc, ?_, hx_act, fun r hr ↦ ?_⟩
  · rw [zeroCountStratum_of_pos 1 one_pos]; rintro ⟨_, hzc1⟩; omega
  · let δ : ℝ := min (r / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    let x' : Fin 6 → ℝ := ![1, -δ, 0, -1, -1, -1]
    have hx'_ball : x' ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i
      fin_cases i <;> simp [x, x', abs_of_pos hδ_pos, hr, hδ_lt_r]
    have hx'_nz : x' ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [x'] at h0
    have hx'_ne2 : ∀ j : Fin 6, j ≠ 2 → x' j ≠ 0 := fun j hj ↦ by
      fin_cases j <;> simp_all [x', hδ_pos.ne']
    have hx'_not_lam : x' ∉ lambdaSet := fun h ↦ by
      have hbad := mem_lambdaSet_iff.mp h 2 rfl
      rw [show ODE.cyclicNext (2 : Fin 6) = 3 by decide, cprev6.2.2.1,
        feedbackSign_of_ne_zero (by decide), feedbackSign_of_ne_zero (by decide)] at hbad
      norm_num [x'] at hbad; linarith
    have hx'_sz := single_zero_perturbation hx'_nz (i := (2 : Fin 6)) rfl hx'_ne2 hx'_not_lam
    let z₁ : Fin 6 → ℝ := ![1, -δ, -1, -1, -1, -1]
    have hz₁_O : z₁ ∈ nonZeroSet :=
      mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> simp [z₁, hδ_pos.ne']
    have hz₁_sig : sigma z₁ = 1 := by
      rw [sigma_eq_card_le_zero_of_mem_nonZeroSet hz₁_O]
      have hfilt : (Finset.univ.filter fun i : Fin 6 ↦
          feedbackSign i * z₁ i * z₁ (ODE.cyclicPrev i) ≤ 0) = {1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [feedbackSign_zero, cprev6.1]; simp [z₁]
        · rw [feedbackSign_of_ne_zero (by decide), cprev6.2.1]; simp [z₁, hδ_pos.le]
        · rw [feedbackSign_of_ne_zero (by decide), cprev6.2.2.1]; simp [z₁]; linarith
        · rw [feedbackSign_of_ne_zero (by decide), cprev6.2.2.2.1]; simp [z₁]
        · rw [feedbackSign_of_ne_zero (by decide), cprev6.2.2.2.2.1]; simp [z₁]
        · rw [feedbackSign_of_ne_zero (by decide), cprev6.2.2.2.2.2]; simp [z₁]
      rw [hfilt, Finset.card_singleton]
    have hz₁_min : sigma z₁ = sigmaMin x' := by
      refine (hx'_sz.2 z₁ (by norm_num [z₁]) fun j hj ↦ ?_).2.1.mpr ?_
      · rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num [x', z₁]
        · dsimp [x', z₁]; nlinarith [sq_pos_of_pos hδ_pos]
        · exact absurd rfl hj
        · norm_num [x', z₁]
        · norm_num [x', z₁]
        · norm_num [x', z₁]
      · rw [cprev6.2.2.1, feedbackSign_of_ne_zero (by decide)]; norm_num [x', z₁]; exact hδ_pos
    have hx'_min : x' ∈ minStratum 1 :=
      mem_minStratum_iff.mpr ⟨hx'_nz, hz₁_min.symm.trans hz₁_sig⟩
    have hx'_printed : x' ∈ printedStratum 1 1 := by
      rw [printedStratum_finSix_one_one]
      refine ⟨hx'_min, ⟨fun p hp hint ↦ ?_, fun i hm ↦ ?_⟩⟩
      · obtain rfl : p = 0 := by omega
        rw [printedStratum_zero] at hint
        exact hx'_not_lam ((mem_interior_minStratum_iff hx'_min).mp hint)
      · have hi0 := hm 0 (Nat.zero_le 1); have hi1 := hm 1 le_rfl; rw [cyclicAdd_zero] at hi0
        by_cases hi2 : i = 2
        · subst hi2; rw [hc21] at hi1; norm_num [x'] at hi1
        · exact absurd hi0 (hx'_ne2 i hi2)
    have hx'_act : activeZeroSet x' = {2} := by
      ext i; rw [mem_activeZeroSet_iff, Set.mem_singleton_iff]
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [x']
      · simp [x', hδ_pos.ne']
      · rw [feedbackSign_of_ne_zero (by decide), feedbackSign_of_ne_zero (by decide), cprev6.2.2.1,
          show ODE.cyclicNext (2 : Fin 6) = 3 by decide]; simp [x', hδ_pos.ne', hδ_pos.le]
      · simp [x']
      · simp [x']
      · simp [x']
    refine ⟨x', ⟨hx'_ball, hx'_printed⟩, hx'_act, ?_⟩
    rw [hx_act, hx'_act]; ext i
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h12⟩; exact absurd h12 (by decide)

end ActiveZeroCounterexamples

/-! ### 5. Single-zero wrap-around sign and literal converse monotonicity failure -/

section Prop33Counterexamples

/-- On `Fin 3 → ℝ`, `x = ![0, 1, 1]` has its sole zero at `0` and satisfies
`0 < x (cyclicPrev 0) * x (cyclicNext 0)`, yet `x ∈ lambdaSet` with
`sigmaMin x = 1 = sigmaMax x = sigma x`. -/
theorem counterexample_prop3_3_single_zero_wrap_sign :
    let x : Fin 3 → ℝ := ![0, 1, 1]
    x 0 = 0 ∧ (∀ j : Fin 3, j ≠ 0 → x j ≠ 0) ∧
    0 < x (ODE.cyclicPrev 0) * x (ODE.cyclicNext 0) ∧
    x ∈ lambdaSet ∧ sigmaMin x = 1 ∧ sigmaMax x = 1 ∧ sigma x = 1 := by
  intro x
  have hx_lam : x ∈ lambdaSet := mem_lambdaSet_iff.mpr fun i hi ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [feedbackSign_zero, cnext3.1, cprev3.1, feedbackSign_of_ne_zero (by decide)]; norm_num [x]
    · norm_num [x] at hi
    · norm_num [x] at hi
  have hsig : sigma x = 1 := by
    rw [sigma_def]
    have h1 : (Finset.univ.filter fun i : Fin 3 ↦
        feedbackSign i * x i * x (ODE.cyclicPrev i) < 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _
      rcases fin3_cases i with rfl | rfl | rfl
      · simp [x]
      · rw [cprev3.2.1]; simp [x]
      · rw [cprev3.2.2, feedbackSign_of_ne_zero (by decide)]; norm_num [x]
    have h2 : (Finset.univ.filter fun i : Fin 3 ↦ x i = 0) = {0} := by
      ext i; fin_cases i <;> simp [x]
    rw [h1, h2, Finset.card_empty, Finset.card_singleton, zero_add]
  refine ⟨rfl, fun j hj ↦ by fin_cases j <;> simp_all [x], by rw [cprev3.1, cnext3.1]; norm_num [x],
    hx_lam, by rw [sigmaMin_eq_sigma_of_mem_lambdaSet hx_lam, hsig],
    by rw [sigmaMax_eq_sigma_of_mem_lambdaSet hx_lam, hsig], hsig⟩

private def converseMatrix : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, -1], ![0, 0, 1], ![-1, 1, 0]]

private lemma const_on_Ioo_of_hasDerivAt_zero {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 t) : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, g t = g 0 := by
  intro t ht
  have hcont : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) := fun s hs ↦
    (hg s hs).continuousAt.continuousWithinAt
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hsub : Set.Icc t 0 ⊆ Set.Ioo (-1 : ℝ) 1 := fun s hs ↦
      ⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩
    obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt (hcont.mono hsub)
      fun s hs ↦ hg s (hsub (Set.Ioo_subset_Icc_self hs))
    linarith [(div_eq_zero_iff.mp hc_eq.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
  · rfl
  · have hsub : Set.Icc 0 t ⊆ Set.Ioo (-1 : ℝ) 1 := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [ht.2, hs.2]⟩
    obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hgt (hcont.mono hsub)
      fun s hs ↦ hg s (hsub (Set.Ioo_subset_Icc_self hs))
    linarith [(div_eq_zero_iff.mp hc_eq.symm).resolve_right (sub_ne_zero.mpr hgt.ne')]

private lemma finite_quad_roots_of_ne_zero {a b c : ℝ} (hac : a ≠ 0 ∨ c ≠ 0) :
    {x : ℝ | a * x ^ 2 + b * x + c = 0}.Finite := by
  by_cases ha : a ≠ 0
  · by_cases hne : {x : ℝ | a * x ^ 2 + b * x + c = 0}.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      refine ({x₀, -x₀ - b / a} : Set ℝ).toFinite.subset fun x hx ↦ ?_
      have hdiff : (x - x₀) * (a * (x + x₀) + b) = 0 := by
        calc (x - x₀) * (a * (x + x₀) + b) = (a * x ^ 2 + b * x + c) - (a * x₀ ^ 2 + b * x₀ + c) :=
            by ring
          _ = 0 := by rw [hx, hx₀, sub_self]
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · refine Or.inr (Set.mem_singleton_iff.mpr ?_)
        have h3 : x + x₀ = -(b / a) := by rw [← neg_div]; exact eq_div_of_mul_eq ha (by linarith)
        linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  · push Not at ha; have hc : c ≠ 0 := hac.resolve_left (not_not.mpr ha)
    by_cases hb : b = 0
    · have hemp : {x : ℝ | a * x ^ 2 + b * x + c = 0} = ∅ := by ext x; simp [ha, hb, hc]
      rw [hemp]; exact Set.finite_empty
    · refine ({-c / b} : Set ℝ).toFinite.subset fun x hx ↦ Set.mem_singleton_iff.mpr ?_
      change a * x ^ 2 + b * x + c = 0 at hx; rw [ha, zero_mul, zero_add] at hx
      exact eq_div_of_mul_eq hb (by linarith)

private lemma finite_exp_lin_comb_zeros {a b c r : ℝ} (hr : r ≠ 0) (hac : a ≠ 0 ∨ c ≠ 0) :
    {t : ℝ | b + a * Real.exp (r * t) + c * Real.exp (-(r * t)) = 0}.Finite := by
  have hexp_inj : Function.Injective (fun t : ℝ ↦ Real.exp (r * t)) := fun t₁ t₂ h ↦
    mul_left_cancel₀ hr (Real.exp_injective h)
  refine ((finite_quad_roots_of_ne_zero (a := a) (b := b) (c := c) hac).preimage
    hexp_inj.injOn).subset fun t ht ↦ ?_
  change a * Real.exp (r * t) ^ 2 + b * Real.exp (r * t) + c = 0
  have ht0 : b + a * Real.exp (r * t) + c * Real.exp (-(r * t)) = 0 := ht
  have hexp_inv : Real.exp (-(r * t)) * Real.exp (r * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc a * Real.exp (r * t) ^ 2 + b * Real.exp (r * t) + c
      = (b + a * Real.exp (r * t) + c * Real.exp (-(r * t))) * Real.exp (r * t) +
        c * (1 - Real.exp (-(r * t)) * Real.exp (r * t)) := by ring
    _ = 0 := by rw [ht0, zero_mul, zero_add, hexp_inv, sub_self, mul_zero]

private lemma sigma_finThree_dichotomy {z : Fin 3 → ℝ} (hz : z ∈ nonZeroSet) :
    (0 < z 0 * z 2 ∧ z 0 * z 1 < 0 → sigma z = 3) ∧
    (z 0 * z 2 < 0 ∨ 0 < z 0 * z 1 → sigma z = 1) := by
  constructor
  · rintro ⟨h02, h01⟩
    have h12 : z 1 * z 2 < 0 := by
      have hsq : 0 < z 0 ^ 2 := sq_pos_of_ne_zero (mem_nonZeroSet_iff.mp hz 0)
      have hprod : z 0 ^ 2 * (z 1 * z 2) < 0 := by
        calc z 0 ^ 2 * (z 1 * z 2) = (z 0 * z 1) * (z 0 * z 2) := by ring
          _ < 0 := mul_neg_of_neg_of_pos h01 h02
      nlinarith
    rw [sigma_eq_card_le_zero_of_mem_nonZeroSet hz]
    have huniv : (Finset.univ.filter fun i : Fin 3 ↦
        feedbackSign i * z i * z (ODE.cyclicPrev i) ≤ 0) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases fin3_cases i with rfl | rfl | rfl
      · rw [feedbackSign_zero, cprev3.1]; linarith
      · rw [feedbackSign_of_ne_zero (by decide), cprev3.2.1]; linarith
      · rw [feedbackSign_of_ne_zero (by decide), cprev3.2.2]; linarith
    rw [huniv]; decide
  · intro hor
    have hz_lam : z ∈ lambdaSet := nonZeroSet_subset_lambdaSet hz
    have hodd : Odd (sigma z) := odd_sigma_of_mem_lambdaSet hz_lam
    have hge1 : 1 ≤ sigma z := one_le_sigma_of_mem_lambdaSet hz_lam
    have hlt3 : sigma z < 3 := by
      rw [sigma_eq_card_le_zero_of_mem_nonZeroSet hz]
      rcases hor with h02 | h01
      · refine (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦ ?_)).trans_eq
          (by decide)
        have hmem0 : (0 : Fin 3) ∈ Finset.univ.filter fun i : Fin 3 ↦
            feedbackSign i * z i * z (ODE.cyclicPrev i) ≤ 0 := by
          rw [huniv]; exact Finset.mem_univ 0
        rw [Finset.mem_filter, feedbackSign_zero, cprev3.1] at hmem0; linarith [hmem0.2]
      · refine (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦ ?_)).trans_eq
          (by decide)
        have hmem1 : (1 : Fin 3) ∈ Finset.univ.filter fun i : Fin 3 ↦
            feedbackSign i * z i * z (ODE.cyclicPrev i) ≤ 0 := by
          rw [huniv]; exact Finset.mem_univ 1
        rw [Finset.mem_filter, feedbackSign_of_ne_zero (by decide), cprev3.2.1] at hmem1
        linarith [hmem1.2]
    rcases hodd with ⟨k, hk⟩; omega

private def hasTwoSidedSign (g : ℝ → ℝ) (t₀ sL sR : ℝ) : Prop :=
  ∃ δ > 0, (∀ t ∈ Set.Ioo (t₀ - δ) t₀, 0 < sL * g t) ∧ (∀ t ∈ Set.Ioo t₀ (t₀ + δ), 0 < sR * g t)

private lemma hasTwoSidedSign_const {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousAt g t₀) (hne : g t₀ ≠ 0) : hasTwoSidedSign g t₀ (g t₀) (g t₀) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_const.mul hg).eventually (Ioi_mem_nhds (mul_self_pos.mpr hne)))
  refine ⟨δ, hδ, fun t ht ↦ hball ?_, fun t ht ↦ hball ?_⟩ <;>
    (rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])

private lemma hasTwoSidedSign_deriv {g : ℝ → ℝ} {t₀ d : ℝ}
    (hg0 : g t₀ = 0) (hd : HasDerivAt g d t₀) (hd_ne : d ≠ 0) :
    hasTwoSidedSign g t₀ (-d) d := by
  have hslope : Tendsto (fun t ↦ d * slope g t₀ t) (𝓝[≠] t₀) (𝓝 (d * d)) :=
    tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.mp hd)
  obtain ⟨U, hU_open, ht₀U, hU_sub⟩ :=
    mem_nhdsWithin.mp (hslope.eventually (Ioi_mem_nhds (mul_self_pos.mpr hd_ne)))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀U
  refine ⟨δ, hδ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hgt : 0 < d * slope g t₀ t := hU_sub ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]), ht.2.ne⟩
    rw [slope_def_field, hg0, sub_zero] at hgt
    have hneg : t - t₀ < 0 := sub_neg.mpr ht.2
    have hprod := mul_neg_of_pos_of_neg hgt hneg
    rw [mul_assoc, div_mul_cancel₀ _ hneg.ne] at hprod; linarith
  · have hgt : 0 < d * slope g t₀ t := hU_sub ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]), ht.1.ne'⟩
    rw [slope_def_field, hg0, sub_zero] at hgt
    have hpos : 0 < t - t₀ := sub_pos.mpr ht.1
    have hprod := mul_pos hgt hpos; rwa [mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hprod

private lemma hasTwoSidedSign_second_deriv {g h : ℝ → ℝ} {t₀ d : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (-1 : ℝ) 1) (hg0 : g t₀ = 0) (hh0 : h t₀ = 0)
    (hgh : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (h t) t)
    (hhd : HasDerivAt h d t₀) (hd_ne : d ≠ 0) : hasTwoSidedSign g t₀ d d := by
  obtain ⟨δ₁, hδ₁, hhL, hhR⟩ := hasTwoSidedSign_deriv hh0 hhd hd_ne
  let δ := min δ₁ (min (t₀ - (-1)) (1 - t₀))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
  have hd1 : δ ≤ δ₁ := min_le_left _ _
  have hsub_Ioo : ∀ s : ℝ, |s - t₀| < δ → s ∈ Set.Ioo (-1 : ℝ) 1 := fun s hs ↦ by
    have h1 := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsub : Set.Icc t t₀ ⊆ Set.Ioo (-1 : ℝ) 1 := fun s hs ↦
      hsub_Ioo s (by rw [abs_lt]; constructor <;> linarith [ht.1, hs.1, hs.2])
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g h ht.2
      (fun s hs ↦ (hgh s (hsub hs)).continuousAt.continuousWithinAt)
      fun s hs ↦ hgh s (hsub (Set.Ioo_subset_Icc_self hs))
    have hc_sign : 0 < -d * h c := hhL c ⟨by linarith [ht.1, hc.1, hd1], hc.2⟩
    have hpos_dt : 0 < t₀ - t := sub_pos.mpr ht.2
    have hmul := congrArg (fun z ↦ z * (t₀ - t)) hc_eq
    rw [hg0, zero_sub, div_mul_cancel₀ _ hpos_dt.ne'] at hmul
    calc 0 < (-d * h c) * (t₀ - t) := mul_pos hc_sign hpos_dt
      _ = -d * (h c * (t₀ - t)) := by ring
      _ = -d * (-g t) := by rw [hmul]
      _ = d * g t := by ring
  · have hsub : Set.Icc t₀ t ⊆ Set.Ioo (-1 : ℝ) 1 := fun s hs ↦
      hsub_Ioo s (by rw [abs_lt]; constructor <;> linarith [ht.2, hs.1, hs.2])
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g h ht.1
      (fun s hs ↦ (hgh s (hsub hs)).continuousAt.continuousWithinAt)
      fun s hs ↦ hgh s (hsub (Set.Ioo_subset_Icc_self hs))
    have hc_sign : 0 < d * h c := hhR c ⟨hc.1, by linarith [ht.2, hc.2, hd1]⟩
    have hpos_dt : 0 < t - t₀ := sub_pos.mpr ht.1
    have hmul := congrArg (fun z ↦ z * (t - t₀)) hc_eq
    rw [hg0, sub_zero, div_mul_cancel₀ _ hpos_dt.ne'] at hmul
    calc 0 < (d * h c) * (t - t₀) := mul_pos hc_sign hpos_dt
      _ = d * (h c * (t - t₀)) := by ring
      _ = d * g t := by rw [hmul]

private lemma mul_sign_transfer {a b x y : ℝ} (hx : 0 < a * x) (hy : 0 < b * y) :
    (0 < a * b → 0 < x * y) ∧ (a * b < 0 → x * y < 0) := by
  have hp : 0 < (a * b) * (x * y) := by
    have := mul_pos hx hy; linarith [show (a * x) * (b * y) = (a * b) * (x * y) by ring]
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩ <;> nlinarith

private lemma combine_twoSidedSigns {φ : ℝ → Fin 3 → ℝ} {t₀ aL aR bL bR cL cR : ℝ}
    (h0 : hasTwoSidedSign (fun s ↦ φ s 0) t₀ aL aR)
    (h1 : hasTwoSidedSign (fun s ↦ φ s 1) t₀ bL bR)
    (h2 : hasTwoSidedSign (fun s ↦ φ s 2) t₀ cL cR)
    (hL02 : 0 < aL * cL) (hL01 : aL * bL < 0) (hR : aR * cR < 0 ∨ 0 < aR * bR) :
    ∃ δs > 0, (∀ t ∈ Set.Ioo (t₀ - δs) t₀, 0 < φ t 0 * φ t 2 ∧ φ t 0 * φ t 1 < 0) ∧
      (∀ t ∈ Set.Ioo t₀ (t₀ + δs), φ t 0 * φ t 2 < 0 ∨ 0 < φ t 0 * φ t 1) := by
  obtain ⟨δ0, hδ0, h0L, h0R⟩ := h0; obtain ⟨δ1, hδ1, h1L, h1R⟩ := h1
  obtain ⟨δ2, hδ2, h2L, h2R⟩ := h2
  let δs := min δ0 (min δ1 δ2)
  have hd0 : δs ≤ δ0 := min_le_left _ _
  have hd1 : δs ≤ δ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δs ≤ δ2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δs, lt_min hδ0 (lt_min hδ1 hδ2), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact ⟨(mul_sign_transfer (h0L t ⟨by linarith [ht.1], ht.2⟩)
        (h2L t ⟨by linarith [ht.1], ht.2⟩)).1 hL02,
      (mul_sign_transfer (h0L t ⟨by linarith [ht.1], ht.2⟩)
        (h1L t ⟨by linarith [ht.1], ht.2⟩)).2 hL01⟩
  · exact hR.imp
      (fun h ↦ (mul_sign_transfer (h0R t ⟨ht.1, by linarith [ht.2]⟩)
        (h2R t ⟨ht.1, by linarith [ht.2]⟩)).2 h)
      (fun h ↦ (mul_sign_transfer (h0R t ⟨ht.1, by linarith [ht.2]⟩)
        (h1R t ⟨ht.1, by linarith [ht.2]⟩)).1 h)

private lemma converse_ode_explicit_form {φ : ℝ → Fin 3 → ℝ}
    (hφ_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ (converseMatrix.mulVec (φ t)) t) :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun s ↦ φ s 0) (-φ t 2) t ∧
      HasDerivAt (fun s ↦ φ s 1) (φ t 2) t ∧ HasDerivAt (fun s ↦ φ s 2) (-φ t 0 + φ t 1) t) ∧
    ∃ α c₁ c₂ : ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      φ t 0 = α + c₁ * Real.exp (Real.sqrt 2 * t) + c₂ * Real.exp (-(Real.sqrt 2 * t)) ∧
      φ t 1 = α - c₁ * Real.exp (Real.sqrt 2 * t) - c₂ * Real.exp (-(Real.sqrt 2 * t)) ∧
      φ t 2 = -Real.sqrt 2 *
        (c₁ * Real.exp (Real.sqrt 2 * t) - c₂ * Real.exp (-(Real.sqrt 2 * t))) := by
  let r := Real.sqrt 2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hcoord : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun s ↦ φ s 0) (-φ t 2) t ∧
      HasDerivAt (fun s ↦ φ s 1) (φ t 2) t ∧
      HasDerivAt (fun s ↦ φ s 2) (-φ t 0 + φ t 1) t := fun t ht ↦ by
    have hd := hasDerivAt_pi.mp (hφ_deriv t ht)
    exact ⟨(hd 0).congr_deriv
        (by simp [converseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]),
      (hd 1).congr_deriv (by simp [converseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]),
      (hd 2).congr_deriv (by simp [converseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three])⟩
  let v := φ 0; let α := (v 0 + v 1) / 2
  let c₁ := (v 0 - v 1 - r * v 2) / 4; let c₂ := (v 0 - v 1 + r * v 2) / 4
  refine ⟨hcoord, α, c₁, c₂, fun t ht ↦ ?_⟩
  have hsum_eq : φ t 0 + φ t 1 = 2 * α := by
    have hc := const_on_Ioo_of_hasDerivAt_zero (g := fun s ↦ φ s 0 + φ s 1) fun s hs ↦ by
      rcases hcoord s hs with ⟨h0, h1, _⟩; exact (h0.fun_add h1).congr_deriv (by ring)
    have h0 := hc t ht; linarith [show 2 * α = v 0 + v 1 by dsimp [α]; ring]
  have hq_pos : φ t 0 - φ t 1 - r * φ t 2 = 4 * c₁ * Real.exp (r * t) := by
    have hc := const_on_Ioo_of_hasDerivAt_zero
        (g := fun s ↦ Real.exp (-(r * s)) * (φ s 0 - φ s 1 - r * φ s 2)) fun s hs ↦ by
      rcases hcoord s hs with ⟨h0, h1, h2⟩
      have harg : HasDerivAt (fun τ ↦ -(r * τ)) (-r) s :=
        ((hasDerivAt_id s).const_mul r).fun_neg.congr_deriv (by ring)
      refine (harg.exp.fun_mul ((h0.fun_sub h1).fun_sub (h2.const_mul r))).congr_deriv ?_
      calc Real.exp (-(r * s)) * (-r) * (φ s 0 - φ s 1 - r * φ s 2) +
            Real.exp (-(r * s)) * (-φ s 2 - φ s 2 - r * (-φ s 0 + φ s 1))
          = Real.exp (-(r * s)) * (r * r - 2) * φ s 2 := by ring
        _ = 0 := by rw [hr_sq]; ring
    have h0 := hc t ht; simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at h0
    have hmul := congrArg (fun z ↦ Real.exp (r * t) * z) h0
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    rw [hmul]; dsimp only [c₁, v]; ring
  have hq_neg : φ t 0 - φ t 1 + r * φ t 2 = 4 * c₂ * Real.exp (-(r * t)) := by
    have hc := const_on_Ioo_of_hasDerivAt_zero
        (g := fun s ↦ Real.exp (r * s) * (φ s 0 - φ s 1 + r * φ s 2)) fun s hs ↦ by
      rcases hcoord s hs with ⟨h0, h1, h2⟩
      have harg : HasDerivAt (fun τ ↦ r * τ) r s := by simpa using (hasDerivAt_id s).const_mul r
      refine (harg.exp.fun_mul ((h0.fun_sub h1).fun_add (h2.const_mul r))).congr_deriv ?_
      calc Real.exp (r * s) * r * (φ s 0 - φ s 1 + r * φ s 2) +
            Real.exp (r * s) * (-φ s 2 - φ s 2 + r * (-φ s 0 + φ s 1))
          = Real.exp (r * s) * (r * r - 2) * φ s 2 := by ring
        _ = 0 := by rw [hr_sq]; ring
    have h0 := hc t ht; simp only [mul_zero, Real.exp_zero, one_mul] at h0
    have hmul := congrArg (fun z ↦ Real.exp (-(r * t)) * z) h0
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    rw [hmul]; dsimp only [c₂, v]; ring
  refine ⟨by linarith, by linarith, ?_⟩
  apply mul_left_cancel₀ hr_pos.ne'
  have hr2 : 2 * r * φ t 2 = 4 * c₂ * Real.exp (-(r * t)) - 4 * c₁ * Real.exp (r * t) := by
    linarith
  calc r * φ t 2 = (2 * r * φ t 2) / 2 := by ring
    _ = -2 * (c₁ * Real.exp (r * t) - c₂ * Real.exp (-(r * t))) := by rw [hr2]; ring
    _ = -(r * r) * (c₁ * Real.exp (r * t) - c₂ * Real.exp (-(r * t))) := by rw [hr_sq]
    _ = r * (-r * (c₁ * Real.exp (r * t) - c₂ * Real.exp (-(r * t)))) := by ring

private lemma converse_ode_local_signs {φ : ℝ → Fin 3 → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (-1 : ℝ) 1) (hw_ne : φ t₀ ≠ 0) (hnotL : φ t₀ ∉ lambdaSet)
    (hcoord : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun s ↦ φ s 0) (-φ t 2) t ∧
      HasDerivAt (fun s ↦ φ s 1) (φ t 2) t ∧ HasDerivAt (fun s ↦ φ s 2) (-φ t 0 + φ t 1) t) :
    ∃ δs > 0, (∀ t ∈ Set.Ioo (t₀ - δs) t₀, 0 < φ t 0 * φ t 2 ∧ φ t 0 * φ t 1 < 0) ∧
      (∀ t ∈ Set.Ioo t₀ (t₀ + δs), φ t 0 * φ t 2 < 0 ∨ 0 < φ t 0 * φ t 1) := by
  rcases hcoord t₀ ht₀ with ⟨hd0, hd1, hd2⟩
  by_cases hz0 : φ t₀ 0 = 0
  · by_cases hz2 : φ t₀ 2 = 0
    · have hz1 : φ t₀ 1 ≠ 0 := fun h ↦ hw_ne (by ext i; fin_cases i <;> assumption)
      have hd2' : HasDerivAt (fun s ↦ φ s 2) (φ t₀ 1) t₀ := by simpa [hz0] using hd2
      exact combine_twoSidedSigns
        (hasTwoSidedSign_second_deriv ht₀ hz0 (by simp [hz2])
          (fun t ht ↦ (hcoord t ht).1) hd2'.fun_neg (neg_ne_zero.mpr hz1))
        (hasTwoSidedSign_const hd1.continuousAt hz1) (hasTwoSidedSign_deriv hz2 hd2' hz1)
        (by nlinarith [sq_pos_of_ne_zero hz1]) (by nlinarith [sq_pos_of_ne_zero hz1])
        (Or.inl (by nlinarith [sq_pos_of_ne_zero hz1]))
    · by_cases hz1 : φ t₀ 1 = 0
      · exact combine_twoSidedSigns (hasTwoSidedSign_deriv hz0 hd0 (neg_ne_zero.mpr hz2))
          (hasTwoSidedSign_deriv hz1 hd1 hz2) (hasTwoSidedSign_const hd2.continuousAt hz2)
          (by nlinarith [sq_pos_of_ne_zero hz2]) (by nlinarith [sq_pos_of_ne_zero hz2])
          (Or.inl (by nlinarith [sq_pos_of_ne_zero hz2]))
      · have hw12_neg : φ t₀ 1 * φ t₀ 2 < 0 := by
          have hbad : ¬ (feedbackSign (0 : Fin 3) * feedbackSign (ODE.cyclicNext 0) *
              φ t₀ (ODE.cyclicNext 0) * φ t₀ (ODE.cyclicPrev 0) < 0) := fun hlt ↦
            hnotL (mem_lambdaSet_iff.mpr fun i hi ↦ by
              rcases fin3_cases i with rfl | rfl | rfl
              · exact hlt
              · exact absurd hi hz1
              · exact absurd hi hz2)
          rw [feedbackSign_zero, cnext3.1, cprev3.1, feedbackSign_of_ne_zero (by decide)] at hbad
          exact lt_of_le_of_ne (by linarith) (mul_ne_zero hz1 hz2)
        exact combine_twoSidedSigns (hasTwoSidedSign_deriv hz0 hd0 (neg_ne_zero.mpr hz2))
          (hasTwoSidedSign_const hd1.continuousAt hz1) (hasTwoSidedSign_const hd2.continuousAt hz2)
          (by nlinarith [sq_pos_of_ne_zero hz2]) (by linarith)
          (Or.inl (by nlinarith [sq_pos_of_ne_zero hz2]))
  · by_cases hz1 : φ t₀ 1 = 0
    · by_cases hz2 : φ t₀ 2 = 0
      · have hd2' : HasDerivAt (fun s ↦ φ s 2) (-φ t₀ 0) t₀ := by simpa [hz1] using hd2
        exact combine_twoSidedSigns (hasTwoSidedSign_const hd0.continuousAt hz0)
          (hasTwoSidedSign_second_deriv ht₀ hz1 hz2
            (fun t ht ↦ (hcoord t ht).2.1) hd2' (neg_ne_zero.mpr hz0))
          (hasTwoSidedSign_deriv hz2 hd2' (neg_ne_zero.mpr hz0))
          (by nlinarith [sq_pos_of_ne_zero hz0]) (by nlinarith [sq_pos_of_ne_zero hz0])
          (Or.inl (by nlinarith [sq_pos_of_ne_zero hz0]))
      · have hw02_pos : 0 < φ t₀ 0 * φ t₀ 2 := by
          have hbad : ¬ (feedbackSign (1 : Fin 3) * feedbackSign (ODE.cyclicNext 1) *
              φ t₀ (ODE.cyclicNext 1) * φ t₀ (ODE.cyclicPrev 1) < 0) := fun hlt ↦
            hnotL (mem_lambdaSet_iff.mpr fun i hi ↦ by
              rcases fin3_cases i with rfl | rfl | rfl
              · exact absurd hi hz0
              · exact hlt
              · exact absurd hi hz2)
          rw [feedbackSign_of_ne_zero (by decide), cnext3.2.1, cprev3.2.1,
            feedbackSign_of_ne_zero (by decide)] at hbad
          exact lt_of_le_of_ne (by linarith) (mul_ne_zero hz0 hz2).symm
        exact combine_twoSidedSigns (hasTwoSidedSign_const hd0.continuousAt hz0)
          (hasTwoSidedSign_deriv hz1 hd1 hz2) (hasTwoSidedSign_const hd2.continuousAt hz2)
          hw02_pos (by linarith) (Or.inr hw02_pos)
    · have hz2 : φ t₀ 2 = 0 := by
        by_contra hz2_ne
        exact hnotL (nonZeroSet_subset_lambdaSet
          (mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> assumption))
      have hw01_neg : φ t₀ 0 * φ t₀ 1 < 0 := by
        have hbad : ¬ (feedbackSign (2 : Fin 3) * feedbackSign (ODE.cyclicNext 2) *
            φ t₀ (ODE.cyclicNext 2) * φ t₀ (ODE.cyclicPrev 2) < 0) := fun hlt ↦
          hnotL (mem_lambdaSet_iff.mpr fun i hi ↦ by
            rcases fin3_cases i with rfl | rfl | rfl
            · exact absurd hi hz0
            · exact absurd hi hz1
            · exact hlt)
        rw [feedbackSign_of_ne_zero (by decide), cnext3.2.2, cprev3.2.2, feedbackSign_zero] at hbad
        exact lt_of_le_of_ne (by linarith) (mul_ne_zero hz0 hz1)
      have hd2_nz : -φ t₀ 0 + φ t₀ 1 ≠ 0 := fun h ↦ by
        have heq : φ t₀ 1 = φ t₀ 0 := by linarith
        rw [heq] at hw01_neg; nlinarith [sq_pos_of_ne_zero hz0]
      exact combine_twoSidedSigns (hasTwoSidedSign_const hd0.continuousAt hz0)
        (hasTwoSidedSign_const hd1.continuousAt hz1) (hasTwoSidedSign_deriv hz2 hd2 hd2_nz)
        (by nlinarith [sq_pos_of_ne_zero hz0, hw01_neg]) hw01_neg
        (Or.inl (by nlinarith [sq_pos_of_ne_zero hz0, hw01_neg]))

/-- Literal converse disproof on `Fin 3 → ℝ`: the constant matrix
`A = ![![0, 0, -1], ![0, 0, 1], ![-1, 1, 0]]` satisfies `IsTwoPositiveMatrix A` and
`¬ IsStronglyTwoPositiveMatrix A` (`∏ prev + ∏ next = 0`); `x₀ = ![0, 0, 1]` lies in
`zeroCountStratum 1 2` while its explicit hyperbolic trajectory enters `nonZeroSet ⊆ lambdaSet`
for all `t > 0`; and every nontrivial solution `φ` of `φ'(t) = A φ(t)` on `Set.Ioo (-1) 1` leaves
`lambdaSet` at only finitely many times with a strict `sigma` drop across each crossing. -/
theorem counterexample_prop3_3_converse_literal :
    let A : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, -1], ![0, 0, 1], ![-1, 1, 0]]
    let x₀ : Fin 3 → ℝ := ![0, 0, 1]
    let φ₀ : ℝ → Fin 3 → ℝ := fun t ↦
      ![-Real.sinh (Real.sqrt 2 * t) / Real.sqrt 2,
        Real.sinh (Real.sqrt 2 * t) / Real.sqrt 2, Real.cosh (Real.sqrt 2 * t)]
    IsTwoPositiveMatrix A ∧ ¬ IsStronglyTwoPositiveMatrix A ∧
    (∏ i : Fin 3, A i (ODE.cyclicPrev i)) + (∏ i : Fin 3, A i (ODE.cyclicNext i)) = 0 ∧
    x₀ ∈ zeroCountStratum 1 2 ∧ sigmaMin x₀ = 1 ∧ sigmaMax x₀ = 3 ∧
    φ₀ 0 = x₀ ∧ (∀ t : ℝ, HasDerivAt φ₀ (A.mulVec (φ₀ t)) t) ∧ (∀ t > 0, φ₀ t ∈ nonZeroSet) ∧
    (∀ φ : ℝ → Fin 3 → ℝ,
      (∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ (A.mulVec (φ t)) t) →
      (∃ s ∈ Set.Ioo (-1 : ℝ) 1, φ s ≠ 0) →
      {t ∈ Set.Ioo (-1 : ℝ) 1 | φ t ∉ lambdaSet}.Finite ∧
      ∀ t₀ ∈ Set.Ioo (-1 : ℝ) 1, φ t₀ ∉ lambdaSet →
        ∃ ε > 0, ∀ t₁ ∈ Set.Ioo (t₀ - ε) t₀, ∀ t₂ ∈ Set.Ioo t₀ (t₀ + ε),
          φ t₁ ∈ lambdaSet ∧ φ t₂ ∈ lambdaSet ∧ sigma (φ t₂) < sigma (φ t₁)) := by
  intro A x₀ φ₀
  have hA_two : IsTwoPositiveMatrix A := by
    refine (isTwoPositiveMatrix_iff A).mpr ⟨?_, ?_, ?_⟩
    · intro i j hij hprev hnext
      fin_cases i <;> fin_cases j <;> simp_all [ODE.cyclicPrev_def, ODE.cyclicNext_def]
    · intro i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [A, feedbackSign_def, cprev3.1, cprev3.2.1, cprev3.2.2]
    · intro i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [A, feedbackSign_def, cnext3.1, cnext3.2.1, cnext3.2.2]
  have hA_prod :
      (∏ i : Fin 3, A i (ODE.cyclicPrev i)) + (∏ i : Fin 3, A i (ODE.cyclicNext i)) = 0 := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three, cprev3.1, cprev3.2.1, cprev3.2.2,
      cnext3.1, cnext3.2.1, cnext3.2.2]; norm_num [A]
  have hA_not_strong : ¬ IsStronglyTwoPositiveMatrix A := fun h ↦ by
    linarith [((isStronglyTwoPositiveMatrix_iff A).mp h).2, hA_prod]
  have hx₀_nz : x₀ ≠ 0 := fun h ↦ by have h2 := congrFun h 2; norm_num [x₀] at h2
  have hx₀_min1 : sigmaMin x₀ = 1 := le_antisymm
    (sigmaMin_eq_sInf_preservesNonzeroSigns x₀ ▸ Nat.sInf_le ⟨![1, 1, 1],
      ⟨mem_nonZeroSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
        preservesNonzeroSigns_iff.mpr fun j hj ↦ by fin_cases j <;> simp_all [x₀]⟩,
      sigma_ones_finThree⟩)
    (one_le_sigmaMin x₀)
  have hx₀_max3 : sigmaMax x₀ = 3 := by
    refine le_antisymm ((sigmaMax_le_tildeN x₀).trans tildeN_three.le) ?_
    rw [sigmaMax_eq_sSup_preservesNonzeroSigns]
    exact le_csSup ⟨tildeN 3, by rintro _ ⟨y, ⟨hy_O, _⟩, rfl⟩; exact
      sigma_le_tildeN_of_mem_lambdaSet (nonZeroSet_subset_lambdaSet hy_O)⟩
      ⟨![1, -1, 1], ⟨alternating_finThree_mem_nonZeroSet,
        preservesNonzeroSigns_iff.mpr fun j hj ↦ by fin_cases j <;> simp_all [x₀]⟩,
        sigma_alternating_finThree⟩
  have hx₀_not_lam : x₀ ∉ lambdaSet := fun h ↦ by
    have := (mem_lambdaSet_iff_sigmaMin_eq_sigmaMax hx₀_nz).mp h; omega
  have hx₀_zc : x₀ ∈ zeroCountStratum 1 2 := by
    rw [zeroCountStratum_of_pos 1 (by decide), boundaryStratum_eq_sdiff_lambdaSet]
    refine ⟨⟨mem_minStratum_iff.mpr ⟨hx₀_nz, hx₀_min1⟩, hx₀_not_lam⟩, ?_⟩; rw [zeroCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ x₀ i = 0) = {0, 1} := by
      ext i; fin_cases i <;> simp [x₀]
    rw [hfilt]; decide
  have hr_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hφ₀_zero : φ₀ 0 = x₀ := by ext i; fin_cases i <;> simp [φ₀, x₀]
  have hφ₀_deriv : ∀ t : ℝ, HasDerivAt φ₀ (A.mulVec (φ₀ t)) t := fun t ↦ by
    rw [hasDerivAt_pi]; intro i
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * s) (Real.sqrt 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
    have hsinh := (Real.hasDerivAt_sinh (Real.sqrt 2 * t)).comp t hlin
    have hcosh := (Real.hasDerivAt_cosh (Real.sqrt 2 * t)).comp t hlin
    rcases fin3_cases i with rfl | rfl | rfl
    · refine (hsinh.fun_neg.div_const (Real.sqrt 2)).congr_deriv ?_
      simp [A, φ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp [hr_pos.ne']
    · refine (hsinh.div_const (Real.sqrt 2)).congr_deriv ?_
      simp [A, φ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · refine hcosh.congr_deriv ?_
      suffices Real.sinh (Real.sqrt 2 * t) * Real.sqrt 2 =
          -(-Real.sinh (Real.sqrt 2 * t) / Real.sqrt 2) +
            Real.sinh (Real.sqrt 2 * t) / Real.sqrt 2 by
        simpa [A, φ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
      apply mul_right_cancel₀ hr_pos.ne'
      calc Real.sinh (Real.sqrt 2 * t) * Real.sqrt 2 * Real.sqrt 2
          = Real.sinh (Real.sqrt 2 * t) * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = Real.sinh (Real.sqrt 2 * t) * 2 := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = _ := by field_simp [hr_pos.ne']; ring
  have hφ₀_nz : ∀ t > 0, φ₀ t ∈ nonZeroSet := fun t ht ↦ by
    have hsh_pos : 0 < Real.sinh (Real.sqrt 2 * t) := Real.sinh_pos_iff.mpr (mul_pos hr_pos ht)
    refine mem_nonZeroSet_iff.mpr fun i ↦ ?_
    rcases fin3_cases i with rfl | rfl | rfl <;> dsimp only [φ₀]
    · exact div_ne_zero (neg_ne_zero.mpr hsh_pos.ne') hr_pos.ne'
    · exact div_ne_zero hsh_pos.ne' hr_pos.ne'
    · exact (Real.cosh_pos _).ne'
  refine ⟨hA_two, hA_not_strong, hA_prod, hx₀_zc, hx₀_min1, hx₀_max3,
    hφ₀_zero, hφ₀_deriv, hφ₀_nz, fun φ hφ_deriv hφ_ne ↦ ?_⟩
  obtain ⟨hcoord, α, c₁, c₂, hφ_form⟩ := converse_ode_explicit_form (φ := φ) hφ_deriv
  by_cases hc12 : c₁ = 0 ∧ c₂ = 0
  · rcases hc12 with ⟨rfl, rfl⟩
    have hα_ne : α ≠ 0 := fun hα ↦ by
      rcases hφ_ne with ⟨s, hs, hs_ne⟩; apply hs_ne; ext i
      rcases hφ_form s hs with ⟨hf0, hf1, hf2⟩
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [hf0, hf1, hf2, hα]
    have hall_lam : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, φ t ∈ lambdaSet := fun t ht ↦ by
      rcases hφ_form t ht with ⟨hf0, hf1, _⟩; simp only [zero_mul, add_zero, sub_zero] at hf0 hf1
      refine mem_lambdaSet_iff.mpr fun i hi ↦ ?_
      rcases fin3_cases i with rfl | rfl | rfl
      · exact absurd hi (hf0.symm ▸ hα_ne)
      · exact absurd hi (hf1.symm ▸ hα_ne)
      · rw [cnext3.2.2, cprev3.2.2, feedbackSign_of_ne_zero (by decide), feedbackSign_zero,
          hf0, hf1]; nlinarith [sq_pos_of_ne_zero hα_ne]
    exact ⟨Set.finite_empty.subset fun t ⟨ht, hnot⟩ ↦ (hnot (hall_lam t ht)).elim,
      fun t₀ ht₀ hnot ↦ absurd (hall_lam t₀ ht₀) hnot⟩
  · have hc_or : c₁ ≠ 0 ∨ c₂ ≠ 0 := by tauto
    have hfin0 : {t ∈ Set.Ioo (-1 : ℝ) 1 | φ t 0 = 0}.Finite :=
      (finite_exp_lin_comb_zeros (b := α) hr_pos.ne' hc_or).subset fun t ⟨ht, ht0⟩ ↦
        (hφ_form t ht).1.symm.trans ht0
    have hfin1 : {t ∈ Set.Ioo (-1 : ℝ) 1 | φ t 1 = 0}.Finite := by
      refine (finite_exp_lin_comb_zeros (a := -c₁) (b := α) (c := -c₂) hr_pos.ne'
        (hc_or.imp neg_ne_zero.mpr neg_ne_zero.mpr)).subset fun t ⟨ht, ht1⟩ ↦ ?_
      have hf1 := (hφ_form t ht).2.1
      change α + -c₁ * Real.exp (Real.sqrt 2 * t) + -c₂ * Real.exp (-(Real.sqrt 2 * t)) = 0
      linarith
    have hfin2 : {t ∈ Set.Ioo (-1 : ℝ) 1 | φ t 2 = 0}.Finite := by
      refine (finite_exp_lin_comb_zeros (a := c₁) (b := 0) (c := -c₂) hr_pos.ne'
        (hc_or.imp id neg_ne_zero.mpr)).subset fun t ⟨ht, ht2⟩ ↦ ?_
      have hd0 : c₁ * Real.exp (Real.sqrt 2 * t) - c₂ * Real.exp (-(Real.sqrt 2 * t)) = 0 :=
        (mul_eq_zero.mp (ht2.symm.trans (hφ_form t ht).2.2).symm).resolve_left
          (neg_ne_zero.mpr hr_pos.ne')
      change 0 + c₁ * Real.exp (Real.sqrt 2 * t) + -c₂ * Real.exp (-(Real.sqrt 2 * t)) = 0
      linarith
    have hfin_notO : {t ∈ Set.Ioo (-1 : ℝ) 1 | φ t ∉ nonZeroSet}.Finite := by
      refine ((hfin0.union hfin1).union hfin2).subset fun t ⟨ht, hnotO⟩ ↦ ?_
      rw [mem_nonZeroSet_iff] at hnotO; push Not at hnotO; rcases hnotO with ⟨i, hi⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨ht, hi⟩)
      · exact Or.inl (Or.inr ⟨ht, hi⟩)
      · exact Or.inr ⟨ht, hi⟩
    refine ⟨hfin_notO.subset fun t ⟨ht, hnotL⟩ ↦
      ⟨ht, fun hO ↦ hnotL (nonZeroSet_subset_lambdaSet hO)⟩, fun t₀ ht₀ hnotL ↦ ?_⟩
    have hw_ne : φ t₀ ≠ 0 := fun hw0 ↦ by
      rcases hφ_form t₀ ht₀ with ⟨hf0, hf1, hf2⟩
      have hw00 : φ t₀ 0 = 0 := by simpa using congrFun hw0 0
      have hw01 : φ t₀ 1 = 0 := by simpa using congrFun hw0 1
      have hw02 : φ t₀ 2 = 0 := by simpa using congrFun hw0 2
      rw [hw00] at hf0; rw [hw01] at hf1; rw [hw02] at hf2
      have hd0 : c₁ * Real.exp (Real.sqrt 2 * t₀) - c₂ * Real.exp (-(Real.sqrt 2 * t₀)) = 0 :=
        (mul_eq_zero.mp hf2.symm).resolve_left (neg_ne_zero.mpr hr_pos.ne')
      have hs0 : c₁ * Real.exp (Real.sqrt 2 * t₀) + c₂ * Real.exp (-(Real.sqrt 2 * t₀)) = 0 := by
        linarith
      have hc1_0 := (mul_eq_zero.mp (show c₁ * Real.exp (Real.sqrt 2 * t₀) = 0 by
        linarith)).resolve_right (Real.exp_pos _).ne'
      have hc2_0 := (mul_eq_zero.mp (show c₂ * Real.exp (-(Real.sqrt 2 * t₀)) = 0 by
        linarith)).resolve_right (Real.exp_pos _).ne'
      exact hc12 ⟨hc1_0, hc2_0⟩
    have hclosed_other : IsClosed ({t ∈ Set.Ioo (-1 : ℝ) 1 | φ t ∉ nonZeroSet} \ {t₀}) :=
      (hfin_notO.subset Set.sdiff_subset).isClosed
    obtain ⟨δ₀, hδ₀, hball_O⟩ :=
      Metric.isOpen_iff.mp hclosed_other.isOpen_compl t₀ (fun h ↦ h.2 rfl)
    let δI := min δ₀ (min (t₀ - (-1)) (1 - t₀))
    have hδI_pos : 0 < δI := lt_min hδ₀ (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    have hpunct_O : ∀ t : ℝ, |t - t₀| < δI → t ≠ t₀ → φ t ∈ nonZeroSet := fun t hdt hne ↦ by
      have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := by
        have h1 := lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_left _ _))
        have h2 := lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_right _ _))
        rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
      have ht_ball : t ∈ Metric.ball t₀ δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hdt (min_le_left _ _)
      by_contra hnotO; exact hball_O ht_ball ⟨⟨ht_Ioo, hnotO⟩, hne⟩
    obtain ⟨δs, hδs, hL_sign, hR_sign⟩ := converse_ode_local_signs ht₀ hw_ne hnotL hcoord
    refine ⟨min δI δs, lt_min hδI_pos hδs, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have ht₁_O : φ t₁ ∈ nonZeroSet := hpunct_O t₁ (by
      rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, min_le_left δI δs]) ht₁.2.ne
    have ht₂_O : φ t₂ ∈ nonZeroSet := hpunct_O t₂ (by
      rw [abs_lt]; constructor <;> linarith [ht₂.1, ht₂.2, min_le_left δI δs]) ht₂.1.ne'
    have hsig1 : sigma (φ t₁) = 3 := (sigma_finThree_dichotomy ht₁_O).1
      (hL_sign t₁ ⟨by linarith [ht₁.1, min_le_right δI δs], ht₁.2⟩)
    have hsig2 : sigma (φ t₂) = 1 := (sigma_finThree_dichotomy ht₂_O).2
      (hR_sign t₂ ⟨ht₂.1, by linarith [ht₂.2, min_le_right δI δs]⟩)
    exact ⟨nonZeroSet_subset_lambdaSet ht₁_O, nonZeroSet_subset_lambdaSet ht₂_O, by omega⟩

end Prop33Counterexamples

/-! ### 6. Finite-time forward domain exit on an unbalanced convex domain -/

section UnbalancedDomainExit

private lemma nonneg_of_deriv_nonneg_on_Icc {g g' : ℝ → ℝ} {b : ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 b)) (hg0 : 0 ≤ g 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt g (g' t) t ∧ 0 ≤ g' t) :
    ∀ t ∈ Set.Icc 0 b, 0 ≤ g t := by
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · exact hg0
  · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hpos
      (hcont.mono (Set.Icc_subset_Icc_right ht.2))
      fun s hs ↦ (hderiv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).1
    have hmul := mul_nonneg (hderiv c ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩).2 hpos.le
    rw [sub_zero] at hc_eq; rw [hc_eq, div_mul_cancel₀ _ hpos.ne'] at hmul; linarith

/-- On `Fin 3 → ℝ`, `Ω = {x | -2 < x 0}` and `f(t, x) = ![-3 * x 0 - x 2, -3 * x 1 + x 0,
-3 * x 2 + x 1]` satisfy `IsSimpleCyclicFeedbackField Ω 1 (-1) f`,
`IsDissipativeCyclic Set.univ 1 1 f`, `closedBall 0 1 ⊆ Ω`, and `![0, 0, 30] ∈ Ω`, yet no forward
trajectory starting at `![0, 0, 30]` remains inside `Ω` on `[0, ∞)`. -/
theorem counterexample_thm5_1_unbalanced_domain :
    let Ω : Set (Fin 3 → ℝ) := {x | -2 < x 0}
    let f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ x ↦
      ![-3 * x 0 - x 2, -3 * x 1 + x 0, -3 * x 2 + x 1]
    let x₀ : Fin 3 → ℝ := ![0, 0, 30]
    IsSimpleCyclicFeedbackField Ω 1 (-1) f ∧ IsCyclicFeedbackField Ω 1 (simpleSign (-1)) f ∧
    IsDissipativeCyclic Set.univ 1 1 f ∧ IsDissipativeCyclic Ω 1 1 f ∧
    Metric.closedBall (0 : Fin 3 → ℝ) 1 ⊆ Ω ∧ x₀ ∈ Ω ∧
    ¬ ∃ ψ : ℝ → Fin 3 → ℝ, ψ 0 = x₀ ∧ ContinuousOn ψ (Set.Ici 0) ∧ (∀ t ≥ 0, ψ t ∈ Ω) ∧
      ∀ t > 0, HasDerivAt ψ (f t (ψ t)) t := by
  intro Ω f x₀
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![![-3, 0, -1], ![1, -3, 0], ![0, 1, -3]]
  have hf_eq : f = fun _ x ↦ A.mulVec x := by
    ext t x i; fin_cases i <;> simp [f, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hΩ_conv : Convex ℝ Ω := fun x hx y hy a b ha hb hab ↦ by
    change -2 < x 0 at hx; change -2 < y 0 at hy; change -2 < a * x 0 + b * y 0
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith
    · nlinarith
  have hcyc : IsCyclicFeedbackField Ω 1 (simpleSign (-1)) f := by
    rw [hf_eq]; refine isCyclicFeedbackField_iff.mpr
      ⟨one_pos, isOpen_lt continuous_const (continuous_apply 0), hΩ_conv, ⟨0, by norm_num [Ω]⟩,
        fun i ↦ by fin_cases i <;> simp [simpleSign_def],
        (contDiff_uncurry_constMatrix A).contDiffOn, fun _ _ _ ↦ rfl, ?_, ?_, ?_⟩
    · intro t x _ i j hij hprev hnext
      fin_cases i <;> fin_cases j <;> simp_all [ODE.cyclicPrev_def, ODE.cyclicNext_def]
    · intro t x _ i; rw [partialDeriv_constMatrix]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [simpleSign_def, A, cprev3.1, cprev3.2.1, cprev3.2.2]
    · intro t x _ i; rw [partialDeriv_constMatrix]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [simpleSign_def, A, cnext3.1, cnext3.2.1, cnext3.2.2]
  have hdiss_univ : IsDissipativeCyclic Set.univ 1 1 f := by
    refine isDissipativeCyclic_iff.mpr ⟨one_pos, fun t _ x _ i hC hprev _ ↦ ?_⟩
    have hsq_prev : x (ODE.cyclicPrev i) ^ 2 ≤ x i ^ 2 := sq_le_sq.mpr hprev
    have hsq_one : 1 ≤ x i ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hC 2
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [cprev3.1] at hsq_prev; dsimp [f]; nlinarith [sq_nonneg (x 0 + x 2)]
    · rw [cprev3.2.1] at hsq_prev; dsimp [f]; nlinarith [sq_nonneg (x 1 - x 0)]
    · rw [cprev3.2.2] at hsq_prev; dsimp [f]; nlinarith [sq_nonneg (x 2 - x 1)]
  have hdiss_Ω : IsDissipativeCyclic Ω 1 1 f := isDissipativeCyclic_iff.mpr
    ⟨one_pos, fun t ht x _ i hC hprev hnext ↦
      (isDissipativeCyclic_iff.mp hdiss_univ).2 t ht x (Set.mem_univ x) i hC hprev hnext⟩
  have hball_sub : Metric.closedBall (0 : Fin 3 → ℝ) 1 ⊆ Ω := fun x hx ↦ by
    have h0 := (mem_closedBall_zero_iff_abs_le zero_le_one x).mp hx 0
    change -2 < x 0; linarith [(abs_le.mp h0).1]
  refine ⟨isSimpleCyclicFeedbackField_iff.mpr ⟨Or.inr rfl, hcyc⟩, hcyc, hdiss_univ, hdiss_Ω,
    hball_sub, by norm_num [Ω, x₀], fun ⟨ψ, hψ0, hψ_cont, hψ_mem, hψ_deriv⟩ ↦ ?_⟩
  let u : Fin 3 → ℝ → ℝ := fun i t ↦ Real.exp (3 * t) * ψ t i
  have hu_cont : ∀ i : Fin 3, ContinuousOn (u i) (Set.Icc 0 (1 / 3)) := fun i ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuous_apply i).comp_continuousOn hψ_cont)).mono Set.Icc_subset_Ici_self
  have hu_deriv : ∀ t > 0, HasDerivAt (u 0) (-u 2 t) t ∧ HasDerivAt (u 1) (u 0 t) t ∧
      HasDerivAt (u 2) (u 1 t) t := fun t ht ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    have hexp := (Real.hasDerivAt_exp (3 * t)).comp t harg
    have hd := hasDerivAt_pi.mp (hψ_deriv t ht)
    exact ⟨(hexp.fun_mul (hd 0)).congr_deriv (by dsimp [u, f]; ring),
      (hexp.fun_mul (hd 1)).congr_deriv (by dsimp [u, f]; ring),
      (hexp.fun_mul (hd 2)).congr_deriv (by dsimp [u, f]; ring)⟩
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hu0_gt : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), -6 < u 0 t := fun t ht ↦ by
    have hψt0 : -2 < ψ t 0 := hψ_mem t ht.1
    have hexp_pos : 0 < Real.exp (3 * t) := Real.exp_pos _
    have hexp_lt3 : Real.exp (3 * t) < 3 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith [ht.2])) hexp1_lt3
    dsimp [u]; by_cases hsign : 0 ≤ ψ t 0 <;> nlinarith
  have hu1_ge : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), -2 ≤ u 1 t := fun t ht ↦ by
    have h := nonneg_of_deriv_nonneg_on_Icc (g := fun s ↦ u 1 s + 6 * s) (g' := fun s ↦ u 0 s + 6)
      ((hu_cont 1).add (continuousOn_const.mul continuousOn_id)) (by simp [u, hψ0, x₀])
      (fun s hs ↦ ⟨((hu_deriv s hs.1).2.1.fun_add ((hasDerivAt_id s).const_mul 6)).congr_deriv
        (by ring), by linarith [hu0_gt s (Set.Ioo_subset_Icc_self hs)]⟩) t ht
    linarith [ht.2]
  have hu2_ge : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), 29 ≤ u 2 t := fun t ht ↦ by
    have h := nonneg_of_deriv_nonneg_on_Icc (g := fun s ↦ u 2 s - 30 + 2 * s)
      (g' := fun s ↦ u 1 s + 2)
      (((hu_cont 2).sub continuousOn_const).add (continuousOn_const.mul continuousOn_id))
      (by simp [u, hψ0, x₀])
      (fun s hs ↦ ⟨(((hu_deriv s hs.1).2.2.fun_sub (hasDerivAt_const s 30)).fun_add
        ((hasDerivAt_id s).const_mul 2)).congr_deriv (by ring),
        by linarith [hu1_ge s (Set.Ioo_subset_Icc_self hs)]⟩) t ht
    linarith [ht.2]
  have hu0_le : u 0 (1 / 3) ≤ -29 / 3 := by
    have h := nonneg_of_deriv_nonneg_on_Icc (g := fun s ↦ -u 0 s - 29 * s)
      (g' := fun s ↦ u 2 s - 29)
      ((hu_cont 0).neg.sub (continuousOn_const.mul continuousOn_id)) (by simp [u, hψ0, x₀])
      (fun s hs ↦ ⟨((hu_deriv s hs.1).1.fun_neg.fun_sub
        ((hasDerivAt_id s).const_mul 29)).congr_deriv (by ring),
        by linarith [hu2_ge s (Set.Ioo_subset_Icc_self hs)]⟩) (1 / 3) (by norm_num)
    linarith
  linarith [hu0_gt (1 / 3) (by norm_num)]

end UnbalancedDomainExit

/-! ### 7. Distinct-edge superdiagonal zeros in `2`-cooperative `4 × 4` matrices -/

section TridiagonalDistinctEdges

/-- On `Fin 4`, `A = ![![0, 0, 0, -1], ![1, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 1, 0]]` satisfies
`IsTwoCooperativeMatrix A` and has two vanishing superdiagonal entries on distinct cycle edges
(`A 0 (cyclicNext 0) = 0` and `A 2 (cyclicNext 2) = 0`), yet no coordinate permutation `σ` and
nonzero diagonal weights `μ` conjugate `A` to `IsTridiagonalMetzlerMatrix`. -/
theorem counterexample_tridiagonal_distinct_edges :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![0, 0, 0, -1], ![1, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 1, 0]]
    IsTwoCooperativeMatrix A ∧ A 0 (ODE.cyclicNext 0) = 0 ∧
    A 2 (ODE.cyclicNext 2) = 0 ∧ A (ODE.cyclicPrev 1) 1 = 0 ∧
    ∀ (σ : Equiv.Perm (Fin 4)) (μ : Fin 4 → ℝ), (∀ i : Fin 4, μ i ≠ 0) →
      ¬ IsTridiagonalMetzlerMatrix (Matrix.of fun i j ↦ μ i * A (σ i) (σ j) * (μ j)⁻¹) := by
  intro A
  have hA : IsTwoCooperativeMatrix A := by
    refine isTwoCooperativeMatrix_iff.mpr ⟨?_, ?_, ?_⟩
    · intro i j hij hprev hnext
      fin_cases i <;> fin_cases j <;> simp_all [A, ODE.cyclicPrev_def, ODE.cyclicNext_def]
    · intro i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp [A, simpleSign_def, show ODE.cyclicPrev (0 : Fin 4) = 3 by decide,
          show ODE.cyclicPrev (1 : Fin 4) = 0 by decide,
          show ODE.cyclicPrev (2 : Fin 4) = 1 by decide,
          show ODE.cyclicPrev (3 : Fin 4) = 2 by decide]
    · intro i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp [A, simpleSign_def, show ODE.cyclicNext (0 : Fin 4) = 1 by decide,
          show ODE.cyclicNext (1 : Fin 4) = 2 by decide,
          show ODE.cyclicNext (2 : Fin 4) = 3 by decide,
          show ODE.cyclicNext (3 : Fin 4) = 0 by decide]
  refine ⟨hA, by rw [show ODE.cyclicNext (0 : Fin 4) = 1 by decide]; rfl,
    by rw [show ODE.cyclicNext (2 : Fin 4) = 3 by decide]; rfl,
    by rw [show ODE.cyclicPrev (1 : Fin 4) = 0 by decide]; rfl, fun σ μ hμ htrid ↦ ?_⟩
  have hprev_ne : ∀ r : Fin 4, ODE.cyclicPrev r ≠ r := by decide
  have hnext_ne : ∀ r : Fin 4, ODE.cyclicNext r ≠ r := by decide
  have hp_ne_n : ∀ r : Fin 4, ODE.cyclicPrev r ≠ ODE.cyclicNext r := by decide
  let k : Fin 4 := σ 0; let u : Fin 4 := ODE.cyclicPrev k; let v : Fin 4 := ODE.cyclicNext k
  let p : Fin 4 := σ.symm u; let q : Fin 4 := σ.symm v
  have hp0 : p ≠ 0 := fun h ↦ hprev_ne k (by simpa [p, k, u] using congrArg σ h)
  have hq0 : q ≠ 0 := fun h ↦ hnext_ne k (by simpa [q, k, v] using congrArg σ h)
  have hpq : p ≠ q := fun h ↦ hp_ne_n k (by simpa [p, q, u, v] using congrArg σ h)
  obtain ⟨j, hj0, hj1, hj_uv⟩ : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ 1 ∧ (σ j = u ∨ σ j = v) := by
    by_cases hp1 : p = 1
    · exact ⟨q, hq0, fun hq1 ↦ hpq (hp1.trans hq1.symm), Or.inr (σ.apply_symm_apply v)⟩
    · exact ⟨p, hp0, hp1, Or.inl (σ.apply_symm_apply u)⟩
  have hj_ge2 : 2 ≤ j.val := by
    have hv0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have hv1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    omega
  have hB_zero := (isTridiagonalMetzlerMatrix_iff.mp htrid).1
  have hB0j : μ 0 * A k (σ j) * (μ j)⁻¹ = 0 :=
    hB_zero 0 j hj0.symm (by dsimp; omega) (by dsimp; omega)
  have hBj0 : μ j * A (σ j) k * (μ 0)⁻¹ = 0 :=
    hB_zero j 0 hj0 (by dsimp; omega) (by dsimp; omega)
  have hAkj : A k (σ j) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hB0j).resolve_right (inv_ne_zero (hμ j)))).resolve_left (hμ 0)
  have hAjk : A (σ j) k = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hBj0).resolve_right (inv_ne_zero (hμ 0)))).resolve_left (hμ j)
  have hedge_nz : ∀ r w : Fin 4, (w = ODE.cyclicPrev r ∨ w = ODE.cyclicNext r) →
      A r w ≠ 0 ∨ A w r ≠ 0 := fun r w hw ↦ by
    fin_cases r <;> fin_cases w <;> simp_all [A, ODE.cyclicPrev_def, ODE.cyclicNext_def]
  exact (hedge_nz k (σ j) hj_uv).elim (· hAkj) (· hAjk)

end TridiagonalDistinctEdges

end Papers.arxiv_2401_08137
