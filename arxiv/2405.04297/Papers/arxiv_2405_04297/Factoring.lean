module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Froleyks, Emily Yu, Armin Biere, Keijo
   Heljanko, "Certifying Phase Abstraction", arXiv:2405.04297, https://arxiv.org/abs/2405.04297.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04297.Unfolding
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Unfolded Cube Lassos, Factor Circuits, and Composite Witness Circuits

This module formalizes the unfolded cube lasso and loop invariant (Appendix §A.3,
`main.tex`, lines 1398–1434), factor circuits (`def:fac`,
lines 452–479), composite witness circuits (`def:compwit`, lines 752–784), and Theorem
`thm:compwit` (lines 787–792, 1447–1468) of Froleyks, Yu, Biere, and Heljanko,
*Certifying Phase Abstraction* (`arXiv:2405.04297`).

## Main definitions

- `unfoldedCubeLasso`, `unfoldedForwardedCubeLasso`: unfolded cube lasso (`main.tex:1398-1408`)
- `lassoLoopInvariant`, `unfoldedLoopInvariant`: loop invariant `φ` (`main.tex:1409-1417`)
- `Circuit.factorCircuit`: factor circuit (`def:fac`, `main.tex:452-479`)
- `compositeWitnessCircuit`: composite witness circuit (`def:compwit`, `main.tex:752-784`)
- `liftSignalTarget`, `unfoldedSignalMap`

## Main results

- `unfoldedCubeLasso` / `unfoldedForwardedCubeLasso` (Lemma 5 in the Appendix, `main.tex:1419-1421`)
- `lassoLoopInvariant_inductive`, `unfoldedLoopInvariant_inductive`
  (Lemma 6 in the Appendix, `main.tex:1422-1434`)
- `compositeWitnessCircuit_isWitness` (Theorem `thm:compwit`, `main.tex:787-792`, `1447-1468`)
- `compositeWitnessCircuit_unfolded_isWitness`: specialization to unfolded periodic signals
-/

public section

namespace Papers.arxiv_2405_04297

open Cslib.Logic.PL

/-! ### Unfolded cube lasso and unfolded loop invariant (Appendix §A.3) -/

section UnfoldedLasso

variable {ι κ α β : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- Arithmetic bound used in unfolded cube lasso indexing. -/
theorem unfolded_index_lt {δ ω n δ' ω' i j : ℕ}
    (hδ : δ' * n = δ) (hω : (ω' + 1) * n = ω + 1) (hi : i < δ' + ω' + 1) (hj : j < n) :
    i * n + j < δ + ω + 1 := by
  have hi' : i ≤ δ' + ω' := Nat.le_of_lt_succ hi
  have hmul : i * n ≤ (δ' + ω') * n := Nat.mul_le_mul_right n hi'
  have htot : (δ' + ω') * n + n = δ + ω + 1 := by
    calc
      (δ' + ω') * n + n = δ' * n + (ω' * n + n) := by rw [Nat.add_mul, Nat.add_assoc]
      _ = δ' * n + (ω' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ = δ + ω + 1 := by rw [hδ, hω, Nat.add_assoc]
  omega

/-- Unfolded cube lasso (`main.tex:1398-1408`, repaired with inclusive upper bound `δ' + ω'`,
witnessing Lemma 5, `main.tex:1419-1421`): given a cube lasso of `C` with `δ' * n = δ`
and `(ω' + 1) * n = ω + 1`, each unfolded cube `c'_i` combines `c_{i * n + j}` across phases
`j ∈ [0, n)`. -/
def unfoldedCubeLasso {C : Circuit ι κ} {δ ω n δ' ω' : ℕ}
    (hn : 0 < n) (lasso : CubeLasso C δ ω)
    (hδ : δ' * n = δ) (hω : (ω' + 1) * n = ω + 1) :
    CubeLasso (unfoldedCircuit (α := α) (β := β) C n hn) δ' ω' where
  cubes i :=
    { lits := Finset.univ.biUnion fun j : Fin n =>
        (lasso.cubes ⟨i.1 * n + j.1, unfolded_index_lt hδ hω i.2 j.2⟩).lits.image
          (fun lit => (UnfoldLatch.phase j lit.1, lit.2))
      consistent v := by
        rintro ⟨h1, h2⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨j1, _, h1'⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨j2, _, h2'⟩
        rcases Finset.mem_image.mp h1' with ⟨⟨l1, b1⟩, hl1, heq1⟩
        rcases Finset.mem_image.mp h2' with ⟨⟨l2, b2⟩, hl2, heq2⟩
        simp only [Prod.mk.injEq] at heq1 heq2
        rcases heq1 with ⟨hv1, rfl⟩
        rcases heq2 with ⟨hv2, rfl⟩
        have hEq := hv1.trans hv2.symm
        injection hEq with hj hl
        subst hj
        subst hl
        exact (lasso.cubes _).consistent l1 ⟨hl1, hl2⟩ }
  cubes_latches i lit hlit := by
    rcases Finset.mem_biUnion.mp hlit with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨lit₀, hlit₀, rfl⟩
    have hlC : lit₀.1 ∈ C.latches := lasso.cubes_latches _ lit₀ hlit₀
    rw [unfoldedCircuit_latches]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(j, lit₀.1), Finset.mem_product.mpr ⟨Finset.mem_univ _, hlC⟩, rfl⟩)
  init σ hR := by
    have hR' := (unfoldedCircuit_isResetState_iff C n hn σ).mp hR
    have hn_le : n ≤ δ + ω + 1 := by
      have : 1 * n ≤ (ω' + 1) * n := Nat.mul_le_mul_right n (Nat.succ_pos ω')
      omega
    have hPhaseSat : ∀ (j : ℕ) (hj : j < n),
        (lasso.cubes ⟨j, by omega⟩).Satisfies (unfoldPhaseState n hn ⟨j, hj⟩ σ ∘ Sum.inr) := by
      intro j
      induction j with
      | zero =>
        intro _
        exact lasso.init (unfoldPhaseState n hn ⟨0, hn⟩ σ) hR'.1
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hst := hR'.2 ⟨j, by omega⟩
        exact lasso.step ⟨j, by omega⟩ _ _ hprev hst
    rw [Cube.satisfies_iff]
    intro lit hlit
    rcases Finset.mem_biUnion.mp hlit with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨lit₀, hlit₀, rfl⟩
    have hsat := (Cube.satisfies_iff.mp (hPhaseSat j.1 j.2)) lit₀ (by simpa using hlit₀)
    simpa [Literal.eval_eq_true_iff] using hsat
  step i σ σ' hSat hStep := by
    have hSt := (unfoldedCircuit_isStep_iff C n hn σ σ').mp hStep
    have hLastBound : i.1 * n + (n - 1) < δ + ω := by
      have hi : i.1 + 1 ≤ δ' + ω' := i.2
      have hmul : (i.1 + 1) * n ≤ (δ' + ω') * n := Nat.mul_le_mul_right n hi
      have htot : (δ' + ω') * n + n = δ + ω + 1 := by
        calc
          (δ' + ω') * n + n = δ' * n + (ω' * n + n) := by rw [Nat.add_mul, Nat.add_assoc]
          _ = δ' * n + (ω' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          _ = δ + ω + 1 := by rw [hδ, hω, Nat.add_assoc]
      have h1 : (i.1 + 1) * n = i.1 * n + n := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hLastSat : (lasso.cubes ⟨i.1 * n + (n - 1), by omega⟩).Satisfies
        (unfoldPhaseState n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ σ ∘ Sum.inr) := by
      rw [Cube.satisfies_iff] at hSat ⊢
      intro lit hlit
      have hmem : ((UnfoldLatch.phase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ lit.1 :
            UnfoldLatch ι κ β n), lit.2) ∈
          Finset.univ.biUnion (fun j : Fin n =>
            (lasso.cubes ⟨i.1 * n + j.1,
              unfolded_index_lt hδ hω (Nat.lt_succ_of_lt i.2) j.2⟩).lits.image
              (fun lit => ((UnfoldLatch.phase j lit.1 : UnfoldLatch ι κ β n), lit.2))) := by
        refine Finset.mem_biUnion.mpr ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, Finset.mem_univ _, ?_⟩
        exact Finset.mem_image.mpr ⟨lit, hlit, rfl⟩
      simpa [Literal.eval_eq_true_iff] using hSat _ hmem
    have hPhaseSat : ∀ (j : ℕ) (hj : j < n),
        (lasso.cubes ⟨(i.1 + 1) * n + j,
          unfolded_index_lt hδ hω (Nat.succ_lt_succ i.2) hj⟩).Satisfies
          (unfoldPhaseState n hn ⟨j, hj⟩ σ' ∘ Sum.inr) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hstep0 := lasso.step ⟨i.1 * n + (n - 1), hLastBound⟩ _ _ hLastSat hSt.2.1
        have hidx : i.1 * n + (n - 1) + 1 = (i.1 + 1) * n + 0 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have heq : (⟨i.1 * n + (n - 1) + 1, by omega⟩ : Fin (δ + ω + 1)) =
            ⟨(i.1 + 1) * n + 0, unfolded_index_lt hδ hω (Nat.succ_lt_succ i.2) hn⟩ :=
          Fin.ext hidx
        simpa [heq] using hstep0
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hlt : (i.1 + 1) * n + j < δ + ω := by
          have := unfolded_index_lt hδ hω (Nat.succ_lt_succ i.2) hj
          dsimp only [Nat.succ_eq_add_one] at this
          omega
        exact lasso.step ⟨(i.1 + 1) * n + j, hlt⟩ _ _ hprev (hSt.2.2 ⟨j, by omega⟩)
    rw [Cube.satisfies_iff]
    intro lit hlit
    rcases Finset.mem_biUnion.mp hlit with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨lit₀, hlit₀, rfl⟩
    have hsat := (Cube.satisfies_iff.mp (hPhaseSat j.1 j.2)) lit₀ (by simpa using hlit₀)
    simpa [Literal.eval_eq_true_iff] using hsat
  loopBack σ σ' hSat hStep := by
    have hSt := (unfoldedCircuit_isStep_iff C n hn σ σ').mp hStep
    have hLastIdx : (δ' + ω') * n + (n - 1) = δ + ω := by
      have htot : (δ' + ω') * n + n = δ + ω + 1 := by
        calc
          (δ' + ω') * n + n = δ' * n + (ω' * n + n) := by rw [Nat.add_mul, Nat.add_assoc]
          _ = δ' * n + (ω' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          _ = δ + ω + 1 := by rw [hδ, hω, Nat.add_assoc]
      omega
    have hLastSat : (lasso.cubes (Fin.last (δ + ω))).Satisfies
        (unfoldPhaseState n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ σ ∘ Sum.inr) := by
      rw [Cube.satisfies_iff] at hSat ⊢
      intro lit hlit
      have hmem : ((UnfoldLatch.phase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ lit.1 :
            UnfoldLatch ι κ β n), lit.2) ∈
          Finset.univ.biUnion (fun j : Fin n =>
            (lasso.cubes ⟨(δ' + ω') * n + j.1,
              unfolded_index_lt hδ hω (Nat.lt_succ_self _) j.2⟩).lits.image
              (fun lit => ((UnfoldLatch.phase j lit.1 : UnfoldLatch ι κ β n), lit.2))) := by
        refine Finset.mem_biUnion.mpr ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, Finset.mem_univ _, ?_⟩
        refine Finset.mem_image.mpr ⟨lit, ?_, rfl⟩
        have heq : (⟨(δ' + ω') * n + (n - 1),
            unfolded_index_lt hδ hω (Nat.lt_succ_self _) (Nat.sub_lt hn zero_lt_one)⟩ :
            Fin (δ + ω + 1)) = Fin.last (δ + ω) :=
          Fin.ext (by dsimp only [Fin.val_last]; exact hLastIdx)
        rwa [heq]
      simpa [Literal.eval_eq_true_iff] using hSat _ hmem
    have hn_le : n ≤ ω + 1 := by
      have : 1 * n ≤ (ω' + 1) * n := Nat.mul_le_mul_right n (Nat.succ_pos ω')
      omega
    have hPhaseSat : ∀ (j : ℕ) (hj : j < n),
        (lasso.cubes ⟨δ' * n + j, by omega⟩).Satisfies
          (unfoldPhaseState n hn ⟨j, hj⟩ σ' ∘ Sum.inr) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hlb := lasso.loopBack _ _ hLastSat hSt.2.1
        have heq : (⟨δ' * n + 0, by omega⟩ : Fin (δ + ω + 1)) = ⟨δ, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [heq]
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        exact lasso.step ⟨δ' * n + j, by omega⟩ _ _ hprev (hSt.2.2 ⟨j, by omega⟩)
    rw [Cube.satisfies_iff]
    intro lit hlit
    rcases Finset.mem_biUnion.mp hlit with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨lit₀, hlit₀, rfl⟩
    have hsat := (Cube.satisfies_iff.mp (hPhaseSat j.1 j.2)) lit₀ (by simpa using hlit₀)
    simpa [Literal.eval_eq_true_iff] using hsat

/-- Cube literal membership for `unfoldedCubeLasso`. -/
theorem mem_unfoldedCubeLasso_lits {C : Circuit ι κ} {δ ω n δ' ω' : ℕ}
    (hn : 0 < n) (lasso : CubeLasso C δ ω)
    (hδ : δ' * n = δ) (hω : (ω' + 1) * n = ω + 1)
    (i : Fin (δ' + ω' + 1)) (j : Fin n) (lit : Literal κ)
    (hlit : lit ∈ (lasso.cubes ⟨i.1 * n + j.1, unfolded_index_lt hδ hω i.2 j.2⟩).lits) :
    (UnfoldLatch.phase j lit.1, lit.2) ∈
      ((unfoldedCubeLasso (α := α) (β := β) hn lasso hδ hω).cubes i).lits := by
  simp only [unfoldedCubeLasso, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨j, lit, hlit, rfl⟩

/-- Lemma 5 (`main.tex:1419-1421`) generalized to a `d`-forwarded circuit with `d ≤ δ`. -/
def unfoldedForwardedCubeLasso {C : Circuit ι κ} {δ ω d n δ' ω' : ℕ}
    (hn : 0 < n) (hd : d ≤ δ) (lasso : CubeLasso C δ ω)
    (hδ : δ' * n + d = δ) (hω : (ω' + 1) * n = ω + 1) :
    CubeLasso (unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn) δ' ω' :=
  unfoldedCubeLasso (α := α) (β := β) hn (forwardedCubeLasso lasso hd) (by omega) hω

/-- Loop invariant `φ = ⋁_{i ∈ [0, δ' + ω']} c'_i` of any cube lasso `lasso`
(Definition *Unfolded loop invariant*, `main.tex:1409-1417`). -/
noncomputable def lassoLoopInvariant {ι₀ κ₀ : Type*} [DecidableEq ι₀] [DecidableEq κ₀]
    {C₀ : Circuit ι₀ κ₀} {δ₀ ω₀ : ℕ} (lasso : CubeLasso C₀ δ₀ ω₀) : Form (ι₀ ⊕ κ₀) :=
  finsetOr (Finset.univ : Finset (Fin (δ₀ + ω₀ + 1)))
    (fun i => (lasso.cubes i).toCircuitCube.toForm)

/-- Evaluation characterization of `lassoLoopInvariant`. -/
theorem eval_lassoLoopInvariant_eq_true_iff {ι₀ κ₀ : Type*} [DecidableEq ι₀] [DecidableEq κ₀]
    {C₀ : Circuit ι₀ κ₀} {δ₀ ω₀ : ℕ} (lasso : CubeLasso C₀ δ₀ ω₀)
    (σ : ι₀ ⊕ κ₀ → Bool) :
    eval σ (lassoLoopInvariant lasso) = true ↔
      ∃ i : Fin (δ₀ + ω₀ + 1), (lasso.cubes i).Satisfies (σ ∘ Sum.inr) := by
  simp only [lassoLoopInvariant, eval_finsetOr_eq_true_iff, Finset.mem_univ, true_and,
    Cube.eval_toForm_eq_true_iff, Cube.satisfies_toCircuitCube_iff]

/-- Every cube lasso's disjunction `lassoLoopInvariant` is an inductive invariant in `C₀`. -/
theorem lassoLoopInvariant_inductive {ι₀ κ₀ : Type*} [DecidableEq ι₀] [DecidableEq κ₀]
    {C₀ : Circuit ι₀ κ₀} {δ₀ ω₀ : ℕ} (lasso : CubeLasso C₀ δ₀ ω₀) :
    C₀.InductiveInvariant (lassoLoopInvariant lasso) := by
  rw [Circuit.inductiveInvariant_iff]
  refine ⟨?_, ?_⟩
  · intro σ hR
    rw [eval_lassoLoopInvariant_eq_true_iff]
    exact ⟨0, lasso.init σ hR⟩
  · intro σ σ' hInv hStep
    rw [eval_lassoLoopInvariant_eq_true_iff] at hInv ⊢
    rcases hInv with ⟨i, hi⟩
    by_cases hlt : i.1 < δ₀ + ω₀
    · exact ⟨⟨i.1 + 1, by omega⟩, lasso.step ⟨i.1, hlt⟩ σ σ' hi hStep⟩
    · have hlast : i = Fin.last (δ₀ + ω₀) := Fin.ext (by simp; omega)
      subst hlast
      exact ⟨⟨δ₀, by omega⟩, lasso.loopBack σ σ' hi hStep⟩

/-- Variables of `lassoLoopInvariant` are all latches in `C₀.latches`. -/
theorem vars_lassoLoopInvariant {ι₀ κ₀ : Type*} [DecidableEq ι₀] [DecidableEq κ₀]
    {C₀ : Circuit ι₀ κ₀} {δ₀ ω₀ : ℕ} (lasso : CubeLasso C₀ δ₀ ω₀) :
    ∀ v ∈ vars (lassoLoopInvariant lasso),
      Sum.elim (· ∈ C₀.inputs) (· ∈ C₀.latches) v := by
  intro v hv
  rcases mem_vars_finsetOr.mp hv with ⟨i, _, hvi⟩
  rcases Cube.mem_vars_toForm.mp hvi with ⟨b, hlit⟩
  rw [Cube.lits_toCircuitCube] at hlit
  rcases Finset.mem_image.mp hlit with ⟨lit₀, hlit₀, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact lasso.cubes_latches i lit₀ hlit₀

/-- Unfolded loop invariant `φ` for the `d`-forwarded, `n`-unfolded circuit (`main.tex:1409-1417`).
-/
noncomputable def unfoldedLoopInvariant {C : Circuit ι κ} {δ ω d n δ' ω' : ℕ}
    (hn : 0 < n) (hd : d ≤ δ) (lasso : CubeLasso C δ ω)
    (hδ : δ' * n + d = δ) (hω : (ω' + 1) * n = ω + 1) :
    Form (UnfoldIn (ForwardIn ι d) α n ⊕ UnfoldLatch (ForwardIn ι d) (ForwardLatch κ d) β n) :=
  lassoLoopInvariant (unfoldedForwardedCubeLasso (α := α) (β := β) hn hd lasso hδ hω)

/-- Variables occurring in `unfoldedLoopInvariant` belong to the unfolded forwarded circuit. -/
theorem vars_unfoldedLoopInvariant {C : Circuit ι κ} {δ ω d n δ' ω' : ℕ}
    (hn : 0 < n) (hd : d ≤ δ) (lasso : CubeLasso C δ ω)
    (hδ : δ' * n + d = δ) (hω : (ω' + 1) * n = ω + 1) :
    ∀ v ∈ vars (unfoldedLoopInvariant (α := α) (β := β) hn hd lasso hδ hω),
      Sum.elim (· ∈ (unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn).inputs)
        (· ∈ (unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn).latches) v := by
  intro v hv
  exact vars_lassoLoopInvariant (unfoldedForwardedCubeLasso (α := α) (β := β) hn hd lasso hδ hω) v
    (by simpa [unfoldedLoopInvariant] using hv)

/-- Lift a latch-level `SignalTarget κ` to a target at phase `p` inside the `d`-forwarded,
`n`-unfolded circuit. -/
def liftSignalTarget (d n : ℕ) (p : Fin n) :
    SignalTarget κ → SignalTarget (UnfoldLatch (ForwardIn ι d) (ForwardLatch κ d) β n)
  | .inl b => .inl b
  | .inr (k, b) => .inr (.phase p (.main k), b)

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq β] in
/-- Constant case of `liftSignalTarget`. -/
@[simp] theorem liftSignalTarget_inl (d n : ℕ) (p : Fin n) (b : Bool) :
    liftSignalTarget (ι := ι) (κ := κ) (β := β) d n p (.inl b) = .inl b := by rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq β] in
/-- Literal case of `liftSignalTarget`. -/
@[simp] theorem liftSignalTarget_inr (d n : ℕ) (p : Fin n) (k : κ) (b : Bool) :
    liftSignalTarget (ι := ι) (κ := κ) (β := β) d n p (.inr (k, b)) =
      .inr (.phase p (.main k), b) := by rfl

/-- Lemma 6 (`main.tex:1422-1434`, repaired with `i ∈ [0, n)` and delay offset `+ d`):
the unfolded loop invariant `φ` is an inductive invariant in the `d`-forwarded, `n`-unfolded circuit
and implies `l^p ≃ λ_l^p` for every latch `l ∈ Γ` with a periodic signal and every phase
`p ∈ [0, n)`. -/
theorem unfoldedLoopInvariant_inductive {C : Circuit ι κ} {δ ω d n δ' ω' : ℕ}
    (hn : 0 < n) (hd : d ≤ δ) (lasso : CubeLasso C δ ω)
    (hδ : δ' * n + d = δ) (hω : (ω' + 1) * n = ω + 1)
    (Γ : Finset κ) (sig : ∀ l ∈ Γ, PeriodicSignal lasso l d n) :
    let C' := unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn
    let φ := unfoldedLoopInvariant (α := α) (β := β) hn hd lasso hδ hω
    C'.InductiveInvariant φ ∧
    ∀ σ, eval σ φ = true →
      ∀ l (hl : l ∈ Γ) (p : Fin n),
        σ (.inr (.phase p (.main l))) =
          eval σ (liftSignalTarget (ι := ι) (β := β) d n p ((sig l hl).phases p)).toForm := by
  intro C' φ
  refine ⟨lassoLoopInvariant_inductive _, ?_⟩
  intro σ hφ l hl p
  rw [show φ = lassoLoopInvariant
      (unfoldedForwardedCubeLasso (α := α) (β := β) hn hd lasso hδ hω) from rfl,
    eval_lassoLoopInvariant_eq_true_iff] at hφ
  rcases hφ with ⟨i, hi⟩
  let ps := sig l hl
  have hk0 : ps.k0 = δ' := by
    have h1 := ps.hδ
    have : ps.k0 * n = δ' * n := by omega
    exact Nat.eq_of_mul_eq_mul_right hn this
  have hk1 : ps.k1 = ω' + 1 := by
    have h1 := ps.hω
    have : ps.k1 * n = (ω' + 1) * n := by omega
    exact Nat.eq_of_mul_eq_mul_right hn this
  have hBound : d + p.1 + i.1 * n < δ + ω + 1 := by
    have h1 := unfolded_index_lt (δ := δ - d) (by omega) hω i.2 p.2
    omega
  let τ : κ → Bool := fun k => σ (.inr (.phase p (.main k)))
  have hCubeSat : (lasso.cubes ⟨d + p.1 + i.1 * n, hBound⟩).Satisfies τ := by
    rw [Cube.satisfies_iff] at hi ⊢
    intro lit hlit
    have hidx : d + (i.1 * n + p.1) = d + p.1 + i.1 * n := by omega
    have hlitFwd : (ForwardLatch.main lit.1, lit.2) ∈
        ((forwardedCubeLasso lasso hd).cubes
          ⟨i.1 * n + p.1, unfolded_index_lt (δ := δ - d) (by omega) hω i.2 p.2⟩).lits := by
      rw [forwardedCubeLasso_cubes, Cube.lits_map]
      refine Finset.mem_image.mpr ⟨lit, ?_, rfl⟩
      have heq : (⟨d + (i.1 * n + p.1), by omega⟩ : Fin (δ + ω + 1)) =
          ⟨d + p.1 + i.1 * n, hBound⟩ := Fin.ext hidx
      rwa [heq]
    have hmem := mem_unfoldedCubeLasso_lits (α := α) (β := β) hn (forwardedCubeLasso lasso hd)
      (by omega) hω i p (ForwardLatch.main lit.1, lit.2) hlitFwd
    simpa [Literal.eval_eq_true_iff, τ] using hi _ hmem
  have hper := ps.periodic p ⟨i.1, by omega⟩ τ hCubeSat
  rw [eval_signalTarget_toForm]
  cases hph : ps.phases p with
  | inl b => simpa [liftSignalTarget, hph] using hper
  | inr lit =>
    rcases lit with ⟨k, b⟩
    simpa [liftSignalTarget, hph, τ, Literal.eval] using hper

end UnfoldedLasso

/-! ### Factor circuit (`def:fac`) and composite witness circuit (`def:compwit`, `thm:compwit`) -/

section FactorAndComposite

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Factor circuit (`def:fac`, `main.tex:452-479`): replaces each latch `l`'s reset and transition
functions according to its periodic signal target `sig l` (constant, positive latch representative,
or negated latch representative). -/
def Circuit.factorCircuit (C : Circuit ι κ) (sig : κ → SignalTarget κ)
    (hSig : ∀ l ∈ C.latches, ∀ k b, sig l = .inr (k, b) → k ∈ C.latches) :
    Circuit ι κ where
  inputs := C.inputs
  latches := C.latches
  reset l :=
    match sig l with
    | .inl b => constForm b
    | .inr (k, true) => C.reset k
    | .inr (k, false) => Proposition.neg (C.reset k)
  trans l :=
    match sig l with
    | .inl b => constForm b
    | .inr (k, true) => C.trans k
    | .inr (k, false) => Proposition.neg (C.trans k)
  prop := C.prop
  reset_vars l hl v hv := by
    cases hs : sig l with
    | inl b => simp [hs] at hv
    | inr lit =>
      rcases lit with ⟨k, b⟩
      have hk := hSig l hl k b hs
      cases b with
      | true =>
        simp only [hs] at hv
        exact C.reset_vars k hk v hv
      | false =>
        simp only [hs, vars_neg] at hv
        exact C.reset_vars k hk v hv
  trans_vars l hl v hv := by
    cases hs : sig l with
    | inl b => simp [hs] at hv
    | inr lit =>
      rcases lit with ⟨k, b⟩
      have hk := hSig l hl k b hs
      cases b with
      | true =>
        simp only [hs] at hv
        exact C.trans_vars k hk v hv
      | false =>
        simp only [hs, vars_neg] at hv
        exact C.trans_vars k hk v hv
  prop_vars := C.prop_vars

/-- Inputs of `factorCircuit` coincide with `C.inputs`. -/
@[simp] theorem Circuit.factorCircuit_inputs (C : Circuit ι κ) (sig : κ → SignalTarget κ)
    (hSig : ∀ l ∈ C.latches, ∀ k b, sig l = .inr (k, b) → k ∈ C.latches) :
    (C.factorCircuit sig hSig).inputs = C.inputs := by rfl

/-- Latches of `factorCircuit` coincide with `C.latches`. -/
@[simp] theorem Circuit.factorCircuit_latches (C : Circuit ι κ) (sig : κ → SignalTarget κ)
    (hSig : ∀ l ∈ C.latches, ∀ k b, sig l = .inr (k, b) → k ∈ C.latches) :
    (C.factorCircuit sig hSig).latches = C.latches := by rfl

/-- Property of `factorCircuit` coincides with `C.prop`. -/
@[simp] theorem Circuit.factorCircuit_prop (C : Circuit ι κ) (sig : κ → SignalTarget κ)
    (hSig : ∀ l ∈ C.latches, ∀ k b, sig l = .inr (k, b) → k ∈ C.latches) :
    (C.factorCircuit sig hSig).prop = C.prop := by rfl

/-- Reset formula of `factorCircuit` at a latch mapped to a Boolean constant. -/
theorem Circuit.factorCircuit_reset_const (C : Circuit ι κ) (sig : κ → SignalTarget κ)
    (hSig : ∀ l ∈ C.latches, ∀ k b, sig l = .inr (k, b) → k ∈ C.latches)
    {l : κ} {b : Bool} (h : sig l = .inl b) :
    (C.factorCircuit sig hSig).reset l = constForm b :=
  show (C.factorCircuit sig hSig).reset l = constForm b from by
    simp [Circuit.factorCircuit, h]

/-- Transition formula of `factorCircuit` at a latch mapped to a Boolean constant. -/
theorem Circuit.factorCircuit_trans_const (C : Circuit ι κ) (sig : κ → SignalTarget κ)
    (hSig : ∀ l ∈ C.latches, ∀ k b, sig l = .inr (k, b) → k ∈ C.latches)
    {l : κ} {b : Bool} (h : sig l = .inl b) :
    (C.factorCircuit sig hSig).trans l = constForm b :=
  show (C.factorCircuit sig hSig).trans l = constForm b from by
    simp [Circuit.factorCircuit, h]

/-- Reset formula of `factorCircuit` at a latch mapped to a positive literal `(k, true)`. -/
theorem Circuit.factorCircuit_reset_pos (C : Circuit ι κ) (sig : κ → SignalTarget κ)
    (hSig : ∀ l ∈ C.latches, ∀ k b, sig l = .inr (k, b) → k ∈ C.latches)
    {l k : κ} (h : sig l = .inr (k, true)) :
    (C.factorCircuit sig hSig).reset l = C.reset k :=
  show (C.factorCircuit sig hSig).reset l = C.reset k from by
    simp [Circuit.factorCircuit, h]

/-- Transition formula of `factorCircuit` at a latch mapped to a positive literal `(k, true)`. -/
theorem Circuit.factorCircuit_trans_pos (C : Circuit ι κ) (sig : κ → SignalTarget κ)
    (hSig : ∀ l ∈ C.latches, ∀ k b, sig l = .inr (k, b) → k ∈ C.latches)
    {l k : κ} (h : sig l = .inr (k, true)) :
    (C.factorCircuit sig hSig).trans l = C.trans k :=
  show (C.factorCircuit sig hSig).trans l = C.trans k from by
    simp [Circuit.factorCircuit, h]

/-- Composite witness circuit (`def:compwit`, `main.tex:752-784`): combines `C`'s latches and
transitions with the auxiliary latches `M' \ L'` of `W'` and strengthens the property to
`φ ∧ Q'`. -/
def compositeWitnessCircuit (C C' W' : Circuit ι κ) (φ : Form (ι ⊕ κ))
    (hφVars : ∀ v ∈ vars φ, Sum.elim (· ∈ C.inputs) (· ∈ C.latches) v)
    (hLatches : C'.latches = C.latches) :
    Circuit ι κ where
  inputs := C.inputs ∪ W'.inputs
  latches := C.latches ∪ (W'.latches \ C'.latches)
  reset l := if l ∈ C.latches then C.reset l else W'.reset l
  trans l := if l ∈ C.latches then C.trans l else W'.trans l
  prop := .and φ W'.prop
  reset_vars l hl v hv := by
    by_cases hlC : l ∈ C.latches
    · simp only [hlC, ↓reduceIte] at hv
      have hvC := C.reset_vars l hlC v hv
      cases v with
      | inl i => exact Finset.mem_union_left _ hvC
      | inr k => exact Finset.mem_union_left _ hvC
    · simp only [hlC, ↓reduceIte] at hv
      have hlW : l ∈ W'.latches := by
        rcases Finset.mem_union.mp hl with h | h
        · exact absurd h hlC
        · exact (Finset.mem_sdiff.mp h).1
      have hvW := W'.reset_vars l hlW v hv
      cases v with
      | inl i => exact Finset.mem_union_right _ hvW
      | inr k =>
        by_cases hkC : k ∈ C.latches
        · exact Finset.mem_union_left _ hkC
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvW, hLatches ▸ hkC⟩)
  trans_vars l hl v hv := by
    by_cases hlC : l ∈ C.latches
    · simp only [hlC, ↓reduceIte] at hv
      have hvC := C.trans_vars l hlC v hv
      cases v with
      | inl i => exact Finset.mem_union_left _ hvC
      | inr k => exact Finset.mem_union_left _ hvC
    · simp only [hlC, ↓reduceIte] at hv
      have hlW : l ∈ W'.latches := by
        rcases Finset.mem_union.mp hl with h | h
        · exact absurd h hlC
        · exact (Finset.mem_sdiff.mp h).1
      have hvW := W'.trans_vars l hlW v hv
      cases v with
      | inl i => exact Finset.mem_union_right _ hvW
      | inr k =>
        by_cases hkC : k ∈ C.latches
        · exact Finset.mem_union_left _ hkC
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvW, hLatches ▸ hkC⟩)
  prop_vars v hv := by
    rw [vars_and] at hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · have hvC := hφVars v h1
      cases v with
      | inl i => exact Finset.mem_union_left _ hvC
      | inr k => exact Finset.mem_union_left _ hvC
    · have hvW := W'.prop_vars v h2
      cases v with
      | inl i => exact Finset.mem_union_right _ hvW
      | inr k =>
        by_cases hkC : k ∈ C.latches
        · exact Finset.mem_union_left _ hkC
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvW, hLatches ▸ hkC⟩)

/-- Theorem `thm:compwit` (`main.tex:787-792`, `1447-1468`): if `C` is stratified, `C'` is the
factor circuit of `C` with respect to signal targets `sig`, `φ` is an inductive invariant of `C`
implying `l ≃ sig l` on `C.latches`, and `W'` is a witness circuit of `C'`, then
`compositeWitnessCircuit C C' W' φ` is a witness circuit of `C`. -/
theorem compositeWitnessCircuit_isWitness {C W' : Circuit ι κ}
    (hStratC : C.Stratified)
    (sig : κ → SignalTarget κ)
    (hSig : ∀ l ∈ C.latches, ∀ k b, sig l = .inr (k, b) → k ∈ C.latches)
    (φ : Form (ι ⊕ κ))
    (hφVars : ∀ v ∈ vars φ, Sum.elim (· ∈ C.inputs) (· ∈ C.latches) v)
    (hφInv : C.InductiveInvariant φ)
    (hφSig : ∀ σ, eval σ φ = true → ∀ l ∈ C.latches, σ (.inr l) = eval σ (sig l).toForm)
    (hW' : IsWitnessCircuit W' (C.factorCircuit sig hSig)) :
    IsWitnessCircuit
      (compositeWitnessCircuit C (C.factorCircuit sig hSig) W' φ hφVars
        (C.factorCircuit_latches sig hSig)) C := by
  let C' := C.factorCircuit sig hSig
  let W := compositeWitnessCircuit C C' W' φ hφVars (C.factorCircuit_latches sig hSig)
  refine ⟨?_, ?_, ?_⟩
  · rw [Circuit.stratified_iff] at hStratC
    have hStratW' := hW'.stratified
    rw [Circuit.stratified_iff] at hStratW'
    rcases hStratC with ⟨rankC, hRankC⟩
    rcases hStratW' with ⟨rankW', hRankW'⟩
    let M : ℕ := C.latches.sup rankC + 1
    rw [Circuit.stratified_iff]
    refine ⟨fun l => if l ∈ C.latches then rankC l else M + rankW' l, ?_⟩
    intro l hl
    by_cases hlC : l ∈ C.latches
    · simp only [compositeWitnessCircuit, hlC, ↓reduceIte]
      rcases hRankC l hlC with hself | hlt
      · exact Or.inl hself
      · right
        intro k hk
        have hkC : k ∈ C.latches := C.reset_vars l hlC (.inr k) hk
        simp only [hkC, ↓reduceIte]
        exact hlt k hk
    · have hlW' : l ∈ W'.latches := by
        rcases Finset.mem_union.mp hl with h | h
        · exact absurd h hlC
        · exact (Finset.mem_sdiff.mp h).1
      simp only [compositeWitnessCircuit, hlC, ↓reduceIte]
      rcases hRankW' l hlW' with hself | hlt
      · exact Or.inl hself
      · right
        intro k hk
        by_cases hkC : k ∈ C.latches
        · simp only [hkC, ↓reduceIte]
          have hle : rankC k < M := Nat.lt_succ_of_le (Finset.le_sup (f := rankC) hkC)
          omega
        · simp only [hkC, ↓reduceIte]
          have := hlt k hk
          omega
  · refine ⟨?_, ?_, ?_⟩
    · intro l hl
      have hlC : l ∈ C.latches := (Finset.mem_inter.mp hl).1
      simp only [compositeWitnessCircuit, hlC, ↓reduceIte]
      exact SemEquiv.refl _
    · intro l hl
      have hlC : l ∈ C.latches := (Finset.mem_inter.mp hl).1
      simp only [compositeWitnessCircuit, hlC, ↓reduceIte]
      exact SemEquiv.refl _
    · rw [semImp_iff]
      intro σ hQ
      simp only [compositeWitnessCircuit, eval_and, Bool.and_eq_true] at hQ
      exact hW'.sim.prop_imp.eval_eq_true σ hQ.2
  · rw [Circuit.inductiveInvariant_iff]
    refine ⟨?_, ?_⟩
    · intro σ hRW
      have hRC : C.IsResetState σ := by
        rw [Circuit.isResetState_iff]
        intro l hl
        have h := hRW.apply (l := l) (Finset.mem_union_left _ hl)
        simpa [compositeWitnessCircuit, hl] using h
      have hφσ : eval σ φ = true := hφInv.init hRC
      have hRW' : W'.IsResetState σ := by
        rw [Circuit.isResetState_iff]
        intro l hlW'
        by_cases hlC : l ∈ C.latches
        · have hlInter : l ∈ C'.latches ∩ W'.latches := Finset.mem_inter.mpr ⟨hlC, hlW'⟩
          rw [← (hW'.sim.reset_equiv l hlInter).eval_eq σ]
          have hsigl := hφSig σ hφσ l hlC
          cases hs : sig l with
          | inl b => simpa [Circuit.factorCircuit, hs] using hsigl
          | inr lit =>
            rcases lit with ⟨k, b⟩
            have hkC := hSig l hlC k b hs
            have hRk := hRC.apply hkC
            cases b with
            | true =>
              simp only [Circuit.factorCircuit, hs]
              simp only [hs, eval_signalTarget_inr, Literal.eval_mk, beq_true,
                Function.comp_apply] at hsigl
              rw [hsigl, hRk]
            | false =>
              simp only [Circuit.factorCircuit, hs, eval_neg]
              simp only [hs, eval_signalTarget_inr, Literal.eval_mk, beq_false,
                Function.comp_apply] at hsigl
              rw [hsigl, hRk]
        · have hlMem : l ∈ W.latches :=
            Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlW', hlC⟩)
          have h := hRW.apply hlMem
          simpa [W, compositeWitnessCircuit, hlC] using h
      simp only [compositeWitnessCircuit, eval_and, Bool.and_eq_true]
      exact ⟨hφσ, hW'.inductiveInv.init hRW'⟩
    · intro σ σ' hQ hStepW
      simp only [compositeWitnessCircuit, eval_and, Bool.and_eq_true] at hQ ⊢
      have hStepC : C.IsStep σ σ' := by
        rw [Circuit.isStep_iff]
        intro l hl
        have h := hStepW.apply (l := l) (Finset.mem_union_left _ hl)
        simpa [compositeWitnessCircuit, hl] using h
      have hφ' : eval σ' φ = true := hφInv.step hQ.1 hStepC
      have hStepW' : W'.IsStep σ σ' := by
        rw [Circuit.isStep_iff]
        intro l hlW'
        by_cases hlC : l ∈ C.latches
        · have hlInter : l ∈ C'.latches ∩ W'.latches := Finset.mem_inter.mpr ⟨hlC, hlW'⟩
          rw [← (hW'.sim.trans_equiv l hlInter).eval_eq σ]
          have hsigl := hφSig σ' hφ' l hlC
          cases hs : sig l with
          | inl b => simpa [Circuit.factorCircuit, hs] using hsigl
          | inr lit =>
            rcases lit with ⟨k, b⟩
            have hkC := hSig l hlC k b hs
            have hTk := hStepC.apply hkC
            cases b with
            | true =>
              simp only [Circuit.factorCircuit, hs]
              simp only [hs, eval_signalTarget_inr, Literal.eval_mk, beq_true,
                Function.comp_apply] at hsigl
              rw [hsigl, hTk]
            | false =>
              simp only [Circuit.factorCircuit, hs, eval_neg]
              simp only [hs, eval_signalTarget_inr, Literal.eval_mk, beq_false,
                Function.comp_apply] at hsigl
              rw [hsigl, hTk]
        · have hlMem : l ∈ W.latches :=
            Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlW', hlC⟩)
          have h := hStepW.apply hlMem
          simpa [W, compositeWitnessCircuit, hlC] using h
      exact ⟨hφ', hW'.inductiveInv.step hQ.2 hStepW'⟩

/-- Target assignment on the latches of `unfoldedCircuit (forwardedCircuit C d) n hn` induced by
a family of periodic signals on `C.latches`. Non-periodic latches map to themselves. -/
def unfoldedSignalMap {β : Type*}
    {C : Circuit ι κ} {δ ω d n : ℕ} {lasso : CubeLasso C δ ω}
    (sig : ∀ l ∈ C.latches, PeriodicSignal lasso l d n) :
    UnfoldLatch (ForwardIn ι d) (ForwardLatch κ d) β n →
      SignalTarget (UnfoldLatch (ForwardIn ι d) (ForwardLatch κ d) β n)
  | .phase p (.main l) =>
    if hl : l ∈ C.latches then
      liftSignalTarget (ι := ι) (β := β) d n p ((sig l hl).phases p)
    else
      .inr (.phase p (.main l), true)
  | l => .inr (l, true)

/-- Value of `unfoldedSignalMap` on a main latch `l ∈ C.latches`. -/
theorem unfoldedSignalMap_phase_main {β : Type*}
    {C : Circuit ι κ} {δ ω d n : ℕ} {lasso : CubeLasso C δ ω}
    (sig : ∀ l ∈ C.latches, PeriodicSignal lasso l d n)
    (p : Fin n) {l : κ} (hl : l ∈ C.latches) :
    unfoldedSignalMap (β := β) sig (.phase p (.main l)) =
      liftSignalTarget (ι := ι) (β := β) d n p ((sig l hl).phases p) := by
  simp [unfoldedSignalMap, hl]

/-- Value of `unfoldedSignalMap` on a history latch `phase p (hist t l)`. -/
theorem unfoldedSignalMap_phase_hist {β : Type*}
    {C : Circuit ι κ} {δ ω d n : ℕ} {lasso : CubeLasso C δ ω}
    (sig : ∀ l ∈ C.latches, PeriodicSignal lasso l d n)
    (p : Fin n) (t : Fin d) (l : κ) :
    unfoldedSignalMap (β := β) sig (.phase p (.hist t l)) =
      .inr (.phase p (.hist t l), true) := by rfl

/-- Value of `unfoldedSignalMap` on a latched input `histIn p x`. -/
theorem unfoldedSignalMap_histIn {β : Type*}
    {C : Circuit ι κ} {δ ω d n : ℕ} {lasso : CubeLasso C δ ω}
    (sig : ∀ l ∈ C.latches, PeriodicSignal lasso l d n)
    (p : Fin (n - 1)) (x : ForwardIn ι d) :
    unfoldedSignalMap (β := β) sig (.histIn p x) = .inr (.histIn p x, true) := by rfl

/-- Target latches of `unfoldedSignalMap` remain inside the unfolded circuit's latch set. -/
theorem unfoldedSignalMap_mem_latches {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C : Circuit ι κ} {δ ω d n : ℕ} (hn : 0 < n) {lasso : CubeLasso C δ ω}
    (sig : ∀ l ∈ C.latches, PeriodicSignal lasso l d n) :
    ∀ l ∈ (unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn).latches,
      ∀ k b, unfoldedSignalMap (β := β) sig l = .inr (k, b) →
        k ∈ (unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn).latches := by
  intro l hl k b heq
  cases l with
  | phase p lf =>
    cases lf with
    | main l₁ =>
      by_cases hl₁ : l₁ ∈ C.latches
      · simp only [unfoldedSignalMap, hl₁, ↓reduceDIte] at heq
        cases hph : (sig l₁ hl₁).phases p with
        | inl c => simp [liftSignalTarget, hph] at heq
        | inr lit =>
          rcases lit with ⟨k₁, b₁⟩
          simp only [liftSignalTarget, hph, Sum.inr.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hk₁ : k₁ ∈ C.latches := (sig l₁ hl₁).phases_latches p k₁ b₁ hph
          rw [unfoldedCircuit_latches]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(p, ForwardLatch.main k₁), Finset.mem_product.mpr ⟨Finset.mem_univ _, by
              rw [forwardedCircuit_latches]
              exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk₁)⟩, rfl⟩)
      · simp only [unfoldedSignalMap, hl₁, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq] at heq
        exact heq.1 ▸ hl
    | hist t l₁ =>
      simp only [unfoldedSignalMap, Sum.inr.injEq, Prod.mk.injEq] at heq
      exact heq.1 ▸ hl
  | histIn p x =>
    simp only [unfoldedSignalMap, Sum.inr.injEq, Prod.mk.injEq] at heq
    exact heq.1 ▸ hl
  | extra e =>
    simp only [unfoldedSignalMap, Sum.inr.injEq, Prod.mk.injEq] at heq
    exact heq.1 ▸ hl

/-- Specialization of Theorem `thm:compwit` (`main.tex:787-792`) to a `d`-forwarded, `n`-unfolded
circuit with periodic signals extracted from a cube lasso and `φ = unfoldedLoopInvariant`. -/
theorem compositeWitnessCircuit_unfolded_isWitness {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C : Circuit ι κ} (hStratC : C.Stratified) {δ ω d n δ' ω' : ℕ}
    (hn : 0 < n) (hd : d ≤ δ) (lasso : CubeLasso C δ ω)
    (hδ : δ' * n + d = δ) (hω : (ω' + 1) * n = ω + 1)
    (sig : ∀ l ∈ C.latches, PeriodicSignal lasso l d n)
    {W' : Circuit (UnfoldIn (ForwardIn ι d) α n)
      (UnfoldLatch (ForwardIn ι d) (ForwardLatch κ d) β n)}
    (hW' : IsWitnessCircuit W'
      ((unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn).factorCircuit
        (unfoldedSignalMap (β := β) sig)
        (unfoldedSignalMap_mem_latches (α := α) (β := β) hn sig))) :
    IsWitnessCircuit
      (compositeWitnessCircuit
        (unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn)
        ((unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn).factorCircuit
          (unfoldedSignalMap (β := β) sig)
          (unfoldedSignalMap_mem_latches (α := α) (β := β) hn sig))
        W'
        (unfoldedLoopInvariant (α := α) (β := β) hn hd lasso hδ hω)
        (vars_unfoldedLoopInvariant (α := α) (β := β) hn hd lasso hδ hω)
        (Circuit.factorCircuit_latches _ _ _))
      (unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn) := by
  have hInv := unfoldedLoopInvariant_inductive (α := α) (β := β) hn hd lasso hδ hω C.latches sig
  apply compositeWitnessCircuit_isWitness
    (unfoldedCircuit_stratified (forwardedCircuit_stratified hStratC d) n hn)
    (unfoldedSignalMap (β := β) sig) (unfoldedSignalMap_mem_latches (α := α) (β := β) hn sig)
    (unfoldedLoopInvariant (α := α) (β := β) hn hd lasso hδ hω)
    (vars_unfoldedLoopInvariant (α := α) (β := β) hn hd lasso hδ hω) hInv.1 _ hW'
  intro σ hφ l _
  cases l with
  | phase p lf =>
    cases lf with
    | main l₁ =>
      by_cases hl₁ : l₁ ∈ C.latches
      · simp only [unfoldedSignalMap, hl₁, ↓reduceDIte]
        exact hInv.2 σ hφ l₁ hl₁ p
      · simp [unfoldedSignalMap, hl₁]
    | hist t l₁ => simp [unfoldedSignalMap]
  | histIn p x => simp [unfoldedSignalMap]
  | extra e => simp [unfoldedSignalMap]

end FactorAndComposite

end Papers.arxiv_2405_04297
