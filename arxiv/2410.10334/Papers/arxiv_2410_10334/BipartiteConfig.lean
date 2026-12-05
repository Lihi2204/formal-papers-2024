module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import Papers.arxiv_2410_10334.MagicSquare

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Bipartite Configuration Model and Derangement Expansion for $H(n, r)$

This module implements the self-contained configuration-model and derangement-expansion proof of
the factorial-ratio asymptotic for `MagicSquare.magicSquareCount n r` ($H(n, r)$) under standard
Lean axioms, backing Equation `\label{asymp}` of Souvik Ray, *Component Spectrum of Large Sparse
Uniformly Random Magical Squares* (`arXiv:2410.10334v1`, Section 1):

1. **Configuration model & fiber identity**: For each permutation
   $\sigma : \mathrm{Equiv.Perm}(\mathrm{Fin}\ n \times \mathrm{Fin}\ r)$, `configMagicSquare σ`
   records the `MagicSquare n r` with entries
   $a_{i, j}(\sigma) = \#\{a : \mathrm{Fin}\ r \mid (\sigma(i, a)).1 = j\}$. Each fiber over
   $A : \mathrm{MagicSquare}\ n\ r$ satisfies
   $\#\{\sigma \mid M(\sigma) = A\} \cdot \prod_{i, j} (A_{i, j})! = (r!)^{2n}$, yielding the exact
   weighted sum identity
   $(r!)^{2n} \cdot H(n, r) = \sum_{\sigma} \prod_{i, j} (a_{i, j}(\sigma))!$.
2. **Derangement expansion & matrix-$D$ decomposition**: Expanding each $(a_{i, j}(\sigma))!$ via
   `Nat.sum_choose_mul_numDerangements` (`PaperLib.Combinatorics.Derangements.Rencontre`) and
   interchanging sums gives
   $\frac{(r!)^{2n}}{(nr)!} H(n, r) = \sum_{D \in \mathcal{D}(n, r)} w(n, r, D)$,
   where $\mathcal{D}(n, r)$ is the finite set of nonnegative integer matrices with no `1` entries
   and row/column sums $\le r$.
3. **Isolated-2 matching sum and defect-core $O(1/n)$ bound**: Splitting each
   $D \in \mathcal{D}(n, r)$ into its isolated-2 matching part $D_{\mathrm{match}}$ and defect
   core $D_{\mathrm{def}}$, we evaluate the pure matching sum
   $S_{\mathrm{match}}(n, r) = \exp((r - 1)^2 / 2) + O(1/n)$ and bound the defect-core sum
   $\sum_{D_{\mathrm{def}} \neq 0} w(n, r, D) = O(1/n)$ via the connected-component inequality
   $6(u' + v') \le 5 K'$ and factorial decay, proving under standard Lean axioms that
   $\left|\frac{(r!)^{2n}}{(nr)!} H(n, r) - \exp((r - 1)^2 / 2)\right| \le C / n$.

## Main declarations

* `Papers.arxiv_2410_10334.MagicSquare.configEntry`,
  `Papers.arxiv_2410_10334.MagicSquare.configMagicSquare`,
  `Papers.arxiv_2410_10334.MagicSquare.card_fiber_mul_prod_factorial`,
  `Papers.arxiv_2410_10334.MagicSquare.factorial_pow_mul_magicSquareCount_eq_sum`.
* `Papers.arxiv_2410_10334.MagicSquare.DerangMatrix`,
  `Papers.arxiv_2410_10334.MagicSquare.derangWeight`,
  `Papers.arxiv_2410_10334.MagicSquare.magicSquareCount_ratio_eq_sum_derangWeight`.
* `Papers.arxiv_2410_10334.MagicSquare.isolatedTwoPart`,
  `Papers.arxiv_2410_10334.MagicSquare.defectCore`,
  `Papers.arxiv_2410_10334.MagicSquare.matchingSum`,
  `Papers.arxiv_2410_10334.MagicSquare.sum_derangWeight_pureMatch_eq_matchingSum`,
  `Papers.arxiv_2410_10334.MagicSquare.matchingSum_asymptotic`,
  `Papers.arxiv_2410_10334.MagicSquare.sum_derangWeight_defect_le`,
  `Papers.arxiv_2410_10334.MagicSquare.magicSquareCount_factorial_ratio_bound`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 1):

* Equation `\label{asymp}` (factorial-ratio form): proved under standard Lean axioms via
  `MagicSquare.magicSquareCount_factorial_ratio_bound` (combining the configuration-model fiber
  identity, derangement expansion, isolated-2 matching evaluation, and defect-core bound).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Nat

namespace Papers.arxiv_2410_10334

namespace MagicSquare

/-! ### 1. Configuration Model and Exact Fiber Identity -/

section ConfigModel

/-- The `(i, j)`-entry $a_{i, j}(\sigma) = \#\{a : \mathrm{Fin}\ r \mid (\sigma(i, a)).1 = j\}$ of
the bipartite configuration induced by $\sigma : \mathrm{Equiv.Perm}(\mathrm{Fin}\ n \times
\mathrm{Fin}\ r)$. -/
def configEntry {n r : ℕ} (σ : Equiv.Perm (Fin n × Fin r)) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun a : Fin r ↦ (σ (i, a)).1 = j).card

theorem configEntry_def {n r : ℕ} (σ : Equiv.Perm (Fin n × Fin r)) (i j : Fin n) :
    configEntry σ i j = (Finset.univ.filter fun a : Fin r ↦ (σ (i, a)).1 = j).card :=
  rfl

/-- The configuration matrix induced by `σ` is a magical square with line sum `r`. -/
theorem isMagicSquare_configEntry {n r : ℕ} (σ : Equiv.Perm (Fin n × Fin r)) :
    IsMagicSquare r (Matrix.of fun i j : Fin n ↦ configEntry σ i j) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.of_apply, configEntry_def]
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin r)))
      (t := (Finset.univ : Finset (Fin n))) (f := fun a ↦ (σ (i, a)).1)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_fin] using h.symm
  · simp only [Matrix.of_apply, configEntry_def]
    have hcard : ∀ i : Fin n,
        (Finset.univ.filter fun a : Fin r ↦ (σ (i, a)).1 = j).card =
          (Finset.univ.filter fun b : Fin r ↦ (σ.symm (j, b)).1 = i).card := fun i ↦ by
      refine Finset.card_bij (fun a _ ↦ (σ (i, a)).2) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        have heq : (j, (σ (i, a)).2) = σ (i, a) := Prod.ext ha.symm rfl
        rw [heq, Equiv.symm_apply_apply]
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        have hpair : σ (i, a₁) = σ (i, a₂) := Prod.ext (ha₁.trans ha₂.symm) heq
        exact congrArg Prod.snd (σ.injective hpair)
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hpair : (i, (σ.symm (j, b)).2) = σ.symm (j, b) := Prod.ext hb.symm rfl
        refine ⟨(σ.symm (j, b)).2, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hpair, Equiv.apply_symm_apply]
        · rw [hpair, Equiv.apply_symm_apply]
    simp_rw [hcard]
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin r)))
      (t := (Finset.univ : Finset (Fin n))) (f := fun b ↦ (σ.symm (j, b)).1)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_fin] using h.symm

/-- The bundled `MagicSquare n r` determined by a configuration permutation
`σ : Equiv.Perm (Fin n × Fin r)`. -/
def configMagicSquare {n r : ℕ} (σ : Equiv.Perm (Fin n × Fin r)) : MagicSquare n r :=
  ⟨Matrix.of fun i j ↦ configEntry σ i j, isMagicSquare_configEntry σ⟩

theorem configMagicSquare_def {n r : ℕ} (σ : Equiv.Perm (Fin n × Fin r)) :
    configMagicSquare σ =
      ⟨Matrix.of fun i j ↦ configEntry σ i j, isMagicSquare_configEntry σ⟩ :=
  rfl

@[simp, grind =]
theorem configMagicSquare_apply {n r : ℕ} (σ : Equiv.Perm (Fin n × Fin r)) (i j : Fin n) :
    (configMagicSquare σ).1 i j = configEntry σ i j :=
  rfl

/-- Canonical row-stub encoding `(Σ j : Fin n, Fin (A.1 i j)) ≃ Fin r` for `A`. -/
private def rowStubEquiv {n r : ℕ} (A : MagicSquare n r) (i : Fin n) :
    (Σ j : Fin n, Fin (A.1 i j)) ≃ Fin r :=
  (finSigmaFinEquiv (n := fun j ↦ A.1 i j)).trans (finCongr (A.2.rowSum i))

/-- Canonical column-stub encoding `(Σ i : Fin n, Fin (A.1 i j)) ≃ Fin r` for `A`. -/
private def colStubEquiv {n r : ℕ} (A : MagicSquare n r) (j : Fin n) :
    (Σ i : Fin n, Fin (A.1 i j)) ≃ Fin r :=
  (finSigmaFinEquiv (n := fun i ↦ A.1 i j)).trans (finCongr (A.2.colSum j))

/-- A pair `(ρ, γ)` of row- and column-stub permutations acts on `Fin n × Fin r` by sending the
`k`-th stub of `(i, j)` to the `k`-th stub of `(j, i)` conjugated by `ρ` and `γ`. -/
private def permOfStubs {n r : ℕ} (A : MagicSquare n r)
    (ρ γ : Fin n → Equiv.Perm (Fin r)) : Equiv.Perm (Fin n × Fin r) :=
  { toFun := fun ⟨i, a⟩ ↦
      let s := (rowStubEquiv A i).symm (ρ i a)
      (s.1, γ s.1 (colStubEquiv A s.1 ⟨i, s.2⟩))
    invFun := fun ⟨j, b⟩ ↦
      let s := (colStubEquiv A j).symm ((γ j).symm b)
      (s.1, (ρ s.1).symm (rowStubEquiv A s.1 ⟨j, s.2⟩))
    left_inv := fun ⟨i, a⟩ ↦ by
      dsimp only
      cases hs : (rowStubEquiv A i).symm (ρ i a) with
      | mk j k =>
        have ha : rowStubEquiv A i ⟨j, k⟩ = ρ i a := by rw [← hs, Equiv.apply_symm_apply]
        have hc : (colStubEquiv A j).symm ((γ j).symm (γ j (colStubEquiv A j ⟨i, k⟩))) =
            ⟨i, k⟩ := by
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rw [hc, ha, Equiv.symm_apply_apply]
    right_inv := fun ⟨j, b⟩ ↦ by
      dsimp only
      cases hs : (colStubEquiv A j).symm ((γ j).symm b) with
      | mk i k =>
        have hb : colStubEquiv A j ⟨i, k⟩ = (γ j).symm b := by rw [← hs, Equiv.apply_symm_apply]
        have hr : (rowStubEquiv A i).symm (ρ i ((ρ i).symm (rowStubEquiv A i ⟨j, k⟩))) =
            ⟨j, k⟩ := by
          rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        rw [hr, hb, Equiv.apply_symm_apply] }

private theorem sigma_mk_cast_snd {α : Type*} {β : α → Type*} {a : α}
    (x : Σ y : α, β y) (h : x.1 = a) :
    (⟨a, cast (congrArg β h) x.2⟩ : Σ y : α, β y) = x := by
  rcases x with ⟨y, b⟩; dsimp only at h; subst h; rfl

private theorem cast_sigma_snd_eq {α : Type*} {β : α → Type*} {a : α} {b : β a}
    {x : Σ y : α, β y} (hx : x = ⟨a, b⟩) (h : x.1 = a) :
    cast (congrArg β h) x.2 = b := by
  subst hx; rfl

private theorem configMagicSquare_permOfStubs {n r : ℕ} (A : MagicSquare n r)
    (ρ γ : Fin n → Equiv.Perm (Fin r)) : configMagicSquare (permOfStubs A ρ γ) = A := by
  ext i j
  rw [configMagicSquare_apply, configEntry_def]
  have hcard :
      (Finset.univ.filter fun a : Fin r ↦ (permOfStubs A ρ γ (i, a)).1 = j).card =
        (Finset.univ.filter fun s : Σ j' : Fin n, Fin (A.1 i j') ↦ s.1 = j).card := by
    refine Finset.card_bij (fun a _ ↦ (rowStubEquiv A i).symm (ρ i a)) ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a₁ _ a₂ _ h; exact (ρ i).injective ((rowStubEquiv A i).symm.injective h)
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine ⟨(ρ i).symm (rowStubEquiv A i s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [permOfStubs] using hs.2
      · simp
  rw [hcard]
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (A.1 i j))))
    (fun s hs ↦ cast (congrArg (fun j' ↦ Fin (A.1 i j')) (Finset.mem_filter.mp hs).2) s.2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro ⟨j₁, k₁⟩ hs₁ ⟨j₂, k₂⟩ hs₂ heq
    have h₁ : j₁ = j := (Finset.mem_filter.mp hs₁).2
    have h₂ : j₂ = j := (Finset.mem_filter.mp hs₂).2
    subst h₁; subst h₂; simpa using heq
  · intro k _; exact ⟨⟨j, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- Exact fiber identity for the bipartite configuration model: for every magical square
`A : MagicSquare n r`,
$$\#\{\sigma \in \mathrm{Perm}(\mathrm{Fin}\ n \times \mathrm{Fin}\ r) \mid M(\sigma) = A\}
  \cdot \prod_{i, j} (A_{i, j})! = (r!)^{2n}.$$ -/
theorem card_fiber_mul_prod_factorial {n r : ℕ} (A : MagicSquare n r) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n × Fin r) ↦ configMagicSquare σ = A).card *
        ∏ i : Fin n, ∏ j : Fin n, (A.1 i j)! = (r ! ) ^ (2 * n) := by
  classical
  let Fib := { σ : Equiv.Perm (Fin n × Fin r) // configMagicSquare σ = A }
  let Cell := ∀ p : Fin n × Fin n, Equiv.Perm (Fin (A.1 p.1 p.2))
  let Stub := (Fin n → Equiv.Perm (Fin r)) × (Fin n → Equiv.Perm (Fin r))
  have hex : ∀ σ : Fib, ∃ s : Stub, permOfStubs A s.1 s.2 = σ.1 := fun ⟨σ, hσ⟩ ↦ by
    have hent : ∀ i j : Fin n,
        (Finset.univ.filter fun a : Fin r ↦ (σ (i, a)).1 = j).card = A.1 i j := fun i j ↦
      congrArg (fun M : MagicSquare n r ↦ M.1 i j) hσ
    let cE (i j : Fin n) : {a : Fin r // (σ (i, a)).1 = j} ≃ Fin (A.1 i j) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hent i j)
    let ρ₀ : Fin n → Equiv.Perm (Fin r) := fun i ↦
      ((Equiv.sigmaFiberEquiv (fun a : Fin r ↦ (σ (i, a)).1)).symm.trans
        (Equiv.sigmaCongrRight (cE i))).trans (rowStubEquiv A i)
    let τ : Equiv.Perm (Fin n × Fin r) := permOfStubs A ρ₀ 1
    have hfst : ∀ p : Fin n × Fin r, (τ p).1 = (σ p).1 := fun ⟨i, a⟩ ↦ by
      simp [τ, permOfStubs, ρ₀]
    let γ₀ : Fin n → Equiv.Perm (Fin r) := fun j ↦
      { toFun := fun b ↦ (σ (τ.symm (j, b))).2
        invFun := fun b ↦ (τ (σ.symm (j, b))).2
        left_inv := fun b ↦ by
          dsimp only
          have h1 : (j, (σ (τ.symm (j, b))).2) = σ (τ.symm (j, b)) :=
            Prod.ext (by simpa using (hfst (τ.symm (j, b)))) rfl
          rw [h1, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        right_inv := fun b ↦ by
          dsimp only
          have h1 : (j, (τ (σ.symm (j, b))).2) = τ (σ.symm (j, b)) :=
            Prod.ext (by simpa using (hfst (σ.symm (j, b))).symm) rfl
          rw [h1, Equiv.symm_apply_apply, Equiv.apply_symm_apply] }
    refine ⟨(ρ₀, γ₀), Equiv.ext fun ⟨i, a⟩ ↦ Prod.ext (hfst (i, a)) ?_⟩
    change γ₀ (τ (i, a)).1 (τ (i, a)).2 = (σ (i, a)).2
    simp only [γ₀, Equiv.coe_fn_mk, Prod.mk.eta, Equiv.symm_apply_apply]
  let sec (σ : Fib) : Stub := (hex σ).choose
  have hsec (σ : Fib) : permOfStubs A (sec σ).1 (sec σ).2 = σ.1 := (hex σ).choose_spec
  let actRow (π : Cell) (i : Fin n) : Equiv.Perm (Fin r) :=
    ((rowStubEquiv A i).symm.trans (Equiv.sigmaCongrRight fun j ↦ π (i, j))).trans
      (rowStubEquiv A i)
  let actCol (π : Cell) (j : Fin n) : Equiv.Perm (Fin r) :=
    ((colStubEquiv A j).symm.trans (Equiv.sigmaCongrRight fun i ↦ (π (i, j)).symm)).trans
      (colStubEquiv A j)
  have hact_eq : ∀ (ρ γ : Fin n → Equiv.Perm (Fin r)) (π : Cell),
      permOfStubs A (fun i ↦ actRow π i * ρ i) (fun j ↦ γ j * actCol π j) = permOfStubs A ρ γ := by
    intro ρ γ π
    refine Equiv.ext fun ⟨i, a⟩ ↦ ?_
    change (let s := (rowStubEquiv A i).symm (actRow π i (ρ i a));
        (s.1, γ s.1 (actCol π s.1 (colStubEquiv A s.1 ⟨i, s.2⟩)))) =
      (let s := (rowStubEquiv A i).symm (ρ i a); (s.1, γ s.1 (colStubEquiv A s.1 ⟨i, s.2⟩)))
    cases hs : (rowStubEquiv A i).symm (ρ i a) with
    | mk j k =>
      have h1 : (rowStubEquiv A i).symm (actRow π i (ρ i a)) = ⟨j, π (i, j) k⟩ := by
        simp [actRow, hs]
      rw [h1]
      dsimp only
      have h2 : actCol π j (colStubEquiv A j ⟨i, π (i, j) k⟩) = colStubEquiv A j ⟨i, k⟩ := by
        simp [actCol]
      rw [h2]
  have hbij : Fintype.card (Fib × Cell) = Fintype.card Stub := by
    refine Fintype.card_congr
      (Equiv.ofBijective
        (fun x : Fib × Cell ↦
          (fun i ↦ actRow x.2 i * (sec x.1).1 i, fun j ↦ (sec x.1).2 j * actCol x.2 j))
        ⟨?_, ?_⟩)
    · intro ⟨σ₁, π₁⟩ ⟨σ₂, π₂⟩ h
      have hσ : σ₁ = σ₂ := by
        apply Subtype.ext
        have hp := congrArg (fun s : Stub ↦ permOfStubs A s.1 s.2) h
        simpa only [hact_eq, hsec] using hp
      subst hσ
      refine Prod.ext rfl (funext fun ⟨i, j⟩ ↦ Equiv.ext fun k ↦ ?_)
      have h1 := congrArg (fun s : Stub ↦
        (rowStubEquiv A i).symm (s.1 i (((sec σ₁).1 i).symm (rowStubEquiv A i ⟨j, k⟩)))) h
      simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, actRow, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply] at h1
      exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    · intro ⟨ρ, γ⟩
      let σ : Fib := ⟨permOfStubs A ρ γ, configMagicSquare_permOfStubs A ρ γ⟩
      have heq : permOfStubs A ρ γ = permOfStubs A (sec σ).1 (sec σ).2 := (hsec σ).symm
      let dR (i : Fin n) : Equiv.Perm (Fin r) := ρ i * ((sec σ).1 i)⁻¹
      have hdR_fst : ∀ i a,
          ((rowStubEquiv A i).symm (dR i a)).1 = ((rowStubEquiv A i).symm a).1 := by
        intro i a
        have h := congrArg (fun f : Equiv.Perm (Fin n × Fin r) ↦
          (f (i, ((sec σ).1 i)⁻¹ a)).1) heq
        simpa [permOfStubs, dR, Equiv.Perm.mul_apply] using h
      let π : Cell := fun ⟨i, j⟩ ↦
        { toFun := fun k ↦
            cast (congrArg (fun j' ↦ Fin (A.1 i j'))
              (by simpa using hdR_fst i (rowStubEquiv A i ⟨j, k⟩)))
              ((rowStubEquiv A i).symm (dR i (rowStubEquiv A i ⟨j, k⟩))).2
          invFun := fun k ↦
            cast (congrArg (fun j' ↦ Fin (A.1 i j'))
              (by simpa using (hdR_fst i ((dR i).symm (rowStubEquiv A i ⟨j, k⟩))).symm))
              ((rowStubEquiv A i).symm ((dR i).symm (rowStubEquiv A i ⟨j, k⟩))).2
          left_inv := fun k ↦ by
            dsimp only
            have hs := sigma_mk_cast_snd (β := fun j' ↦ Fin (A.1 i j'))
              ((rowStubEquiv A i).symm (dR i (rowStubEquiv A i ⟨j, k⟩)))
              (by simpa using hdR_fst i (rowStubEquiv A i ⟨j, k⟩))
            have hx : (rowStubEquiv A i).symm ((dR i).symm (rowStubEquiv A i ⟨j,
                cast (congrArg (fun j' ↦ Fin (A.1 i j'))
                  (by simpa using hdR_fst i (rowStubEquiv A i ⟨j, k⟩)))
                  ((rowStubEquiv A i).symm (dR i (rowStubEquiv A i ⟨j, k⟩))).2⟩)) = ⟨j, k⟩ := by
              rw [hs, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            exact cast_sigma_snd_eq (β := fun j' ↦ Fin (A.1 i j')) hx (by rw [hx])
          right_inv := fun k ↦ by
            dsimp only
            have hs := sigma_mk_cast_snd (β := fun j' ↦ Fin (A.1 i j'))
              ((rowStubEquiv A i).symm ((dR i).symm (rowStubEquiv A i ⟨j, k⟩)))
              (by simpa using (hdR_fst i ((dR i).symm (rowStubEquiv A i ⟨j, k⟩))).symm)
            have hx : (rowStubEquiv A i).symm (dR i (rowStubEquiv A i ⟨j,
                cast (congrArg (fun j' ↦ Fin (A.1 i j'))
                  (by simpa using (hdR_fst i ((dR i).symm (rowStubEquiv A i ⟨j, k⟩))).symm))
                  ((rowStubEquiv A i).symm ((dR i).symm (rowStubEquiv A i ⟨j, k⟩))).2⟩)) =
                ⟨j, k⟩ := by
              rw [hs, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
            exact cast_sigma_snd_eq (β := fun j' ↦ Fin (A.1 i j')) hx (by rw [hx]) }
      have hactRow : ∀ i, actRow π i * (sec σ).1 i = ρ i := fun i ↦ Equiv.ext fun a ↦ by
        simp only [Equiv.Perm.mul_apply, actRow, Equiv.trans_apply]
        cases hs : (rowStubEquiv A i).symm ((sec σ).1 i a) with
        | mk j k =>
          have ha : rowStubEquiv A i ⟨j, k⟩ = (sec σ).1 i a := by rw [← hs, Equiv.apply_symm_apply]
          have hpair : (⟨j, π (i, j) k⟩ : Σ j', Fin (A.1 i j')) =
              (rowStubEquiv A i).symm (dR i (rowStubEquiv A i ⟨j, k⟩)) :=
            sigma_mk_cast_snd (β := fun j' ↦ Fin (A.1 i j'))
              ((rowStubEquiv A i).symm (dR i (rowStubEquiv A i ⟨j, k⟩)))
              (by simpa using hdR_fst i (rowStubEquiv A i ⟨j, k⟩))
          simp only [Equiv.sigmaCongrRight_apply, hpair, Equiv.apply_symm_apply, ha, dR,
            Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      refine ⟨(σ, π), Prod.ext (funext hactRow) (funext fun j ↦ Equiv.ext fun b ↦ ?_)⟩
      have hpeq : permOfStubs A ρ (fun j' ↦ (sec σ).2 j' * actCol π j') = permOfStubs A ρ γ := by
        simpa only [funext hactRow, hsec] using hact_eq (sec σ).1 (sec σ).2 π
      cases hc : (colStubEquiv A j).symm b with
      | mk i k =>
        have hb : colStubEquiv A j ⟨i, k⟩ = b := by rw [← hc, Equiv.apply_symm_apply]
        let a := (ρ i).symm (rowStubEquiv A i ⟨j, k⟩)
        have ha : (rowStubEquiv A i).symm (ρ i a) = ⟨j, k⟩ := by
          simp [a]
        have h := congrArg (fun f : Equiv.Perm (Fin n × Fin r) ↦ (f (i, a)).2) hpeq
        dsimp only [permOfStubs, Equiv.coe_fn_mk] at h
        rw [ha, hb] at h
        exact h
  rw [Fintype.card_prod, Fintype.card_subtype] at hbij
  have hcell : Fintype.card Cell = ∏ i : Fin n, ∏ j : Fin n, (A.1 i j)! := by
    rw [Fintype.card_pi]; simp_rw [Fintype.card_perm, Fintype.card_fin]
    exact Fintype.prod_prod_type fun p : Fin n × Fin n ↦ (A.1 p.1 p.2)!
  have hstub : Fintype.card Stub = (r ! ) ^ (2 * n) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
      ← pow_add, two_mul]
  rw [hcell, hstub] at hbij
  exact hbij

/-- Exact weighted configuration-model sum identity:
$$(r!)^{2n} \cdot H(n, r) = \sum_{\sigma : \mathrm{Perm}(\mathrm{Fin}\ n \times \mathrm{Fin}\ r)}
  \prod_{i, j : \mathrm{Fin}\ n} (a_{i, j}(\sigma))!.$$ -/
theorem factorial_pow_mul_magicSquareCount_eq_sum (n r : ℕ) :
    (r ! ) ^ (2 * n) * magicSquareCount n r =
      ∑ σ : Equiv.Perm (Fin n × Fin r), ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j)! := by
  classical
  have hpart :
      ∑ σ : Equiv.Perm (Fin n × Fin r), ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j)! =
        ∑ A : MagicSquare n r,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n × Fin r) ↦ configMagicSquare σ = A),
            ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j)! := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (MagicSquare n r)))
      (g := configMagicSquare) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  have hfib : ∀ A : MagicSquare n r,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n × Fin r) ↦ configMagicSquare σ = A),
          ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j)! = (r ! ) ^ (2 * n) := fun A ↦ by
    have hcongr :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n × Fin r) ↦ configMagicSquare σ = A),
            ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j)! =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n × Fin r) ↦ configMagicSquare σ = A),
            ∏ i : Fin n, ∏ j : Fin n, (A.1 i j)! := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hM := (Finset.mem_filter.mp hσ).2
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← configMagicSquare_apply σ i j, hM]
    rw [hcongr, Finset.sum_const, smul_eq_mul, card_fiber_mul_prod_factorial A]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, magicSquareCount_def]

end ConfigModel

/-! ### 2. Derangement Expansion and Matrix-$D$ Decomposition -/

section DerangExpansion

/-- Row sum $R_i(D) = \sum_j D_{i, j}$ of a matrix `D : Matrix (Fin n) (Fin n) ℕ`. -/
def matRowSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin n, D i j

/-- Column sum $C_j(D) = \sum_i D_{i, j}$ of a matrix `D : Matrix (Fin n) (Fin n) ℕ`. -/
def matColSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) : ℕ :=
  ∑ i : Fin n, D i j

/-- Total sum $S(D) = \sum_{i, j} D_{i, j}$ of a matrix `D : Matrix (Fin n) (Fin n) ℕ`. -/
def matTotalSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, D i j

theorem matTotalSum_eq_sum_rowSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) :
    matTotalSum D = ∑ i : Fin n, matRowSum D i := rfl

theorem matTotalSum_eq_sum_colSum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) :
    matTotalSum D = ∑ j : Fin n, matColSum D j :=
  Finset.sum_comm

/-- Predicate characterizing matrices $D \in \mathcal{D}(n, r)$: nonnegative integer `n × n`
matrices with no `1` entries and every row sum and column sum at most `r`. -/
def IsDerangMatrix (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i j : Fin n, D i j ≠ 1) ∧ (∀ i : Fin n, matRowSum D i ≤ r) ∧
    (∀ j : Fin n, matColSum D j ≤ r)

instance instDecidableIsDerangMatrix (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) :
    Decidable (IsDerangMatrix n r D) := by
  have : ∀ i : Fin n, Decidable (∀ j : Fin n, D i j ≠ 1) :=
    fun _ ↦ Fintype.decidableForallFintype
  have : Decidable (∀ i j : Fin n, D i j ≠ 1) := Fintype.decidableForallFintype
  have : Decidable (∀ i : Fin n, matRowSum D i ≤ r) := Fintype.decidableForallFintype
  have : Decidable (∀ j : Fin n, matColSum D j ≤ r) := Fintype.decidableForallFintype
  exact inferInstanceAs
    (Decidable ((∀ i j : Fin n, D i j ≠ 1) ∧ (∀ i : Fin n, matRowSum D i ≤ r) ∧
      (∀ j : Fin n, matColSum D j ≤ r)))

/-- The finite set $\mathcal{D}(n, r)$ of derangement-core matrices for line sum `r`. -/
def DerangMatrix (n r : ℕ) : Type :=
  { D : Matrix (Fin n) (Fin n) ℕ // IsDerangMatrix n r D }

namespace DerangMatrix

@[ext]
theorem ext {n r : ℕ} {D E : DerangMatrix n r} (h : D.1 = E.1) : D = E :=
  Subtype.ext h

instance instDecidableEq (n r : ℕ) : DecidableEq (DerangMatrix n r) :=
  fun D E ↦ decidable_of_iff (D.1 = E.1) Subtype.ext_iff.symm

theorem entry_ne_one {n r : ℕ} (D : DerangMatrix n r) (i j : Fin n) : D.1 i j ≠ 1 :=
  D.2.1 i j

theorem rowSum_le {n r : ℕ} (D : DerangMatrix n r) (i : Fin n) : matRowSum D.1 i ≤ r :=
  D.2.2.1 i

theorem colSum_le {n r : ℕ} (D : DerangMatrix n r) (j : Fin n) : matColSum D.1 j ≤ r :=
  D.2.2.2 j

theorem entry_le {n r : ℕ} (D : DerangMatrix n r) (i j : Fin n) : D.1 i j ≤ r :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans (D.rowSum_le i)

theorem totalSum_le {n r : ℕ} (D : DerangMatrix n r) : matTotalSum D.1 ≤ n * r := by
  calc
    matTotalSum D.1 = ∑ i : Fin n, matRowSum D.1 i := rfl
    _ ≤ ∑ _i : Fin n, r := Finset.sum_le_sum fun i _ ↦ D.rowSum_le i
    _ = n * r := by simp

/-- Canonical equivalence from `DerangMatrix n r` to bounded grids `Fin n × Fin n → Fin (r + 1)`
satisfying `IsDerangMatrix n r`. -/
def equivBounded (n r : ℕ) :
    DerangMatrix n r ≃
      { f : Fin n × Fin n → Fin (r + 1) //
        IsDerangMatrix n r (Matrix.of fun i j ↦ (f (i, j) : ℕ)) } where
  toFun D := ⟨fun p ↦ ⟨D.1 p.1 p.2, Nat.lt_succ_of_le (D.entry_le p.1 p.2)⟩, D.2⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f.1 (i, j) : ℕ), f.2⟩
  left_inv D := by ext i j; rfl
  right_inv f := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)

instance instFintype (n r : ℕ) : Fintype (DerangMatrix n r) :=
  Fintype.ofEquiv _ (equivBounded n r).symm

end DerangMatrix

/-- The matrix-$D$ weight $w(n, r, D)$ in the derangement expansion of
$\frac{(r!)^{2n}}{(nr)!} H(n, r)$. -/
noncomputable def derangWeight (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) : ℝ :=
  (((n * r - matTotalSum D)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ) *
    (∏ i : Fin n, ((r ! : ℕ) : ℝ) / (((r - matRowSum D i)! : ℕ) : ℝ)) *
    (∏ j : Fin n, ((r ! : ℕ) : ℝ) / (((r - matColSum D j)! : ℕ) : ℝ)) *
    ∏ i : Fin n, ∏ j : Fin n, ((numDerangements (D i j) : ℕ) : ℝ) / (((D i j)! : ℕ) : ℝ)

theorem derangWeight_def (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) :
    derangWeight n r D =
      (((n * r - matTotalSum D)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ) *
        (∏ i : Fin n, ((r ! : ℕ) : ℝ) / (((r - matRowSum D i)! : ℕ) : ℝ)) *
        (∏ j : Fin n, ((r ! : ℕ) : ℝ) / (((r - matColSum D j)! : ℕ) : ℝ)) *
        ∏ i : Fin n, ∏ j : Fin n,
          ((numDerangements (D i j) : ℕ) : ℝ) / (((D i j)! : ℕ) : ℝ) :=
  rfl

theorem derangWeight_nonneg (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℕ) :
    0 ≤ derangWeight n r D := by
  rw [derangWeight_def]
  have h1 : 0 ≤ ∏ i : Fin n, ((r ! : ℕ) : ℝ) / (((r - matRowSum D i)! : ℕ) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have h2 : 0 ≤ ∏ j : Fin n, ((r ! : ℕ) : ℝ) / (((r - matColSum D j)! : ℕ) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have h3 : 0 ≤ ∏ i : Fin n, ∏ j : Fin n,
      ((numDerangements (D i j) : ℕ) : ℝ) / (((D i j)! : ℕ) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  positivity

/-- Exact integer count of pairs `(σ, S)` where `σ : Equiv.Perm (Fin n × Fin r)` and
`S : Fin n → Fin n → Finset (Fin r)` selects `D i j` stubs in row `i` mapped into column `j`:
equals `(n * r - S(D))! * ∏ i, r!/(r - R_i)! * ∏ j, r!/(r - C_j)! / ∏ i, j, D_{i,j}!`
in cleared-denominator form. -/
private theorem card_config_with_subsets_mul {n r : ℕ} (D : DerangMatrix n r) :
    (∑ σ : Equiv.Perm (Fin n × Fin r),
        ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j).choose (D.1 i j)) *
        (∏ i : Fin n, (r - matRowSum D.1 i)!) *
        (∏ j : Fin n, (r - matColSum D.1 j)!) *
        (∏ i : Fin n, ∏ j : Fin n, (D.1 i j)!) =
      (n * r - matTotalSum D.1)! * (r ! ) ^ (2 * n) := by
  classical
  let Idx := Σ p : Fin n × Fin n, Fin (D.1 p.1 p.2)
  have hcard_Idx : Fintype.card Idx = matTotalSum D.1 := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact Fintype.sum_prod_type fun p : Fin n × Fin n ↦ D.1 p.1 p.2
  let RowInj := { f : Idx ↪ Fin n × Fin r // ∀ x : Idx, (f x).1 = x.1.1 }
  let ColInj := { g : Idx ↪ Fin n × Fin r // ∀ x : Idx, (g x).1 = x.1.2 }
  have hcard_RowInj :
      Fintype.card RowInj * (∏ i : Fin n, (r - matRowSum D.1 i)!) = (r ! ) ^ n := by
    let eR : RowInj ≃ ∀ i : Fin n, (Σ j : Fin n, Fin (D.1 i j)) ↪ Fin r :=
      { toFun := fun ⟨f, hf⟩ i ↦
          { toFun := fun ⟨j, k⟩ ↦ (f ⟨(i, j), k⟩).2
            inj' := fun ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h ↦ by
              have h1 : (f ⟨(i, j₁), k₁⟩).1 = i := hf ⟨(i, j₁), k₁⟩
              have h2 : (f ⟨(i, j₂), k₂⟩).1 = i := hf ⟨(i, j₂), k₂⟩
              have hq := f.injective (Prod.ext (h1.trans h2.symm) h)
              cases hq; rfl }
        invFun := fun g ↦
          ⟨{ toFun := fun ⟨⟨i, j⟩, k⟩ ↦ (i, g i ⟨j, k⟩)
             inj' := fun ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩ h ↦ by
               have hi : i₁ = i₂ := congrArg Prod.fst h
               subst hi
               have hjk := (g i₁).injective (congrArg Prod.snd h)
               cases hjk; rfl }, fun _ ↦ rfl⟩
        left_inv := fun ⟨f, hf⟩ ↦ by
          apply Subtype.ext
          refine Function.Embedding.ext fun ⟨⟨i, j⟩, k⟩ ↦ Prod.ext (hf ⟨(i, j), k⟩).symm rfl
        right_inv := fun g ↦ by funext i; ext ⟨j, k⟩; rfl }
    have : ∀ i : Fin n, Fintype ((Σ j : Fin n, Fin (D.1 i j)) ↪ Fin r) := fun _ ↦ inferInstance
    rw [Fintype.card_congr eR, Fintype.card_pi, ← Finset.prod_mul_distrib]
    have hfac : ∀ i : Fin n,
        Fintype.card ((Σ j : Fin n, Fin (D.1 i j)) ↪ Fin r) * (r - matRowSum D.1 i)! = r ! :=
      fun i ↦ by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_sigma]
        simp_rw [Fintype.card_fin]
        rw [mul_comm]
        exact Nat.factorial_mul_descFactorial (D.rowSum_le i)
    simp_rw [hfac]
    simp
  have hcard_ColInj :
      Fintype.card ColInj * (∏ j : Fin n, (r - matColSum D.1 j)!) = (r ! ) ^ n := by
    let eC : ColInj ≃ ∀ j : Fin n, (Σ i : Fin n, Fin (D.1 i j)) ↪ Fin r :=
      { toFun := fun ⟨g, hg⟩ j ↦
          { toFun := fun ⟨i, k⟩ ↦ (g ⟨(i, j), k⟩).2
            inj' := fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h ↦ by
              have h1 : (g ⟨(i₁, j), k₁⟩).1 = j := hg ⟨(i₁, j), k₁⟩
              have h2 : (g ⟨(i₂, j), k₂⟩).1 = j := hg ⟨(i₂, j), k₂⟩
              have hq := g.injective (Prod.ext (h1.trans h2.symm) h)
              cases hq; rfl }
        invFun := fun g ↦
          ⟨{ toFun := fun ⟨⟨i, j⟩, k⟩ ↦ (j, g j ⟨i, k⟩)
             inj' := fun ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩ h ↦ by
               have hj : j₁ = j₂ := congrArg Prod.fst h
               subst hj
               have hik := (g j₁).injective (congrArg Prod.snd h)
               cases hik; rfl }, fun _ ↦ rfl⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          apply Subtype.ext
          refine Function.Embedding.ext fun ⟨⟨i, j⟩, k⟩ ↦ Prod.ext (hg ⟨(i, j), k⟩).symm rfl
        right_inv := fun g ↦ by funext j; ext ⟨i, k⟩; rfl }
    have : ∀ j : Fin n, Fintype ((Σ i : Fin n, Fin (D.1 i j)) ↪ Fin r) := fun _ ↦ inferInstance
    rw [Fintype.card_congr eC, Fintype.card_pi, ← Finset.prod_mul_distrib]
    have hfac : ∀ j : Fin n,
        Fintype.card ((Σ i : Fin n, Fin (D.1 i j)) ↪ Fin r) * (r - matColSum D.1 j)! = r ! :=
      fun j ↦ by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_sigma]
        simp_rw [Fintype.card_fin]
        rw [mul_comm]
        exact Nat.factorial_mul_descFactorial (D.colSum_le j)
    simp_rw [hfac]
    simp
  let Triple := { p : RowInj × Equiv.Perm (Fin n × Fin r) // ∀ x : Idx, (p.2 (p.1.1 x)).1 = x.1.2 }
  have hway1 : Fintype.card Triple =
      Fintype.card RowInj * Fintype.card ColInj * (n * r - matTotalSum D.1)! := by
    let toFG (t : Triple) : RowInj × ColInj :=
      (t.1.1, ⟨t.1.1.1.trans t.1.2.toEmbedding, t.2⟩)
    have hfib : ∀ p : RowInj × ColInj,
        (Finset.univ.filter fun t : Triple ↦ toFG t = p).card = (n * r - matTotalSum D.1)! := by
      intro ⟨f, g⟩
      let S_f : Finset (Fin n × Fin r) := Finset.univ.image f.1
      let S_g : Finset (Fin n × Fin r) := Finset.univ.image g.1
      have hcard_Sf : S_f.card = matTotalSum D.1 := by
        rw [Finset.card_image_of_injective _ f.1.injective, Finset.card_univ, hcard_Idx]
      have hcard_Sg : S_g.card = matTotalSum D.1 := by
        rw [Finset.card_image_of_injective _ g.1.injective, Finset.card_univ, hcard_Idx]
      have hcard_comp_f :
          Fintype.card { u : Fin n × Fin r // u ∉ S_f } = n * r - matTotalSum D.1 := by
        rw [Fintype.card_of_subtype S_fᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard_Sf]
      have hcard_comp_g :
          Fintype.card { v : Fin n × Fin r // v ∉ S_g } = n * r - matTotalSum D.1 := by
        rw [Fintype.card_of_subtype S_gᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard_Sg]
      have hcomp_eq :
          Nonempty ({ u : Fin n × Fin r // u ∉ S_f } ≃ { v : Fin n × Fin r // v ∉ S_g }) :=
        ⟨Fintype.equivOfCardEq (hcard_comp_f.trans hcard_comp_g.symm)⟩
      rw [← Fintype.card_subtype]
      have hcard_e :
          Fintype.card ({ u : Fin n × Fin r // u ∉ S_f } ≃ { v : Fin n × Fin r // v ∉ S_g }) =
            (n * r - matTotalSum D.1)! := by
        rw [Fintype.card_equiv hcomp_eq.some, hcard_comp_f]
      rw [← hcard_e]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨⟨f', σ⟩, hσ⟩, hfg⟩ ↦
            have hf' : f' = f := congrArg Prod.fst hfg
            have hg' : ∀ x : Idx, σ (f.1 x) = g.1 x := fun x ↦ by
              have h := congrArg (fun q : RowInj × ColInj ↦ q.2.1 x) hfg
              simpa [toFG, hf'] using h
            { toFun := fun ⟨u, hu⟩ ↦ ⟨σ u, by
                intro hmem
                rcases Finset.mem_image.mp hmem with ⟨x, _, hgx⟩
                have hfx : σ (f.1 x) = σ u := (hg' x).trans hgx
                exact hu (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, σ.injective hfx⟩)⟩
              invFun := fun ⟨v, hv⟩ ↦ ⟨σ.symm v, by
                intro hmem
                rcases Finset.mem_image.mp hmem with ⟨x, _, hfx⟩
                have hgx : g.1 x = v := by rw [← hg' x, hfx, Equiv.apply_symm_apply]
                exact hv (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hgx⟩)⟩
              left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply σ u)
              right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply σ v) }
          invFun := fun e ↦
            let toFunσ (u : Fin n × Fin r) : Fin n × Fin r :=
              if hu : u ∈ S_f then g.1 (Finset.mem_image.mp hu).choose else (e ⟨u, hu⟩).1
            let invFunσ (v : Fin n × Fin r) : Fin n × Fin r :=
              if hv : v ∈ S_g then f.1 (Finset.mem_image.mp hv).choose else (e.symm ⟨v, hv⟩).1
            have hto_f : ∀ x : Idx, toFunσ (f.1 x) = g.1 x := fun x ↦ by
              have hm : f.1 x ∈ S_f := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
              change (if hu : f.1 x ∈ S_f then g.1 (Finset.mem_image.mp hu).choose
                else (e ⟨f.1 x, hu⟩).1) = g.1 x
              rw [dite_eq_left_of_eq_true (eq_true hm)]
              exact congrArg g.1 (f.1.injective (Finset.mem_image.mp hm).choose_spec.2)
            have hinv_g : ∀ x : Idx, invFunσ (g.1 x) = f.1 x := fun x ↦ by
              have hm : g.1 x ∈ S_g := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
              change (if hv : g.1 x ∈ S_g then f.1 (Finset.mem_image.mp hv).choose
                else (e.symm ⟨g.1 x, hv⟩).1) = f.1 x
              rw [dite_eq_left_of_eq_true (eq_true hm)]
              exact congrArg f.1 (g.1.injective (Finset.mem_image.mp hm).choose_spec.2)
            let σ : Equiv.Perm (Fin n × Fin r) :=
              { toFun := toFunσ
                invFun := invFunσ
                left_inv := fun u ↦ by
                  by_cases hu : u ∈ S_f
                  · rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
                    rw [hto_f x, hinv_g x]
                  · have hto_u : toFunσ u = (e ⟨u, hu⟩).1 :=
                      dite_eq_right_of_eq_false (eq_false hu)
                    have hmem : (e ⟨u, hu⟩).1 ∉ S_g := (e ⟨u, hu⟩).2
                    rw [hto_u]
                    have hinv_u : invFunσ (e ⟨u, hu⟩).1 = (e.symm ⟨(e ⟨u, hu⟩).1, hmem⟩).1 :=
                      dite_eq_right_of_eq_false (eq_false hmem)
                    rw [hinv_u]
                    exact congrArg Subtype.val (Equiv.symm_apply_apply e ⟨u, hu⟩)
                right_inv := fun v ↦ by
                  by_cases hv : v ∈ S_g
                  · rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
                    rw [hinv_g x, hto_f x]
                  · have hinv_v : invFunσ v = (e.symm ⟨v, hv⟩).1 :=
                      dite_eq_right_of_eq_false (eq_false hv)
                    have hmem : (e.symm ⟨v, hv⟩).1 ∉ S_f := (e.symm ⟨v, hv⟩).2
                    rw [hinv_v]
                    have hto_v : toFunσ (e.symm ⟨v, hv⟩).1 = (e ⟨(e.symm ⟨v, hv⟩).1, hmem⟩).1 :=
                      dite_eq_right_of_eq_false (eq_false hmem)
                    rw [hto_v]
                    exact congrArg Subtype.val (Equiv.apply_symm_apply e ⟨v, hv⟩) }
            ⟨⟨(f, σ), fun x ↦ by
              change (toFunσ (f.1 x)).1 = x.1.2
              rw [hto_f x]; exact g.2 x⟩,
              Prod.ext rfl (Subtype.ext (Function.Embedding.ext fun x ↦ hto_f x))⟩
          left_inv := fun ⟨⟨⟨f', σ⟩, hσ⟩, hfg⟩ ↦ by
            have hf' : f' = f := congrArg Prod.fst hfg
            have hg' : ∀ x : Idx, σ (f.1 x) = g.1 x := fun x ↦ by
              have h := congrArg (fun q : RowInj × ColInj ↦ q.2.1 x) hfg
              simpa [toFG, hf'] using h
            apply Subtype.ext; apply Subtype.ext
            refine Prod.ext hf'.symm (Equiv.ext fun u ↦ ?_)
            dsimp only [Equiv.coe_fn_mk]
            by_cases hu : u ∈ S_f
            · rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
              rw [dite_eq_left_of_eq_true (eq_true hu),
                f.1.injective (Finset.mem_image.mp hu).choose_spec.2, hg' x]
            · rw [dite_eq_right_of_eq_false (eq_false hu)]
          right_inv := fun e ↦ by
            refine Equiv.ext fun ⟨u, hu⟩ ↦ Subtype.ext ?_
            exact dite_eq_right_of_eq_false (eq_false hu) }
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Triple))
      (t := (Finset.univ : Finset (RowInj × ColInj))) (f := toFG) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl (fun p _ ↦ hfib p), Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, smul_eq_mul]
  have hway2 : Fintype.card Triple =
      (∑ σ : Equiv.Perm (Fin n × Fin r),
          ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j).choose (D.1 i j)) *
        (∏ i : Fin n, ∏ j : Fin n, (D.1 i j)!) := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Triple))
      (t := (Finset.univ : Finset (Equiv.Perm (Fin n × Fin r)))) (f := fun t : Triple ↦ t.1.2)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    let CellEmb := ∀ p : Fin n × Fin n, Fin (D.1 p.1 p.2) ↪ { a : Fin r // (σ (p.1, a)).1 = p.2 }
    have hfib_σ : (Finset.univ.filter fun t : Triple ↦ t.1.2 = σ).card = Fintype.card CellEmb := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨⟨f, σ'⟩, hσ'⟩, hEq⟩ ⟨i, j⟩ ↦
            { toFun := fun k ↦ ⟨(f.1 ⟨(i, j), k⟩).2, by
                have hf1 : (f.1 ⟨(i, j), k⟩).1 = i := f.2 ⟨(i, j), k⟩
                have h1 : (i, (f.1 ⟨(i, j), k⟩).2) = f.1 ⟨(i, j), k⟩ := Prod.ext hf1.symm rfl
                rw [h1, ← hEq]; exact hσ' ⟨(i, j), k⟩⟩
              inj' := fun k₁ k₂ h ↦ by
                have hval : (f.1 ⟨(i, j), k₁⟩).2 = (f.1 ⟨(i, j), k₂⟩).2 := congrArg Subtype.val h
                have hf1 : (f.1 ⟨(i, j), k₁⟩).1 = i := f.2 ⟨(i, j), k₁⟩
                have hf2 : (f.1 ⟨(i, j), k₂⟩).1 = i := f.2 ⟨(i, j), k₂⟩
                have hp : f.1 ⟨(i, j), k₁⟩ = f.1 ⟨(i, j), k₂⟩ := Prod.ext (hf1.trans hf2.symm) hval
                exact eq_of_heq (Sigma.mk.inj_iff.mp (f.1.injective hp)).2 }
          invFun := fun g ↦
            ⟨⟨(⟨{ toFun := fun ⟨⟨i, j⟩, k⟩ ↦ (i, (g (i, j) k).1)
                  inj' := fun ⟨⟨i₁, j₁⟩, k₁⟩ ⟨⟨i₂, j₂⟩, k₂⟩ h ↦ by
                    have hi : i₁ = i₂ := congrArg Prod.fst h
                    subst hi
                    have ha : (g (i₁, j₁) k₁).1 = (g (i₁, j₂) k₂).1 := congrArg Prod.snd h
                    have hj : j₁ = j₂ := by
                      have h1 := (g (i₁, j₁) k₁).2
                      have h2 := (g (i₁, j₂) k₂).2
                      rw [ha] at h1; exact h1.symm.trans h2
                    subst hj
                    have hk : k₁ = k₂ := (g (i₁, j₁)).injective (Subtype.ext ha)
                    subst hk; rfl }, fun _ ↦ rfl⟩, σ),
              fun ⟨⟨i, j⟩, k⟩ ↦ (g (i, j) k).2⟩, rfl⟩
          left_inv := fun ⟨⟨⟨f, σ'⟩, hσ'⟩, hEq⟩ ↦ by
            apply Subtype.ext; apply Subtype.ext
            refine Prod.ext (Subtype.ext (Function.Embedding.ext fun ⟨⟨i, j⟩, k⟩ ↦ ?_)) hEq.symm
            exact Prod.ext (f.2 ⟨(i, j), k⟩).symm rfl
          right_inv := fun g ↦ by funext ⟨i, j⟩; ext k; rfl }
    rw [hfib_σ, Fintype.card_pi]
    simp_rw [Fintype.card_embedding_eq, Fintype.card_subtype, ← configEntry_def, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
    rw [Fintype.prod_prod_type]
    simp_rw [Finset.prod_mul_distrib]
    exact mul_comm _ _
  calc
    (∑ σ : Equiv.Perm (Fin n × Fin r),
        ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j).choose (D.1 i j)) *
        (∏ i : Fin n, (r - matRowSum D.1 i)!) *
        (∏ j : Fin n, (r - matColSum D.1 j)!) *
        (∏ i : Fin n, ∏ j : Fin n, (D.1 i j)!)
        = Fintype.card Triple *
            (∏ i : Fin n, (r - matRowSum D.1 i)!) *
            (∏ j : Fin n, (r - matColSum D.1 j)!) := by
          rw [hway2]; ring
    _ = (n * r - matTotalSum D.1)! *
          (Fintype.card RowInj * (∏ i : Fin n, (r - matRowSum D.1 i)!)) *
          (Fintype.card ColInj * (∏ j : Fin n, (r - matColSum D.1 j)!)) := by
          rw [hway1]; ring
    _ = (n * r - matTotalSum D.1)! * (r ! ) ^ (2 * n) := by
          rw [hcard_RowInj, hcard_ColInj, mul_assoc, ← pow_add, two_mul]

/-- **Exact derangement expansion** of $\frac{(r!)^{2n}}{(nr)!} H(n, r)$:
for all $n, r \in \mathbb{N}$,
$$\frac{(r!)^{2n}}{(n r)!} H(n, r) = \sum_{D \in \mathcal{D}(n, r)} w(n, r, D).$$ -/
theorem magicSquareCount_ratio_eq_sum_derangWeight (n r : ℕ) :
    (((r ! : ℕ) : ℝ) ^ (2 * n) / (((n * r)! : ℕ) : ℝ)) * (magicSquareCount n r : ℝ) =
      ∑ D : DerangMatrix n r, derangWeight n r D.1 := by
  classical
  have hnr_ne : (((n * r)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_eq_mul_div, div_eq_iff hnr_ne]
  have hnat_lhs :
      (((r ! : ℕ) : ℝ) ^ (2 * n)) * (magicSquareCount n r : ℝ) =
        ∑ σ : Equiv.Perm (Fin n × Fin r),
          ∏ i : Fin n, ∏ j : Fin n, (((configEntry σ i j)! : ℕ) : ℝ) := by
    have h := factorial_pow_mul_magicSquareCount_eq_sum n r
    exact_mod_cast h
  rw [hnat_lhs]
  have hexp_σ : ∀ σ : Equiv.Perm (Fin n × Fin r),
      ∏ i : Fin n, ∏ j : Fin n, ((configEntry σ i j)!) =
        ∑ D : DerangMatrix n r,
          ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j).choose (D.1 i j) *
            numDerangements (D.1 i j) := fun σ ↦ by
    have hcell : ∀ i j : Fin n, (configEntry σ i j)! =
        ∑ d : Fin (r + 1), (configEntry σ i j).choose d.1 * numDerangements d.1 := fun i j ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun d ↦ (configEntry σ i j).choose d * numDerangements d),
        ← Nat.sum_choose_mul_numDerangements (configEntry σ i j)]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
        ((configMagicSquare σ).2.entry_le i j))) ?_)
      intro d _ hd
      have hgt : configEntry σ i j < d := by
        rw [Finset.mem_range] at hd; omega
      rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
    simp_rw [hcell]
    rw [← Fintype.prod_prod_type (f := fun p : Fin n × Fin n ↦
        ∑ d : Fin (r + 1), (configEntry σ p.1 p.2).choose d.1 * numDerangements d.1),
      Fintype.prod_sum]
    let Dom := Fin n × Fin n → Fin (r + 1)
    have hzero : ∀ f : Dom,
        ¬ IsDerangMatrix n r (Matrix.of fun i j ↦ (f (i, j)).1) →
          ∏ p : Fin n × Fin n, (configEntry σ p.1 p.2).choose (f p).1 *
            numDerangements (f p).1 = 0 := fun f hf ↦ by
      by_cases h1 : ∃ i j : Fin n, (f (i, j)).1 = 1
      · rcases h1 with ⟨i, j, hij⟩
        exact Finset.prod_eq_zero (Finset.mem_univ (i, j))
          (by rw [hij, numDerangements_one, mul_zero])
      · push Not at h1
        have hsum_bad : (∃ i : Fin n, r < matRowSum (Matrix.of fun a b ↦ (f (a, b)).1) i) ∨
            (∃ j : Fin n, r < matColSum (Matrix.of fun a b ↦ (f (a, b)).1) j) := by
          by_contra hok; push Not at hok
          exact hf ⟨h1, hok.1, hok.2⟩
        rcases hsum_bad with ⟨i, hi⟩ | ⟨j, hj⟩
        · have hex_gt : ∃ j : Fin n, configEntry σ i j < (f (i, j)).1 := by
            by_contra hall; push Not at hall
            have hle : matRowSum (Matrix.of fun a b ↦ (f (a, b)).1) i ≤
                ∑ j : Fin n, configEntry σ i j := Finset.sum_le_sum fun j _ ↦ hall j
            have hrow : ∑ j : Fin n, configEntry σ i j = r := (configMagicSquare σ).2.rowSum i
            omega
          rcases hex_gt with ⟨j, hj_gt⟩
          exact Finset.prod_eq_zero (Finset.mem_univ (i, j))
            (by rw [Nat.choose_eq_zero_of_lt hj_gt, zero_mul])
        · have hex_gt : ∃ i : Fin n, configEntry σ i j < (f (i, j)).1 := by
            by_contra hall; push Not at hall
            have hle : matColSum (Matrix.of fun a b ↦ (f (a, b)).1) j ≤
                ∑ i : Fin n, configEntry σ i j := Finset.sum_le_sum fun i _ ↦ hall i
            have hcol : ∑ i : Fin n, configEntry σ i j = r := (configMagicSquare σ).2.colSum j
            omega
          rcases hex_gt with ⟨i, hi_gt⟩
          exact Finset.prod_eq_zero (Finset.mem_univ (i, j))
            (by rw [Nat.choose_eq_zero_of_lt hi_gt, zero_mul])
    rw [← Finset.sum_filter_of_ne (p := fun f : Dom ↦
        IsDerangMatrix n r (Matrix.of fun i j ↦ (f (i, j)).1))
      (fun f _ hne ↦ by by_contra hnot; exact hne (hzero f hnot))]
    refine Finset.sum_bij (fun f hf ↦
        ⟨Matrix.of fun i j ↦ (f (i, j)).1, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro f₁ _ f₂ _ heq
      funext ⟨i, j⟩
      apply Fin.ext
      exact congrArg (fun D : DerangMatrix n r ↦ D.1 i j) heq
    · intro D _
      refine ⟨fun p ↦ ⟨D.1 p.1 p.2, Nat.lt_succ_of_le (D.entry_le p.1 p.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.2⟩, by ext i j; rfl⟩
    · intro f _
      exact Fintype.prod_prod_type
        (f := fun p : Fin n × Fin n ↦
          (configEntry σ p.1 p.2).choose (f p).1 * numDerangements (f p).1)
  have hswap :
      (∑ σ : Equiv.Perm (Fin n × Fin r), ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j)!) =
        ∑ D : DerangMatrix n r,
          (∑ σ : Equiv.Perm (Fin n × Fin r),
            ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j).choose (D.1 i j)) *
            ∏ i : Fin n, ∏ j : Fin n, numDerangements (D.1 i j) := by
    simp_rw [hexp_σ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib]
  have hcast :
      (∑ σ : Equiv.Perm (Fin n × Fin r),
          ∏ i : Fin n, ∏ j : Fin n, (((configEntry σ i j)! : ℕ) : ℝ)) =
        ∑ D : DerangMatrix n r,
          ((∑ σ : Equiv.Perm (Fin n × Fin r),
            ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j).choose (D.1 i j)) : ℝ) *
            ∏ i : Fin n, ∏ j : Fin n, ((numDerangements (D.1 i j) : ℕ) : ℝ) := by
    exact_mod_cast hswap
  rw [hcast, Finset.sum_mul]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have hrow_ne : (∏ i : Fin n, (((r - matRowSum D.1 i)! : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcol_ne : (∏ j : Fin n, (((r - matColSum D.1 j)! : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcell_ne : (∏ i : Fin n, ∏ j : Fin n, (((D.1 i j)! : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsub_eq :
      ((∑ σ : Equiv.Perm (Fin n × Fin r),
          ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j).choose (D.1 i j)) : ℝ) *
        (∏ i : Fin n, (((r - matRowSum D.1 i)! : ℕ) : ℝ)) *
        (∏ j : Fin n, (((r - matColSum D.1 j)! : ℕ) : ℝ)) *
        (∏ i : Fin n, ∏ j : Fin n, (((D.1 i j)! : ℕ) : ℝ)) =
      (((n * r - matTotalSum D.1)! : ℕ) : ℝ) * (((r ! : ℕ) : ℝ) ^ (2 * n)) := by
    exact_mod_cast card_config_with_subsets_mul D
  have hprod_r : (∏ _i : Fin n, ((r ! : ℕ) : ℝ)) * (∏ _j : Fin n, ((r ! : ℕ) : ℝ)) =
      ((r ! : ℕ) : ℝ) ^ (2 * n) := by
    simp [Finset.prod_const, ← pow_add, two_mul]
  rw [derangWeight_def]
  simp_rw [Finset.prod_div_distrib]
  have hmul :
      ((∑ σ : Equiv.Perm (Fin n × Fin r),
          ∏ i : Fin n, ∏ j : Fin n, (configEntry σ i j).choose (D.1 i j)) : ℝ) *
        (∏ i : Fin n, ∏ j : Fin n, ((numDerangements (D.1 i j) : ℕ) : ℝ)) *
        ((∏ i : Fin n, (((r - matRowSum D.1 i)! : ℕ) : ℝ)) *
          (∏ j : Fin n, (((r - matColSum D.1 j)! : ℕ) : ℝ)) *
          (∏ i : Fin n, ∏ j : Fin n, (((D.1 i j)! : ℕ) : ℝ))) =
      ((((n * r - matTotalSum D.1)! : ℕ) : ℝ) / (((n * r)! : ℕ) : ℝ) *
        ((∏ _i : Fin n, ((r ! : ℕ) : ℝ)) / (∏ i : Fin n, (((r - matRowSum D.1 i)! : ℕ) : ℝ))) *
        ((∏ _j : Fin n, ((r ! : ℕ) : ℝ)) / (∏ j : Fin n, (((r - matColSum D.1 j)! : ℕ) : ℝ))) *
        ((∏ i : Fin n, ∏ j : Fin n, ((numDerangements (D.1 i j) : ℕ) : ℝ)) /
          (∏ i : Fin n, ∏ j : Fin n, (((D.1 i j)! : ℕ) : ℝ))) * (((n * r)! : ℕ) : ℝ)) *
        ((∏ i : Fin n, (((r - matRowSum D.1 i)! : ℕ) : ℝ)) *
          (∏ j : Fin n, (((r - matColSum D.1 j)! : ℕ) : ℝ)) *
          (∏ i : Fin n, ∏ j : Fin n, (((D.1 i j)! : ℕ) : ℝ))) := by
    field_simp [hnr_ne, hrow_ne, hcol_ne, hcell_ne]
    rw [← hprod_r] at hsub_eq
    linarith [congrArg (· * (∏ i : Fin n, ∏ j : Fin n, ((numDerangements (D.1 i j) : ℕ) : ℝ)))
      hsub_eq]
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hrow_ne hcol_ne) hcell_ne) hmul

end DerangExpansion

end MagicSquare

end Papers.arxiv_2410_10334
