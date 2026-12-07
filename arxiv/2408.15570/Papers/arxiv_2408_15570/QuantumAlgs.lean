module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15570.ClassicalAlgs
public import Papers.arxiv_2408_15570.QuantumSeq
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Randomized Adaptive Quantum Oracle Algorithms and Quantum Fact 3

Sections 2.2, 3, and 4–6 (`Preliminaries.tex:56–126`, `Technical.tex:19–33`) of Daiki Suruga,
*Direct sum theorems beyond query complexity* (`arXiv:2408.15570v1`):

## Main definitions & results

* `MeasurableQTree`: measurability predicate for seed-indexed families of adaptive quantum trees
  over arbitrary Borel probability spaces `(Seed, law)`, closed under constants, measurable
  reparameterization, finite mixtures, budget truncation, single-coordinate internal simulation,
  `n`-fold independent repetition, and classical-algorithm embedding.
* `QuantumAlg`, `QOracleAlg`, `QOracleAlgN`: finite-query-bounded adaptive quantum oracle algorithms
  equipped with arbitrary private Borel randomness (`Preliminaries.tex:59–69`).
* `QuantumAlg.fact_continuous_expectedCost`, `QuantumAlg.fact_continuous_stdDev`: quantum **Fact 3**
  (`Technical.tex:19–33`) via dominated convergence and weak-`*` compactness.
* `QuantumAlg.integral_tailProb_le_variance_div_sq`,
  `QuantumAlg.integral_tailProb_le_expectedCost_div`: quantum Chebyshev and Markov query-tail
  inequalities.
* `QuantumAlg.ofTree`, `QuantumAlg.mixFin`, `QuantumAlg.mixTwo`, `QuantumAlg.truncate`,
  `QuantumAlg.repeatN`, `QuantumAlg.simulateCoord`, `QuantumAlg.ofClassicalAlg`: all algorithm
  combinators used across Sections 4–6 and Appendix B.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter Matrix MeasureTheory Topology
open scoped ComplexOrder ENNReal Kronecker NNReal

universe u v v' z w

/-! ### Measurable Families of Adaptive Quantum Trees -/

/-- Superoperator matrix-unit measurability implies entrywise measurability on any entrywise
measurable input state `ρ : α → Matrix HIn HIn ℂ`. -/
theorem measurable_cpMap_apply_of_units {α HIn HOut : Type*} [MeasurableSpace α]
    [Fintype HIn] [DecidableEq HIn]
    {op : α → QuantumCPMap HIn HOut}
    (hop : ∀ x₁ x₂ y₁ y₂,
      Measurable fun r ↦ ((op r).apply (Matrix.single x₁ x₂ 1)) y₁ y₂)
    {ρ : α → Matrix HIn HIn ℂ} (hρ : ∀ x₁ x₂, Measurable fun r ↦ ρ r x₁ x₂)
    (y₁ y₂ : HOut) :
    Measurable fun r ↦ ((op r).apply (ρ r)) y₁ y₂ := by
  have hlin : (fun r ↦ ((op r).apply (ρ r)) y₁ y₂) = fun r ↦
      ∑ x₁ : HIn, ∑ x₂ : HIn,
        ρ r x₁ x₂ * ((op r).apply (Matrix.single x₁ x₂ 1)) y₁ y₂ := by
    ext r
    have hdec : ρ r = ∑ x₁ : HIn, ∑ x₂ : HIn, ρ r x₁ x₂ • Matrix.single x₁ x₂ (1 : ℂ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [sum_eq_single i (fun x _ hx ↦ sum_eq_zero fun _ _ ↦ by simp [hx]) (by simp),
        sum_eq_single j (fun y _ hy ↦ by simp [hy]) (by simp)]
      simp
    conv_lhs => rw [hdec]
    simp only [QuantumCPMap.apply_sum, QuantumCPMap.apply_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
  rw [hlin]
  exact Finset.measurable_sum univ fun x₁ _ ↦ Finset.measurable_sum univ fun x₂ _ ↦
    (hρ x₁ x₂).mul (hop x₁ x₂ y₁ y₂)

/-- Measurability predicate for a seed-indexed family `r ↦ f r` of adaptive quantum trees. -/
inductive MeasurableQTree {α Idx QIn QOut HOut COut : Type*}
    [MeasurableSpace α] [MeasurableSpace COut]
    [Fintype QIn] [Fintype QOut] [Fintype HOut] :
    ∀ {anc : ℕ}, (α → QuantumTree Idx QIn QOut HOut COut anc) → Prop where
  | halt {anc : ℕ} (m : ℕ)
      (op : α → Fin m → QuantumCPMap (Fin anc) HOut)
      (hTP : ∀ r, IsTracePreservingFamily (op r))
      (cout : α → Fin m → COut)
      (hop : ∀ a x₁ x₂ y₁ y₂,
        Measurable fun r ↦ ((op r a).apply (Matrix.single x₁ x₂ 1)) y₁ y₂)
      (hcout : ∀ a, Measurable fun r ↦ cout r a) :
      MeasurableQTree fun r ↦ .halt m (op r) (hTP r) (cout r)
  | measure {anc : ℕ} (m anc' : ℕ)
      (op : α → Fin m → QuantumCPMap (Fin anc) (Fin anc'))
      (hTP : ∀ r, IsTracePreservingFamily (op r))
      (next : Fin m → α → QuantumTree Idx QIn QOut HOut COut anc')
      (hop : ∀ a x₁ x₂ y₁ y₂,
        Measurable fun r ↦ ((op r a).apply (Matrix.single x₁ x₂ 1)) y₁ y₂)
      (hnext : ∀ a, MeasurableQTree (next a)) :
      MeasurableQTree fun r ↦ .measure m anc' (op r) (hTP r) (fun a ↦ next a r)
  | call (anc : ℕ) (idx : Idx)
      (next : α → QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut))
      (hnext : MeasurableQTree next) :
      MeasurableQTree fun r ↦ .call anc idx (next r)
  | piece {anc : ℕ} {s : Set α} (hs : MeasurableSet s)
      {f₁ f₂ f : α → QuantumTree Idx QIn QOut HOut COut anc}
      (h₁ : MeasurableQTree f₁) (h₂ : MeasurableQTree f₂)
      (hf : ∀ r, f r = by classical exact if r ∈ s then f₁ r else f₂ r) :
      MeasurableQTree f

namespace MeasurableQTree

section Closure

variable {α β Idx QIn QOut HOut COut : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace COut]
  [Fintype QIn] [Fintype QOut] [Fintype HOut]

/-- Any constant `QuantumTree` forms a measurable family. -/
theorem const {anc : ℕ} (t : QuantumTree Idx QIn QOut HOut COut anc) :
    MeasurableQTree (fun _ : α ↦ t) := by
  induction t with
  | halt m op hTP cout =>
    exact .halt m (fun _ ↦ op) (fun _ ↦ hTP) (fun _ ↦ cout)
      (fun _ _ _ _ _ ↦ measurable_const) (fun _ ↦ measurable_const)
  | measure m anc' op hTP _ ih =>
    exact .measure m anc' (fun _ ↦ op) (fun _ ↦ hTP) _
      (fun _ _ _ _ _ ↦ measurable_const) ih
  | call anc idx _ ih =>
    exact .call anc idx _ ih

/-- Precomposition of a measurable quantum tree family with a measurable map `g : β → α`. -/
theorem comp {anc : ℕ} {f : α → QuantumTree Idx QIn QOut HOut COut anc}
    (hf : MeasurableQTree f) {g : β → α} (hg : Measurable g) :
    MeasurableQTree (fun b ↦ f (g b)) := by
  induction hf with
  | halt m op hTP cout hop hcout =>
    exact .halt m (fun b ↦ op (g b)) (fun b ↦ hTP (g b)) (fun b ↦ cout (g b))
      (fun a x₁ x₂ y₁ y₂ ↦ (hop a x₁ x₂ y₁ y₂).comp hg) (fun a ↦ (hcout a).comp hg)
  | measure m anc' op hTP _ hop _ ih =>
    exact .measure m anc' (fun b ↦ op (g b)) (fun b ↦ hTP (g b)) _
      (fun a x₁ x₂ y₁ y₂ ↦ (hop a x₁ x₂ y₁ y₂).comp hg) ih
  | call anc idx _ _ ih =>
    exact .call anc idx _ ih
  | piece hs _ _ hfeq ih₁ ih₂ =>
    refine .piece (hg hs) ih₁ ih₂ fun b ↦ ?_
    classical
    simpa using hfeq (g b)

/-- Extensional transfer of `MeasurableQTree` along pointwise equality. -/
theorem congr {anc : ℕ} {f₁ f₂ : α → QuantumTree Idx QIn QOut HOut COut anc}
    (hf₁ : MeasurableQTree f₁) (heq : ∀ r, f₂ r = f₁ r) :
    MeasurableQTree f₂ :=
  .piece MeasurableSet.univ hf₁ hf₁ fun r ↦ by simp [heq r]

/-- `castAnc` preserves `MeasurableQTree`. -/
theorem castAnc {a₁ a₂ : ℕ} (h : a₁ = a₂)
    {f : α → QuantumTree Idx QIn QOut HOut COut a₁} (hf : MeasurableQTree f) :
    MeasurableQTree (fun r ↦ (f r).castAnc h) := by
  subst h; exact hf

/-- `truncate` preserves `MeasurableQTree`. -/
theorem truncate (σ₀ : DensityState HOut) (c₀ : COut) (B : ℕ) {anc : ℕ}
    {f : α → QuantumTree Idx QIn QOut HOut COut anc} (hf : MeasurableQTree f) :
    MeasurableQTree (fun r ↦ (f r).truncate σ₀ c₀ B) := by
  induction hf generalizing B with
  | halt m op hTP cout hop hcout =>
    exact .halt m op hTP cout hop hcout
  | measure m anc' op hTP _ hop _ ih =>
    exact .measure m anc' op hTP _ hop fun a ↦ ih a B
  | call anc idx _ _ ih =>
    cases B with
    | zero => exact const _
    | succ B => exact .call anc idx _ (ih B)
  | piece hs _ _ hfeq ih₁ ih₂ =>
    refine .piece hs (ih₁ B) (ih₂ B) fun r ↦ ?_
    classical
    rw [hfeq r]
    split_ifs <;> rfl

/-- `mapCOut` preserves `MeasurableQTree` for any measurable post-processing `g`. -/
theorem mapCOut {COut' : Type*} [MeasurableSpace COut'] {g : COut → COut'}
    (hg : Measurable g) {anc : ℕ}
    {f : α → QuantumTree Idx QIn QOut HOut COut anc} (hf : MeasurableQTree f) :
    MeasurableQTree (fun r ↦ (f r).mapCOut g) := by
  induction hf with
  | halt m op hTP cout hop hcout =>
    exact .halt m op hTP (fun r ↦ g ∘ cout r) hop fun a ↦ hg.comp (hcout a)
  | measure m anc' op hTP _ hop _ ih =>
    exact .measure m anc' op hTP _ hop ih
  | call anc idx _ _ ih =>
    exact .call anc idx _ ih
  | piece hs _ _ hfeq ih₁ ih₂ =>
    refine .piece hs ih₁ ih₂ fun r ↦ ?_
    classical
    rw [hfeq r]
    split_ifs <;> rfl

/-- `mapHOut` preserves `MeasurableQTree`. -/
theorem mapHOut [DecidableEq HOut] {HOut' : Type*} [Fintype HOut']
    (Ψ : QuantumChannel HOut HOut') {anc : ℕ}
    {f : α → QuantumTree Idx QIn QOut HOut COut anc} (hf : MeasurableQTree f) :
    MeasurableQTree (fun r ↦ (f r).mapHOut Ψ) := by
  induction hf with
  | halt m op hTP cout hop hcout =>
    refine .halt m (fun r a ↦ Ψ.toQuantumCPMap.comp (op r a))
      (fun r ↦ (hTP r).comp_left Ψ.trace_preserving) cout (fun a x₁ x₂ z₁ z₂ ↦ ?_) hcout
    simp_rw [QuantumCPMap.apply_comp]
    exact measurable_cpMap_apply_of_units (fun _ _ _ _ ↦ measurable_const)
      (fun y₁ y₂ ↦ hop a x₁ x₂ y₁ y₂) z₁ z₂
  | measure m anc' op hTP _ hop _ ih =>
    exact .measure m anc' op hTP _ hop ih
  | call anc idx _ _ ih =>
    exact .call anc idx _ ih
  | piece hs _ _ hfeq ih₁ ih₂ =>
    refine .piece hs ih₁ ih₂ fun r ↦ ?_
    classical
    rw [hfeq r]
    split_ifs <;> rfl

/-- `mapIdx` preserves `MeasurableQTree`. -/
theorem mapIdx {Idx' : Type*} (g : Idx → Idx') {anc : ℕ}
    {f : α → QuantumTree Idx QIn QOut HOut COut anc} (hf : MeasurableQTree f) :
    MeasurableQTree (fun r ↦ (f r).mapIdx g) := by
  induction hf with
  | halt m op hTP cout hop hcout => exact .halt m op hTP cout hop hcout
  | measure m anc' op hTP _ hop _ ih => exact .measure m anc' op hTP _ hop ih
  | call anc idx _ _ ih => exact .call anc (g idx) _ ih
  | piece hs _ _ hfeq ih₁ ih₂ =>
    refine .piece hs ih₁ ih₂ fun r ↦ ?_
    classical
    rw [hfeq r]
    split_ifs <;> rfl

/-- `simCoord` preserves `MeasurableQTree` when simulated parameters vary measurably in `Θ^n`. -/
theorem simCoord [DecidableEq QIn] {n : ℕ} {Θ : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (E : QuantumOracle Θ QIn QOut) (sim : α → Fin n → Θ)
    (hsim : ∀ j, Measurable fun r ↦ sim r j) (i : Fin n) {anc : ℕ}
    {f : α → QuantumTree (Fin n) QIn QOut HOut COut anc} (hf : MeasurableQTree f) :
    MeasurableQTree (fun r ↦ (f r).simCoord (fun j ↦ E.chan (sim r j)) i) := by
  induction hf with
  | halt m op hTP cout hop hcout => exact .halt m op hTP cout hop hcout
  | measure m anc' op hTP _ hop _ ih => exact .measure m anc' op hTP _ hop ih
  | call anc idx _ _ ih =>
    by_cases h : idx = i
    · refine congr (.call anc () _ ih) fun r ↦ ?_
      simp [h]
    · refine congr
        (.measure 1 (anc * Fintype.card QOut)
          (fun r _ ↦ ((E.chan (sim r idx)).amplified anc).toQuantumCPMap)
          (fun r ↦ ((E.chan (sim r idx)).amplified anc).isTracePreservingFamily_singleton)
          (fun _ ↦ _) (fun _ x₁ x₂ y₁ y₂ ↦ ?_) (fun _ ↦ ih))
        fun r ↦ by simp [h]
      have hcont : Continuous fun θ : Θ ↦
          (((E.chan θ).amplified anc).apply (Matrix.single x₁ x₂ 1)) y₁ y₂ :=
        (_root_.continuous_apply y₂).comp
          ((_root_.continuous_apply y₁).comp
            (E.continuous_amplified_joint anc continuous_id continuous_const))
      exact hcont.measurable.comp (hsim idx)
  | piece hs _ _ hfeq ih₁ ih₂ =>
    refine .piece hs ih₁ ih₂ fun r ↦ ?_
    classical
    rw [hfeq r]
    split_ifs <;> rfl

private theorem reindex_leftAnc_single {W : Type*} [Fintype W] [DecidableEq W]
    (anc : ℕ) (x₁ x₂ : Fin (Fintype.card W * anc)) :
    Matrix.reindex (QuantumTree.leftAncEquiv W anc).symm.symm
      (QuantumTree.leftAncEquiv W anc).symm.symm (Matrix.single x₁ x₂ (1 : ℂ)) =
      Matrix.single (QuantumTree.leftAncEquiv W anc x₁).1
        (QuantumTree.leftAncEquiv W anc x₂).1 (1 : ℂ) ⊗ₖ
        Matrix.single (QuantumTree.leftAncEquiv W anc x₁).2
          (QuantumTree.leftAncEquiv W anc x₂).2 (1 : ℂ) := by
  ext ⟨v₁, j₁⟩ ⟨v₂, j₂⟩
  change Matrix.single x₁ x₂ (1 : ℂ)
      ((QuantumTree.leftAncEquiv W anc).symm (v₁, j₁))
      ((QuantumTree.leftAncEquiv W anc).symm (v₂, j₂)) =
    Matrix.single (QuantumTree.leftAncEquiv W anc x₁).1
      (QuantumTree.leftAncEquiv W anc x₂).1 (1 : ℂ) v₁ v₂ *
    Matrix.single (QuantumTree.leftAncEquiv W anc x₁).2
      (QuantumTree.leftAncEquiv W anc x₂).2 (1 : ℂ) j₁ j₂
  rw [Matrix.single_apply, Matrix.single_apply, Matrix.single_apply]
  have h1 : x₁ = (QuantumTree.leftAncEquiv W anc).symm (v₁, j₁) ↔
      (QuantumTree.leftAncEquiv W anc x₁).1 = v₁ ∧
        (QuantumTree.leftAncEquiv W anc x₁).2 = j₁ := by
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
    · rw [h, Equiv.apply_symm_apply]; exact ⟨rfl, rfl⟩
    · apply (QuantumTree.leftAncEquiv W anc).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext ha hb
  have h2 : x₂ = (QuantumTree.leftAncEquiv W anc).symm (v₂, j₂) ↔
      (QuantumTree.leftAncEquiv W anc x₂).1 = v₂ ∧
        (QuantumTree.leftAncEquiv W anc x₂).2 = j₂ := by
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
    · rw [h, Equiv.apply_symm_apply]; exact ⟨rfl, rfl⟩
    · apply (QuantumTree.leftAncEquiv W anc).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext ha hb
  rw [if_congr ((and_congr h1 h2).trans and_and_and_comm) rfl rfl]
  by_cases hv : (QuantumTree.leftAncEquiv W anc x₁).1 = v₁ ∧
      (QuantumTree.leftAncEquiv W anc x₂).1 = v₂ <;>
    by_cases hj : (QuantumTree.leftAncEquiv W anc x₁).2 = j₁ ∧
      (QuantumTree.leftAncEquiv W anc x₂).2 = j₂ <;>
    simp [hv, hj]

/-- `amplifyLeftTree` preserves `MeasurableQTree` for any measurable prefix `c₁ : α → C₁`. -/
theorem amplifyLeftTree (W : Type*) [Fintype W] [DecidableEq W]
    {C₁ : Type*} [MeasurableSpace C₁] {c₁ : α → C₁} (hc₁ : Measurable c₁) {anc : ℕ}
    {f : α → QuantumTree Idx QIn QOut HOut COut anc} (hf : MeasurableQTree f) :
    MeasurableQTree (fun r ↦ (f r).amplifyLeftTree W (c₁ r)) := by
  induction hf with
  | @halt anc_in m op hTP cout hop hcout =>
    refine .halt m
      (fun r a ↦ ((op r a).amplifyLeft W).reindex
        (QuantumTree.leftAncEquiv W anc_in).symm (Equiv.refl _))
      (fun r ↦ ((hTP r).amplifyLeft (W := W)).reindex
        (QuantumTree.leftAncEquiv W anc_in).symm (Equiv.refl _))
      (fun r a ↦ (c₁ r, cout r a))
      (fun a x₁ x₂ ⟨w₁, o₁⟩ ⟨w₂, o₂⟩ ↦ ?_)
      (fun a ↦ hc₁.prodMk (hcout a))
    let p₁ := QuantumTree.leftAncEquiv W anc_in x₁
    let p₂ := QuantumTree.leftAncEquiv W anc_in x₂
    have hval : ∀ r, ((((op r a).amplifyLeft W).reindex
        (QuantumTree.leftAncEquiv W anc_in).symm (Equiv.refl _)).apply
          (Matrix.single x₁ x₂ 1)) (w₁, o₁) (w₂, o₂) =
        Matrix.single p₁.1 p₂.1 (1 : ℂ) w₁ w₂ *
          ((op r a).apply (Matrix.single p₁.2 p₂.2 1)) o₁ o₂ := fun r ↦ by
      rw [QuantumCPMap.apply_reindex, reindex_leftAnc_single,
        QuantumCPMap.apply_amplifyLeft_kronecker]
      rfl
    simp_rw [hval]
    exact measurable_const.mul (hop a p₁.2 p₂.2 o₁ o₂)
  | @measure anc_in m anc' op hTP _ hop _ ih =>
    refine .measure m (Fintype.card W * anc')
      (fun r a ↦ ((op r a).amplifyLeft W).reindex
        (QuantumTree.leftAncEquiv W anc_in).symm (QuantumTree.leftAncEquiv W anc').symm)
      (fun r ↦ ((hTP r).amplifyLeft (W := W)).reindex
        (QuantumTree.leftAncEquiv W anc_in).symm (QuantumTree.leftAncEquiv W anc').symm)
      _ (fun a x₁ x₂ y₁ y₂ ↦ ?_) ih
    let p₁ := QuantumTree.leftAncEquiv W anc_in x₁
    let p₂ := QuantumTree.leftAncEquiv W anc_in x₂
    let q₁ := QuantumTree.leftAncEquiv W anc' y₁
    let q₂ := QuantumTree.leftAncEquiv W anc' y₂
    have hval : ∀ r, ((((op r a).amplifyLeft W).reindex
        (QuantumTree.leftAncEquiv W anc_in).symm (QuantumTree.leftAncEquiv W anc').symm).apply
          (Matrix.single x₁ x₂ 1)) y₁ y₂ =
        Matrix.single p₁.1 p₂.1 (1 : ℂ) q₁.1 q₂.1 *
          ((op r a).apply (Matrix.single p₁.2 p₂.2 1)) q₁.2 q₂.2 := fun r ↦ by
      rw [QuantumCPMap.apply_reindex, reindex_leftAnc_single,
        QuantumCPMap.apply_amplifyLeft_kronecker]
      rfl
    simp_rw [hval]
    exact measurable_const.mul (hop a p₁.2 p₂.2 q₁.2 q₂.2)
  | call anc idx _ _ ih =>
    exact castAnc (Nat.mul_assoc _ _ _)
      (.call (Fintype.card W * anc) idx _ (castAnc (Nat.mul_assoc _ _ _).symm ih))
  | piece hs _ _ hfeq ih₁ ih₂ =>
    refine .piece hs ih₁ ih₂ fun r ↦ ?_
    classical
    rw [hfeq r]
    split_ifs <;> rfl

/-- `pairTree` preserves `MeasurableQTree`. -/
theorem pairTree {Idx₁ Idx₂ H₁ H₂ C₁ C₂ : Type*}
    [Fintype H₁] [DecidableEq H₁] [Fintype H₂]
    [MeasurableSpace C₁] [MeasurableSpace C₂] {anc₁ : ℕ}
    {f₁ : α → QuantumTree Idx₁ QIn QOut H₁ C₁ anc₁}
    {f₂ : α → QuantumTree Idx₂ QIn QOut H₂ C₂ 1}
    (hf₁ : MeasurableQTree f₁) (hf₂ : MeasurableQTree f₂) :
    MeasurableQTree (fun r ↦ QuantumTree.pairTree (f₁ r) (f₂ r)) := by
  induction hf₁ with
  | @halt anc_in m op hTP cout hop hcout =>
    refine .measure m (Fintype.card H₁ * 1)
      (fun r a ↦ (op r a).reindex (Equiv.refl (Fin anc_in)) (QuantumTree.unitRightEquiv H₁))
      (fun r ↦ (hTP r).reindex (Equiv.refl (Fin anc_in)) (QuantumTree.unitRightEquiv H₁))
      (fun a r ↦ ((f₂ r).mapIdx Sum.inr).amplifyLeftTree H₁ (cout r a))
      (fun a x₁ x₂ y₁ y₂ ↦ ?_)
      (fun a ↦ amplifyLeftTree H₁ (hcout a) (mapIdx Sum.inr hf₂))
    simp_rw [QuantumCPMap.apply_reindex]
    have hrefl : Matrix.reindex (Equiv.refl (Fin anc_in)).symm (Equiv.refl (Fin anc_in)).symm
        (Matrix.single x₁ x₂ (1 : ℂ)) = Matrix.single x₁ x₂ (1 : ℂ) := by ext; rfl
    simp_rw [hrefl, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hop a x₁ x₂ _ _
  | measure m anc' op hTP _ hop _ ih =>
    exact .measure m anc' op hTP _ hop ih
  | call anc idx _ _ ih =>
    exact .call anc (Sum.inl idx) _ ih
  | piece hs _ _ hfeq ih₁ ih₂ =>
    refine .piece hs ih₁ ih₂ fun r ↦ ?_
    classical
    rw [hfeq r]
    split_ifs <;> rfl

/-- `seqTrees` preserves `MeasurableQTree`. -/
theorem seqTrees [DecidableEq HOut] :
    ∀ (n : ℕ) {ts : Fin n → α → QuantumTree Unit QIn QOut HOut COut 1},
      (∀ i, MeasurableQTree (ts i)) →
      MeasurableQTree (fun r ↦ QuantumTree.seqTrees n (fun i ↦ ts i r))
  | 0, _, _ => const _
  | n + 1, _, hts =>
      have hp := pairTree (hts 0) (seqTrees n fun i ↦ hts i.succ)
      have hm := mapCOut (measurable_pi_iff.mpr fun j ↦
        Fin.cases measurable_fst (fun k ↦ (measurable_pi_apply k).comp measurable_snd) j)
        (mapIdx (Sum.elim (fun _ ↦ 0) Fin.succ) hp)
      mapHOut _ hm

/-! ### Measurable Evaluations of `MeasurableQTree` -/

/-- `stepProb` of a `MeasurableQTree` is jointly measurable. -/
theorem measurable_stepProb [DecidableEq QIn]
    {E : Idx → α → QuantumChannel QIn QOut}
    (hE_all : ∀ (anc : ℕ) idx x₁ x₂ y₁ y₂,
      Measurable fun r ↦
        (((E idx r).amplified anc).apply (Matrix.single x₁ x₂ 1)) y₁ y₂)
    {anc : ℕ} {f : α → QuantumTree Idx QIn QOut HOut COut anc} (hf : MeasurableQTree f)
    {ρ : α → Matrix (Fin anc) (Fin anc) ℂ} (hρ : ∀ i j, Measurable fun r ↦ ρ r i j)
    (k : ℕ) :
    Measurable fun r ↦ (f r).stepProb (fun idx ↦ E idx r) (ρ r) k := by
  induction hf generalizing k with
  | halt =>
    cases k with
    | zero =>
      exact Complex.continuous_re.measurable.comp <|
        Finset.measurable_sum univ fun i _ ↦ hρ i i
    | succ => exact measurable_const
  | measure m anc' op _ _ hop _ ih =>
    exact Finset.measurable_sum univ fun a _ ↦
      ih a (fun y₁ y₂ ↦ measurable_cpMap_apply_of_units (hop a) hρ y₁ y₂) k
  | call anc idx _ _ ih =>
    cases k with
    | zero => exact measurable_const
    | succ k =>
      exact ih (fun y₁ y₂ ↦ measurable_cpMap_apply_of_units (hE_all anc idx) hρ y₁ y₂) k
  | @piece _ s hs f₁ f₂ f_cur _ _ hfeq ih₁ ih₂ =>
    have heq : (fun r ↦ (f_cur r).stepProb (fun idx ↦ E idx r) (ρ r) k) = fun r ↦
        by classical exact if r ∈ s then (f₁ r).stepProb (fun idx ↦ E idx r) (ρ r) k
          else (f₂ r).stepProb (fun idx ↦ E idx r) (ρ r) k := by
      ext r; classical rw [hfeq r]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hs (ih₁ hρ k) (ih₂ hρ k)

/-- `coordCost` of a `MeasurableQTree` is jointly measurable. -/
theorem measurable_coordCost [DecidableEq QIn] {n : ℕ}
    {E : Fin n → α → QuantumChannel QIn QOut}
    (hE_all : ∀ (anc : ℕ) idx x₁ x₂ y₁ y₂,
      Measurable fun r ↦
        (((E idx r).amplified anc).apply (Matrix.single x₁ x₂ 1)) y₁ y₂)
    (i : Fin n) {anc : ℕ}
    {f : α → QuantumTree (Fin n) QIn QOut HOut COut anc} (hf : MeasurableQTree f)
    {ρ : α → Matrix (Fin anc) (Fin anc) ℂ} (hρ : ∀ i₁ i₂, Measurable fun r ↦ ρ r i₁ i₂) :
    Measurable fun r ↦ (f r).coordCost (fun j ↦ E j r) i (ρ r) := by
  induction hf with
  | halt => exact measurable_const
  | measure m anc' op _ _ hop _ ih =>
    exact Finset.measurable_sum univ fun a _ ↦
      ih a fun y₁ y₂ ↦ measurable_cpMap_apply_of_units (hop a) hρ y₁ y₂
  | call anc idx _ _ ih =>
    have h1 : Measurable fun r ↦ if idx = i then (ρ r).trace.re else 0 := by
      by_cases h : idx = i
      · simp only [h, ↓reduceIte]
        exact Complex.continuous_re.measurable.comp <|
          Finset.measurable_sum univ fun k _ ↦ hρ k k
      · simp only [h, ↓reduceIte]; exact measurable_const
    exact h1.add (ih fun y₁ y₂ ↦ measurable_cpMap_apply_of_units (hE_all anc idx) hρ y₁ y₂)
  | @piece _ s hs f₁ f₂ f_cur _ _ hfeq ih₁ ih₂ =>
    have heq : (fun r ↦ (f_cur r).coordCost (fun j ↦ E j r) i (ρ r)) = fun r ↦
        by classical exact if r ∈ s then (f₁ r).coordCost (fun j ↦ E j r) i (ρ r)
          else (f₂ r).coordCost (fun j ↦ E j r) i (ρ r) := by
      ext r; classical rw [hfeq r]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hs (ih₁ hρ) (ih₂ hρ)

/-- `errorProb` of a `MeasurableQTree` is jointly measurable. -/
theorem measurable_errorProb [DecidableEq QIn] {Dom : Type*} [MeasurableSpace Dom]
    {E : Idx → α → QuantumChannel QIn QOut}
    (hE_all : ∀ (anc : ℕ) idx x₁ x₂ y₁ y₂,
      Measurable fun r ↦
        (((E idx r).amplified anc).apply (Matrix.single x₁ x₂ 1)) y₁ y₂)
    {proj : α → Dom} (hproj : Measurable proj)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1})
    {anc : ℕ} {f : α → QuantumTree Idx QIn QOut HOut COut anc} (hf : MeasurableQTree f)
    {ρ : α → Matrix (Fin anc) (Fin anc) ℂ}
    (hρ : ∀ i₁ i₂, Measurable fun r ↦ ρ r i₁ i₂)
    (hpsd : ∀ r, (ρ r).PosSemidef) :
    Measurable fun r ↦ (f r).errorProb (fun idx ↦ E idx r) (F (proj r)) (ρ r) := by
  classical
  induction hf with
  | halt m op _ cout hop hcout =>
    refine Finset.measurable_sum univ fun a _ ↦ ?_
    let σ : α → Matrix HOut HOut ℂ := fun r ↦ (op r a).apply (ρ r)
    have hσ_meas : ∀ y₁ y₂, Measurable fun r ↦ σ r y₁ y₂ :=
      fun y₁ y₂ ↦ measurable_cpMap_apply_of_units (hop a) hρ y₁ y₂
    have hσ_psd : ∀ r, (σ r).PosSemidef := fun r ↦ (op r a).posSemidef_apply (hpsd r)
    have htr_meas : Measurable fun r ↦ (σ r).trace.re :=
      Complex.continuous_re.measurable.comp <|
        Finset.measurable_sum univ fun y _ ↦ hσ_meas y y
    let posSet : Set α := {r | 0 < (σ r).trace.re}
    have hpos_meas : MeasurableSet posSet := measurableSet_lt measurable_const htr_meas
    by_cases hne : Nonempty HOut
    · let h₀ : HOut := Classical.choice hne
      let st : α → DensityState HOut := fun r ↦
        if hp : 0 < (σ r).trace.re then DensityState.ofPosSemidef (hσ_psd r) hp
        else DensityState.basis h₀
      have hst_meas : Measurable st := by
        refine measurable_densityState_mk (fun y₁ y₂ ↦ ?_) fun r ↦ (st r).isDensity
        have heq : (fun r ↦ (st r).mat y₁ y₂) = fun r ↦
            if 0 < (σ r).trace.re then Cslib.Quantum.normalizeDensity (σ r) y₁ y₂
            else (DensityState.basis h₀).mat y₁ y₂ := by
          ext r; by_cases hp : 0 < (σ r).trace.re <;> simp [st, hp]
        rw [heq]
        have hnorm : Measurable fun r ↦ Cslib.Quantum.normalizeDensity (σ r) y₁ y₂ := by
          simp only [Cslib.Quantum.normalizeDensity_apply, Matrix.smul_apply, Complex.real_smul]
          exact (Complex.continuous_ofReal.measurable.comp htr_meas.inv).mul (hσ_meas y₁ y₂)
        exact Measurable.ite hpos_meas hnorm measurable_const
      let hitSet : Set α := {r | (st r, cout r a) ∈ F (proj r)}
      have hhit_meas : MeasurableSet hitSet :=
        (hproj.prodMk (hst_meas.prodMk (hcout a))) hF
      have hval : (fun r ↦
          if h : (σ r).PosSemidef ∧ 0 < (σ r).trace.re then
            if (DensityState.ofPosSemidef h.1 h.2, cout r a) ∈ F (proj r)
              then (0 : ℝ) else (σ r).trace.re
          else 0) =
          fun r ↦ if r ∈ posSet ∩ hitSetᶜ then (σ r).trace.re else 0 := by
        ext r
        by_cases hp : 0 < (σ r).trace.re
        · have h : (σ r).PosSemidef ∧ 0 < (σ r).trace.re := ⟨hσ_psd r, hp⟩
          have hst_eq : st r = DensityState.ofPosSemidef h.1 h.2 := by simp [st, hp]
          rw [dite_eq_left_of_eq_true (eq_true h)]
          simp only [posSet, hitSet, Set.mem_inter_iff, Set.mem_compl_iff,
            Set.mem_ofPred_eq, hp, true_and, hst_eq]
          by_cases hm : (DensityState.ofPosSemidef h.1 h.2, cout r a) ∈ F (proj r) <;> simp [hm]
        · have h : ¬((σ r).PosSemidef ∧ 0 < (σ r).trace.re) := fun hc ↦ hp hc.2
          rw [dite_eq_right_of_eq_false (eq_false h)]
          simp [posSet, hp]
      change Measurable fun r ↦
        if h : (σ r).PosSemidef ∧ 0 < (σ r).trace.re then
          if (DensityState.ofPosSemidef h.1 h.2, cout r a) ∈ F (proj r)
            then (0 : ℝ) else (σ r).trace.re
        else 0
      rw [hval]
      exact Measurable.ite (hpos_meas.inter hhit_meas.compl) htr_meas measurable_const
    · have hempty : IsEmpty HOut := not_nonempty_iff.mp hne
      have h0 : ∀ r, (σ r).trace.re = 0 := fun r ↦ by simp [Matrix.trace]
      have hval : (fun r ↦
          if h : (σ r).PosSemidef ∧ 0 < (σ r).trace.re then
            if (DensityState.ofPosSemidef h.1 h.2, cout r a) ∈ F (proj r)
              then (0 : ℝ) else (σ r).trace.re
          else 0) = fun _ ↦ 0 := by
        ext r
        have hn : ¬((σ r).PosSemidef ∧ 0 < (σ r).trace.re) := fun hc ↦ by linarith [hc.2, h0 r]
        rw [dite_eq_right_of_eq_false (eq_false hn)]
      change Measurable fun r ↦
        if h : (σ r).PosSemidef ∧ 0 < (σ r).trace.re then
          if (DensityState.ofPosSemidef h.1 h.2, cout r a) ∈ F (proj r)
            then (0 : ℝ) else (σ r).trace.re
        else 0
      rw [hval]
      exact measurable_const
  | measure _ _ op _ _ hop _ ih =>
    exact Finset.measurable_sum univ fun a _ ↦
      ih a (fun y₁ y₂ ↦ measurable_cpMap_apply_of_units (hop a) hρ y₁ y₂)
        fun r ↦ (op r a).posSemidef_apply (hpsd r)
  | call anc idx _ _ ih =>
    exact ih (fun y₁ y₂ ↦ measurable_cpMap_apply_of_units (hE_all anc idx) hρ y₁ y₂)
      fun r ↦ ((E idx r).amplified anc).posSemidef_apply (hpsd r)
  | @piece _ s hs f₁ f₂ f_cur _ _ hfeq ih₁ ih₂ =>
    have heq : (fun r ↦ (f_cur r).errorProb (fun idx ↦ E idx r) (F (proj r)) (ρ r)) = fun r ↦
        if r ∈ s then (f₁ r).errorProb (fun idx ↦ E idx r) (F (proj r)) (ρ r)
        else (f₂ r).errorProb (fun idx ↦ E idx r) (F (proj r)) (ρ r) := by
      ext r; rw [hfeq r]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hs (ih₁ hρ hpsd) (ih₂ hρ hpsd)

end Closure

end MeasurableQTree

/-! ### Randomized Adaptive Quantum Oracle Algorithms -/

/-- A randomized adaptive quantum oracle algorithm `π` making at most `bound < ∞` oracle queries,
equipped with an arbitrary Borel probability space `(Seed, law)` of private classical randomness
(`Preliminaries.tex:59–69`, Figures 1 and 2). -/
structure QuantumAlg (Idx QIn QOut HOut COut : Type*)
    [MeasurableSpace COut] [Fintype QIn] [Fintype QOut] [Fintype HOut] where
  /-- Finite upper bound on the number of oracle queries across all random seeds. -/
  bound : ℕ
  /-- Sample space of private classical randomness. -/
  Seed : Type w
  /-- Measurable-space structure on `Seed`. -/
  instMeas : MeasurableSpace Seed
  /-- Probability distribution of the private classical randomness. -/
  law : @ProbabilityMeasure Seed instMeas
  /-- Adaptive quantum computation tree selected by random seed `r`. -/
  tree : Seed → QuantumTree Idx QIn QOut HOut COut 1
  /-- Every execution terminates within `bound` oracle calls. -/
  depth_le : ∀ r, (tree r).queryDepth ≤ bound
  /-- Measurability of the seed-indexed quantum tree family. -/
  measurable_tree : @MeasurableQTree Seed Idx QIn QOut HOut COut instMeas _ _ _ _ 1 tree

attribute [instance] QuantumAlg.instMeas

/-- Universe-aligned 1-oracle quantum algorithm type for problems on `(Θ, QIn, QOut, HOut)`. -/
abbrev QOracleAlg (_Θ : Type u) (QIn : Type v) (QOut : Type v') (HOut : Type z) (COut : Type*)
    [MeasurableSpace COut] [Fintype QIn] [Fintype QOut] [Fintype HOut] :=
  QuantumAlg.{max u v v' z} Unit QIn QOut HOut COut

/-- Universe-aligned `n`-oracle quantum algorithm type for problems on `(Θ, QIn, QOut, HOut)`. -/
abbrev QOracleAlgN (_Θ : Type u) (QIn : Type v) (QOut : Type v') (HOut : Type z) (COut : Type*)
    (n : ℕ) [MeasurableSpace COut] [Fintype QIn] [Fintype QOut] [Fintype HOut] :=
  QuantumAlg.{max u v v' z} (Fin n) QIn QOut (Fin n → HOut) (Fin n → COut)

namespace QuantumAlg

section Metrics

variable {Dom Idx QIn QOut HOut COut : Type*}
  [TopologicalSpace Dom] [MeasurableSpace COut]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [Fintype HOut]

omit [DecidableEq QIn] in
/-- Worst-case number of oracle queries `|π| = min {k ∈ ℕ | ∀ r, queryDepth(π_r) ≤ k}`
(`Preliminaries.tex:102–104, 123–124`). -/
@[expose] noncomputable def worstCost (π : QuantumAlg.{w} Idx QIn QOut HOut COut) : ℕ :=
  sInf {k : ℕ | ∀ r, (π.tree r).queryDepth ≤ k}

omit [DecidableEq QIn] in
theorem depth_le_worstCost (π : QuantumAlg.{w} Idx QIn QOut HOut COut) (r : π.Seed) :
    (π.tree r).queryDepth ≤ π.worstCost :=
  Nat.sInf_mem (s := {k : ℕ | ∀ r, (π.tree r).queryDepth ≤ k}) ⟨π.bound, π.depth_le⟩ r

omit [DecidableEq QIn] in
theorem worstCost_le_iff (π : QuantumAlg.{w} Idx QIn QOut HOut COut) {k : ℕ} :
    π.worstCost ≤ k ↔ ∀ r, (π.tree r).queryDepth ≤ k :=
  ⟨fun hk r ↦ (π.depth_le_worstCost r).trans hk, fun h ↦ Nat.sInf_le h⟩

omit [DecidableEq QIn] in
theorem worstCost_le_bound (π : QuantumAlg.{w} Idx QIn QOut HOut COut) :
    π.worstCost ≤ π.bound :=
  π.worstCost_le_iff.mpr π.depth_le

/-- Probability `Pr_d(π makes k queries)` averaged over `π`'s private randomness. -/
@[expose] noncomputable def stepProbAt (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) (k : ℕ) : ℝ :=
  ∫ r, (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k ∂(π.law : Measure π.Seed)

theorem stepProbAt_eq_integral (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) (k : ℕ) :
    π.stepProbAt E d k =
      ∫ r, (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k ∂(π.law : Measure π.Seed) :=
  rfl

/-- Expected number of oracle calls `E_d[π]` at a fixed parameter `d : Dom`. -/
@[expose] noncomputable def expectedCostAt (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) : ℝ :=
  ∑ k ∈ range (π.bound + 1), (k : ℝ) * π.stepProbAt E d k

/-- Expected squared number of oracle calls `E_d[π^2]` at a fixed parameter `d : Dom`. -/
@[expose] noncomputable def expectedSqCostAt (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) : ℝ :=
  ∑ k ∈ range (π.bound + 1), ((k : ℝ) ^ 2) * π.stepProbAt E d k

theorem expectedSqCostAt_eq_sum (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    π.expectedSqCostAt E d = ∑ k ∈ range (π.bound + 1), ((k : ℝ) ^ 2) * π.stepProbAt E d k := rfl

private theorem measurable_seed_stepProb (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) (k : ℕ) :
    Measurable fun r : π.Seed ↦ (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k :=
  π.measurable_tree.measurable_stepProb
    (E := fun i _ ↦ (E i).chan d) (ρ := fun _ ↦ initAncilla)
    (fun _ _ _ _ _ _ ↦ measurable_const)
    (fun _ _ ↦ measurable_const) k

theorem integrable_seed_stepProb (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) (k : ℕ) :
    Integrable (fun r : π.Seed ↦ (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k)
      (π.law : Measure π.Seed) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (π.measurable_seed_stepProb E d k).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ ?_)
  have hnn := (π.tree r).stepProb_nonneg (fun i ↦ (E i).chan d) posSemidef_initAncilla k
  rw [Real.norm_of_nonneg hnn]
  by_cases hk : k ∈ range (π.bound + 1)
  · exact (single_le_sum
        (fun j _ ↦ (π.tree r).stepProb_nonneg _ posSemidef_initAncilla j) hk).trans_eq
      (((π.tree r).sum_stepProb _ initAncilla (π.depth_le r)).trans trace_re_initAncilla)
  · have hlt : (π.tree r).queryDepth < k := by
      have := π.depth_le r; simp only [mem_range, not_lt] at hk; omega
    rw [(π.tree r).stepProb_eq_zero_of_lt _ _ hlt]; norm_num

theorem stepProbAt_nonneg (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) (k : ℕ) :
    0 ≤ π.stepProbAt E d k :=
  integral_nonneg fun r ↦ (π.tree r).stepProb_nonneg _ posSemidef_initAncilla k

theorem sum_stepProbAt (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    ∑ k ∈ range (π.bound + 1), π.stepProbAt E d k = 1 := by
  unfold stepProbAt
  rw [← integral_finsetSum _ fun k _ ↦ π.integrable_seed_stepProb E d k]
  have hpt : ∀ r : π.Seed,
      ∑ k ∈ range (π.bound + 1),
        (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k = 1 :=
    fun r ↦ ((π.tree r).sum_stepProb _ initAncilla (π.depth_le r)).trans trace_re_initAncilla
  simp [hpt, integral_const, Measure.real]

/-- `expectedCostAt` equals the seed average `∫ r, (π.tree r).expectedCost ...`. -/
theorem integral_expectedCost_eq (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    (∫ r, (π.tree r).expectedCost (fun i ↦ (E i).chan d) initAncilla
      ∂(π.law : Measure π.Seed)) = π.expectedCostAt E d := by
  have hpt : ∀ r : π.Seed,
      (π.tree r).expectedCost (fun i ↦ (E i).chan d) initAncilla =
        ∑ k ∈ range (π.bound + 1),
          (k : ℝ) * (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k :=
    fun r ↦ (π.tree r).expectedCost_eq_sum_stepProb _ initAncilla (π.depth_le r)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ (π.integrable_seed_stepProb E d k).const_mul _]
  exact sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- `expectedSqCostAt` equals the seed average `∫ r, (π.tree r).expectedSqCost ...`. -/
theorem integral_expectedSqCost_eq (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    (∫ r, (π.tree r).expectedSqCost (fun i ↦ (E i).chan d) initAncilla
      ∂(π.law : Measure π.Seed)) = π.expectedSqCostAt E d := by
  have hpt : ∀ r : π.Seed,
      (π.tree r).expectedSqCost (fun i ↦ (E i).chan d) initAncilla =
        ∑ k ∈ range (π.bound + 1),
          ((k : ℝ) ^ 2) * (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k :=
    fun r ↦ (π.tree r).expectedSqCost_eq_sum_stepProb _ initAncilla (π.depth_le r)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ (π.integrable_seed_stepProb E d k).const_mul _]
  exact sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- Continuity of `d ↦ π.stepProbAt E d k` via dominated convergence. -/
theorem continuous_stepProbAt [FirstCountableTopology Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (k : ℕ) :
    Continuous fun d : Dom ↦ π.stepProbAt E d k := by
  unfold stepProbAt
  refine MeasureTheory.continuous_of_dominated
    (bound := fun _ : π.Seed ↦ (1 : ℝ))
    (fun d ↦ (π.measurable_seed_stepProb E d k).aestronglyMeasurable)
    (fun d ↦ Eventually.of_forall fun r ↦ ?_)
    (integrable_const 1)
    (Eventually.of_forall fun r ↦ ?_)
  · have hnn := (π.tree r).stepProb_nonneg (fun i ↦ (E i).chan d) posSemidef_initAncilla k
    rw [Real.norm_of_nonneg hnn]
    by_cases hk : k ∈ range (π.bound + 1)
    · exact (single_le_sum (fun j _ ↦ (π.tree r).stepProb_nonneg _ posSemidef_initAncilla j)
        hk).trans_eq (((π.tree r).sum_stepProb _ initAncilla (π.depth_le r)).trans
        trace_re_initAncilla)
    · have hlt : (π.tree r).queryDepth < k := by
        have := π.depth_le r; simp only [mem_range, not_lt] at hk; omega
      rw [(π.tree r).stepProb_eq_zero_of_lt _ _ hlt]; norm_num
  ·-- Note: for a single tree `π.tree r`, `d ↦ stepProb` is continuous even when each `i : Idx`
    -- has its own `E i : QuantumOracle Dom QIn QOut`!
    have htree : ∀ {anc : ℕ} (u : QuantumTree Idx QIn QOut HOut COut anc)
        (g : Dom → Matrix (Fin anc) (Fin anc) ℂ), Continuous g → ∀ j : ℕ,
        Continuous fun d : Dom ↦ u.stepProb (fun i ↦ (E i).chan d) (g d) j := by
      intro anc u
      induction u with
      | halt =>
        intro g hg j; cases j with
        | zero =>
          exact Complex.continuous_re.comp <| continuous_finsetSum _ fun x _ ↦
            (_root_.continuous_apply x).comp ((_root_.continuous_apply x).comp hg)
        | succ => exact continuous_const
      | measure _ _ op _ _ ih =>
        intro g hg j
        exact continuous_finsetSum _ fun a _ ↦ ih a _ ((op a).continuous_apply.comp hg) j
      | call anc idx _ ih =>
        intro g hg j; cases j with
        | zero => exact continuous_const
        | succ j =>
          exact ih _ ((E idx).continuous_amplified_joint anc continuous_id hg) j
    exact htree (π.tree r) (fun _ ↦ initAncilla) continuous_const k

theorem continuous_expectedCostAt [FirstCountableTopology Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) :
    Continuous fun d : Dom ↦ π.expectedCostAt E d :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (π.continuous_stepProbAt E k)

theorem continuous_expectedSqCostAt [FirstCountableTopology Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) :
    Continuous fun d : Dom ↦ π.expectedSqCostAt E d :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (π.continuous_stepProbAt E k)

theorem expectedCostAt_nonneg (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    0 ≤ π.expectedCostAt E d :=
  sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (π.stepProbAt_nonneg E d k)

theorem expectedCostAt_le_worstCost (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    π.expectedCostAt E d ≤ π.worstCost := by
  rw [← π.integral_expectedCost_eq]
  calc ∫ r, (π.tree r).expectedCost (fun i ↦ (E i).chan d) initAncilla
        ∂(π.law : Measure π.Seed)
      ≤ ∫ _, (π.worstCost : ℝ) ∂(π.law : Measure π.Seed) := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun r ↦ (π.tree r).expectedCost_nonneg _ posSemidef_initAncilla)
          (integrable_const _) (Eventually.of_forall fun r ↦ ?_)
        exact (((π.tree r).expectedCost_le_queryDepth _ posSemidef_initAncilla).trans_eq
          (by rw [trace_re_initAncilla, mul_one])).trans (Nat.cast_le.mpr (π.depth_le_worstCost r))
    _ = π.worstCost := by simp [Measure.real]

/-- Expected number of oracle calls `E_μ[π] = ∫ d, E_d[π] dμ`. -/
@[expose] noncomputable def expectedCost [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) : ℝ :=
  ∫ d, π.expectedCostAt E d ∂(μ : Measure Dom)

theorem expectedCost_eq_integral [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    π.expectedCost E μ = ∫ d, π.expectedCostAt E d ∂(μ : Measure Dom) := rfl

/-- Expected squared number of oracle calls `E_μ[π^2]`. -/
@[expose] noncomputable def expectedSqCost [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) : ℝ :=
  ∫ d, π.expectedSqCostAt E d ∂(μ : Measure Dom)

theorem expectedSqCost_eq_integral [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    π.expectedSqCost E μ = ∫ d, π.expectedSqCostAt E d ∂(μ : Measure Dom) := rfl

/-- Variance `σ^2(π, μ) = E_μ[π^2] - E_μ[π]^2` (`Technical.tex:32`). -/
@[expose] noncomputable def varianceCost [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) : ℝ :=
  π.expectedSqCost E μ - π.expectedCost E μ ^ 2

theorem varianceCost_eq_sub [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    π.varianceCost E μ = π.expectedSqCost E μ - π.expectedCost E μ ^ 2 := rfl

/-- Standard deviation `σ(π, μ) = √(E_μ[π^2] - E_μ[π]^2)` (`Technical.tex:20, 32`). -/
@[expose] noncomputable def stdDev [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) : ℝ :=
  Real.sqrt (π.varianceCost E μ)

theorem expectedCost_nonneg [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    0 ≤ π.expectedCost E μ :=
  integral_nonneg fun d ↦ π.expectedCostAt_nonneg E d

theorem expectedCost_le_worstCost [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    π.expectedCost E μ ≤ π.worstCost := by
  calc ∫ d, π.expectedCostAt E d ∂(μ : Measure Dom)
      ≤ ∫ _, (π.worstCost : ℝ) ∂(μ : Measure Dom) :=
        integral_mono_of_nonneg (Eventually.of_forall fun d ↦ π.expectedCostAt_nonneg E d)
          (integrable_const _) (Eventually.of_forall fun d ↦ π.expectedCostAt_le_worstCost E d)
    _ = π.worstCost := by simp [Measure.real]

private theorem varianceCost_eq_centered_sum [FirstCountableTopology Dom] [CompactSpace Dom]
    [MeasurableSpace Dom] [BorelSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    ∑ k ∈ range (π.bound + 1),
      ((k : ℝ) - π.expectedCost E μ) ^ 2 * ∫ d, π.stepProbAt E d k ∂(μ : Measure Dom) =
      π.varianceCost E μ := by
  set m := π.expectedCost E μ
  have hint_k : ∀ k : ℕ, Integrable (fun d ↦ π.stepProbAt E d k) (μ : Measure Dom) :=
    fun k ↦ (π.continuous_stepProbAt E k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : ∑ k ∈ range (π.bound + 1), ∫ d, π.stepProbAt E d k ∂(μ : Measure Dom) = 1 := by
    rw [← integral_finsetSum _ fun k _ ↦ hint_k k]; simp [π.sum_stepProbAt E, Measure.real]
  have h2 : ∑ k ∈ range (π.bound + 1), (k : ℝ) * ∫ d, π.stepProbAt E d k ∂(μ : Measure Dom) =
      m := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]; rfl
  have h3 : ∑ k ∈ range (π.bound + 1),
      (k : ℝ) ^ 2 * ∫ d, π.stepProbAt E d k ∂(μ : Measure Dom) = π.expectedSqCost E μ := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]; rfl
  have hlin : ∀ k : ℕ, ((k : ℝ) - m) ^ 2 * (∫ d, π.stepProbAt E d k ∂(μ : Measure Dom)) =
      (k : ℝ) ^ 2 * (∫ d, π.stepProbAt E d k ∂(μ : Measure Dom)) -
        2 * m * ((k : ℝ) * ∫ d, π.stepProbAt E d k ∂(μ : Measure Dom)) +
        m ^ 2 * ∫ d, π.stepProbAt E d k ∂(μ : Measure Dom) := fun _ ↦ by ring
  simp_rw [hlin, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, h3]
  unfold varianceCost; ring

theorem varianceCost_nonneg [FirstCountableTopology Dom] [CompactSpace Dom]
    [MeasurableSpace Dom] [BorelSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    0 ≤ π.varianceCost E μ := by
  rw [← π.varianceCost_eq_centered_sum E μ]
  exact sum_nonneg fun k _ ↦
    mul_nonneg (sq_nonneg _) (integral_nonneg fun d ↦ π.stepProbAt_nonneg E d k)

/-- **Quantum Fact 3 (`Fact_conti_expe`, part 1)** (`Technical.tex:19–33`): `μ ↦ E_μ[π]` is
continuous on `P(Dom)` with respect to the weak-`*` topology. -/
theorem fact_continuous_expectedCost [FirstCountableTopology Dom] [CompactSpace Dom]
    [MeasurableSpace Dom] [BorelSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) :
    Continuous fun μ : ProbabilityMeasure Dom ↦ π.expectedCost E μ := by
  let g : BoundedContinuousFunction Dom ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, π.continuous_expectedCostAt E⟩
  simpa [expectedCost, g] using
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

/-- **Quantum Fact 3 (`Fact_conti_expe`, part 2)** (`Technical.tex:19–33`): `μ ↦ σ(π, μ)` is
continuous on `P(Dom)` with respect to the weak-`*` topology. -/
theorem fact_continuous_stdDev [FirstCountableTopology Dom] [CompactSpace Dom]
    [MeasurableSpace Dom] [BorelSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) :
    Continuous fun μ : ProbabilityMeasure Dom ↦ π.stdDev E μ := by
  let g₂ : BoundedContinuousFunction Dom ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, π.continuous_expectedSqCostAt E⟩
  have hsq : Continuous fun μ : ProbabilityMeasure Dom ↦ π.expectedSqCost E μ := by
    simpa [expectedSqCost, g₂] using
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction g₂
  exact Real.continuous_sqrt.comp (hsq.sub ((π.fact_continuous_expectedCost E).pow 2))

/-- Quantum Chebyshev query-tail inequality: `∫ d, Pr_d[T > B] dμ ≤ σ^2(π, μ) / c^2` whenever
`E_μ[π] + c ≤ B + 1` (`c > 0`). -/
theorem integral_tailProb_le_variance_div_sq [FirstCountableTopology Dom] [CompactSpace Dom]
    [MeasurableSpace Dom] [BorelSpace Dom] (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom)
    {B : ℕ} {c : ℝ} (hc : 0 < c) (hBc : π.expectedCost E μ + c ≤ (B : ℝ) + 1) :
    ∫ d, (∫ r, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B
      ∂(π.law : Measure π.Seed)) ∂(μ : Measure Dom) ≤
      π.varianceCost E μ / c ^ 2 := by
  set m := π.expectedCost E μ
  have hint_k : ∀ k : ℕ, Integrable (fun d ↦ π.stepProbAt E d k) (μ : Measure Dom) :=
    fun k ↦ (π.continuous_stepProbAt E k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htail_d : ∀ d, ∫ r, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B
      ∂(π.law : Measure π.Seed) =
      ∑ k ∈ (range (π.bound + 1)).filter (B < ·), π.stepProbAt E d k := fun d ↦ by
    have hpt : ∀ r : π.Seed, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B =
        ∑ k ∈ (range (π.bound + 1)).filter (B < ·),
          (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k :=
      fun r ↦ (π.tree r).tailProb_eq_sum_filter _ initAncilla B π.bound (π.depth_le r)
    simp_rw [hpt]
    exact integral_finsetSum _ fun k _ ↦ π.integrable_seed_stepProb E d k
  simp_rw [htail_d]
  rw [integral_finsetSum _ fun k _ ↦ hint_k k, le_div_iff₀ (sq_pos_of_pos hc),
    ← π.varianceCost_eq_centered_sum E μ, sum_mul]
  refine (sum_le_sum fun k hk ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg fun d ↦ π.stepProbAt_nonneg E d k))
  have hge : B + 1 ≤ k := Nat.succ_le_of_lt (mem_filter.mp hk).2
  have hkc : c ≤ (k : ℝ) - m := by
    have : (B : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hge
    linarith
  have hsq : c ^ 2 ≤ ((k : ℝ) - m) ^ 2 := by nlinarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hsq (integral_nonneg fun d ↦ π.stepProbAt_nonneg E d k)

/-- Quantum Markov query-tail inequality: `∫ d, Pr_d[T > B] dμ ≤ E_μ[π] / (B + 1)`. -/
theorem integral_tailProb_le_expectedCost_div [FirstCountableTopology Dom] [CompactSpace Dom]
    [MeasurableSpace Dom] [BorelSpace Dom] (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) (B : ℕ) :
    ∫ d, (∫ r, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B
      ∂(π.law : Measure π.Seed)) ∂(μ : Measure Dom) ≤
      π.expectedCost E μ / ((B : ℝ) + 1) := by
  have hint_k : ∀ k : ℕ, Integrable (fun d ↦ π.stepProbAt E d k) (μ : Measure Dom) :=
    fun k ↦ (π.continuous_stepProbAt E k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htail_d : ∀ d, ∫ r, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B
      ∂(π.law : Measure π.Seed) =
      ∑ k ∈ (range (π.bound + 1)).filter (B < ·), π.stepProbAt E d k := fun d ↦ by
    have hpt : ∀ r : π.Seed, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B =
        ∑ k ∈ (range (π.bound + 1)).filter (B < ·),
          (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k :=
      fun r ↦ (π.tree r).tailProb_eq_sum_filter _ initAncilla B π.bound (π.depth_le r)
    simp_rw [hpt]
    exact integral_finsetSum _ fun k _ ↦ π.integrable_seed_stepProb E d k
  simp_rw [htail_d]
  rw [integral_finsetSum _ fun k _ ↦ hint_k k, le_div_iff₀ (by positivity)]
  have h2 : ∑ k ∈ range (π.bound + 1),
      (k : ℝ) * ∫ d, π.stepProbAt E d k ∂(μ : Measure Dom) = π.expectedCost E μ := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]; rfl
  rw [← h2, sum_mul]
  refine (sum_le_sum fun k hk ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
      mul_nonneg (Nat.cast_nonneg k) (integral_nonneg fun d ↦ π.stepProbAt_nonneg E d k))
  have hge : (B : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (mem_filter.mp hk).2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hge (integral_nonneg fun d ↦ π.stepProbAt_nonneg E d k)

/-! ### Born-Rule Error Probabilities and Joint Fubini Integrability -/

/-- Born-rule error probability `Pr_d[π_out ∉ F_d]` at a fixed parameter `d : Dom`. -/
@[expose] noncomputable def errorProbAt (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    (F : Dom → Set (DensityState HOut × COut)) (d : Dom) : ℝ :=
  ∫ r, (π.tree r).errorProb (fun i ↦ (E i).chan d) (F d) initAncilla
    ∂(π.law : Measure π.Seed)

theorem errorProbAt_eq_integral (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    (F : Dom → Set (DensityState HOut × COut)) (d : Dom) :
    π.errorProbAt E F d =
      ∫ r, (π.tree r).errorProb (fun i ↦ (E i).chan d) (F d) initAncilla
        ∂(π.law : Measure π.Seed) := rfl

/-- Distributional Born-rule error probability `Pr_{d ~ μ}[π_out ∉ F_d]`. -/
@[expose] noncomputable def distErrorProb [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    (F : Dom → Set (DensityState HOut × COut)) (μ : ProbabilityMeasure Dom) : ℝ :=
  ∫ d, π.errorProbAt E F d ∂(μ : Measure Dom)

theorem distErrorProb_eq_integral [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    (F : Dom → Set (DensityState HOut × COut)) (μ : ProbabilityMeasure Dom) :
    π.distErrorProb E F μ = ∫ d, π.errorProbAt E F d ∂(μ : Measure Dom) := rfl

theorem measurable_joint_errorProb [MeasurableSpace Dom] [OpensMeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1}) :
    Measurable fun p : π.Seed × Dom ↦
      (π.tree p.1).errorProb (fun i ↦ (E i).chan p.2) (F p.2) initAncilla := by
  refine (π.measurable_tree.comp measurable_fst).measurable_errorProb
    (fun anc idx x₁ x₂ y₁ y₂ ↦ ?_) measurable_snd hF
    (fun _ _ ↦ measurable_const) (fun _ ↦ posSemidef_initAncilla)
  have hcont : Continuous fun d : Dom ↦
      (((E idx).chan d).amplified anc |>.apply (Matrix.single x₁ x₂ 1)) y₁ y₂ :=
    (_root_.continuous_apply y₂).comp
      ((_root_.continuous_apply y₁).comp
        ((E idx).continuous_amplified_joint anc continuous_id continuous_const))
  exact hcont.measurable.comp measurable_snd

theorem integrable_seed_errorProb [MeasurableSpace Dom] [OpensMeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1}) (d : Dom) :
    Integrable (fun r : π.Seed ↦
      (π.tree r).errorProb (fun i ↦ (E i).chan d) (F d) initAncilla)
      (π.law : Measure π.Seed) := by
  have hm : Measurable fun r : π.Seed ↦
      (π.tree r).errorProb (fun i ↦ (E i).chan d) (F d) initAncilla :=
    (π.measurable_joint_errorProb E hF).comp (measurable_id.prodMk measurable_const)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg ((π.tree r).errorProb_nonneg _ _ posSemidef_initAncilla)]
  exact ((π.tree r).errorProb_le_trace_re _ _ posSemidef_initAncilla).trans_eq trace_re_initAncilla

theorem errorProbAt_nonneg (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    (F : Dom → Set (DensityState HOut × COut)) (d : Dom) :
    0 ≤ π.errorProbAt E F d :=
  integral_nonneg fun r ↦ (π.tree r).errorProb_nonneg _ _ posSemidef_initAncilla

theorem errorProbAt_le_one (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    (F : Dom → Set (DensityState HOut × COut)) (d : Dom) :
    π.errorProbAt E F d ≤ 1 := by
  calc ∫ r, (π.tree r).errorProb (fun i ↦ (E i).chan d) (F d) initAncilla
        ∂(π.law : Measure π.Seed)
      ≤ ∫ _, (1 : ℝ) ∂(π.law : Measure π.Seed) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun r ↦ (π.tree r).errorProb_nonneg _ _ posSemidef_initAncilla)
          (integrable_const _) (Eventually.of_forall fun r ↦
            ((π.tree r).errorProb_le_trace_re _ _ posSemidef_initAncilla).trans_eq
              trace_re_initAncilla)
    _ = 1 := by simp [Measure.real]

theorem distErrorProb_nonneg [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    (F : Dom → Set (DensityState HOut × COut)) (μ : ProbabilityMeasure Dom) :
    0 ≤ π.distErrorProb E F μ :=
  integral_nonneg fun d ↦ π.errorProbAt_nonneg E F d

theorem distErrorProb_le_of_forall [MeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    (F : Dom → Set (DensityState HOut × COut)) (μ : ProbabilityMeasure Dom)
    {ε : ℝ} (h : ∀ d, π.errorProbAt E F d ≤ ε) :
    π.distErrorProb E F μ ≤ ε := by
  calc ∫ d, π.errorProbAt E F d ∂(μ : Measure Dom)
      ≤ ∫ _, ε ∂(μ : Measure Dom) :=
        integral_mono_of_nonneg (Eventually.of_forall fun d ↦ π.errorProbAt_nonneg E F d)
          (integrable_const _) (Eventually.of_forall h)
    _ = ε := by simp [Measure.real]

theorem integrable_errorProbAt [MeasurableSpace Dom] [OpensMeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1})
    (μ : ProbabilityMeasure Dom) :
    Integrable (fun d ↦ π.errorProbAt E F d) (μ : Measure Dom) := by
  have hint_prod : Integrable (fun p : π.Seed × Dom ↦
      (π.tree p.1).errorProb (fun i ↦ (E i).chan p.2) (F p.2) initAncilla)
      ((π.law : Measure π.Seed).prod (μ : Measure Dom)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (π.measurable_joint_errorProb E hF).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg ((π.tree p.1).errorProb_nonneg _ _ posSemidef_initAncilla)]
    exact ((π.tree p.1).errorProb_le_trace_re _ _ posSemidef_initAncilla).trans_eq
      trace_re_initAncilla
  exact hint_prod.integral_prod_right

end Metrics

end QuantumAlg

/-- Coordinate-`i` hybrid target set on `n`-instance outputs: the `i`-th marginal quantum state
and `i`-th classical output belong to `F (θ i)`. -/
@[expose] def qCoordTarget {Θ HOut COut : Type*} [Fintype HOut]
    (F : Θ → Set (DensityState HOut × COut)) {n : ℕ} (i : Fin n) (θ : Fin n → Θ) :
    Set (DensityState (Fin n → HOut) × (Fin n → COut)) :=
  {p | (p.1.marginal i, p.2 i) ∈ F (θ i)}

/-- Joint `n`-instance hybrid target set: every coordinate `i : Fin n` satisfies
`(p.1.marginal i, p.2 i) ∈ F (θ i)` (`Introduction.tex:142`, `Preliminaries.tex:93`). -/
@[expose] def qJointTarget {Θ HOut COut : Type*} [Fintype HOut]
    (F : Θ → Set (DensityState HOut × COut)) (n : ℕ) (θ : Fin n → Θ) :
    Set (DensityState (Fin n → HOut) × (Fin n → COut)) :=
  {p | ∀ i : Fin n, (p.1.marginal i, p.2 i) ∈ F (θ i)}

theorem mem_qCoordTarget_iff {Θ HOut COut : Type*} [Fintype HOut]
    (F : Θ → Set (DensityState HOut × COut)) {n : ℕ} (i : Fin n) (θ : Fin n → Θ)
    (p : DensityState (Fin n → HOut) × (Fin n → COut)) :
    p ∈ qCoordTarget F i θ ↔ (p.1.marginal i, p.2 i) ∈ F (θ i) := by rfl

theorem mem_qJointTarget_iff {Θ HOut COut : Type*} [Fintype HOut]
    (F : Θ → Set (DensityState HOut × COut)) (n : ℕ) (θ : Fin n → Θ)
    (p : DensityState (Fin n → HOut) × (Fin n → COut)) :
    p ∈ qJointTarget F n θ ↔ ∀ i : Fin n, (p.1.marginal i, p.2 i) ∈ F (θ i) := by rfl

theorem qJointTarget_eq_iInter {Θ HOut COut : Type*} [Fintype HOut]
    (F : Θ → Set (DensityState HOut × COut)) (n : ℕ) (θ : Fin n → Θ) :
    qJointTarget F n θ = ⋂ i : Fin n, qCoordTarget F i θ := by
  ext; simp [qJointTarget, qCoordTarget]

@[simp] theorem qJointTarget_zero {Θ HOut COut : Type*} [Fintype HOut]
    (F : Θ → Set (DensityState HOut × COut)) (θ : Fin 0 → Θ) :
    qJointTarget F 0 θ = Set.univ := by
  ext; simp [qJointTarget]

namespace QuantumAlg

/-! ### Algorithm Combinators -/

section Combinators

variable {Dom Idx QIn QOut HOut COut : Type*}
  [TopologicalSpace Dom] [MeasurableSpace COut]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [Fintype HOut]

/-- Deterministic-seed wrapper turning a single `QuantumTree` into a `QuantumAlg.{w}`. -/
@[expose] noncomputable def ofTree (t : QuantumTree Idx QIn QOut HOut COut 1) :
    QuantumAlg.{w} Idx QIn QOut HOut COut where
  bound := t.queryDepth
  Seed := PUnit.{w + 1}
  instMeas := ⊤
  law := ⟨Measure.dirac PUnit.unit, Measure.dirac.isProbabilityMeasure⟩
  tree _ := t
  depth_le _ := le_rfl
  measurable_tree := .const t

omit [DecidableEq QIn] in
@[simp] theorem bound_ofTree (t : QuantumTree Idx QIn QOut HOut COut 1) :
    (ofTree.{w} t).bound = t.queryDepth := rfl

omit [DecidableEq QIn] in
@[simp] theorem worstCost_ofTree (t : QuantumTree Idx QIn QOut HOut COut 1) :
    (ofTree.{w} t).worstCost = t.queryDepth :=
  le_antisymm (worstCost_le_bound _) ((ofTree.{w} t).depth_le_worstCost PUnit.unit)

@[simp] theorem expectedCostAt_ofTree (t : QuantumTree Idx QIn QOut HOut COut 1)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    (ofTree.{w} t).expectedCostAt E d =
      t.expectedCost (fun i ↦ (E i).chan d) initAncilla := by
  rw [← (ofTree.{w} t).integral_expectedCost_eq]
  have hmeas : @MeasurableSingletonClass PUnit.{w + 1} (ofTree.{w} t).instMeas :=
    ⟨fun _ ↦ trivial⟩
  change ∫ _r : PUnit.{w + 1}, t.expectedCost (fun i ↦ (E i).chan d) initAncilla
      ∂Measure.dirac PUnit.unit = _
  rw [integral_dirac]

@[simp] theorem errorProbAt_ofTree (t : QuantumTree Idx QIn QOut HOut COut 1)
    (E : Idx → QuantumOracle Dom QIn QOut)
    (F : Dom → Set (DensityState HOut × COut)) (d : Dom) :
    (ofTree.{w} t).errorProbAt E F d =
      t.errorProb (fun i ↦ (E i).chan d) (F d) initAncilla := by
  have hmeas : @MeasurableSingletonClass PUnit.{w + 1} (ofTree.{w} t).instMeas :=
    ⟨fun _ ↦ trivial⟩
  change ∫ _r : PUnit.{w + 1}, t.errorProb (fun i ↦ (E i).chan d) (F d) initAncilla
      ∂Measure.dirac PUnit.unit = _
  rw [integral_dirac]

/-- Zero-query constant quantum algorithm returning `(σ₀, c₀)`. -/
@[expose] noncomputable def const (σ₀ : DensityState HOut) (c₀ : COut) :
    QuantumAlg.{w} Idx QIn QOut HOut COut :=
  ofTree (QuantumTree.haltConst 1 σ₀ c₀)

@[simp] theorem expectedCostAt_const (σ₀ : DensityState HOut) (c₀ : COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    (const.{w} (Idx := Idx) (QIn := QIn) (QOut := QOut) σ₀ c₀).expectedCostAt E d = 0 := by
  simp [const]

@[simp] theorem expectedCost_const [MeasurableSpace Dom] (σ₀ : DensityState HOut) (c₀ : COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    (const.{w} (Idx := Idx) (QIn := QIn) (QOut := QOut) σ₀ c₀).expectedCost E μ = 0 := by
  simp [expectedCost]

private theorem measure_sum_apply_q {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [sum_insert ha, ih]

/-- Finite convex mixture `∑_{j : Fin m} w_j π_j` of quantum algorithms (`Appendix.tex:41`). -/
noncomputable def mixFin {m : ℕ} [NeZero m]
    (π : Fin m → QuantumAlg.{w} Idx QIn QOut HOut COut)
    (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    QuantumAlg.{w} Idx QIn QOut HOut COut := by
  let Sidx := ULift.{w} (Fin m)
  let _ : MeasurableSpace Sidx := ⊤
  have : MeasurableSingletonClass Sidx := ⟨fun _ ↦ trivial⟩
  let lawIdx : ProbabilityMeasure Sidx :=
    ⟨∑ i : Fin m, ENNReal.ofReal (w i) • Measure.dirac (ULift.up i), by
      refine ⟨?_⟩
      rw [measure_sum_apply_q]
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw0 i, hw1, ENNReal.ofReal_one]⟩
  let Sprod := ∀ i : Fin m, (π i).Seed
  let _ : MeasurableSpace Sprod := MeasurableSpace.pi
  let lawProd : ProbabilityMeasure Sprod :=
    ⟨Measure.pi fun i ↦ ((π i).law : Measure _), inferInstance⟩
  exact
    { bound := univ.sup fun j ↦ (π j).bound
      Seed := Sidx × Sprod
      instMeas := inferInstance
      law := ⟨(lawIdx : Measure Sidx).prod (lawProd : Measure Sprod), inferInstance⟩
      tree := fun p ↦ (π p.1.down).tree (p.2 p.1.down)
      depth_le := fun p ↦ ((π p.1.down).depth_le _).trans
        (le_sup (f := fun j ↦ (π j).bound) (mem_univ p.1.down))
      measurable_tree := by
        have haux : ∀ k : ℕ, (hkm : k ≤ m) →
            MeasurableQTree (fun p : Sidx × Sprod ↦
              if hk : p.1.down.val < k then
                (π ⟨p.1.down.val, hk.trans_le hkm⟩).tree (p.2 ⟨p.1.down.val, hk.trans_le hkm⟩)
              else (π 0).tree (p.2 0)) := by
          intro k
          induction k with
          | zero =>
            intro _
            exact ((π 0).measurable_tree.comp
              ((measurable_pi_apply 0).comp measurable_snd)).congr fun p ↦ by simp
          | succ k ih =>
            intro hkm
            have hk_lt : k < m := Nat.lt_of_succ_le hkm
            let j₀ : Fin m := ⟨k, hk_lt⟩
            have hs : MeasurableSet {p : Sidx × Sprod | p.1 = ULift.up j₀} :=
              measurable_fst (measurableSet_singleton (ULift.up j₀))
            refine .piece hs
              (((π j₀).measurable_tree.comp
                ((measurable_pi_apply j₀).comp measurable_snd)))
              (ih hk_lt.le) fun p ↦ ?_
            classical
            by_cases heq : p.1 = ULift.up j₀
            · have hdown : p.1.down = j₀ := congrArg ULift.down heq
              have hlt : p.1.down.val < k + 1 := by simp [hdown, j₀]
              have hj : (⟨p.1.down.val, hlt.trans_le hkm⟩ : Fin m) = j₀ :=
                Fin.ext (by simp [hdown, j₀])
              rw [dite_eq_left_of_eq_true (eq_true hlt)]
              simp only [heq, Set.mem_ofPred_eq, ↓reduceIte]
              rw [hj]
              rfl
            · have hne : p.1.down.val ≠ k := fun hv ↦
                heq (ULift.ext (Fin.ext hv))
              by_cases hlt : p.1.down.val < k
              · have hlt' : p.1.down.val < k + 1 := by omega
                simp [heq, hlt, hlt']
              · have hlt' : ¬(p.1.down.val < k + 1) := by omega
                simp [heq, hlt, hlt']
        exact (haux m le_rfl).congr fun p ↦ by simp [p.1.down.isLt] }

omit [TopologicalSpace Dom] [DecidableEq QIn] in
private theorem integral_mixFin_q {m : ℕ} [NeZero m]
    (π : Fin m → QuantumAlg.{w} Idx QIn QOut HOut COut)
    (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (g : QuantumTree Idx QIn QOut HOut COut 1 → ℝ) {C : ℝ}
    (hbound : ∀ i r, ‖g ((π i).tree r)‖ ≤ C)
    (hint : ∀ i, Integrable (fun r ↦ g ((π i).tree r)) ((π i).law : Measure _)) :
    ∫ p, g ((mixFin π w hw0 hw1).tree p) ∂((mixFin π w hw0 hw1).law : Measure _) =
      ∑ i : Fin m, w i * ∫ r, g ((π i).tree r) ∂((π i).law : Measure _) := by
  let Sidx := ULift.{w} (Fin m)
  let mIdx : MeasurableSpace Sidx := ⊤
  have : MeasurableSingletonClass Sidx := ⟨fun _ ↦ trivial⟩
  let Sprod := ∀ i : Fin m, (π i).Seed
  let lawIdx : Measure Sidx := ∑ i : Fin m, ENNReal.ofReal (w i) • Measure.dirac (ULift.up i)
  let lawProd : Measure Sprod := Measure.pi fun i ↦ ((π i).law : Measure (π i).Seed)
  have : IsProbabilityMeasure lawProd := inferInstance
  have hint_coord : ∀ i : Fin m, Integrable (fun rs : Sprod ↦ g ((π i).tree (rs i))) lawProd :=
    fun i ↦ (MeasureTheory.measurePreserving_eval
      (fun j : Fin m ↦ ((π j).law : Measure (π j).Seed)) i
      |>.integrable_comp_of_integrable (g := fun r ↦ g ((π i).tree r)) (hint i))
  have hint_prod : Integrable (fun p : Sidx × Sprod ↦ g ((π p.1.down).tree (p.2 p.1.down)))
      (lawIdx.prod lawProd) := by
    have haesm : AEStronglyMeasurable
        (fun p : Sidx × Sprod ↦ g ((π p.1.down).tree (p.2 p.1.down))) (lawIdx.prod lawProd) := by
      have hsum_eq : (fun p : Sidx × Sprod ↦ g ((π p.1.down).tree (p.2 p.1.down))) = fun p ↦
          ∑ i : Fin m, (if p.1 = ULift.up i then (1 : ℝ) else 0) *
            g ((π i).tree (p.2 i)) := by
        ext ⟨⟨j⟩, rs⟩; simp [ULift.up.injEq]
      rw [hsum_eq]
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
      have h1 : Measurable fun p : Sidx × Sprod ↦ if p.1 = ULift.up i then (1 : ℝ) else 0 :=
        measurable_const.piecewise ((show MeasurableSet ({ULift.up i} : Set Sidx) from trivial)
          |>.preimage measurable_fst) measurable_const
      have h2 : AEStronglyMeasurable (fun p : Sidx × Sprod ↦ g ((π i).tree (p.2 i)))
          (lawIdx.prod lawProd) :=
        (hint_coord i).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      exact h1.aestronglyMeasurable.mul h2
    have : IsFiniteMeasure lawIdx := ⟨by
      dsimp only [lawIdx]
      rw [measure_sum_apply_q]
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound haesm C (Eventually.of_forall fun p ↦ hbound p.1.down _)
  change ∫ p, g ((π p.1.down).tree (p.2 p.1.down)) ∂(lawIdx.prod lawProd) = _
  rw [integral_prod _ hint_prod]
  have heval : ∀ i : Fin m, ∫ rs, g ((π i).tree (rs i)) ∂lawProd =
      ∫ r, g ((π i).tree r) ∂((π i).law : Measure _) := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun j : Fin m ↦ ((π j).law : Measure (π j).Seed)) i
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      (by simpa [hmp.map_eq] using (hint i).aestronglyMeasurable)]
  dsimp only [lawIdx]
  rw [integral_finsetSum_measure fun i _ ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal (w i) • Measure.dirac (ULift.up i)) := ⟨by simp⟩
    exact Integrable.of_finite]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 i), integral_dirac, smul_eq_mul, heval i]

theorem integrable_seed_expectedCost (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    Integrable (fun r : π.Seed ↦ (π.tree r).expectedCost (fun i ↦ (E i).chan d) initAncilla)
      (π.law : Measure π.Seed) := by
  have heq : (fun r : π.Seed ↦ (π.tree r).expectedCost (fun i ↦ (E i).chan d) initAncilla) =
      fun r ↦ ∑ k ∈ range (π.bound + 1),
        (k : ℝ) * (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k := by
    ext r; exact (π.tree r).expectedCost_eq_sum_stepProb _ initAncilla (π.depth_le r)
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ (π.integrable_seed_stepProb E d k).const_mul _

theorem integrable_seed_expectedSqCost (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    Integrable (fun r : π.Seed ↦ (π.tree r).expectedSqCost (fun i ↦ (E i).chan d) initAncilla)
      (π.law : Measure π.Seed) := by
  have heq : (fun r : π.Seed ↦ (π.tree r).expectedSqCost (fun i ↦ (E i).chan d) initAncilla) =
      fun r ↦ ∑ k ∈ range (π.bound + 1),
        ((k : ℝ) ^ 2) * (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k := by
    ext r; exact (π.tree r).expectedSqCost_eq_sum_stepProb _ initAncilla (π.depth_le r)
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ (π.integrable_seed_stepProb E d k).const_mul _

theorem expectedCostAt_mixFin {m : ℕ} [NeZero m]
    (π : Fin m → QuantumAlg.{w} Idx QIn QOut HOut COut)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (E : Idx → QuantumOracle Dom QIn QOut) (d : Dom) :
    (mixFin π w hw0 hw1).expectedCostAt E d =
      ∑ i : Fin m, w i * (π i).expectedCostAt E d := by
  rw [← (mixFin π w hw0 hw1).integral_expectedCost_eq,
    integral_mixFin_q π w hw0 hw1 (fun t ↦ t.expectedCost (fun j ↦ (E j).chan d) initAncilla)
      (C := ((univ.sup fun i ↦ (π i).bound : ℕ) : ℝ))
      (fun i r ↦ by
        rw [Real.norm_of_nonneg (((π i).tree r).expectedCost_nonneg _ posSemidef_initAncilla)]
        exact ((((π i).tree r).expectedCost_le_queryDepth _ posSemidef_initAncilla).trans_eq
          (by rw [trace_re_initAncilla, mul_one])).trans
          (Nat.cast_le.mpr (((π i).depth_le r).trans
            (le_sup (f := fun j ↦ (π j).bound) (mem_univ i)))))
      (fun i ↦ (π i).integrable_seed_expectedCost E d)]
  exact sum_congr rfl fun i _ ↦ by rw [(π i).integral_expectedCost_eq]

theorem expectedCost_mixFin [FirstCountableTopology Dom] [CompactSpace Dom]
    [MeasurableSpace Dom] [BorelSpace Dom]
    {m : ℕ} [NeZero m] (π : Fin m → QuantumAlg.{w} Idx QIn QOut HOut COut)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    (mixFin π w hw0 hw1).expectedCost E μ =
      ∑ i : Fin m, w i * (π i).expectedCost E μ := by
  unfold expectedCost
  simp_rw [expectedCostAt_mixFin]
  rw [integral_finsetSum _ fun i _ ↦
    (((π i).continuous_expectedCostAt E).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _]
  exact sum_congr rfl fun i _ ↦ integral_const_mul _ _

theorem errorProbAt_mixFin [MeasurableSpace Dom] [OpensMeasurableSpace Dom]
    {m : ℕ} [NeZero m] (π : Fin m → QuantumAlg.{w} Idx QIn QOut HOut COut)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (E : Idx → QuantumOracle Dom QIn QOut)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1}) (d : Dom) :
    (mixFin π w hw0 hw1).errorProbAt E F d =
      ∑ i : Fin m, w i * (π i).errorProbAt E F d :=
  integral_mixFin_q π w hw0 hw1
    (fun t ↦ t.errorProb (fun j ↦ (E j).chan d) (F d) initAncilla) (C := 1)
    (fun i r ↦ by
      rw [Real.norm_of_nonneg (((π i).tree r).errorProb_nonneg _ _ posSemidef_initAncilla)]
      exact (((π i).tree r).errorProb_le_trace_re _ _ posSemidef_initAncilla).trans_eq
        trace_re_initAncilla)
    (fun i ↦ (π i).integrable_seed_errorProb E hF d)

theorem distErrorProb_mixFin [MeasurableSpace Dom] [OpensMeasurableSpace Dom]
    {m : ℕ} [NeZero m] (π : Fin m → QuantumAlg.{w} Idx QIn QOut HOut COut)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (E : Idx → QuantumOracle Dom QIn QOut)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1})
    (μ : ProbabilityMeasure Dom) :
    (mixFin π w hw0 hw1).distErrorProb E F μ =
      ∑ i : Fin m, w i * (π i).distErrorProb E F μ := by
  unfold distErrorProb
  simp_rw [errorProbAt_mixFin π w hw0 hw1 E hF]
  rw [integral_finsetSum _ fun i _ ↦ ((π i).integrable_errorProbAt E hF μ).const_mul _]
  exact sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Two-way mixture: run `π₁` with probability `p` and `π₂` with probability `1 - p`. -/
noncomputable def mixTwo (π₁ π₂ : QuantumAlg.{w} Idx QIn QOut HOut COut)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QuantumAlg.{w} Idx QIn QOut HOut COut :=
  mixFin (m := 2) ![π₁, π₂] ![p, 1 - p]
    (fun i ↦ by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two])

theorem expectedCost_mixTwo [FirstCountableTopology Dom] [CompactSpace Dom]
    [MeasurableSpace Dom] [BorelSpace Dom]
    (π₁ π₂ : QuantumAlg.{w} Idx QIn QOut HOut COut) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Idx → QuantumOracle Dom QIn QOut) (μ : ProbabilityMeasure Dom) :
    (mixTwo π₁ π₂ hp0 hp1).expectedCost E μ =
      p * π₁.expectedCost E μ + (1 - p) * π₂.expectedCost E μ := by
  simp [mixTwo, expectedCost_mixFin, Fin.sum_univ_two]

theorem errorProbAt_mixTwo [MeasurableSpace Dom] [OpensMeasurableSpace Dom]
    (π₁ π₂ : QuantumAlg.{w} Idx QIn QOut HOut COut) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Idx → QuantumOracle Dom QIn QOut)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1}) (d : Dom) :
    (mixTwo π₁ π₂ hp0 hp1).errorProbAt E F d =
      p * π₁.errorProbAt E F d + (1 - p) * π₂.errorProbAt E F d := by
  simp [mixTwo, errorProbAt_mixFin, hF, Fin.sum_univ_two]

theorem distErrorProb_mixTwo [MeasurableSpace Dom] [OpensMeasurableSpace Dom]
    (π₁ π₂ : QuantumAlg.{w} Idx QIn QOut HOut COut) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Idx → QuantumOracle Dom QIn QOut)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1})
    (μ : ProbabilityMeasure Dom) :
    (mixTwo π₁ π₂ hp0 hp1).distErrorProb E F μ =
      p * π₁.distErrorProb E F μ + (1 - p) * π₂.distErrorProb E F μ := by
  simp [mixTwo, distErrorProb_mixFin, hF, Fin.sum_univ_two]

end Combinators

end QuantumAlg

end Papers.arxiv_2408_15570
