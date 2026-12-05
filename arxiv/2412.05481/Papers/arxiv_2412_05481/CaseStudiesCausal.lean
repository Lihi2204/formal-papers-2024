module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05481.TwoAMC

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compositional Inference Case Studies — 2AMC and Causal Inference (Appendix B.1–B.2)

This module formalizes Rows 1–6 (7 complexity bounds) of Table 2 in *"A Compositional Atlas for
Algebraic Circuits"* (`arXiv:2412.05481`, Section 4 & Appendix B.1–B.2):

1. **PASP (Max-Credal)** (`appx:pasp`, `O(|C|)`): Sm, Dec, `X`-Det.
2. **PASP (MaxEnt)** (`appx:pasp`, `O(|C|)`): Sm, Dec, Det, `X`-Det.
3. **Marginal MAP (MMAP)** (`appx:mmap`, `O(|C|)`): Sm, Dec, Det, `X`-Det.
4. **Same-Decision Probability (SDP)** (`appx:sdp`, `O(|C|)`): Sm, Dec, Det, `X`-Det, `X`-First,
   using the zero-preserving guarded threshold `sdpMap T (a, b) = ⟦0 < b ∧ b * T ≤ a⟧`, together
   with `counterexample_sdp_unguarded_zero` showing that the unguarded indicator `⟦a ≥ b * T⟧`
   violates `τ(0, 0) = 0`.
5. **Causal Backdoor (Quadratic, `O(|C|^2)`)** (`appx:backdoor`): Sm, Dec, SD, `(X ∪ Z)`-Det.
6. **Causal Backdoor (Linear, `O(|C|)`)** (`appx:backdoor`): Sm, Dec, `Z`-Det, `(X ∪ Z)`-Det.
7. **Causal Frontdoor (Quadratic, `O(|C|^2)`)** (`appx:frontdoor`): Sm, Dec, SD, `X`-Det,
   `(X ∪ Z)`-Det, plus the joint non-degenerate witness `witness_causal_joint_hypotheses`.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped NNReal BigOperators

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}

/-! ## Section B.1: 2AMC Case Studies (PASP, MMAP, SDP) -/

/-- General `O(|C|)` tractability for 2AMC instances whose outer mapping `τ : SY → SX` is
multiplicative (`τ 0 = 0`, `IsMultiplicative τ`): `X`-firstness is not required (covering
PASP (MaxEnt) and MMAP in `main.tex:1548, 1571`). -/
theorem twoAMC_multiplicative_tractable [∀ i, Fintype (Dom i)]
    {SY SX : Type*} [CommSemiring SY] [CommSemiring SX] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    (hdet : C.IsNodeDeterministic)
    {X Y : Finset ι} (hdXY : Disjoint X Y) (hvars : C.vars = X ∪ Y)
    (hxdet : C.IsXDeterministic X)
    (ωY : ∀ i, Dom i → SY) (ωX : ∀ i, Dom i → SX)
    {τ : SY → SX} (h0 : τ 0 = 0) (hmul : IsMultiplicative τ) :
    let P := C.twoAMCCircuit X Y ωY ωX τ
    P.IsSmooth ∧
    P.IsDecomposable ∧
    P.vars = ∅ ∧
    (∀ x₀, P.evalRoot x₀ = twoAMCValue X Y C.evalRoot ωY ωX τ x₀) ∧
    P.numEdges ≤ C.numEdges ∧
    P.numNodes = C.numNodes := by
  set C₁ := C.mapCircuit (supportMap (S := BoolSemiring) (S' := SY))
  set C₂ := C₁.factorizedMul Y ωY
  set C₃ := C₂.aggCircuit Y
  set C₄ := C₃.mapCircuit τ
  set C₅ := C₄.factorizedMul X ωX
  set C₆ := C₅.aggCircuit X
  have hdsum : C.DistributesOverSums (supportMap (S := BoolSemiring) (S' := SY)) :=
    (distributesOverSums_iff ..).mpr (Or.inr hdet)
  have hdprod : C.DistributesOverProds (supportMap (S := BoolSemiring) (S' := SY)) :=
    (distributesOverProds_iff ..).mpr
      (Or.inl ((isMultiplicative_iff _).mpr (supportMap_mul (S := BoolSemiring) (S' := SY))))
  have hsm₁ := C.mapCircuit_isSmooth hsm (supportMap (S := BoolSemiring) (S' := SY))
  have hdec₁ := C.mapCircuit_isDecomposable hdec (supportMap (S := BoolSemiring) (S' := SY))
  have hb₁ := C.mapCircuit_hasBoundedScopes hb (supportMap (S := BoolSemiring) (S' := SY))
  have hv₁ : C₁.vars = X ∪ Y := by rw [C.mapCircuit_vars, hvars]
  have hxdet₁ : C₁.IsXDeterministic X :=
    C.mapCircuit_isXDeterministic (supportMap_zero ..) hdsum hdprod hxdet
  have hev₁ : ∀ x, C₁.evalRoot x = supportMap (S := BoolSemiring) (S' := SY) (C.evalRoot x) :=
    fun x ↦ by
      rw [evalRoot_eq, evalRoot_eq, C.mapCircuit_root]
      exact C.mapCircuit_eval (supportMap_zero ..) hdsum hdprod C.root x
  have hsm₂ := C₁.factorizedMul_isSmooth hsm₁ Y ωY
  have hdec₂ := C₁.factorizedMul_isDecomposable hdec₁ Y ωY
  have hb₂ := C₁.factorizedMul_hasBoundedScopes hb₁ Y ωY
  have hv₂ : C₂.vars = X ∪ Y := by rw [C₁.factorizedMul_vars, hv₁]
  have hxdet₂ : C₂.IsXDeterministic X := C₁.factorizedMul_isXDeterministic hsm₁ hdec₁ hxdet₁ Y ωY
  have hev₂ : ∀ x, C₂.evalRoot x = prodFn C₁.evalRoot (factorizedFn Y ωY) x :=
    C₁.factorizedMul_evalRoot hsm₁ hdec₁ (by rw [hv₁]; exact Finset.subset_union_right) ωY
  have hsm₃ := C₂.aggCircuit_isSmooth hsm₂ Y
  have hdec₃ := C₂.aggCircuit_isDecomposable hdec₂ Y
  have hb₃ := C₂.aggCircuit_hasBoundedScopes hb₂ Y
  have hv₃ : C₃.vars = X := by rw [C₂.aggCircuit_vars, hv₂, Finset.union_sdiff_cancel_right hdXY]
  have hxdet₃ : C₃.IsXDeterministic X := C₂.aggCircuit_isXDeterministic hsm₂ hdec₂ hdXY.symm hxdet₂
  have hdet₃ : C₃.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb₃ (C₂.aggCircuit_hasNonemptySumScopes Y)
      (by rw [hv₃]) hxdet₃
  have hev₃ : ∀ x, C₃.evalRoot x = aggFn C₂.evalRoot Y x :=
    (C₂.tractable_aggregation hsm₂ hdec₂ (by rw [hv₂]; exact Finset.subset_union_right)).2.2.2.1
  have hmap₄ := C₃.tractable_mapping hsm₃ hdec₃ h0
    ((distributesOverSums_iff ..).mpr (Or.inr hdet₃))
    ((distributesOverProds_iff ..).mpr (Or.inl hmul))
  have hsm₄ : C₄.IsSmooth := hmap₄.1
  have hdec₄ : C₄.IsDecomposable := hmap₄.2.1
  have hv₄ : C₄.vars = X := by rw [hmap₄.2.2.1, hv₃]
  have hev₄ : ∀ x, C₄.evalRoot x = mapFn τ C₃.evalRoot x := hmap₄.2.2.2.1
  have hsm₅ := C₄.factorizedMul_isSmooth hsm₄ X ωX
  have hdec₅ := C₄.factorizedMul_isDecomposable hdec₄ X ωX
  have hv₅ : C₅.vars = X := by rw [C₄.factorizedMul_vars, hv₄]
  have hev₅ : ∀ x, C₅.evalRoot x = prodFn C₄.evalRoot (factorizedFn X ωX) x :=
    C₄.factorizedMul_evalRoot hsm₄ hdec₄ (by rw [hv₄]) ωX
  have hagg₆ := C₅.tractable_aggregation hsm₅ hdec₅ (by rw [hv₅])
  change C₆.IsSmooth ∧ C₆.IsDecomposable ∧ C₆.vars = ∅ ∧
    (∀ x₀, C₆.evalRoot x₀ = twoAMCValue X Y C.evalRoot ωY ωX τ x₀) ∧
    C₆.numEdges ≤ C.numEdges ∧ C₆.numNodes = C.numNodes
  refine ⟨hagg₆.1, hagg₆.2.1, by rw [hagg₆.2.2.1, hv₅, Finset.sdiff_self], ?_, ?_, ?_⟩
  · intro x₀
    rw [hagg₆.2.2.2.1 x₀, aggFn_eq_sum, twoAMCValue_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hev₅, prodFn_eq, factorizedFn_eq_prod, hev₄, mapFn_eq, hev₃, aggFn_eq_sum]
    congr 2
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [hev₂, prodFn_eq, factorizedFn_eq_prod, hev₁]
  · calc C₆.numEdges ≤ C₅.numEdges := hagg₆.2.2.2.2.1
      _ = C₄.numEdges := C₄.factorizedMul_numEdges X ωX
      _ = C₃.numEdges := hmap₄.2.2.2.2.1
      _ ≤ C₂.numEdges := C₂.aggCircuit_numEdges_le Y
      _ = C₁.numEdges := C₁.factorizedMul_numEdges Y ωY
      _ = C.numEdges := C.mapCircuit_numEdges _
  · rw [hagg₆.2.2.2.2.2, C₄.factorizedMul_numNodes, hmap₄.2.2.2.2.2, C₂.aggCircuit_numNodes,
        C₁.factorizedMul_numNodes, C.mapCircuit_numNodes]

/-- **Table 2, Row 1 — PASP (Max-Credal) (`appx:pasp`, `main.tex:1551-1573`, `O(|C|)`)**:
With Boolean inner semiring, probability outer semiring `ℝ≥0`, and `supportMap`, smoothness,
decomposability, and `X`-determinism alone suffice (no full determinism or `X`-firstness). -/
theorem pasp_maxCredal_tractable [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    {X Y : Finset ι} (hdXY : Disjoint X Y) (hvars : C.vars = X ∪ Y)
    (hxdet : C.IsXDeterministic X)
    (ωY : ∀ i, Dom i → BoolSemiring) (ωX : ∀ i, Dom i → ℝ≥0) :
    let C₁ := C.factorizedMul Y ωY
    let C₂ := C₁.aggCircuit Y
    let C₃ := C₂.mapCircuit (supportMap (S := BoolSemiring) (S' := ℝ≥0))
    let C₄ := C₃.factorizedMul X ωX
    let C₅ := C₄.aggCircuit X
    C₅.IsSmooth ∧
    C₅.IsDecomposable ∧
    C₅.vars = ∅ ∧
    (∀ x₀, C₅.evalRoot x₀ =
      twoAMCValue X Y C.evalRoot ωY ωX (supportMap (S := BoolSemiring) (S' := ℝ≥0)) x₀) ∧
    C₅.numEdges ≤ C.numEdges ∧
    C₅.numNodes = C.numNodes := by
  set C₁ := C.factorizedMul Y ωY
  set C₂ := C₁.aggCircuit Y
  set C₃ := C₂.mapCircuit (supportMap (S := BoolSemiring) (S' := ℝ≥0))
  set C₄ := C₃.factorizedMul X ωX
  set C₅ := C₄.aggCircuit X
  have hsm₁ := C.factorizedMul_isSmooth hsm Y ωY
  have hdec₁ := C.factorizedMul_isDecomposable hdec Y ωY
  have hb₁ := C.factorizedMul_hasBoundedScopes hb Y ωY
  have hv₁ : C₁.vars = X ∪ Y := by rw [C.factorizedMul_vars, hvars]
  have hxdet₁ : C₁.IsXDeterministic X := C.factorizedMul_isXDeterministic hsm hdec hxdet Y ωY
  have hsm₂ := C₁.aggCircuit_isSmooth hsm₁ Y
  have hdec₂ := C₁.aggCircuit_isDecomposable hdec₁ Y
  have hb₂ := C₁.aggCircuit_hasBoundedScopes hb₁ Y
  have hv₂ : C₂.vars = X := by rw [C₁.aggCircuit_vars, hv₁, Finset.union_sdiff_cancel_right hdXY]
  have hxdet₂ : C₂.IsXDeterministic X := C₁.aggCircuit_isXDeterministic hsm₁ hdec₁ hdXY.symm hxdet₁
  have hdet₂ : C₂.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb₂ (C₁.aggCircuit_hasNonemptySumScopes Y)
      (by rw [hv₂]) hxdet₂
  have hmap₃ := C₂.tractable_mapping hsm₂ hdec₂ (supportMap_zero ..)
    ((distributesOverSums_iff ..).mpr (Or.inr hdet₂))
    ((distributesOverProds_iff ..).mpr
      (Or.inl ((isMultiplicative_iff _).mpr (supportMap_mul (S := BoolSemiring) (S' := ℝ≥0)))))
  have hsm₃ : C₃.IsSmooth := hmap₃.1
  have hdec₃ : C₃.IsDecomposable := hmap₃.2.1
  have hv₃ : C₃.vars = X := by rw [hmap₃.2.2.1, hv₂]
  have hsm₄ := C₃.factorizedMul_isSmooth hsm₃ X ωX
  have hdec₄ := C₃.factorizedMul_isDecomposable hdec₃ X ωX
  have hv₄ : C₄.vars = X := by rw [C₃.factorizedMul_vars, hv₃]
  have hagg₅ := C₄.tractable_aggregation hsm₄ hdec₄ (by rw [hv₄])
  have hsup_id : ∀ b : BoolSemiring, supportMap (S := BoolSemiring) (S' := BoolSemiring) b = b := by
    rintro ⟨b⟩; cases b
    · exact supportMap_zero
    · exact supportMap_of_ne_zero (by intro h; exact Bool.noConfusion (congrArg BoolSemiring.val h))
  refine ⟨hagg₅.1, hagg₅.2.1, by rw [hagg₅.2.2.1, hv₄, Finset.sdiff_self], ?_, ?_, ?_⟩
  · intro x₀
    rw [hagg₅.2.2.2.1 x₀, aggFn_eq_sum, twoAMCValue_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hagg₁ := C₁.tractable_aggregation hsm₁ hdec₁ (W := Y)
      (by rw [hv₁]; exact Finset.subset_union_right)
    rw [C₃.factorizedMul_evalRoot hsm₃ hdec₃ (by rw [hv₃]), prodFn_eq, factorizedFn_eq_prod,
        hmap₃.2.2.2.1, mapFn_eq, hagg₁.2.2.2.1, aggFn_eq_sum]
    congr 2
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [C.factorizedMul_evalRoot hsm hdec (by rw [hvars]; exact Finset.subset_union_right),
        prodFn_eq, factorizedFn_eq_prod, hsup_id]
  · calc C₅.numEdges ≤ C₄.numEdges := hagg₅.2.2.2.2.1
      _ = C₃.numEdges := C₃.factorizedMul_numEdges X ωX
      _ = C₂.numEdges := hmap₃.2.2.2.2.1
      _ ≤ C₁.numEdges := C₁.aggCircuit_numEdges_le Y
      _ = C.numEdges := C.factorizedMul_numEdges Y ωY
  · rw [hagg₅.2.2.2.2.2, C₃.factorizedMul_numNodes, hmap₃.2.2.2.2.2, C₁.aggCircuit_numNodes,
        C.factorizedMul_numNodes]

/-- Ratio mapping `τ((a, b)) = a / b` (`0 / 0 = 0`) from `ℕ × ℕ` to `ℝ≥0` used in PASP (MaxEnt)
(`main.tex:1564`). -/
noncomputable def maxEntDivMap (p : ℕ × ℕ) : ℝ≥0 := (p.1 : ℝ≥0) / (p.2 : ℝ≥0)

/-- **Table 2, Row 2a — PASP (MaxEnt) (`appx:pasp`, `main.tex:1558-1572`, `O(|C|)`)**:
With `SY = ℕ × ℕ`, `SX = ℝ≥0`, and `maxEntDivMap`, smoothness, decomposability, determinism, and
`X`-determinism suffice. -/
theorem pasp_maxEnt_tractable [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    (hdet : C.IsNodeDeterministic)
    {X Y : Finset ι} (hdXY : Disjoint X Y) (hvars : C.vars = X ∪ Y)
    (hxdet : C.IsXDeterministic X)
    (ωY : ∀ i, Dom i → ℕ × ℕ) (ωX : ∀ i, Dom i → ℝ≥0) :
    let P := C.twoAMCCircuit X Y ωY ωX maxEntDivMap
    P.IsSmooth ∧
    P.IsDecomposable ∧
    P.vars = ∅ ∧
    (∀ x₀, P.evalRoot x₀ = twoAMCValue X Y C.evalRoot ωY ωX maxEntDivMap x₀) ∧
    P.numEdges ≤ C.numEdges ∧
    P.numNodes = C.numNodes :=
  C.twoAMC_multiplicative_tractable hsm hdec hb hdet hdXY hvars hxdet ωY ωX
    (by simp [maxEntDivMap])
    (by
      rw [isMultiplicative_iff]
      intro a b
      simp only [maxEntDivMap, Prod.fst_mul, Prod.snd_mul, Nat.cast_mul, div_mul_div_comm])

/-- **Table 2, Row 2b — Marginal MAP (MMAP) (`appx:mmap`, `main.tex:1538-1549`, `O(|C|)`)**:
With `SY = ℝ≥0`, `SX = MaxTimesSemiring`, and the identity mapping `a ↦ ⟨a⟩`, smoothness,
decomposability, determinism, and `X`-determinism suffice. -/
theorem mmap_tractable [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    (hdet : C.IsNodeDeterministic)
    {X Y : Finset ι} (hdXY : Disjoint X Y) (hvars : C.vars = X ∪ Y)
    (hxdet : C.IsXDeterministic X)
    (ωY : ∀ i, Dom i → ℝ≥0) (ωX : ∀ i, Dom i → MaxTimesSemiring) :
    let P := C.twoAMCCircuit X Y ωY ωX (fun a : ℝ≥0 ↦ (⟨a⟩ : MaxTimesSemiring))
    P.IsSmooth ∧
    P.IsDecomposable ∧
    P.vars = ∅ ∧
    (∀ x₀, P.evalRoot x₀ =
      twoAMCValue X Y C.evalRoot ωY ωX (fun a : ℝ≥0 ↦ (⟨a⟩ : MaxTimesSemiring)) x₀) ∧
    P.numEdges ≤ C.numEdges ∧
    P.numNodes = C.numNodes :=
  C.twoAMC_multiplicative_tractable hsm hdec hb hdet hdXY hvars hxdet ωY ωX
    rfl (by rw [isMultiplicative_iff]; intro a b; rfl)

/-- Guarded Same-Decision Probability (SDP) threshold mapping (`Formalization Notes` for
`appx:sdp`, `main.tex:1585`): `τ_T(a, b) = 𝟙[0 < b ∧ b * T ≤ a]`. Satisfies `τ_T(0, 0) = 0` and,
for `T ∈ (0, 1]`, `τ_T(1, 1) = 1`. -/
noncomputable def sdpMap (T : ℝ≥0) (p : ℝ≥0 × ℝ≥0) : ℝ≥0 :=
  if 0 < p.2 ∧ p.2 * T ≤ p.1 then 1 else 0

/-- **Table 2, Row 3 — Same-Decision Probability (SDP) (`appx:sdp`, `main.tex:1575-1591`,
`O(|C|)`)**:
For any threshold `T ∈ (0, 1]`, `sdpMap T` satisfies `sdpMap T (0, 0) = 0` and
`sdpMap T (1, 1) = 1`, so Algorithm 5 (`twoAMCCircuit`) computes the SDP query in `O(|C|)` on
smooth, decomposable, deterministic, `X`-deterministic, `X`-first circuits. -/
theorem sdp_tractable [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom BoolSemiring N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    (hdet : C.IsNodeDeterministic)
    {X Y : Finset ι} (hdXY : Disjoint X Y) (hvars : C.vars = X ∪ Y)
    (hxdet : C.IsXDeterministic X) (hxf : C.IsXFirst X Y)
    (ωY : ∀ i, Dom i → ℝ≥0 × ℝ≥0) (ωX : ∀ i, Dom i → ℝ≥0)
    {T : ℝ≥0} (hT1 : T ≤ 1) :
    let P := C.twoAMCCircuit X Y ωY ωX (sdpMap T)
    P.IsSmooth ∧
    P.IsDecomposable ∧
    P.vars = ∅ ∧
    (∀ x₀, P.evalRoot x₀ = twoAMCValue X Y C.evalRoot ωY ωX (sdpMap T) x₀) ∧
    P.numEdges ≤ C.numEdges ∧
    P.numNodes = C.numNodes :=
  C.twoAMCCircuit_correct hsm hdec hb hdet hdXY hvars hxdet hxf ωY ωX
    (by simp [sdpMap])
    (by simp [sdpMap, hT1])

private def sdpRawCounterCircuit : AlgCircuit (Fin 1) (fun _ ↦ Bool) (ℝ≥0 × ℝ≥0) (Fin 3) where
  kind
    | ⟨0, _⟩ => .input {0} (fun x ↦ if x 0 then (1, 1) else (0, 0))
        (fun _ _ h ↦ by rw [h 0 (by simp)])
    | ⟨1, _⟩ => .input {0} (fun x ↦ if !x 0 then (1, 1) else (0, 0))
        (fun _ _ h ↦ by rw [h 0 (by simp)])
    | ⟨2, _⟩ => .sum [⟨0, by omega⟩, ⟨1, by omega⟩] (by simp)
  rank u := u.1
  root := ⟨2, by omega⟩
  sum_lt u _ _ v hk hv := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk
    | 2 =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> (dsimp only; omega)
  prod_lt u _ _ hk := by rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk

/-- **Counterexample to unguarded SDP mapping `τ((a, b)) = ⟦a ≥ b * T⟧`** (`Formalization Notes`
for `appx:sdp`, `main.tex:1585`):
Without the `0 < b` guard, `τ((0, 0)) = 1 ≠ 0` for every threshold `T`, violating the `τ 0 = 0`
precondition of Theorem 4 and causing `mapCircuit` to produce `2 ≠ 1` on a deterministic sum of
two mutually exclusive indicator inputs. -/
theorem counterexample_sdp_unguarded_zero (T : ℝ≥0) :
    let τ_raw : ℝ≥0 × ℝ≥0 → ℝ≥0 := fun p ↦ if p.2 * T ≤ p.1 then 1 else 0
    τ_raw (0, 0) = 1 ∧
    ∃ (C : AlgCircuit (Fin 1) (fun _ ↦ Bool) (ℝ≥0 × ℝ≥0) (Fin 3)),
      C.IsReachable ∧ C.IsSmooth ∧ C.IsDecomposable ∧ C.IsUnivariate ∧
      C.IsNodeDeterministic ∧
      (C.mapCircuit τ_raw).evalRoot (fun _ ↦ true) ≠ τ_raw (C.evalRoot (fun _ ↦ true)) := by
  intro τ_raw
  refine ⟨by simp [τ_raw], ?_⟩
  let C := sdpRawCounterCircuit
  have hs0 : C.scope ⟨0, by omega⟩ = {0} := C.scope_input (u := ⟨0, by omega⟩) rfl
  have hs1 : C.scope ⟨1, by omega⟩ = {0} := C.scope_input (u := ⟨1, by omega⟩) rfl
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isReachable_iff]; intro u
    have r2 : C.Reachable ⟨2, by omega⟩ := Reachable.root
    rcases u with ⟨u, hu⟩
    match u with
    | 0 => exact Reachable.sum r2 rfl (by simp)
    | 1 => exact Reachable.sum r2 rfl (by simp)
    | 2 => exact r2
  · rw [isSmooth_iff]; intro u _ _ hk v hv w hw
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk
    | 2 =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · rfl
      · rw [hs0, hs1]
      · rw [hs0, hs1]
      · rfl
  · rw [isDecomposable_iff]; intro u _ _ hk
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk
  · rw [isUnivariate_iff]; intro u _ _ _ hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk; simp
    | 2 => cases hk
  · rw [isNodeDeterministic_iff]; intro u _ _ hk i j hij x hne
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk
    | 2 =>
      cases hk; fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · change C.eval ⟨0, by omega⟩ x ≠ 0 at hne
        change C.eval ⟨1, by omega⟩ x = 0
        rw [C.eval_input (u := ⟨0, by omega⟩) rfl] at hne
        rw [C.eval_input (u := ⟨1, by omega⟩) rfl]
        cases hx : x 0 <;> simp_all
      · change C.eval ⟨1, by omega⟩ x ≠ 0 at hne
        change C.eval ⟨0, by omega⟩ x = 0
        rw [C.eval_input (u := ⟨1, by omega⟩) rfl] at hne
        rw [C.eval_input (u := ⟨0, by omega⟩) rfl]
        cases hx : x 0 <;> simp_all
      · exact (hij rfl).elim
  · have hC : C.evalRoot (fun _ ↦ true) = (1, 1) := by
      rw [evalRoot_eq]
      change C.eval ⟨2, by omega⟩ (fun _ ↦ true) = (1, 1)
      rw [C.eval_sum (u := ⟨2, by omega⟩) (cs := [⟨0, by omega⟩, ⟨1, by omega⟩])
          (hne := by simp) rfl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        C.eval_input (u := ⟨0, by omega⟩) rfl, C.eval_input (u := ⟨1, by omega⟩) rfl]
      simp
    have hM : (C.mapCircuit τ_raw).evalRoot (fun _ ↦ true) = τ_raw (1, 1) + 1 := by
      rw [evalRoot_eq, C.mapCircuit_root]
      change (C.mapCircuit τ_raw).eval ⟨2, by omega⟩ (fun _ ↦ true) = τ_raw (1, 1) + 1
      have hk2 : (C.mapCircuit τ_raw).kind ⟨2, by omega⟩ =
          .sum [⟨0, by omega⟩, ⟨1, by omega⟩] (by simp) :=
        C.mapCircuit_kind_sum τ_raw (u := ⟨2, by omega⟩) rfl
      obtain ⟨_, hk0⟩ := C.mapCircuit_kind_input τ_raw (u := ⟨0, by omega⟩) rfl
      obtain ⟨_, hk1⟩ := C.mapCircuit_kind_input τ_raw (u := ⟨1, by omega⟩) rfl
      rw [(C.mapCircuit τ_raw).eval_sum hk2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        (C.mapCircuit τ_raw).eval_input hk0, (C.mapCircuit τ_raw).eval_input hk1, mapFn_eq]
      simp [τ_raw]
    rw [hC, hM]
    intro heq
    have h1 : (1 : ℝ≥0) = 0 := by
      have := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) heq
      push_cast at this
      linarith
    exact one_ne_zero h1

/-! ## Section B.2: Causal Inference Case Studies (Backdoor & Frontdoor) -/

/-- Semantic Backdoor interventional distribution `p(y | do(x)) = ∑_z p(z) p(y | x, z)`
(`appx:backdoor`, `main.tex:1611`):
`⨁_z ((⨁_{x, y} p(v)) * p(v) * τ_{-1}(⨁_y p(v)))`. -/
noncomputable def backdoorValue [∀ i, Fintype (Dom i)]
    (X Y Z : Finset ι) (p : (∀ i, Dom i) → ℝ≥0) (x₀ : ∀ i, Dom i) : ℝ≥0 :=
  aggFn (fun x ↦ aggFn p (X ∪ Y) x * p x * invMap (aggFn p Y x)) Z x₀

/-- Semantic Frontdoor interventional distribution (`appx:frontdoor`, `main.tex:1637`):
`⨁_z ((⨁_y p(v)) * τ_{-1}(⨁_{y, z} p(v)) * BACKDOOR(p; z, y))`. -/
noncomputable def frontdoorValue [∀ i, Fintype (Dom i)]
    (X Y Z : Finset ι) (p : (∀ i, Dom i) → ℝ≥0) (x₀ : ∀ i, Dom i) : ℝ≥0 :=
  aggFn (fun x ↦ aggFn p Y x * invMap (aggFn p (Y ∪ Z) x) * backdoorValue Z Y X p x) Z x₀

private lemma causal_aggY_spec [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    {X Y Z : Finset ι} (hdXY : Disjoint X Y) (hdYZ : Disjoint Y Z)
    (hvars : C.vars = X ∪ Y ∪ Z) :
    let C₁ := C.aggCircuit Y
    C₁.IsSmooth ∧ C₁.IsDecomposable ∧ C₁.HasBoundedScopes ∧ C₁.vars = X ∪ Z ∧
      (∀ x₀, C₁.evalRoot x₀ = aggFn C.evalRoot Y x₀) ∧
      C₁.numEdges ≤ C.numEdges ∧ C₁.numNodes = C.numNodes := by
  have hYsub : Y ⊆ C.vars := by rw [hvars]; intro v hv; simp [hv]
  have hagg₁ := C.tractable_aggregation hsm hdec hYsub
  refine ⟨hagg₁.1, hagg₁.2.1, C.aggCircuit_hasBoundedScopes hb Y, ?_,
    hagg₁.2.2.2.1, hagg₁.2.2.2.2.1, hagg₁.2.2.2.2.2⟩
  rw [hagg₁.2.2.1, hvars]
  ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨(hX | hY) | hZ, hnY⟩
    · exact Or.inl hX
    · exact (hnY hY).elim
    · exact Or.inr hZ
  · rintro (hX | hZ)
    · exact ⟨Or.inl (Or.inl hX), Finset.disjoint_left.mp hdXY hX⟩
    · exact ⟨Or.inr hZ, Finset.disjoint_right.mp hdYZ hZ⟩

/-- **Table 2, Row 4 — Causal Backdoor (Quadratic, `O(|C|^2)`)** (`appx:backdoor`,
`main.tex:1618-1627`):
Given a reachable, smooth, structured decomposable, univariate, `(X ∪ Z)`-deterministic circuit
`C` over `X ∪ Y ∪ Z` (pairwise disjoint), there exists a smooth, decomposable circuit `C₆` over
`X ∪ Y` computing `backdoorValue X Y Z C.evalRoot` with `≤ 20 * (|C| + 1)^2` edges. -/
theorem causal_backdoor_quadratic.{uN} [∀ i, Fintype (Dom i)] {N : Type uN} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N)
    (hreach : C.IsReachable) (hsm : C.IsSmooth) (hdec : C.IsDecomposable)
    (hsd : C.IsStructuredDecomposable) (huni : C.IsUnivariate)
    {X Y Z : Finset ι} (hdXY : Disjoint X Y) (hdXZ : Disjoint X Z) (hdYZ : Disjoint Y Z)
    (hvars : C.vars = X ∪ Y ∪ Z) (hxzdet : C.IsXDeterministic (X ∪ Z)) :
    ∃ (N' : Type uN) (_ : Fintype N') (P : AlgCircuit ι Dom ℝ≥0 N'),
      P.IsSmooth ∧
      P.IsDecomposable ∧
      P.HasBoundedScopes ∧
      P.vars = X ∪ Y ∧
      (∀ x₀, P.evalRoot x₀ = backdoorValue X Y Z C.evalRoot x₀) ∧
      P.numEdges ≤ 20 * (C.numEdges + 1) ^ 2 := by
  have hb : C.HasBoundedScopes := hreach.hasBoundedScopes
  have hXYsub : X ∪ Y ⊆ C.vars := by rw [hvars]; exact Finset.subset_union_left
  have hXZsub : X ∪ Z ⊆ C.vars := by
    rw [hvars]; intro v hv; rcases Finset.mem_union.mp hv with h | h <;> simp [h]
  have hZsub : Z ⊆ C.vars := by rw [hvars]; exact Finset.subset_union_right
  have hdY_XZ : Disjoint Y (X ∪ Z) := Finset.disjoint_union_right.mpr ⟨hdXY.symm, hdYZ⟩
  have hdXY_Z : Disjoint (X ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩
  set C₁ := C.aggCircuit Y
  obtain ⟨hsm₁, hdec₁, hb₁, hv₁, hev₁, hE₁, hN₁⟩ := causal_aggY_spec C hsm hdec hb hdXY hdYZ hvars
  have huni₁ : C₁.IsUnivariate := C.aggCircuit_isUnivariate huni Y
  have hxzdet₁ : C₁.IsXDeterministic (X ∪ Z) := C.aggCircuit_isXDeterministic hsm hdec hdY_XZ hxzdet
  have hdet₁ : C₁.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb₁ (C.aggCircuit_hasNonemptySumScopes Y)
      (by rw [hv₁]) hxzdet₁
  have hdsum₁ : C₁.DistributesOverSums invMap :=
    (distributesOverSums_iff ..).mpr (Or.inr hdet₁)
  have hdprod₁ : C₁.DistributesOverProds invMap :=
    (distributesOverProds_iff ..).mpr (Or.inl ((isMultiplicative_iff _).mpr invMap_mul))
  set C₂ := C₁.mapCircuit invMap
  have hmap₂ := C₁.tractable_mapping hsm₁ hdec₁ invMap_zero hdsum₁ hdprod₁
  have hsm₂ : C₂.IsSmooth := hmap₂.1
  have hdec₂ : C₂.IsDecomposable := hmap₂.2.1
  have hb₂ : C₂.HasBoundedScopes := C₁.mapCircuit_hasBoundedScopes hb₁ invMap
  have huni₂ : C₂.IsUnivariate := C₁.mapCircuit_isUnivariate huni₁ invMap
  have hv₂ : C₂.vars = X ∪ Z := by rw [hmap₂.2.2.1, hv₁]
  have hscC_C : C.IsXSupportCompatible C (X ∪ Z) :=
    C.isXSupportCompatible_self_of_isXDeterministic hsm hdec hXZsub hxzdet
  have hscC_C₁ : C.IsXSupportCompatible C₁ (X ∪ Z) :=
    C.aggCircuit_isXSupportCompatible C hdY_XZ hscC_C
  have hscC_C₂ : C.IsXSupportCompatible C₂ (X ∪ Z) :=
    C₁.mapCircuit_isXSupportCompatible C invMap_zero hdsum₁ hdprod₁ hscC_C₁
  have hinter_C_C₂ : C.vars ∩ C₂.vars = X ∪ Z := by
    rw [hv₂]; exact Finset.inter_eq_right.mpr hXZsub
  have ⟨ι₁₂⟩ : Nonempty (C.XSupportIso C₂ (C.vars ∩ C₂.vars)) := by
    rw [hinter_C_C₂]; exact ((isXSupportCompatible_iff ..).mp hscC_C₂).2.2.2.2.2
  set C₃ := C.prodScmpCircuit C₂ hsm hsm₂ ι₁₂
  have hsm₃ : C₃.IsSmooth := C.prodScmpCircuit_isSmooth C₂ hsm hsm₂ ι₁₂
  have hdec₃ : C₃.IsDecomposable := C.prodScmpCircuit_isDecomposable C₂ hsm hdec hsm₂ hdec₂ ι₁₂
  have hb₃ : C₃.HasBoundedScopes := C.prodScmpCircuit_hasBoundedScopes C₂ hsm hsm₂ ι₁₂
  have huni₃ : C₃.IsUnivariate := C.prodScmpCircuit_isUnivariate C₂ hsm hsm₂ ι₁₂ huni huni₂
  have hv₃ : C₃.vars = X ∪ Y ∪ Z := by
    rw [C.prodScmpCircuit_vars, hvars, hv₂]
    ext v; simp only [Finset.mem_union]; tauto
  set C₄ := C.aggCircuit (X ∪ Y)
  have hagg₄ := C.tractable_aggregation hsm hdec hXYsub
  have hsm₄ : C₄.IsSmooth := hagg₄.1
  have hdec₄ : C₄.IsDecomposable := hagg₄.2.1
  have huni₄ : C₄.IsUnivariate := C.aggCircuit_isUnivariate huni (X ∪ Y)
  have hv₄ : C₄.vars = Z := by
    rw [hagg₄.2.2.1, hvars, Finset.union_sdiff_cancel_left hdXY_Z]
  have hCZ : C.IsXCompatible C Z :=
    C.isXCompatible_of_subset C hreach hreach ((isCompatible_iff C C).mp
      ((isStructuredDecomposable_iff C).mp hsd)) (by rw [Finset.inter_self]; exact hZsub)
  have hC₄_C : C₄.IsXCompatible C Z := C.aggCircuit_isXCompatible C hdXY_Z hCZ
  have hC₃_C₄ : C₃.IsXCompatible C₄ Z :=
    C.prodScmpCircuit_isXCompatible C₂ C₄ hsm hdec hsm₂ hdec₂ ι₁₂
      (by rw [hinter_C_C₂]; exact Finset.subset_union_right) hC₄_C.symm
  have hcmp₄₃ : C₄.IsCompatible C₃ := by
    rw [isCompatible_iff]
    have hinter : C₄.vars ∩ C₃.vars = Z := by
      rw [hv₄, hv₃]; exact Finset.inter_eq_left.mpr Finset.subset_union_right
    rw [hinter]; exact hC₃_C₄.symm
  set C₅ := C₄.prodCmpCircuit C₃ hcmp₄₃ huni₄ huni₃
  have hsm₅ : C₅.IsSmooth := C₄.prodCmpCircuit_isSmooth C₃ hcmp₄₃ huni₄ huni₃
  have hdec₅ : C₅.IsDecomposable := C₄.prodCmpCircuit_isDecomposable C₃ hcmp₄₃ huni₄ huni₃
  have hb₅ : C₅.HasBoundedScopes := C₄.prodCmpCircuit_hasBoundedScopes C₃ hcmp₄₃ huni₄ huni₃
  have hv₅ : C₅.vars = X ∪ Y ∪ Z := by
    rw [C₄.prodCmpCircuit_vars, hv₄, hv₃]; ext v; simp only [Finset.mem_union]; tauto
  set C₆ := C₅.aggCircuit Z
  have hagg₆ := C₅.tractable_aggregation hsm₅ hdec₅ (W := Z)
    (by rw [hv₅]; exact Finset.subset_union_right)
  refine ⟨ProdCmpVNode C₄ C₃, inferInstance, C₆, hagg₆.1, hagg₆.2.1,
    C₅.aggCircuit_hasBoundedScopes hb₅ Z,
    by rw [hagg₆.2.2.1, hv₅, Finset.union_sdiff_cancel_right hdXY_Z], ?_, ?_⟩
  · intro x₀
    rw [hagg₆.2.2.2.1 x₀]
    unfold backdoorValue
    rw [aggFn_eq_sum, aggFn_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [evalRoot_eq, C₄.prodCmpCircuit_eval C₃ hcmp₄₃ huni₄ huni₃, C₄.prodCmpCircuit_root,
        prodCmpExpectedEval_pair, prodFn_eq, ← evalRoot_eq, ← evalRoot_eq,
        hagg₄.2.2.2.1, C.prodScmpCircuit_evalRoot, prodFn_eq, hmap₂.2.2.2.1, mapFn_eq,
        hev₁]
    ring
  · have hNle : C.numNodes ≤ C.numEdges + 1 := C.numNodes_le_numEdges_add_one hreach
    have hE₂ : C₂.numEdges ≤ C.numEdges := by rw [hmap₂.2.2.2.2.1]; exact hE₁
    have hN₂ : C₂.numNodes = C.numNodes := by rw [hmap₂.2.2.2.2.2, hN₁]
    have hE₃ : C₃.numEdges ≤ 4 * C.numEdges + 2 := by
      have h : C₃.numEdges ≤ 3 * C.numEdges + C₂.numEdges + 2 :=
        C.prodScmpCircuit_numEdges_le C₂ hsm hsm₂ ι₁₂
      omega
    have hN₃ : C₃.numNodes ≤ 4 * C.numNodes + 1 := by
      have h : C₃.numNodes ≤ 3 * C.numNodes + C₂.numNodes + 1 :=
        C.prodScmpCircuit_numNodes_le C₂ hsm hsm₂ ι₁₂
      omega
    have hE₄ : C₄.numEdges ≤ C.numEdges := hagg₄.2.2.2.2.1
    have hN₄ : C₄.numNodes = C.numNodes := hagg₄.2.2.2.2.2
    have hE₅ : C₅.numEdges ≤ C₄.numEdges + C₃.numEdges + C₄.numEdges * C₃.numEdges +
        C₄.numEdges * C₃.numNodes + C₄.numNodes * C₃.numEdges + 2 * C₄.numNodes * C₃.numNodes :=
      C₄.prodCmpCircuit_numEdges_le C₃ hcmp₄₃ huni₄ huni₃
    have hE₆ : C₆.numEdges ≤ C₅.numEdges := hagg₆.2.2.2.2.1
    have hN₃' : C₃.numNodes ≤ 4 * C.numEdges + 5 := by omega
    have hN₄' : C₄.numNodes ≤ C.numEdges + 1 := by omega
    have hmul0 : C₄.numEdges * C₃.numEdges ≤ C.numEdges * (4 * C.numEdges + 2) :=
      Nat.mul_le_mul hE₄ hE₃
    have hmul1 : C₄.numEdges * C₃.numNodes ≤ C.numEdges * (4 * C.numEdges + 5) :=
      Nat.mul_le_mul hE₄ hN₃'
    have hmul2 : C₄.numNodes * C₃.numEdges ≤ (C.numEdges + 1) * (4 * C.numEdges + 2) :=
      Nat.mul_le_mul hN₄' hE₃
    have hmul3 : C₄.numNodes * C₃.numNodes ≤ (C.numEdges + 1) * (4 * C.numEdges + 5) :=
      Nat.mul_le_mul hN₄' hN₃'
    nlinarith

/-- **Table 2, Row 5 — Causal Backdoor (Linear, `O(|C|)`)** (`appx:backdoor`,
`main.tex:1628-1632`):
When `C` is smooth, decomposable, bounded-scope, `Z`-deterministic, and `(X ∪ Z)`-deterministic
(with no structured decomposability or univariate requirement), `backdoorValue` is computed in
`O(|C|)` (`≤ 7 * |C| + 4` edges and `≤ 7 * C.numNodes + 2` nodes). -/
theorem causal_backdoor_linear.{uN} [∀ i, Fintype (Dom i)] {N : Type uN} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    {X Y Z : Finset ι} (hdXY : Disjoint X Y) (hdXZ : Disjoint X Z) (hdYZ : Disjoint Y Z)
    (hvars : C.vars = X ∪ Y ∪ Z)
    (hzdet : C.IsXDeterministic Z) (hxzdet : C.IsXDeterministic (X ∪ Z)) :
    ∃ (N' : Type uN) (_ : Fintype N') (P : AlgCircuit ι Dom ℝ≥0 N'),
      P.IsSmooth ∧
      P.IsDecomposable ∧
      P.HasBoundedScopes ∧
      P.vars = X ∪ Y ∧
      (∀ x₀, P.evalRoot x₀ = backdoorValue X Y Z C.evalRoot x₀) ∧
      P.numEdges ≤ 7 * C.numEdges + 4 ∧
      P.numNodes ≤ 7 * C.numNodes + 2 ∧
      (C.IsUnivariate → P.IsUnivariate) ∧
      (∀ {N₀ : Type uN} [Fintype N₀] {S₀ : Type} [CommSemiring S₀]
          (C_other : AlgCircuit ι Dom S₀ N₀),
        C.IsXCompatible C_other X → P.IsXCompatible C_other X) := by
  have hXYsub : X ∪ Y ⊆ C.vars := by rw [hvars]; exact Finset.subset_union_left
  have hXZsub : X ∪ Z ⊆ C.vars := by
    rw [hvars]; intro v hv; rcases Finset.mem_union.mp hv with h | h <;> simp [h]
  have hZsub : Z ⊆ C.vars := by rw [hvars]; exact Finset.subset_union_right
  have hdY_XZ : Disjoint Y (X ∪ Z) := Finset.disjoint_union_right.mpr ⟨hdXY.symm, hdYZ⟩
  have hdXY_Z : Disjoint (X ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩
  set C₁ := C.aggCircuit Y
  obtain ⟨hsm₁, hdec₁, hb₁, hv₁, hev₁, hE₁, hN₁⟩ := causal_aggY_spec C hsm hdec hb hdXY hdYZ hvars
  have hxzdet₁ : C₁.IsXDeterministic (X ∪ Z) := C.aggCircuit_isXDeterministic hsm hdec hdY_XZ hxzdet
  have hdet₁ : C₁.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb₁ (C.aggCircuit_hasNonemptySumScopes Y)
      (by rw [hv₁]) hxzdet₁
  have hdsum₁ : C₁.DistributesOverSums invMap :=
    (distributesOverSums_iff ..).mpr (Or.inr hdet₁)
  have hdprod₁ : C₁.DistributesOverProds invMap :=
    (distributesOverProds_iff ..).mpr (Or.inl ((isMultiplicative_iff _).mpr invMap_mul))
  set C₂ := C₁.mapCircuit invMap
  have hmap₂ := C₁.tractable_mapping hsm₁ hdec₁ invMap_zero hdsum₁ hdprod₁
  have hsm₂ : C₂.IsSmooth := hmap₂.1
  have hdec₂ : C₂.IsDecomposable := hmap₂.2.1
  have hb₂ : C₂.HasBoundedScopes := C₁.mapCircuit_hasBoundedScopes hb₁ invMap
  have hv₂ : C₂.vars = X ∪ Z := by rw [hmap₂.2.2.1, hv₁]
  have hscC_C₂ : C.IsXSupportCompatible C₂ (X ∪ Z) :=
    C₁.mapCircuit_isXSupportCompatible C invMap_zero hdsum₁ hdprod₁
      (C.aggCircuit_isXSupportCompatible C hdY_XZ
        (C.isXSupportCompatible_self_of_isXDeterministic hsm hdec hXZsub hxzdet))
  have hinter_C_C₂ : C.vars ∩ C₂.vars = X ∪ Z := by
    rw [hv₂]; exact Finset.inter_eq_right.mpr hXZsub
  have ⟨ι₁₂⟩ : Nonempty (C.XSupportIso C₂ (C.vars ∩ C₂.vars)) := by
    rw [hinter_C_C₂]; exact ((isXSupportCompatible_iff ..).mp hscC_C₂).2.2.2.2.2
  set C₃ := C.prodScmpCircuit C₂ hsm hsm₂ ι₁₂
  have hsm₃ : C₃.IsSmooth := C.prodScmpCircuit_isSmooth C₂ hsm hsm₂ ι₁₂
  have hdec₃ : C₃.IsDecomposable := C.prodScmpCircuit_isDecomposable C₂ hsm hdec hsm₂ hdec₂ ι₁₂
  have hb₃ : C₃.HasBoundedScopes := C.prodScmpCircuit_hasBoundedScopes C₂ hsm hsm₂ ι₁₂
  have hv₃ : C₃.vars = X ∪ Y ∪ Z := by
    rw [C.prodScmpCircuit_vars, hvars, hv₂]; ext v; simp only [Finset.mem_union]; tauto
  set C₄ := C.aggCircuit (X ∪ Y)
  have hagg₄ := C.tractable_aggregation hsm hdec hXYsub
  have hsm₄ : C₄.IsSmooth := hagg₄.1
  have hdec₄ : C₄.IsDecomposable := hagg₄.2.1
  have hb₄ : C₄.HasBoundedScopes := C.aggCircuit_hasBoundedScopes hb (X ∪ Y)
  have hv₄ : C₄.vars = Z := by rw [hagg₄.2.2.1, hvars, Finset.union_sdiff_cancel_left hdXY_Z]
  have hscC_C₄ : C.IsXSupportCompatible C₄ Z :=
    C.aggCircuit_isXSupportCompatible C hdXY_Z
      (C.isXSupportCompatible_self_of_isXDeterministic hsm hdec hZsub hzdet)
  have hscC₃_C₄ : C₃.IsXSupportCompatible C₄ Z :=
    C.prodScmpCircuit_isXSupportCompatible C₂ C₄ hsm hdec hb hsm₂ hdec₂ hb₂ ι₁₂
      (by rw [hinter_C_C₂]; exact Finset.subset_union_right) hscC_C₄
  have hinter_C₄_C₃ : C₄.vars ∩ C₃.vars = Z := by
    rw [hv₄, hv₃]; exact Finset.inter_eq_left.mpr Finset.subset_union_right
  have ⟨ι₄₃⟩ : Nonempty (C₄.XSupportIso C₃ (C₄.vars ∩ C₃.vars)) := by
    rw [hinter_C₄_C₃]; exact ((isXSupportCompatible_iff ..).mp hscC₃_C₄.symm).2.2.2.2.2
  set C₅ := C₄.prodScmpCircuit C₃ hsm₄ hsm₃ ι₄₃
  have hsm₅ : C₅.IsSmooth := C₄.prodScmpCircuit_isSmooth C₃ hsm₄ hsm₃ ι₄₃
  have hdec₅ : C₅.IsDecomposable := C₄.prodScmpCircuit_isDecomposable C₃ hsm₄ hdec₄ hsm₃ hdec₃ ι₄₃
  have hb₅ : C₅.HasBoundedScopes := C₄.prodScmpCircuit_hasBoundedScopes C₃ hsm₄ hsm₃ ι₄₃
  have hv₅ : C₅.vars = X ∪ Y ∪ Z := by
    rw [C₄.prodScmpCircuit_vars, hv₄, hv₃]; ext v; simp only [Finset.mem_union]; tauto
  set C₆ := C₅.aggCircuit Z
  have hagg₆ := C₅.tractable_aggregation hsm₅ hdec₅ (W := Z)
    (by rw [hv₅]; exact Finset.subset_union_right)
  refine ⟨ProdScmpVNode C₄ C₃ ι₄₃, inferInstance, C₆, hagg₆.1, hagg₆.2.1,
    C₅.aggCircuit_hasBoundedScopes hb₅ Z,
    by rw [hagg₆.2.2.1, hv₅, Finset.union_sdiff_cancel_right hdXY_Z], ?_, ?_, ?_, ?_, ?_⟩
  · intro x₀
    rw [hagg₆.2.2.2.1 x₀]
    unfold backdoorValue
    rw [aggFn_eq_sum, aggFn_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [C₄.prodScmpCircuit_evalRoot, prodFn_eq, hagg₄.2.2.2.1, C.prodScmpCircuit_evalRoot,
        prodFn_eq, hmap₂.2.2.2.1, mapFn_eq, hev₁]
    ring
  · have hE₂ : C₂.numEdges ≤ C.numEdges := by rw [hmap₂.2.2.2.2.1]; exact hE₁
    have hE₃ : C₃.numEdges ≤ 4 * C.numEdges + 2 := by
      have h : C₃.numEdges ≤ 3 * C.numEdges + C₂.numEdges + 2 :=
        C.prodScmpCircuit_numEdges_le C₂ hsm hsm₂ ι₁₂
      omega
    have hE₄ : C₄.numEdges ≤ C.numEdges := hagg₄.2.2.2.2.1
    have hE₅ : C₅.numEdges ≤ 3 * C₄.numEdges + C₃.numEdges + 2 :=
      C₄.prodScmpCircuit_numEdges_le C₃ hsm₄ hsm₃ ι₄₃
    have hE₆ : C₆.numEdges ≤ C₅.numEdges := hagg₆.2.2.2.2.1
    omega
  · have hN₂ : C₂.numNodes = C.numNodes := by rw [hmap₂.2.2.2.2.2, hN₁]
    have hN₃ : C₃.numNodes ≤ 4 * C.numNodes + 1 := by
      have h : C₃.numNodes ≤ 3 * C.numNodes + C₂.numNodes + 1 :=
        C.prodScmpCircuit_numNodes_le C₂ hsm hsm₂ ι₁₂
      omega
    have hN₄ : C₄.numNodes = C.numNodes := hagg₄.2.2.2.2.2
    have hN₅ : C₅.numNodes ≤ 3 * C₄.numNodes + C₃.numNodes + 1 :=
      C₄.prodScmpCircuit_numNodes_le C₃ hsm₄ hsm₃ ι₄₃
    have hN₆ : C₆.numNodes = C₅.numNodes := hagg₆.2.2.2.2.2
    omega
  · intro huni
    have huni₁ := C.aggCircuit_isUnivariate huni Y
    have huni₂ := C₁.mapCircuit_isUnivariate huni₁ invMap
    have huni₃ := C.prodScmpCircuit_isUnivariate C₂ hsm hsm₂ ι₁₂ huni huni₂
    have huni₄ := C.aggCircuit_isUnivariate huni (X ∪ Y)
    have huni₅ := C₄.prodScmpCircuit_isUnivariate C₃ hsm₄ hsm₃ ι₄₃ huni₄ huni₃
    exact C₅.aggCircuit_isUnivariate huni₅ Z
  · intro N₀ _ S₀ _ C_other hCO
    have hC₃O : C₃.IsXCompatible C_other X :=
      C.prodScmpCircuit_isXCompatible C₂ C_other hsm hdec hsm₂ hdec₂ ι₁₂
        (by rw [hinter_C_C₂]; exact Finset.subset_union_left) hCO
    have hC₅O : C₅.IsXCompatible C_other X :=
      C₄.prodScmpCircuit_isXCompatible_right C₃ C_other hsm₄ hdec₄ hb₄ hsm₃ hdec₃ ι₄₃
        (by rw [hv₄]; exact hdXZ) hC₃O
    exact C₅.aggCircuit_isXCompatible C_other hdXZ.symm hC₅O

/-- **Table 2, Row 6 — Causal Frontdoor (Quadratic, `O(|C|^2)`)** (`appx:frontdoor`,
`main.tex:1634-1651`):
Given a reachable, smooth, structured decomposable, univariate, `X`-deterministic, and
`(X ∪ Z)`-deterministic circuit `C` over `X ∪ Y ∪ Z` (pairwise disjoint), there exists a smooth,
decomposable circuit `C₁₂` over `X ∪ Y` computing `frontdoorValue X Y Z C.evalRoot` with
`≤ 142 * (|C| + 1)^2` edges. -/
theorem causal_frontdoor_quadratic.{uN} [∀ i, Fintype (Dom i)] {N : Type uN} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N)
    (hreach : C.IsReachable) (hsm : C.IsSmooth) (hdec : C.IsDecomposable)
    (hsd : C.IsStructuredDecomposable) (huni : C.IsUnivariate)
    {X Y Z : Finset ι} (hdXY : Disjoint X Y) (hdXZ : Disjoint X Z) (hdYZ : Disjoint Y Z)
    (hvars : C.vars = X ∪ Y ∪ Z)
    (hxdet : C.IsXDeterministic X) (hxzdet : C.IsXDeterministic (X ∪ Z)) :
    ∃ (N' : Type uN) (_ : Fintype N') (P : AlgCircuit ι Dom ℝ≥0 N'),
      P.IsSmooth ∧
      P.IsDecomposable ∧
      P.HasBoundedScopes ∧
      P.vars = X ∪ Y ∧
      (∀ x₀, P.evalRoot x₀ = frontdoorValue X Y Z C.evalRoot x₀) ∧
      P.numEdges ≤ 142 * (C.numEdges + 1) ^ 2 := by
  have hb : C.HasBoundedScopes := hreach.hasBoundedScopes
  have hYZsub : Y ∪ Z ⊆ C.vars := by
    rw [hvars]; intro v hv; rcases Finset.mem_union.mp hv with h | h <;> simp [h]
  have hXsub : X ⊆ C.vars := by rw [hvars]; intro v hv; simp [hv]
  have hZsub : Z ⊆ C.vars := by rw [hvars]; exact Finset.subset_union_right
  have hdYZ_X : Disjoint (Y ∪ Z) X := Finset.disjoint_union_left.mpr ⟨hdXY.symm, hdXZ.symm⟩
  set C₁ := C.aggCircuit Y
  obtain ⟨hsm₁, hdec₁, hb₁, hv₁, hev₁, hE₁, hN₁⟩ := causal_aggY_spec C hsm hdec hb hdXY hdYZ hvars
  have huni₁ : C₁.IsUnivariate := C.aggCircuit_isUnivariate huni Y
  set C₇ := C.aggCircuit (Y ∪ Z)
  have hagg₇ := C.tractable_aggregation hsm hdec hYZsub
  have hsm₇ : C₇.IsSmooth := hagg₇.1
  have hdec₇ : C₇.IsDecomposable := hagg₇.2.1
  have hb₇ : C₇.HasBoundedScopes := C.aggCircuit_hasBoundedScopes hb (Y ∪ Z)
  have huni₇ : C₇.IsUnivariate := C.aggCircuit_isUnivariate huni (Y ∪ Z)
  have hv₇ : C₇.vars = X := by
    rw [hagg₇.2.2.1, hvars]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨(hX | hY) | hZ, hnot⟩
      · exact hX
      · exact (hnot (Or.inl hY)).elim
      · exact (hnot (Or.inr hZ)).elim
    · intro hX
      exact ⟨Or.inl (Or.inl hX), fun h ↦
        h.elim (Finset.disjoint_left.mp hdXY hX) (Finset.disjoint_left.mp hdXZ hX)⟩
  have hxdet₇ : C₇.IsXDeterministic X := C.aggCircuit_isXDeterministic hsm hdec hdYZ_X hxdet
  have hdet₇ : C₇.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb₇ (C.aggCircuit_hasNonemptySumScopes (Y ∪ Z))
      (by rw [hv₇]) hxdet₇
  have hdsum₇ : C₇.DistributesOverSums invMap :=
    (distributesOverSums_iff ..).mpr (Or.inr hdet₇)
  have hdprod₇ : C₇.DistributesOverProds invMap :=
    (distributesOverProds_iff ..).mpr (Or.inl ((isMultiplicative_iff _).mpr invMap_mul))
  set C₈ := C₇.mapCircuit invMap
  have hmap₈ := C₇.tractable_mapping hsm₇ hdec₇ invMap_zero hdsum₇ hdprod₇
  have hsm₈ : C₈.IsSmooth := hmap₈.1
  have hdec₈ : C₈.IsDecomposable := hmap₈.2.1
  have hb₈ : C₈.HasBoundedScopes := C₇.mapCircuit_hasBoundedScopes hb₇ invMap
  have huni₈ : C₈.IsUnivariate := C₇.mapCircuit_isUnivariate huni₇ invMap
  have hv₈ : C₈.vars = X := by rw [hmap₈.2.2.1, hv₇]
  have hscC_C : C.IsXSupportCompatible C X :=
    C.isXSupportCompatible_self_of_isXDeterministic hsm hdec hXsub hxdet
  have hscC₁_C : C₁.IsXSupportCompatible C X :=
    (C.aggCircuit_isXSupportCompatible C hdXY.symm hscC_C).symm
  have hscC₁_C₇ : C₁.IsXSupportCompatible C₇ X :=
    C.aggCircuit_isXSupportCompatible C₁ hdYZ_X hscC₁_C
  have hscC₁_C₈ : C₁.IsXSupportCompatible C₈ X :=
    C₇.mapCircuit_isXSupportCompatible C₁ invMap_zero hdsum₇ hdprod₇ hscC₁_C₇
  have hinter_C₈_C₁ : C₈.vars ∩ C₁.vars = X := by
    rw [hv₈, hv₁]; exact Finset.inter_eq_left.mpr Finset.subset_union_left
  have ⟨ι₈₁⟩ : Nonempty (C₈.XSupportIso C₁ (C₈.vars ∩ C₁.vars)) := by
    rw [hinter_C₈_C₁]; exact ((isXSupportCompatible_iff ..).mp hscC₁_C₈.symm).2.2.2.2.2
  set C₉ := C₈.prodScmpCircuit C₁ hsm₈ hsm₁ ι₈₁
  have hsm₉ : C₉.IsSmooth := C₈.prodScmpCircuit_isSmooth C₁ hsm₈ hsm₁ ι₈₁
  have hdec₉ : C₉.IsDecomposable := C₈.prodScmpCircuit_isDecomposable C₁ hsm₈ hdec₈ hsm₁ hdec₁ ι₈₁
  have huni₉ : C₉.IsUnivariate := C₈.prodScmpCircuit_isUnivariate C₁ hsm₈ hsm₁ ι₈₁ huni₈ huni₁
  have hv₉ : C₉.vars = X ∪ Z := by
    rw [C₈.prodScmpCircuit_vars, hv₈, hv₁]; ext v; simp only [Finset.mem_union]; tauto
  have hCZ : C.IsXCompatible C Z :=
    C.isXCompatible_of_subset C hreach hreach ((isCompatible_iff C C).mp
      ((isStructuredDecomposable_iff C).mp hsd)) (by rw [Finset.inter_self]; exact hZsub)
  have hC₁_C : C₁.IsXCompatible C Z := C.aggCircuit_isXCompatible C hdYZ hCZ
  have hC₉_C : C₉.IsXCompatible C Z :=
    C₈.prodScmpCircuit_isXCompatible_right C₁ C hsm₈ hdec₈ hb₈ hsm₁ hdec₁ ι₈₁
      (by rw [hv₈]; exact hdXZ.symm) hC₁_C
  have hvars_swap : C.vars = Z ∪ Y ∪ X := by
    rw [hvars]; ext v; simp only [Finset.mem_union]; tauto
  have hzxdet : C.IsXDeterministic (Z ∪ X) := by rwa [Finset.union_comm]
  obtain ⟨N₁₀, _, C₁₀, hsm₁₀, hdec₁₀, _, hv₁₀, hev₁₀, hE₁₀, hN₁₀, huni₁₀_fn, hcmp₁₀_fn⟩ :=
    C.causal_backdoor_linear hsm hdec hb hdYZ.symm hdXZ.symm hdXY.symm hvars_swap hxdet hzxdet
  have huni₁₀ : C₁₀.IsUnivariate := huni₁₀_fn huni
  have hC₁₀_C₉ : C₁₀.IsXCompatible C₉ Z := hcmp₁₀_fn C₉ hC₉_C.symm
  have hcmp₉₁₀ : C₉.IsCompatible C₁₀ := by
    rw [isCompatible_iff]
    have hinter : C₉.vars ∩ C₁₀.vars = Z := by
      rw [hv₉, hv₁₀]
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hX | hZ, hZ' | hY⟩
        · exact hZ'
        · exact (Finset.disjoint_left.mp hdXY hX hY).elim
        · exact hZ
        · exact hZ
      · intro hZ; exact ⟨Or.inr hZ, Or.inl hZ⟩
    rw [hinter]; exact hC₁₀_C₉.symm
  set C₁₁ := C₉.prodCmpCircuit C₁₀ hcmp₉₁₀ huni₉ huni₁₀
  have hsm₁₁ : C₁₁.IsSmooth := C₉.prodCmpCircuit_isSmooth C₁₀ hcmp₉₁₀ huni₉ huni₁₀
  have hdec₁₁ : C₁₁.IsDecomposable := C₉.prodCmpCircuit_isDecomposable C₁₀ hcmp₉₁₀ huni₉ huni₁₀
  have hb₁₁ : C₁₁.HasBoundedScopes := C₉.prodCmpCircuit_hasBoundedScopes C₁₀ hcmp₉₁₀ huni₉ huni₁₀
  have hv₁₁ : C₁₁.vars = X ∪ Y ∪ Z := by
    rw [C₉.prodCmpCircuit_vars, hv₉, hv₁₀]; ext v; simp only [Finset.mem_union]; tauto
  set C₁₂ := C₁₁.aggCircuit Z
  have hdXY_Z : Disjoint (X ∪ Y) Z := Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩
  have hagg₁₂ := C₁₁.tractable_aggregation hsm₁₁ hdec₁₁ (W := Z)
    (by rw [hv₁₁]; exact Finset.subset_union_right)
  refine ⟨ProdCmpVNode C₉ C₁₀, inferInstance, C₁₂, hagg₁₂.1, hagg₁₂.2.1,
    C₁₁.aggCircuit_hasBoundedScopes hb₁₁ Z,
    by rw [hagg₁₂.2.2.1, hv₁₁, Finset.union_sdiff_cancel_right hdXY_Z], ?_, ?_⟩
  · intro x₀
    rw [hagg₁₂.2.2.2.1 x₀]
    unfold frontdoorValue
    rw [aggFn_eq_sum, aggFn_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [evalRoot_eq, C₉.prodCmpCircuit_eval C₁₀ hcmp₉₁₀ huni₉ huni₁₀, C₉.prodCmpCircuit_root,
        prodCmpExpectedEval_pair, prodFn_eq, ← evalRoot_eq, ← evalRoot_eq,
        C₈.prodScmpCircuit_evalRoot, prodFn_eq, hmap₈.2.2.2.1, mapFn_eq, hagg₇.2.2.2.1,
        hev₁, hev₁₀]
    ring
  · have hNle : C.numNodes ≤ C.numEdges + 1 := C.numNodes_le_numEdges_add_one hreach
    have hE₈ : C₈.numEdges ≤ C.numEdges := by rw [hmap₈.2.2.2.2.1]; exact hagg₇.2.2.2.2.1
    have hN₈ : C₈.numNodes = C.numNodes := by rw [hmap₈.2.2.2.2.2, hagg₇.2.2.2.2.2]
    have hE₉ : C₉.numEdges ≤ 4 * C.numEdges + 2 := by
      have h : C₉.numEdges ≤ 3 * C₈.numEdges + C₁.numEdges + 2 :=
        C₈.prodScmpCircuit_numEdges_le C₁ hsm₈ hsm₁ ι₈₁
      dsimp only [C₁] at h
      omega
    have hN₉ : C₉.numNodes ≤ 4 * C.numEdges + 5 := by
      have h : C₉.numNodes ≤ 3 * C₈.numNodes + C₁.numNodes + 1 :=
        C₈.prodScmpCircuit_numNodes_le C₁ hsm₈ hsm₁ ι₈₁
      dsimp only [C₁] at h
      omega
    have hN₁₀' : C₁₀.numNodes ≤ 7 * C.numEdges + 9 := by omega
    have hE₁₁ : C₁₁.numEdges ≤ C₉.numEdges + C₁₀.numEdges + C₉.numEdges * C₁₀.numEdges +
        C₉.numEdges * C₁₀.numNodes + C₉.numNodes * C₁₀.numEdges + 2 * C₉.numNodes * C₁₀.numNodes :=
      C₉.prodCmpCircuit_numEdges_le C₁₀ hcmp₉₁₀ huni₉ huni₁₀
    have hE₁₂ : C₁₂.numEdges ≤ C₁₁.numEdges := hagg₁₂.2.2.2.2.1
    have hmul0 : C₉.numEdges * C₁₀.numEdges ≤ (4 * C.numEdges + 2) * (7 * C.numEdges + 4) :=
      Nat.mul_le_mul hE₉ hE₁₀
    have hmul1 : C₉.numEdges * C₁₀.numNodes ≤ (4 * C.numEdges + 2) * (7 * C.numEdges + 9) :=
      Nat.mul_le_mul hE₉ hN₁₀'
    have hmul2 : C₉.numNodes * C₁₀.numEdges ≤ (4 * C.numEdges + 5) * (7 * C.numEdges + 4) :=
      Nat.mul_le_mul hN₉ hE₁₀
    have hmul3 : C₉.numNodes * C₁₀.numNodes ≤ (4 * C.numEdges + 5) * (7 * C.numEdges + 9) :=
      Nat.mul_le_mul hN₉ hN₁₀'
    nlinarith

private noncomputable def causalWitnessCircuit : AlgCircuit (Fin 3) (fun _ ↦ Bool) ℝ≥0 (Fin 7) where
  kind
    | ⟨0, _⟩ => .input {0} (fun x ↦ if x 0 then (1 / 2 : ℝ≥0) else 0)
        (fun _ _ h ↦ by rw [h 0 (by simp)])
    | ⟨1, _⟩ => .input {0} (fun x ↦ if !x 0 then (1 / 2 : ℝ≥0) else 0)
        (fun _ _ h ↦ by rw [h 0 (by simp)])
    | ⟨2, _⟩ => .sum [⟨0, by omega⟩, ⟨1, by omega⟩] (by simp)
    | ⟨3, _⟩ => .input {1} (fun _ ↦ (1 / 2 : ℝ≥0)) (fun _ _ _ ↦ rfl)
    | ⟨4, _⟩ => .input {2} (fun _ ↦ (1 / 2 : ℝ≥0)) (fun _ _ _ ↦ rfl)
    | ⟨5, _⟩ => .prod ⟨2, by omega⟩ ⟨3, by omega⟩
    | ⟨6, _⟩ => .prod ⟨5, by omega⟩ ⟨4, by omega⟩
  rank u := u.1
  root := ⟨6, by omega⟩
  sum_lt u _ _ v hk hv := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 3 | 4 | 5 | 6 => cases hk
    | 2 =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> (dsimp only; omega)
  prod_lt u _ _ hk := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 => cases hk
    | 5 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    | 6 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- Unconditional non-degenerate witness showing that the joint hypotheses of causal Backdoor and
Frontdoor (and Theorem 7's probabilistic circuit hypotheses) are jointly satisfiable on a
non-trivial reachable 3-variable circuit with sum and product nodes (`numEdges > 0`, nonzero
`backdoorValue` and `frontdoorValue`). -/
theorem witness_causal_joint_hypotheses :
    ∃ (C : AlgCircuit (Fin 3) (fun _ ↦ Bool) ℝ≥0 (Fin 7)),
      C.IsReachable ∧ C.IsSmooth ∧ C.IsDecomposable ∧ C.IsStructuredDecomposable ∧
      C.IsUnivariate ∧ C.vars = ({0} : Finset (Fin 3)) ∪ {1} ∪ {2} ∧
      C.IsXDeterministic {0} ∧ C.IsXDeterministic {2} ∧ C.IsXDeterministic ({0} ∪ {2}) ∧
      0 < C.numEdges ∧
      backdoorValue ({0} : Finset (Fin 3)) {1} {2} C.evalRoot (fun _ ↦ true) ≠ 0 ∧
      frontdoorValue ({0} : Finset (Fin 3)) {1} {2} C.evalRoot (fun _ ↦ true) ≠ 0 := by
  let C := causalWitnessCircuit
  have hs0 : C.scope ⟨0, by omega⟩ = {0} := C.scope_input (u := ⟨0, by omega⟩) rfl
  have hs1 : C.scope ⟨1, by omega⟩ = {0} := C.scope_input (u := ⟨1, by omega⟩) rfl
  have hs2 : C.scope ⟨2, by omega⟩ = {0} := by
    rw [C.scope_sum (u := ⟨2, by omega⟩) (cs := [⟨0, by omega⟩, ⟨1, by omega⟩])
        (hne := by simp) rfl]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hs0, hs1]; decide
  have hs3 : C.scope ⟨3, by omega⟩ = {1} := C.scope_input (u := ⟨3, by omega⟩) rfl
  have hs4 : C.scope ⟨4, by omega⟩ = {2} := C.scope_input (u := ⟨4, by omega⟩) rfl
  have hs5 : C.scope ⟨5, by omega⟩ = {0, 1} := by
    rw [C.scope_prod (u := ⟨5, by omega⟩) (l := ⟨2, by omega⟩) (r := ⟨3, by omega⟩) rfl, hs2, hs3]
    rfl
  have hs6 : C.scope ⟨6, by omega⟩ = {0, 1, 2} := by
    rw [C.scope_prod (u := ⟨6, by omega⟩) (l := ⟨5, by omega⟩) (r := ⟨4, by omega⟩) rfl, hs5, hs4]
    decide
  have hv : C.vars = ({0} : Finset (Fin 3)) ∪ {1} ∪ {2} := by
    rw [vars_eq]; change C.scope ⟨6, by omega⟩ = _; rw [hs6]; decide
  have heRoot : ∀ x, C.evalRoot x = (1 / 8 : ℝ≥0) := fun x ↦ by
    rw [evalRoot_eq]; change C.eval ⟨6, by omega⟩ x = _
    rw [C.eval_prod (u := ⟨6, by omega⟩) (l := ⟨5, by omega⟩) (r := ⟨4, by omega⟩)
        rfl, C.eval_prod (u := ⟨5, by omega⟩) (l := ⟨2, by omega⟩) (r := ⟨3, by omega⟩) rfl,
        C.eval_sum (u := ⟨2, by omega⟩) (cs := [⟨0, by omega⟩, ⟨1, by omega⟩]) (hne := by simp) rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      C.eval_input (u := ⟨0, by omega⟩) rfl, C.eval_input (u := ⟨1, by omega⟩) rfl,
      C.eval_input (u := ⟨3, by omega⟩) rfl, C.eval_input (u := ⟨4, by omega⟩) rfl]
    cases x 0 <;> (ext; push_cast; norm_num)
  have hsm : C.IsSmooth := (isSmooth_iff C).mpr fun u _ _ hk v hv' w hw' ↦ by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 3 | 4 | 5 | 6 => cases hk
    | 2 =>
      cases hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv' hw'
      rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
      · rfl
      · rw [hs0, hs1]
      · rw [hs0, hs1]
      · rfl
  have hdec : C.IsDecomposable := (isDecomposable_iff C).mpr fun u _ _ hk ↦ by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 => cases hk
    | 5 => cases hk; rw [hs2, hs3]; decide
    | 6 => cases hk; rw [hs5, hs4]; decide
  have hxdet_of0 : ∀ X : Finset (Fin 3), (0 : Fin 3) ∈ X → C.IsXDeterministic X := fun X h0X ↦ by
    rw [isXDeterministic_iff]; intro u cs hne hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 3 | 4 | 5 | 6 => cases hk
    | 2 =>
      cases hk; right; intro i j hij y₁ y₂ hagree hne1
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · have heq0 : y₁ 0 = y₂ 0 := by
          apply hagree 0
          change (0 : Fin 3) ∈ C.scope ⟨0, by omega⟩ ∩ X
          exact Finset.mem_inter.mpr ⟨by rw [hs0]; simp, h0X⟩
        change C.eval ⟨0, by omega⟩ y₁ ≠ 0 at hne1
        change C.eval ⟨1, by omega⟩ y₂ = 0
        rw [C.eval_input (u := ⟨0, by omega⟩) rfl] at hne1
        rw [C.eval_input (u := ⟨1, by omega⟩) rfl, ← heq0]
        cases hy : y₁ 0 <;> simp_all
      · have heq0 : y₁ 0 = y₂ 0 := by
          apply hagree 0
          change (0 : Fin 3) ∈ C.scope ⟨1, by omega⟩ ∩ X
          exact Finset.mem_inter.mpr ⟨by rw [hs1]; simp, h0X⟩
        change C.eval ⟨1, by omega⟩ y₁ ≠ 0 at hne1
        change C.eval ⟨0, by omega⟩ y₂ = 0
        rw [C.eval_input (u := ⟨1, by omega⟩) rfl] at hne1
        rw [C.eval_input (u := ⟨0, by omega⟩) rfl, ← heq0]
        cases hy : y₁ 0 <;> simp_all
      · exact (hij rfl).elim
  have hagg_const : ∀ (W : Finset (Fin 3)) (c : ℝ≥0) (x : Fin 3 → Bool),
      aggFn (fun _ ↦ c) W x = (2 ^ W.card : ℕ) * c := fun W c x ↦ by
    rw [aggFn_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_coe, Fintype.card_bool, nsmul_eq_mul]
  refine ⟨C, ?_, hsm, hdec, ?_, ?_, hv, hxdet_of0 {0} (by simp), ?_,
    hxdet_of0 ({0} ∪ {2}) (by simp), ?_, ?_, ?_⟩
  · rw [isReachable_iff]; intro u
    have r6 : C.Reachable ⟨6, by omega⟩ := Reachable.root
    have r5 : C.Reachable ⟨5, by omega⟩ := Reachable.prod_left r6 rfl
    have r2 : C.Reachable ⟨2, by omega⟩ := Reachable.prod_left r5 rfl
    rcases u with ⟨u, hu⟩
    match u with
    | 0 => exact Reachable.sum r2 rfl (by simp)
    | 1 => exact Reachable.sum r2 rfl (by simp)
    | 2 => exact r2
    | 3 => exact Reachable.prod_right r5 rfl
    | 4 => exact Reachable.prod_right r6 rfl
    | 5 => exact r5
    | 6 => exact r6
  · rw [isStructuredDecomposable_iff, isCompatible_iff, isXCompatible_iff]
    refine ⟨hsm, hdec, hsm, hdec, Finset.Subset.rfl, ?_⟩
    intro u l r hk _ u' l' r' hk' _ hsc
    rw [Finset.inter_self] at hsc
    have hprodC : ∀ v x y, C.kind v = .prod x y →
        (v = ⟨5, by omega⟩ ∧ x = ⟨2, by omega⟩ ∧ y = ⟨3, by omega⟩) ∨
        (v = ⟨6, by omega⟩ ∧ x = ⟨5, by omega⟩ ∧ y = ⟨4, by omega⟩) := fun v x y hkv ↦ by
      rcases v with ⟨v, hv'⟩
      match v with
      | 0 | 1 | 2 | 3 | 4 => cases hkv
      | 5 => cases hkv; exact Or.inl ⟨rfl, rfl, rfl⟩
      | 6 => cases hkv; exact Or.inr ⟨rfl, rfl, rfl⟩
    rcases hprodC u l r hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hprodC u' l' r' hk' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [hs5, hs6, hv] at hsc; exfalso; revert hsc; decide
    · rw [hs6, hs5, hv] at hsc; exfalso; revert hsc; decide
    · exact ⟨rfl, rfl⟩
  · rw [isUnivariate_iff]; intro u _ _ _ hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 3 | 4 => cases hk; simp
    | 2 | 5 | 6 => cases hk
  · rw [isXDeterministic_iff]; intro u cs hne hk
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 | 3 | 4 | 5 | 6 => cases hk
    | 2 => left; rw [hs2]; decide
  · rw [numEdges_eq]
    have hpos : 0 < C.outDegree ⟨6, by omega⟩ := by
      rw [C.outDegree_prod (u := ⟨6, by omega⟩) rfl]; omega
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := C.outDegree) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  · unfold backdoorValue
    have hfun : (fun x ↦ aggFn C.evalRoot ({0} ∪ {1}) x * C.evalRoot x *
        invMap (aggFn C.evalRoot {1} x)) = fun _ ↦ (1 / 4 : ℝ≥0) := by
      funext x
      have hf : C.evalRoot = fun _ ↦ (1 / 8 : ℝ≥0) := funext heRoot
      rw [hf, hagg_const, hagg_const, invMap_eq_inv]
      have hc1 : ({0} ∪ {1} : Finset (Fin 3)).card = 2 := by decide
      have hc2 : ({1} : Finset (Fin 3)).card = 1 := by decide
      rw [hc1, hc2]; ext; push_cast; norm_num
    rw [hfun, hagg_const]
    have hc : ({2} : Finset (Fin 3)).card = 1 := by decide
    rw [hc]; intro h; have := congrArg NNReal.toReal h; push_cast at this; linarith
  · unfold frontdoorValue backdoorValue
    have hbd : (fun x ↦ aggFn (fun y ↦ aggFn C.evalRoot ({2} ∪ {1}) y * C.evalRoot y *
        invMap (aggFn C.evalRoot {1} y)) {0} x) = fun _ ↦ (1 / 2 : ℝ≥0) := by
      funext x
      have hf : C.evalRoot = fun _ ↦ (1 / 8 : ℝ≥0) := funext heRoot
      have hin : (fun y ↦ aggFn (fun _ : Fin 3 → Bool ↦ (1 / 8 : ℝ≥0)) ({2} ∪ {1}) y *
          (1 / 8 : ℝ≥0) * invMap (aggFn (fun _ : Fin 3 → Bool ↦ (1 / 8 : ℝ≥0)) {1} y)) =
          fun _ ↦ (1 / 4 : ℝ≥0) := by
        funext y; rw [hagg_const, hagg_const, invMap_eq_inv]
        have hc1 : ({2} ∪ {1} : Finset (Fin 3)).card = 2 := by decide
        have hc2 : ({1} : Finset (Fin 3)).card = 1 := by decide
        rw [hc1, hc2]; ext; push_cast; norm_num
      rw [hf, hin, hagg_const]
      have hc : ({0} : Finset (Fin 3)).card = 1 := by decide
      rw [hc]; ext; push_cast; norm_num
    have hfun : (fun x ↦ aggFn C.evalRoot {1} x * invMap (aggFn C.evalRoot ({1} ∪ {2}) x) *
        aggFn (fun y ↦ aggFn C.evalRoot ({2} ∪ {1}) y * C.evalRoot y *
          invMap (aggFn C.evalRoot {1} y)) {0} x) = fun _ ↦ (1 / 4 : ℝ≥0) := by
      funext x
      have hbdx := congrFun hbd x
      rw [hbdx]
      have hf : C.evalRoot = fun _ ↦ (1 / 8 : ℝ≥0) := funext heRoot
      rw [hf, hagg_const, hagg_const, invMap_eq_inv]
      have hc1 : ({1} : Finset (Fin 3)).card = 1 := by decide
      have hc2 : ({1} ∪ {2} : Finset (Fin 3)).card = 2 := by decide
      rw [hc1, hc2]; ext; push_cast; norm_num
    rw [hfun, hagg_const]
    have hc : ({2} : Finset (Fin 3)).card = 1 := by decide
    rw [hc]; intro h; have := congrArg NNReal.toReal h; push_cast at this; linarith

end AlgCircuit

end Papers.arxiv_2412_05481
