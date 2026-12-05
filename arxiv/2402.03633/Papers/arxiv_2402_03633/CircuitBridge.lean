module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import CslibFrontier.Probability.StatisticalDistance
public import Papers.arxiv_2402_03633.Defs

import CslibFrontier.Computability.Circuit.FullArithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic-to-Boolean Circuit Bridge and Non-Uniform Reductions

Establishes the full-binary-basis (`ZMod 2`) to De Morgan (`Bool`) circuit simulation bridge
(`boolean_simulatesWithCost_fullTwo`, `complexity_boolean_of_fullTwo_zmod2`), the
`CircuitIndistinguishable` equivalence, postprocessing, coin-fixing, and hybrid calculus, and the
`ℓ`-sample matrix LPN hybrid reduction from 1-sample LPN
(`matrixLpn_indistinguishable_of_isLPNPolyHard`).
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2402_03633

/-! ### Full-Binary-Basis (`ZMod 2`) to De Morgan (`Bool`) Circuit Simulation Bridge -/

/-- Conjugation of `fullInterpretation (k := 2)` from `ZMod 2` onto `Bool` via
`Cslib.BitString.bitEquiv`. -/
def zmod2FullOnBool :
    Cslib.Circuits.Interpretation
      (Cslib.Circuits.fullSignature (Carrier := ZMod 2) 2) Bool :=
  fun op args ↦
    Cslib.BitString.bitEquiv
      (Cslib.Circuits.fullInterpretation (k := 2) op (Cslib.BitString.bitEquiv.symm ∘ args))

/-- `Cslib.BitString.bitEquiv` is a circuit homomorphism from `fullInterpretation (k := 2)` on
`ZMod 2` to `zmod2FullOnBool` on `Bool`. -/
def bitEquivHomomorphism :
    Cslib.Circuits.Homomorphism
      (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
      zmod2FullOnBool where
  map := Cslib.BitString.bitEquiv
  homomorphic op input := by
    simp only [zmod2FullOnBool]
    congr 2
    funext i
    exact (Cslib.BitString.bitEquiv.symm_apply_apply (input i)).symm

/-- Every primitive operation in `fullInterpretation (k := 2)` on `Bool` can be simulated by a
De Morgan Boolean circuit of at most `25` gates. -/
theorem boolean_simulatesWithCost_fullTwo :
    Cslib.Circuits.Boolean.interpretation.SimulatesWithCost
      (Cslib.Circuits.fullInterpretation (Carrier := Bool) (k := 2)) (fun _ ↦ 25) := by
  intro op
  cases op with
  | con value =>
    obtain ⟨c, hc, hsize⟩ :=
      (Cslib.Circuits.Synthesis.of_forall_eq_const
        (s := Cslib.Circuits.inputs 0) value (fun _ ↦ rfl)).exists_circuit
    exact ⟨c, hc, hsize.trans (by dsimp only; decide)⟩
  | fn g =>
    obtain ⟨c, hc, hsize⟩ := (Cslib.Circuits.Synthesis.selected id g).exists_circuit
    exact ⟨c, hc, hsize⟩

/-- `Boolean.interpretation` simulates `zmod2FullOnBool` with at most `25` gates per operation. -/
theorem boolean_simulatesWithCost_zmod2FullOnBool :
    Cslib.Circuits.Boolean.interpretation.SimulatesWithCost zmod2FullOnBool (fun _ ↦ 25) := by
  intro op
  cases op with
  | con value =>
    obtain ⟨c, hc, hsize⟩ :=
      (Cslib.Circuits.Synthesis.of_forall_eq_const
        (s := Cslib.Circuits.inputs 0) (Cslib.BitString.bitEquiv value)
        (fun _ ↦ rfl)).exists_circuit
    exact ⟨c, hc, hsize.trans (by dsimp only; decide)⟩
  | fn g =>
    obtain ⟨c, hc, hsize⟩ :=
      (Cslib.Circuits.Synthesis.selected id (zmod2FullOnBool (.fn g))).exists_circuit
    exact ⟨c, hc, hsize⟩

/-- **Algebraic-to-Boolean Circuit Bridge**: any family `F : Fin M → (Fin N → ZMod 2) → ZMod 2`
synthesized in `fullInterpretation (k := 2)` over `ZMod 2` with gate cost `cost` has multi-output
De Morgan Boolean circuit complexity at most `25 * cost`. -/
theorem complexity_boolean_of_fullTwo_zmod2 {N M cost : ℕ}
    {F : Fin M → (Fin N → ZMod 2) → ZMod 2}
    (h : Cslib.Circuits.Synthesis
      (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
      (Cslib.Circuits.inputs N) (Set.range F) cost) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun (x : Fin N → Bool) (j : Fin M) ↦
        Cslib.BitString.bitEquiv (F j (Cslib.BitString.bitEquiv.symm ∘ x))) ≤
      25 * cost := by
  obtain ⟨c, hc, hsize⟩ := h.exists_circuit_outputs
  obtain ⟨d, hd_eval, hd_size⟩ := c.exists_simulation_le boolean_simulatesWithCost_zmod2FullOnBool
  have hd_comp :
      d.Computes Cslib.Circuits.Boolean.interpretation
        (fun (x : Fin N → Bool) (j : Fin M) ↦
          Cslib.BitString.bitEquiv (F j (Cslib.BitString.bitEquiv.symm ∘ x))) := by
    intro x
    rw [congrFun hd_eval x]
    have hhom := c.map_eval bitEquivHomomorphism (Cslib.BitString.bitEquiv.symm ∘ x)
    have hx : (bitEquivHomomorphism.map ∘ (Cslib.BitString.bitEquiv.symm ∘ x)) = x := by
      funext i
      exact Cslib.BitString.bitEquiv.apply_symm_apply (x i)
    rw [hx] at hhom
    rw [← hhom, hc (Cslib.BitString.bitEquiv.symm ∘ x)]
    rfl
  exact (Cslib.Circuits.complexity_le_of_computes d hd_comp).trans
    (hd_size.trans (Nat.mul_le_mul_left 25 hsize))

/-- Padding the uniform random seed of `IsCircuitSampleableMatrixDist` from `r₁` to `r₂ ≥ r₁` bits
by reading the first `r₁` input wires preserves circuit complexity. -/
theorem isCircuitSampleableMatrixDist_pad_seed {n m r₁ r₂ s : ℕ}
    {M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))}
    (hM : InformationTheory.IsCircuitSampleableMatrixDist M r₁ s) (hr : r₁ ≤ r₂) :
    InformationTheory.IsCircuitSampleableMatrixDist M r₂ s := by
  obtain ⟨f, hf, hmap⟩ := hM
  let proj : (Fin r₂ → Bool) → (Fin r₁ → Bool) := fun ω ↦ ω ∘ Fin.castLE hr
  refine ⟨fun ω ↦ f (proj ω), ?_, ?_⟩
  · have hcomp :=
      Cslib.Circuits.complexity_comp_le (I := Cslib.Circuits.Boolean.interpretation) proj f
    have hwir : Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation proj = 0 :=
      Cslib.Circuits.complexity_wiring (Fin.castLE hr)
    exact hcomp.trans (by omega)
  · -- `proj` pushes `uniformOfFintype (Fin r₂ → Bool)` to `uniformOfFintype (Fin r₁ → Bool)`
    have hunif :
        (PMF.uniformOfFintype (Fin r₂ → Bool)).map proj =
          PMF.uniformOfFintype (Fin r₁ → Bool) := by
      ext u
      rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
      let Rest := Fin (r₂ - r₁) → Bool
      let splitEquiv : (Fin r₂ → Bool) ≃ ((Fin r₁ → Bool) × Rest) :=
        { toFun := fun ω ↦ (proj ω, fun j ↦ ω ⟨r₁ + j.1, by omega⟩)
          invFun := fun p i ↦
            if h : i.1 < r₁ then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - r₁, by omega⟩
          left_inv := fun ω ↦ by
            ext i
            dsimp only [proj, Function.comp_apply, Fin.castLE]
            split_ifs with h
            · rfl
            · congr 1; ext; dsimp; omega
          right_inv := fun ⟨v, rest⟩ ↦ by
            apply Prod.ext
            · ext i; simp [proj, i.2]
            · ext j
              have hnot : ¬ (r₁ + j.1 < r₁) := by omega
              simp only [hnot, ↓reduceDIte]
              congr 1; ext; dsimp; omega }
      have hcard_hit : ∀ [DecidablePred fun ω : Fin r₂ → Bool ↦ u = proj ω],
          (Finset.univ.filter fun ω : Fin r₂ → Bool ↦ u = proj ω).card =
            Fintype.card Rest := by
        intro _
        let hitEquiv : {ω : Fin r₂ → Bool // ω ∈ Finset.univ.filter fun ω ↦ u = proj ω} ≃ Rest :=
          { toFun := fun ⟨ω, _⟩ ↦ (splitEquiv ω).2
            invFun := fun rest ↦
              ⟨splitEquiv.symm (u, rest), by
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                have h1 := congrArg Prod.fst (splitEquiv.apply_symm_apply (u, rest))
                exact h1.symm⟩
            left_inv := fun ⟨ω, hω⟩ ↦ by
              apply Subtype.ext
              dsimp only
              have hu : (splitEquiv ω).1 = u := (Finset.mem_filter.mp hω).2.symm
              have hpair : (u, (splitEquiv ω).2) = splitEquiv ω := Prod.ext hu.symm rfl
              rw [hpair]
              exact splitEquiv.symm_apply_apply ω
            right_inv := fun rest ↦ congrArg Prod.snd (splitEquiv.apply_symm_apply (u, rest)) }
        exact (Fintype.card_coe _).symm.trans (Fintype.card_congr hitEquiv)
      simp only [PMF.uniformOfFintype_apply, ← Finset.sum_filter, Finset.sum_const,
        hcard_hit, nsmul_eq_mul]
      have htot :
          Fintype.card (Fin r₂ → Bool) = Fintype.card (Fin r₁ → Bool) * Fintype.card Rest := by
        simpa [Fintype.card_prod] using Fintype.card_congr splitEquiv
      rw [htot, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
      rw [mul_comm (Fintype.card (Fin r₁ → Bool) : ℝ≥0∞)⁻¹, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    rw [hmap, ← hunif, PMF.map_comp]
    rfl

/-! ### Non-Uniform Circuit Indistinguishability Calculus -/

private lemma pmf_bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a ↦ q.map (f a)) = q.bind fun b ↦ p.map (fun a ↦ f a b) := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm p q (fun a b ↦ PMF.pure (f a b))

theorem CircuitIndistinguishable.refl (len : ℕ → ℕ)
    (X : (sec : ℕ) → PMF (Fin (len sec) → Bool)) :
    CircuitIndistinguishable len X X :=
  Cslib.Crypto.Game.Indistinguishable.refl _ _

theorem CircuitIndistinguishable.symm {len : ℕ → ℕ}
    {X Y : (sec : ℕ) → PMF (Fin (len sec) → Bool)}
    (h : CircuitIndistinguishable len X Y) :
    CircuitIndistinguishable len Y X :=
  Cslib.Crypto.Game.Indistinguishable.symm h

theorem CircuitIndistinguishable.trans {len : ℕ → ℕ}
    {X Y Z : (sec : ℕ) → PMF (Fin (len sec) → Bool)}
    (hXY : CircuitIndistinguishable len X Y)
    (hYZ : CircuitIndistinguishable len Y Z) :
    CircuitIndistinguishable len X Z :=
  Cslib.Crypto.Game.Indistinguishable.trans hXY hYZ

/-- Deterministic polynomial-size De Morgan circuit postprocessing preserves
`CircuitIndistinguishable`. -/
theorem CircuitIndistinguishable.map {len₁ len₂ : ℕ → ℕ}
    {X Y : (sec : ℕ) → PMF (Fin (len₁ sec) → Bool)}
    (h : CircuitIndistinguishable len₁ X Y)
    (f : (sec : ℕ) → (Fin (len₁ sec) → Bool) → (Fin (len₂ sec) → Bool))
    (hf : Cslib.PolynomiallyBounded (fun sec ↦
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (f sec))) :
    CircuitIndistinguishable len₂
      (fun sec ↦ (X sec).map (f sec))
      (fun sec ↦ (Y sec).map (f sec)) := by
  intro D hD
  have hadm :
      Cslib.PolynomiallyBounded (fun sec ↦
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single (D sec ∘ f sec))) := by
    refine (hf.add hD).mono_of_le fun sec ↦ ?_
    exact Cslib.Circuits.complexity_comp_le (f sec) (Cslib.Circuits.single (D sec))
  simpa only [PMF.map_comp] using h (fun sec ↦ D sec ∘ f sec) hadm

/-- **Coin-Fixing Randomized Postprocessing**: if `X ≈_c Y`, `Z sec : PMF (α sec)` is any
distribution over a finite nonempty randomness type `α sec`, and for every `z : α sec` the map
`g sec z` has De Morgan circuit complexity at most `B sec` (`PolynomiallyBounded B`), then
`x ← X sec; z ← Z sec; return g sec z x` is `CircuitIndistinguishable` from
`y ← Y sec; z ← Z sec; return g sec z y`. -/
theorem CircuitIndistinguishable.bind_fintype {len₁ len₂ : ℕ → ℕ}
    {α : ℕ → Type*} [∀ sec, Finite (α sec)] [∀ sec, Nonempty (α sec)]
    {X Y : (sec : ℕ) → PMF (Fin (len₁ sec) → Bool)}
    (h : CircuitIndistinguishable len₁ X Y)
    (Z : (sec : ℕ) → PMF (α sec))
    (g : (sec : ℕ) → α sec → (Fin (len₁ sec) → Bool) → (Fin (len₂ sec) → Bool))
    {B : ℕ → ℕ} (hB : Cslib.PolynomiallyBounded B)
    (hg : ∀ sec (z : α sec),
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (g sec z) ≤ B sec) :
    CircuitIndistinguishable len₂
      (fun sec ↦ (X sec).bind fun x ↦ (Z sec).map fun z ↦ g sec z x)
      (fun sec ↦ (Y sec).bind fun y ↦ (Z sec).map fun z ↦ g sec z y) := by
  intro D hD
  let advAt (sec : ℕ) (z : α sec) : ℝ≥0 :=
    Cslib.Crypto.Game.advantage
      ((X sec).map (D sec ∘ g sec z))
      ((Y sec).map (D sec ∘ g sec z))
  have hex_max : ∀ sec, ∃ zStar : α sec, ∀ z : α sec, advAt sec z ≤ advAt sec zStar := by
    intro sec
    let _ := Fintype.ofFinite (α sec)
    obtain ⟨zStar, -, hz⟩ := Finset.exists_max_image Finset.univ (advAt sec) Finset.univ_nonempty
    exact ⟨zStar, fun z ↦ hz z (Finset.mem_univ z)⟩
  choose zStar hzStar using hex_max
  have hadm :
      Cslib.PolynomiallyBounded (fun sec ↦
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single (D sec ∘ g sec (zStar sec)))) := by
    refine (hB.add hD).mono_of_le fun sec ↦ ?_
    exact (Cslib.Circuits.complexity_comp_le (g sec (zStar sec))
      (Cslib.Circuits.single (D sec))).trans (Nat.add_le_add_right (hg sec (zStar sec)) _)
  have hneg := h (fun sec ↦ D sec ∘ g sec (zStar sec)) hadm
  refine Cslib.Crypto.negligible_of_le hneg fun sec ↦ ?_
  have hswapX :
      ((X sec).bind fun x ↦ (Z sec).map fun z ↦ g sec z x).map (D sec) =
        (Z sec).bind fun z ↦ (X sec).map (D sec ∘ g sec z) := by
    rw [PMF.map_bind]
    simp only [PMF.map_comp]
    exact pmf_bind_map_comm (X sec) (Z sec) (fun x z ↦ (D sec ∘ g sec z) x)
  have hswapY :
      ((Y sec).bind fun y ↦ (Z sec).map fun z ↦ g sec z y).map (D sec) =
        (Z sec).bind fun z ↦ (Y sec).map (D sec ∘ g sec z) := by
    rw [PMF.map_bind]
    simp only [PMF.map_comp]
    exact pmf_bind_map_comm (Y sec) (Z sec) (fun y z ↦ (D sec ∘ g sec z) y)
  change Cslib.Crypto.Game.advantage
      (((X sec).bind fun x ↦ (Z sec).map fun z ↦ g sec z x).map (D sec))
      (((Y sec).bind fun y ↦ (Z sec).map fun z ↦ g sec z y).map (D sec)) ≤
    Cslib.Crypto.Game.advantage
      ((X sec).map (D sec ∘ g sec (zStar sec)))
      ((Y sec).map (D sec ∘ g sec (zStar sec)))
  rw [hswapX, hswapY]
  exact Cslib.Crypto.Game.advantage_bind_le_nnreal (Z sec) _ _ (hzStar sec)

/-! ### Explicit Gate Budgets for Linear Maps over `ZMod 2` and LPN Reductions -/

/-- For fixed `s : Fin r → ZMod 2` and `e : Fin m → ZMod 2`, the LPN postprocessing map
`A ↦ (A, s ᵥ* A + e)` on bit-encoded `r × m` matrices has De Morgan circuit complexity at most
`25 * (m * (2 * r + 3))`. -/
theorem complexity_lpnPostprocess_le (r m : ℕ) (s : Fin r → ZMod 2) (e : Fin m → ZMod 2) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun (aBits : Fin (r * m) → Bool) ↦
        let A := (matBitsEquiv r m).symm aBits
        lpnBitsEquiv r m (A, s ᵥ* A + e)) ≤
      25 * (m * (2 * r + 3)) := by
  let F : Fin (r * m + m) → (Fin (r * m) → ZMod 2) → ZMod 2 := fun out a ↦
    match finSumFinEquiv.symm out with
    | Sum.inl idx => a idx
    | Sum.inr j => (∑ i : Fin r, s i * a (finProdFinEquiv (i, j))) + e j
  have hsynth :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        (Cslib.Circuits.inputs (r * m)) (Set.range F) (m * (2 * r + 3)) := by
    let cost : Fin (r * m + m) → ℕ := fun out ↦
      match finSumFinEquiv.symm out with
      | Sum.inl _ => 0
      | Sum.inr _ => 2 * r + 3
    refine (Cslib.Circuits.Synthesis.family F cost ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · intro out
      rcases h : finSumFinEquiv.symm out with idx | j
      · simp only [F, cost, h]
        exact Cslib.Circuits.Synthesis.of_mem ⟨idx, rfl⟩
      · simp only [F, cost, h]
        have hconst : ∀ i : Fin r,
            Cslib.Circuits.Synthesis
              (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
              (Cslib.Circuits.inputs (r * m))
              {fun a : Fin (r * m) → ZMod 2 ↦ s i * a (finProdFinEquiv (i, j))} 1 := fun i ↦
          Cslib.Circuits.Synthesis.full_unary (s i * ·) ⟨finProdFinEquiv (i, j), rfl⟩
        have hfam := Cslib.Circuits.Synthesis.family
          (fun i : Fin r ↦ fun a : Fin (r * m) → ZMod 2 ↦ s i * a (finProdFinEquiv (i, j)))
          (fun _ ↦ 1) hconst
        have hsum := Cslib.Circuits.Synthesis.full_sum
          (s := Cslib.Circuits.inputs (r * m) ∪
            Set.range fun i : Fin r ↦ fun a : Fin (r * m) → ZMod 2 ↦
              s i * a (finProdFinEquiv (i, j)))
          Finset.univ
          (fun i a ↦ s i * a (finProdFinEquiv (i, j)))
          (fun i _ ↦ Set.mem_union_right _ ⟨i, rfl⟩)
        have hcomb := hfam.trans hsum
        have hadd := hcomb.trans (Cslib.Circuits.Synthesis.full_unary (· + e j)
          (Set.mem_union_right _ rfl))
        refine hadd.mono Set.Subset.rfl Set.Subset.rfl ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
    · have hsum_eq :
          (∑ out : Fin (r * m + m), cost out) =
            (∑ idx : Fin (r * m), cost (finSumFinEquiv (Sum.inl idx))) +
              ∑ j : Fin m, cost (finSumFinEquiv (Sum.inr j)) := by
        rw [← Equiv.sum_comp finSumFinEquiv cost, Fintype.sum_sum_type]
      rw [hsum_eq]
      simp [cost]
  have hbridge := complexity_boolean_of_fullTwo_zmod2 hsynth
  refine (le_of_eq ?_).trans hbridge
  congr 1
  funext aBits out
  dsimp only [F]
  rcases h : finSumFinEquiv.symm out with idx | j
  · have hout : out = finSumFinEquiv (Sum.inl idx) := ((Equiv.eq_symm_apply _).mp h.symm).symm
    subst hout
    simp
  · have hout : out = finSumFinEquiv (Sum.inr j) := ((Equiv.eq_symm_apply _).mp h.symm).symm
    subst hout
    simp [Matrix.vecMul, dotProduct]

/-- Indistinguishability of matrix ensembles `M₁ ≈_c M₂` implies indistinguishability of their LPN
sample distributions `(A, s ᵥ* A + e)`. -/
theorem lpnSample_indistinguishable_of_matrix_indistinguishable
    {rDim m : ℕ → ℕ}
    (hr_poly : Cslib.PolynomiallyBounded rDim)
    (hm_poly : Cslib.PolynomiallyBounded m)
    {M₁ M₂ : (sec : ℕ) → PMF (Matrix (Fin (rDim sec)) (Fin (m sec)) (ZMod 2))}
    {ε : ℕ → ℝ} {hε0 : ∀ sec, 0 ≤ ε sec} {hε1 : ∀ sec, ε sec ≤ 1}
    (hM : CircuitIndistinguishable (fun sec ↦ rDim sec * m sec)
      (fun sec ↦ (M₁ sec).map (matBitsEquiv (rDim sec) (m sec)))
      (fun sec ↦ (M₂ sec).map (matBitsEquiv (rDim sec) (m sec)))) :
    CircuitIndistinguishable (fun sec ↦ rDim sec * m sec + m sec)
      (fun sec ↦ (lpnSamplePMF (M₁ sec) (ε sec) (hε0 sec) (hε1 sec)).map
        (lpnBitsEquiv (rDim sec) (m sec)))
      (fun sec ↦ (lpnSamplePMF (M₂ sec) (ε sec) (hε0 sec) (hε1 sec)).map
        (lpnBitsEquiv (rDim sec) (m sec))) := by
  let Z (sec : ℕ) : PMF ((Fin (rDim sec) → ZMod 2) × (Fin (m sec) → ZMod 2)) :=
    (PMF.uniformOfFintype (Fin (rDim sec) → ZMod 2)).bind fun s ↦
      (vecBernoulliPMF (ZMod 2) (Fin (m sec)) (ε sec) (hε0 sec) (hε1 sec)).map fun e ↦ (s, e)
  let g (sec : ℕ) (se : (Fin (rDim sec) → ZMod 2) × (Fin (m sec) → ZMod 2))
      (aBits : Fin (rDim sec * m sec) → Bool) : Fin (rDim sec * m sec + m sec) → Bool :=
    let A := (matBitsEquiv (rDim sec) (m sec)).symm aBits
    lpnBitsEquiv (rDim sec) (m sec) (A, se.1 ᵥ* A + se.2)
  have hB : Cslib.PolynomiallyBounded (fun sec ↦ 25 * (m sec * (2 * rDim sec + 3))) := by
    fun_prop
  have hbind := hM.bind_fintype Z g hB (fun sec se ↦
    complexity_lpnPostprocess_le (rDim sec) (m sec) se.1 se.2)
  have hrew : ∀ (sec : ℕ) (M : PMF (Matrix (Fin (rDim sec)) (Fin (m sec)) (ZMod 2))),
      ((M.map (matBitsEquiv (rDim sec) (m sec))).bind fun aBits ↦
        (Z sec).map fun se ↦ g sec se aBits) =
      (lpnSamplePMF M (ε sec) (hε0 sec) (hε1 sec)).map (lpnBitsEquiv (rDim sec) (m sec)) := by
    intro sec M
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, lpnSamplePMF_eq, Z, g, Function.comp_def,
      Equiv.symm_apply_apply]
  simpa only [hrew] using hbind

/-- Indistinguishability of matrix ensembles `M₁ ≈_c M₂` implies indistinguishability of their
uniform-target LPN distributions `(A, u)`. -/
theorem lpnUniform_indistinguishable_of_matrix_indistinguishable
    {rDim m : ℕ → ℕ}
    (hr_poly : Cslib.PolynomiallyBounded rDim)
    (hm_poly : Cslib.PolynomiallyBounded m)
    {M₁ M₂ : (sec : ℕ) → PMF (Matrix (Fin (rDim sec)) (Fin (m sec)) (ZMod 2))}
    (hM : CircuitIndistinguishable (fun sec ↦ rDim sec * m sec)
      (fun sec ↦ (M₁ sec).map (matBitsEquiv (rDim sec) (m sec)))
      (fun sec ↦ (M₂ sec).map (matBitsEquiv (rDim sec) (m sec)))) :
    CircuitIndistinguishable (fun sec ↦ rDim sec * m sec + m sec)
      (fun sec ↦ (lpnUniformPMF (M₁ sec)).map (lpnBitsEquiv (rDim sec) (m sec)))
      (fun sec ↦ (lpnUniformPMF (M₂ sec)).map (lpnBitsEquiv (rDim sec) (m sec))) := by
  let Z (sec : ℕ) : PMF (Fin (m sec) → ZMod 2) := PMF.uniformOfFintype (Fin (m sec) → ZMod 2)
  let g (sec : ℕ) (u : Fin (m sec) → ZMod 2)
      (aBits : Fin (rDim sec * m sec) → Bool) : Fin (rDim sec * m sec + m sec) → Bool :=
    let A := (matBitsEquiv (rDim sec) (m sec)).symm aBits
    lpnBitsEquiv (rDim sec) (m sec) (A, (0 : Fin (rDim sec) → ZMod 2) ᵥ* A + u)
  have hB : Cslib.PolynomiallyBounded (fun sec ↦ 25 * (m sec * (2 * rDim sec + 3))) := by
    fun_prop
  have hbind := hM.bind_fintype Z g hB (fun sec u ↦
    complexity_lpnPostprocess_le (rDim sec) (m sec) 0 u)
  have hrew : ∀ (sec : ℕ) (M : PMF (Matrix (Fin (rDim sec)) (Fin (m sec)) (ZMod 2))),
      ((M.map (matBitsEquiv (rDim sec) (m sec))).bind fun aBits ↦
        (Z sec).map fun u ↦ g sec u aBits) =
      (lpnUniformPMF M).map (lpnBitsEquiv (rDim sec) (m sec)) := by
    intro sec M
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, lpnUniformPMF_eq, Z, g, Function.comp_def,
      Equiv.symm_apply_apply, Matrix.zero_vecMul, zero_add]
  simpa only [hrew] using hbind

/-! ### Multi-Sample (`ℓ`-Row) Matrix LPN from Single-Sample LPN -/

/-- `ℓ`-row matrix LPN sample distribution `(A, S * A + E)` where `A ← M`,
`S ← Unif(𝔽₂^{ℓ × r})`, and `E ← Ber(ε)^{ℓ × m}` (`6-LTDF.tex:60-61`). -/
noncomputable def matrixLpnSamplePMF {ℓ r m : ℕ}
    (M : PMF (Matrix (Fin r) (Fin m) (ZMod 2)))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF (Matrix (Fin r) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2)) :=
  M.bind fun A ↦
    (PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin r) (ZMod 2))).bind fun S ↦
      (matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).map fun E ↦
        (A, S * A + E)

/-- Monadic bind decomposition of `matrixLpnSamplePMF`. -/
theorem matrixLpnSamplePMF_eq {ℓ r m : ℕ}
    (M : PMF (Matrix (Fin r) (Fin m) (ZMod 2)))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    matrixLpnSamplePMF (ℓ := ℓ) M ε hε0 hε1 =
      M.bind fun A ↦
        (PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin r) (ZMod 2))).bind fun S ↦
          (matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).map fun E ↦ (A, S * A + E) := by rfl

/-- `ℓ`-row uniform-target matrix LPN distribution `(A, U)` where `A ← M` and
`U ← Unif(𝔽₂^{ℓ × m})`. -/
noncomputable def matrixLpnUniformPMF {ℓ r m : ℕ}
    (M : PMF (Matrix (Fin r) (Fin m) (ZMod 2))) :
    PMF (Matrix (Fin r) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2)) :=
  M.bind fun A ↦
    (PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin m) (ZMod 2))).map fun U ↦ (A, U)

/-- Monadic bind decomposition of `matrixLpnUniformPMF`. -/
theorem matrixLpnUniformPMF_eq {ℓ r m : ℕ}
    (M : PMF (Matrix (Fin r) (Fin m) (ZMod 2))) :
    matrixLpnUniformPMF (ℓ := ℓ) M =
      M.bind fun A ↦
        (PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin m) (ZMod 2))).map fun U ↦ (A, U) := by rfl

/-- Intermediate `k`-th hybrid distribution (`0 ≤ k ≤ ℓ`) for `ℓ`-row matrix LPN: rows `< k` are
uniformly random, while rows `≥ k` are independent LPN samples `sᵢ ᵥ* A + eᵢ`. -/
private noncomputable def matrixLpnHybridPMF {ℓ r m : ℕ}
    (M : PMF (Matrix (Fin r) (Fin m) (ZMod 2)))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) :
    PMF (Matrix (Fin r) (Fin m) (ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2)) :=
  M.bind fun A ↦
    (PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin m) (ZMod 2))).bind fun U ↦
      (PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin r) (ZMod 2))).bind fun S ↦
        (matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).map fun E ↦
          (A, Matrix.of fun i j ↦ if i.1 < k then U i j else (S * A + E) i j)

private lemma matrixLpnHybridPMF_zero {ℓ r m : ℕ}
    (M : PMF (Matrix (Fin r) (Fin m) (ZMod 2)))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    matrixLpnHybridPMF (ℓ := ℓ) M ε hε0 hε1 0 = matrixLpnSamplePMF M ε hε0 hε1 := by
  unfold matrixLpnHybridPMF matrixLpnSamplePMF
  congr 1; funext A
  have hmat : ∀ (U : Matrix (Fin ℓ) (Fin m) (ZMod 2))
      (S : Matrix (Fin ℓ) (Fin r) (ZMod 2)) (E : Matrix (Fin ℓ) (Fin m) (ZMod 2)),
      (Matrix.of fun i j ↦ if i.1 < 0 then U i j else (S * A + E) i j) = S * A + E := by
    intro U S E; ext i j; simp
  simp_rw [hmat, PMF.bind_const]

private lemma matrixLpnHybridPMF_ell {ℓ r m : ℕ}
    (M : PMF (Matrix (Fin r) (Fin m) (ZMod 2)))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    matrixLpnHybridPMF (ℓ := ℓ) M ε hε0 hε1 ℓ = matrixLpnUniformPMF M := by
  unfold matrixLpnHybridPMF matrixLpnUniformPMF
  congr 1; funext A
  have hmat : ∀ (U : Matrix (Fin ℓ) (Fin m) (ZMod 2))
      (S : Matrix (Fin ℓ) (Fin r) (ZMod 2)) (E : Matrix (Fin ℓ) (Fin m) (ZMod 2)),
      (Matrix.of fun i j ↦ if i.1 < ℓ then U i j else (S * A + E) i j) = U := by
    intro U S E; ext i j; simp only [Matrix.of_apply]; exact ite_eq_left i.2
  simp_rw [hmat, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]

private lemma complexity_hybridSplice_le (ℓ r m : ℕ) (k : Fin ℓ)
    (U : Matrix (Fin ℓ) (Fin m) (ZMod 2))
    (S : Matrix (Fin ℓ) (Fin r) (ZMod 2))
    (E : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun (ab : Fin (r * m + m) → Bool) ↦
        let p := (lpnBitsEquiv r m).symm ab
        let A := p.1
        let b := p.2
        matPairBitsEquiv r m ℓ m
          (A, Matrix.of fun i j ↦
            if i.1 < k.1 then U i j
            else if i = k then b j
            else (S * A + E) i j)) ≤
      25 * ((ℓ * m) * (2 * r + 3)) := by
  let F : Fin (r * m + ℓ * m) → (Fin (r * m + m) → ZMod 2) → ZMod 2 := fun out inp ↦
    match finSumFinEquiv.symm out with
    | Sum.inl idx => inp (finSumFinEquiv (Sum.inl idx))
    | Sum.inr idx =>
      let ij := finProdFinEquiv.symm idx
      let i := ij.1
      let j := ij.2
      if i.1 < k.1 then U i j
      else if i = k then inp (finSumFinEquiv (Sum.inr j))
      else (∑ t : Fin r, S i t * inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (t, j))))) + E i j
  have hsynth :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        (Cslib.Circuits.inputs (r * m + m)) (Set.range F) ((ℓ * m) * (2 * r + 3)) := by
    let cost : Fin (r * m + ℓ * m) → ℕ := fun out ↦
      match finSumFinEquiv.symm out with
      | Sum.inl _ => 0
      | Sum.inr _ => 2 * r + 3
    refine (Cslib.Circuits.Synthesis.family F cost ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · intro out
      rcases h : finSumFinEquiv.symm out with idx | idx
      · simp only [F, cost, h]
        exact Cslib.Circuits.Synthesis.of_mem ⟨finSumFinEquiv (Sum.inl idx), rfl⟩
      · simp only [F, cost, h]
        set i := (finProdFinEquiv.symm idx).1
        set j := (finProdFinEquiv.symm idx).2
        by_cases hlt : i.1 < k.1
        · simp only [hlt, ↓reduceIte]
          exact (Cslib.Circuits.Synthesis.full_const (U i j)).mono Set.Subset.rfl Set.Subset.rfl
            (by omega)
        · simp only [hlt, ↓reduceIte]
          by_cases heq : i = k
          · simp only [heq, ↓reduceIte]
            exact (Cslib.Circuits.Synthesis.of_mem (s := Cslib.Circuits.inputs (r * m + m))
              ⟨finSumFinEquiv (Sum.inr j), rfl⟩).mono Set.Subset.rfl Set.Subset.rfl (by omega)
          · simp only [heq, ↓reduceIte]
            have hconst : ∀ t : Fin r,
                Cslib.Circuits.Synthesis
                  (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
                  (Cslib.Circuits.inputs (r * m + m))
                  {fun inp : Fin (r * m + m) → ZMod 2 ↦
                    S i t * inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (t, j))))} 1 :=
              fun t ↦ Cslib.Circuits.Synthesis.full_unary (S i t * ·)
                ⟨finSumFinEquiv (Sum.inl (finProdFinEquiv (t, j))), rfl⟩
            have hfam := Cslib.Circuits.Synthesis.family
              (fun t : Fin r ↦ fun inp : Fin (r * m + m) → ZMod 2 ↦
                S i t * inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (t, j)))))
              (fun _ ↦ 1) hconst
            have hsum := Cslib.Circuits.Synthesis.full_sum
              (s := Cslib.Circuits.inputs (r * m + m) ∪
                Set.range fun t : Fin r ↦ fun inp : Fin (r * m + m) → ZMod 2 ↦
                  S i t * inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (t, j)))))
              Finset.univ
              (fun t inp ↦ S i t * inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (t, j)))))
              (fun t _ ↦ Set.mem_union_right _ ⟨t, rfl⟩)
            have hadd := (hfam.trans hsum).trans
              (Cslib.Circuits.Synthesis.full_unary (· + E i j) (Set.mem_union_right _ rfl))
            refine hadd.mono Set.Subset.rfl Set.Subset.rfl ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            omega
    · have hsum_eq :
          (∑ out : Fin (r * m + ℓ * m), cost out) =
            (∑ idx : Fin (r * m), cost (finSumFinEquiv (Sum.inl idx))) +
              ∑ idx : Fin (ℓ * m), cost (finSumFinEquiv (Sum.inr idx)) := by
        rw [← Equiv.sum_comp finSumFinEquiv cost, Fintype.sum_sum_type]
      rw [hsum_eq]
      simp [cost]
  have hbridge := complexity_boolean_of_fullTwo_zmod2 hsynth
  refine (le_of_eq ?_).trans hbridge
  congr 1
  funext ab out
  dsimp only [F]
  rcases h : finSumFinEquiv.symm out with idx | idx
  · have hout : out = finSumFinEquiv (Sum.inl idx) := ((Equiv.eq_symm_apply _).mp h.symm).symm
    subst hout
    simp
  · have hout : out = finSumFinEquiv (Sum.inr idx) := ((Equiv.eq_symm_apply _).mp h.symm).symm
    subst hout
    rcases hp : finProdFinEquiv.symm idx with ⟨i, j⟩
    have hidx : idx = finProdFinEquiv (i, j) := ((Equiv.eq_symm_apply _).mp hp.symm).symm
    subst hidx
    simp only [Equiv.symm_apply_apply, Function.comp_apply, matPairBitsEquiv_apply, Sum.elim_inr,
      matBitsEquiv_apply_prod, Matrix.of_apply]
    congr 1
    simp [Matrix.mul_apply]

private lemma uniformOfFintype_matrix_update_row {ℓ c : ℕ} (k : Fin ℓ) :
    ((PMF.uniformOfFintype (Fin c → ZMod 2)).bind fun r ↦
      (PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin c) (ZMod 2))).map
        fun M ↦ Matrix.of fun i j ↦ if i = k then r j else M i j) =
    PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin c) (ZMod 2)) := by
  let α := Fin c → ZMod 2
  let β := Matrix (Fin ℓ) (Fin c) (ZMod 2)
  let swapEquiv : (α × β) ≃ (α × β) :=
    { toFun := fun p ↦ (p.2 k, Matrix.of fun i j ↦ if i = k then p.1 j else p.2 i j)
      invFun := fun p ↦ (p.2 k, Matrix.of fun i j ↦ if i = k then p.1 j else p.2 i j)
      left_inv := fun ⟨r, M⟩ ↦ by
        apply Prod.ext
        · ext j; simp
        · ext i j; by_cases hik : i = k <;> simp [hik]
      right_inv := fun ⟨r, M⟩ ↦ by
        apply Prod.ext
        · ext j; simp
        · ext i j; by_cases hik : i = k <;> simp [hik] }
  have hprod :
      ((PMF.uniformOfFintype α).bind fun r ↦
        (PMF.uniformOfFintype β).map fun M ↦ (r, M)) =
      PMF.uniformOfFintype (α × β) := by
    ext ⟨r₀, M₀⟩
    rw [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype, Prod.mk.injEq]
    have hinner : ∀ r : α,
        (∑ M : β, if r₀ = r ∧ M₀ = M then (Fintype.card β : ℝ≥0∞)⁻¹ else 0) =
          if r = r₀ then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
      intro r
      by_cases hr : r = r₀
      · subst hr
        rw [ite_eq_left rfl, Finset.sum_eq_single M₀]
        · simp
        · intro M _ hne; exact ite_eq_right fun h ↦ hne h.2.symm
        · simp
      · rw [ite_eq_right hr]
        exact Finset.sum_eq_zero fun M _ ↦ ite_eq_right fun h ↦ hr h.1.symm
    simp_rw [hinner]
    rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by simp [hne]) (by simp)]
    simp [Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
  have hswap_unif :
      (PMF.uniformOfFintype (α × β)).map swapEquiv = PMF.uniformOfFintype (α × β) := by
    ext p₀
    rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    rw [Finset.sum_eq_single (swapEquiv.symm p₀)]
    · simp
    · intro p _ hne
      exact ite_eq_right fun h ↦ hne ((swapEquiv.eq_symm_apply).mpr h.symm)
    · simp
  have hlhs :
      ((PMF.uniformOfFintype α).bind fun r ↦
        (PMF.uniformOfFintype β).map
          fun M ↦ Matrix.of fun i j ↦ if i = k then r j else M i j) =
      (((PMF.uniformOfFintype α).bind fun r ↦
        (PMF.uniformOfFintype β).map fun M ↦ (r, M)).map swapEquiv).map Prod.snd := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, swapEquiv]
    rfl
  rw [hlhs, hprod, hswap_unif, ← hprod]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id _

private lemma matBernoulliPMF_update_row {ℓ m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (k : Fin ℓ) :
    ((vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).bind fun e ↦
      (matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).map
        fun E ↦ Matrix.of fun i j ↦ if i = k then e j else E i j) =
    matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1 := by
  let w := fieldBernoulliPMF (ZMod 2) ε hε0 hε1
  let swapEquiv :
      ((Fin m → ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2)) ≃
        ((Fin m → ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2)) :=
    { toFun := fun p ↦ (p.2 k, Matrix.of fun i j ↦ if i = k then p.1 j else p.2 i j)
      invFun := fun p ↦ (p.2 k, Matrix.of fun i j ↦ if i = k then p.1 j else p.2 i j)
      left_inv := fun ⟨r, M⟩ ↦ by
        apply Prod.ext
        · ext j; simp
        · ext i j; by_cases hik : i = k <;> simp [hik]
      right_inv := fun ⟨r, M⟩ ↦ by
        apply Prod.ext
        · ext j; simp
        · ext i j; by_cases hik : i = k <;> simp [hik] }
  let J : PMF ((Fin m → ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2)) :=
    (vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).bind fun e ↦
      (matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).map fun E ↦ (e, E)
  have hJ_apply : ∀ p : (Fin m → ZMod 2) × Matrix (Fin ℓ) (Fin m) (ZMod 2),
      J p = (∏ j : Fin m, w (p.1 j)) *
        ((∏ j : Fin m, w (p.2 k j)) *
          ∏ i ∈ Finset.univ.erase k, ∏ j : Fin m, w (p.2 i j)) := by
    rintro ⟨e₀, E₀⟩
    dsimp only [J]
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.map_apply, matBernoulliPMF_eq, tsum_fintype, vecBernoulliPMF_apply]
    have he_single : ∀ e : Fin m → ZMod 2,
        (∏ j : Fin m, w (e j)) *
          (∑ E : Matrix (Fin ℓ) (Fin m) (ZMod 2), if (e₀, E₀) = (e, E) then
            ∑ f : Fin ℓ × Fin m → ZMod 2,
              if E = Matrix.of (fun i j ↦ f (i, j)) then ∏ q, w (f q) else 0
          else 0) =
        if e = e₀ then
          (∏ j : Fin m, w (e₀ j)) * ∏ q : Fin ℓ × Fin m, w (E₀ q.1 q.2)
        else 0 := by
      intro e
      by_cases he : e = e₀
      · subst he
        rw [ite_eq_left rfl]
        congr 1
        rw [Finset.sum_eq_single E₀]
        · rw [ite_eq_left rfl]
          rw [Finset.sum_eq_single (fun q : Fin ℓ × Fin m ↦ E₀ q.1 q.2)]
          · have hmat_eq : E₀ = Matrix.of (fun i j ↦ E₀ i j) := by ext; rfl
            rw [ite_eq_left hmat_eq]
          · intro f _ hne
            refine ite_eq_right fun h ↦ hne ?_
            ext ⟨i, j⟩
            have := congrFun (congrFun h i) j
            exact this.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro E _ hne; exact ite_eq_right fun h ↦ hne (Prod.mk.inj h).2.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right he, Finset.sum_eq_zero fun E _ ↦
          ite_eq_right fun h ↦ he (Prod.mk.inj h).1.symm, mul_zero]
    rw [Finset.sum_congr rfl fun e _ ↦ he_single e]
    rw [Finset.sum_eq_single e₀]
    · rw [ite_eq_left rfl]
      congr 1
      rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    · intro e _ hne; exact ite_eq_right hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJ_swap : J.map swapEquiv = J := by
    ext p₀
    rw [PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single (swapEquiv.symm p₀)]
    · rw [ite_eq_left (swapEquiv.apply_symm_apply p₀).symm]
      rw [hJ_apply (swapEquiv.symm p₀), hJ_apply p₀]
      rcases p₀ with ⟨e₀, E₀⟩
      dsimp only [swapEquiv, Equiv.coe_fn_symm_mk]
      have hk_row :
          (∏ j : Fin m, w ((Matrix.of fun i j ↦ if i = k then e₀ j else E₀ i j) k j)) =
          ∏ j : Fin m, w (e₀ j) :=
        Finset.prod_congr rfl fun _ _ ↦ by simp
      have herase :
          (∏ i ∈ Finset.univ.erase k, ∏ j : Fin m,
            w ((Matrix.of fun i j ↦ if i = k then e₀ j else E₀ i j) i j)) =
          ∏ i ∈ Finset.univ.erase k, ∏ j : Fin m, w (E₀ i j) :=
        Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun _ _ ↦ by
          simp [Finset.ne_of_mem_erase hi]
      rw [hk_row, herase]
      exact mul_left_comm _ _ _
    · intro p _ hne
      exact ite_eq_right fun h ↦ hne ((swapEquiv.eq_symm_apply).mpr h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlhs :
      ((vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).bind fun e ↦
        (matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).map
          fun E ↦ Matrix.of fun i j ↦ if i = k then e j else E i j) =
      (J.map swapEquiv).map Prod.snd := by
    simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def, swapEquiv]
    rfl
  rw [hlhs, hJ_swap]
  simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id _

/-- **`ℓ`-Row Matrix LPN from Single-Sample LPN**: if single-sample LPN is polynomially hard
(`IsLPNPolyHard rDim m M ε`) and `ℓ, rDim, m` are polynomially bounded, then `ℓ`-row matrix LPN
`(A, S * A + E)` is `CircuitIndistinguishable` from `(A, U)`. -/
theorem matrixLpn_indistinguishable_of_isLPNPolyHard
    {ℓ rDim m : ℕ → ℕ}
    (hℓ_poly : Cslib.PolynomiallyBounded ℓ)
    (hr_poly : Cslib.PolynomiallyBounded rDim)
    (hm_poly : Cslib.PolynomiallyBounded m)
    {M : (sec : ℕ) → PMF (Matrix (Fin (rDim sec)) (Fin (m sec)) (ZMod 2))}
    {ε : ℕ → ℝ} {hε0 : ∀ sec, 0 ≤ ε sec} {hε1 : ∀ sec, ε sec ≤ 1}
    (hLPN : IsLPNPolyHard rDim m M ε hε0 hε1) :
    CircuitIndistinguishable (fun sec ↦ rDim sec * m sec + ℓ sec * m sec)
      (fun sec ↦ (matrixLpnSamplePMF (ℓ := ℓ sec) (M sec) (ε sec) (hε0 sec) (hε1 sec)).map
        (matPairBitsEquiv (rDim sec) (m sec) (ℓ sec) (m sec)))
      (fun sec ↦ (matrixLpnUniformPMF (ℓ := ℓ sec) (M sec)).map
        (matPairBitsEquiv (rDim sec) (m sec) (ℓ sec) (m sec))) := by
  intro D hD
  let gameHyb (sec : ℕ) (k : ℕ) : Cslib.Crypto.Game :=
    ((matrixLpnHybridPMF (ℓ := ℓ sec) (M sec) (ε sec) (hε0 sec) (hε1 sec) k).map
      (matPairBitsEquiv (rDim sec) (m sec) (ℓ sec) (m sec))).map (D sec)
  have htri_sum : ∀ (sec : ℕ) (K : ℕ),
      Cslib.Crypto.Game.advantage (gameHyb sec 0) (gameHyb sec K) ≤
        ∑ k ∈ Finset.range K, Cslib.Crypto.Game.advantage (gameHyb sec k) (gameHyb sec (k +
          1)) := by
    intro sec K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      exact (Cslib.Crypto.Game.advantage_triangle _ (gameHyb sec K) _).trans
        (add_le_add ih le_rfl)
  let Aux (sec : ℕ) :=
    Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2) ×
      Matrix (Fin (ℓ sec)) (Fin (rDim sec)) (ZMod 2) ×
      Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2)
  let splice (sec : ℕ) (k : Fin (ℓ sec)) (aux : Aux sec)
      (ab : Fin (rDim sec * m sec + m sec) → Bool) :
      Fin (rDim sec * m sec + ℓ sec * m sec) → Bool :=
    let p := (lpnBitsEquiv (rDim sec) (m sec)).symm ab
    matPairBitsEquiv (rDim sec) (m sec) (ℓ sec) (m sec)
      (p.1, Matrix.of fun i j ↦
        if i.1 < k.1 then aux.1 i j
        else if i = k then p.2 j
        else (aux.2.1 * p.1 + aux.2.2) i j)
  have hstep_le : ∀ (sec : ℕ) (k : Fin (ℓ sec)),
      ∃ aux : Aux sec,
        Cslib.Crypto.Game.advantage (gameHyb sec k.1) (gameHyb sec (k.1 + 1)) ≤
          Cslib.Crypto.Game.advantage
            (((lpnSamplePMF (M sec) (ε sec) (hε0 sec) (hε1 sec)).map
              (lpnBitsEquiv (rDim sec) (m sec))).map (D sec ∘ splice sec k aux))
            (((lpnUniformPMF (M sec)).map
              (lpnBitsEquiv (rDim sec) (m sec))).map (D sec ∘ splice sec k aux)) := by
    intro sec k
    let pU := PMF.uniformOfFintype (Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2))
    let pS := PMF.uniformOfFintype (Matrix (Fin (ℓ sec)) (Fin (rDim sec)) (ZMod 2))
    let pE := matBernoulliPMF (ZMod 2) (ℓ sec) (m sec) (ε sec) (hε0 sec) (hε1 sec)
    let ZAux : PMF (Aux sec) :=
      pU.bind fun U ↦ pS.bind fun S ↦ pE.map fun E ↦ (U, S, E)
    have hident_left :
        matrixLpnHybridPMF (ℓ := ℓ sec) (M sec) (ε sec) (hε0 sec) (hε1 sec) k.1 =
          (lpnSamplePMF (M sec) (ε sec) (hε0 sec) (hε1 sec)).bind fun ab ↦
            ZAux.map fun aux ↦
              (ab.1, Matrix.of fun i j ↦
                if i.1 < k.1 then aux.1 i j
                else if i = k then ab.2 j
                else (aux.2.1 * ab.1 + aux.2.2) i j) := by
      unfold matrixLpnHybridPMF ZAux
      rw [lpnSamplePMF_eq]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1; funext A
      let ps := PMF.uniformOfFintype (Fin (rDim sec) → ZMod 2)
      let pe := vecBernoulliPMF (ZMod 2) (Fin (m sec)) (ε sec) (hε0 sec) (hε1 sec)
      let updS (s : Fin (rDim sec) → ZMod 2)
          (S : Matrix (Fin (ℓ sec)) (Fin (rDim sec)) (ZMod 2)) :
          Matrix (Fin (ℓ sec)) (Fin (rDim sec)) (ZMod 2) :=
        Matrix.of fun i t ↦ if i = k then s t else S i t
      let updE (e : Fin (m sec) → ZMod 2)
          (E : Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2)) :
          Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2) :=
        Matrix.of fun i j ↦ if i = k then e j else E i j
      let outFn (U : Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2))
          (S : Matrix (Fin (ℓ sec)) (Fin (rDim sec)) (ZMod 2))
          (E : Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2)) :=
        (A, Matrix.of fun i j ↦ if i.1 < k.1 then U i j else (S * A + E) i j)
      have hout : ∀ s e U S E,
          (A, Matrix.of fun i j ↦
            if i.1 < k.1 then U i j
            else if i = k then (s ᵥ* A + e) j
            else (S * A + E) i j) = outFn U (updS s S) (updE e E) := by
        intro s e U S E
        dsimp only [outFn, updS, updE]
        congr 1
        ext r' c'
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
        by_cases hlt : r'.1 < k.1
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          by_cases heq : r' = k
          · subst heq; simp [Matrix.vecMul, dotProduct]
          · simp [heq]
      change (pU.bind fun U ↦ pS.bind fun S ↦ pE.map fun E ↦ outFn U S E) =
        ps.bind fun s ↦ pe.bind fun e ↦ pU.bind fun U ↦ pS.bind fun S ↦ pE.map fun E ↦ _
      simp_rw [hout]
      symm
      calc
        (ps.bind fun s ↦ pe.bind fun e ↦ pU.bind fun U ↦ pS.bind fun S ↦ pE.map fun E ↦
            outFn U (updS s S) (updE e E))
          = ps.bind fun s ↦ pU.bind fun U ↦ pe.bind fun e ↦ pS.bind fun S ↦ pE.map fun E ↦
              outFn U (updS s S) (updE e E) := by
                congr 1; funext s; exact PMF.bind_comm pe pU _
        _ = pU.bind fun U ↦ ps.bind fun s ↦ pe.bind fun e ↦ pS.bind fun S ↦ pE.map fun E ↦
              outFn U (updS s S) (updE e E) := PMF.bind_comm ps pU _
        _ = pU.bind fun U ↦ ps.bind fun s ↦ pS.bind fun S ↦ pe.bind fun e ↦ pE.map fun E ↦
              outFn U (updS s S) (updE e E) := by
                congr 1; funext U; congr 1; funext s; exact PMF.bind_comm pe pS _
        _ = pU.bind fun U ↦
              ((ps.bind fun s ↦ pS.map (updS s)).bind fun S' ↦
                (pe.bind fun e ↦ pE.map (updE e)).map fun E' ↦ outFn U S' E') := by
                simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
                  Function.comp_def]
        _ = pU.bind fun U ↦ pS.bind fun S' ↦ pE.map fun E' ↦ outFn U S' E' := by
                dsimp only [ps, pS, pe, pE, updS, updE]
                rw [uniformOfFintype_matrix_update_row k,
                  matBernoulliPMF_update_row (hε0 sec) (hε1 sec) k]
    have hident_right :
        matrixLpnHybridPMF (ℓ := ℓ sec) (M sec) (ε sec) (hε0 sec) (hε1 sec) (k.1 + 1) =
          (lpnUniformPMF (M sec)).bind fun ab ↦
            ZAux.map fun aux ↦
              (ab.1, Matrix.of fun i j ↦
                if i.1 < k.1 then aux.1 i j
                else if i = k then ab.2 j
                else (aux.2.1 * ab.1 + aux.2.2) i j) := by
      unfold matrixLpnHybridPMF ZAux
      rw [lpnUniformPMF_eq]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1; funext A
      let pu := PMF.uniformOfFintype (Fin (m sec) → ZMod 2)
      let updU (u : Fin (m sec) → ZMod 2)
          (U : Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2)) :
          Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2) :=
        Matrix.of fun i j ↦ if i = k then u j else U i j
      let outFnR (U : Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2))
          (S : Matrix (Fin (ℓ sec)) (Fin (rDim sec)) (ZMod 2))
          (E : Matrix (Fin (ℓ sec)) (Fin (m sec)) (ZMod 2)) :=
        (A, Matrix.of fun i j ↦ if i.1 < k.1 + 1 then U i j else (S * A + E) i j)
      have houtR : ∀ u U S E,
          (A, Matrix.of fun i j ↦
            if i.1 < k.1 then U i j
            else if i = k then u j
            else (S * A + E) i j) = outFnR (updU u U) S E := by
        intro u U S E
        dsimp only [outFnR, updU]
        congr 1
        ext r' c'
        simp only [Matrix.of_apply]
        by_cases hlt : r'.1 < k.1
        · have hlt' : r'.1 < k.1 + 1 := by omega
          have hne : r' ≠ k := fun h ↦ by subst h; omega
          simp [hlt, hlt', hne]
        · by_cases heq : r' = k
          · subst heq; simp
          · have hnot : ¬ (r'.1 < k.1 + 1) := by
              intro hle
              apply heq
              ext
              omega
            simp [hlt, heq, hnot]
      change (pU.bind fun U ↦ pS.bind fun S ↦ pE.map fun E ↦ outFnR U S E) =
        pu.bind fun u ↦ pU.bind fun U ↦ pS.bind fun S ↦ pE.map fun E ↦ _
      simp_rw [houtR]
      symm
      calc
        (pu.bind fun u ↦ pU.bind fun U ↦ pS.bind fun S ↦ pE.map fun E ↦ outFnR (updU u U) S E)
          = (pu.bind fun u ↦ pU.map (updU u)).bind fun U' ↦
              pS.bind fun S ↦ pE.map fun E ↦ outFnR U' S E := by
                simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        _ = pU.bind fun U' ↦ pS.bind fun S ↦ pE.map fun E ↦ outFnR U' S E := by
                dsimp only [pu, pU, updU]
                rw [uniformOfFintype_matrix_update_row k]
    let advAux (aux : Aux sec) : ℝ≥0 :=
      Cslib.Crypto.Game.advantage
        (((lpnSamplePMF (M sec) (ε sec) (hε0 sec) (hε1 sec)).map
          (lpnBitsEquiv (rDim sec) (m sec))).map (D sec ∘ splice sec k aux))
        (((lpnUniformPMF (M sec)).map
          (lpnBitsEquiv (rDim sec) (m sec))).map (D sec ∘ splice sec k aux))
    obtain ⟨auxStar, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ advAux Finset.univ_nonempty
    refine ⟨auxStar, ?_⟩
    have hL :
        gameHyb sec k.1 =
          ZAux.bind fun aux ↦
            (((lpnSamplePMF (M sec) (ε sec) (hε0 sec) (hε1 sec)).map
              (lpnBitsEquiv (rDim sec) (m sec))).map (D sec ∘ splice sec k aux)) := by
      dsimp only [gameHyb]
      rw [hident_left, PMF.map_bind, PMF.map_bind]
      simp only [PMF.map_comp]
      rw [pmf_bind_map_comm]
      congr 1; funext aux
      simp only [splice, Function.comp_def, Equiv.symm_apply_apply]
    have hR :
        gameHyb sec (k.1 + 1) =
          ZAux.bind fun aux ↦
            (((lpnUniformPMF (M sec)).map
              (lpnBitsEquiv (rDim sec) (m sec))).map (D sec ∘ splice sec k aux)) := by
      dsimp only [gameHyb]
      rw [hident_right, PMF.map_bind, PMF.map_bind]
      simp only [PMF.map_comp]
      rw [pmf_bind_map_comm]
      congr 1; funext aux
      simp only [splice, Function.comp_def, Equiv.symm_apply_apply]
    rw [hL, hR]
    exact Cslib.Crypto.Game.advantage_bind_le_nnreal ZAux _ _
      (fun aux ↦ hmax aux (Finset.mem_univ _))
  let B_single : (sec : ℕ) → (Fin (rDim sec * m sec + m sec) → Bool) → Bool := fun sec ↦
    if hℓ0 : 0 < ℓ sec then
      let allChoices : Finset (Fin (ℓ sec)) := Finset.univ
      let hne : allChoices.Nonempty := ⟨⟨0, hℓ0⟩, Finset.mem_univ _⟩
      let kStar : Fin (ℓ sec) :=
        Classical.choose (Finset.exists_max_image allChoices
          (fun k ↦ Cslib.Crypto.Game.advantage (gameHyb sec k.1) (gameHyb sec (k.1 + 1))) hne)
      let auxStar : Aux sec := Classical.choose (hstep_le sec kStar)
      D sec ∘ splice sec kStar auxStar
    else fun _ ↦ false
  have hB_adm :
      Cslib.PolynomiallyBounded (fun sec ↦
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single (B_single sec))) := by
    have hbound :
        Cslib.PolynomiallyBounded (fun sec ↦
          25 * ((ℓ sec * m sec) * (2 * rDim sec + 3)) +
            Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
              (Cslib.Circuits.single (D sec)) + 1) := by
      fun_prop
    refine hbound.mono_of_le fun sec ↦ ?_
    dsimp only [B_single]
    split_ifs with hℓ0
    · have hbranch : ∀ (k : Fin (ℓ sec)) (aux : Aux sec),
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.single (D sec ∘ splice sec k aux)) ≤
          25 * ((ℓ sec * m sec) * (2 * rDim sec + 3)) +
            Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
              (Cslib.Circuits.single (D sec)) + 1 := by
        intro k aux
        have hcomp :=
          Cslib.Circuits.complexity_comp_le (I := Cslib.Circuits.Boolean.interpretation)
            (splice sec k aux) (Cslib.Circuits.single (D sec))
        have hsp := complexity_hybridSplice_le (ℓ sec) (rDim sec) (m sec) k aux.1 aux.2.1 aux.2.2
        exact (hcomp.trans (Nat.add_le_add_right hsp _)).trans (Nat.le_succ _)
      exact hbranch _ _
    · have hsyn :
          Cslib.Circuits.Synthesis Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.inputs (rDim sec * m sec + m sec)) {fun _ ↦ false} _ :=
        Cslib.Circuits.Synthesis.of_forall_eq_const
          (s := Cslib.Circuits.inputs (rDim sec * m sec + m sec)) false (fun _ ↦ rfl)
      obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit
      have hle : Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single fun _ : Fin (rDim sec * m sec + m sec) → Bool ↦ false) ≤ 1 :=
        (Cslib.Circuits.complexity_le_of_computes c hc).trans (hsize.trans (by decide))
      omega
  have hneg_single := hLPN B_single hB_adm
  have hneg_mul :
      Cslib.Crypto.Negligible (fun sec ↦
        (ℓ sec : ℝ≥0) *
          Cslib.Crypto.Game.advantage
            (((lpnSamplePMF (M sec) (ε sec) (hε0 sec) (hε1 sec)).map
              (lpnBitsEquiv (rDim sec) (m sec))).map (B_single sec))
            (((lpnUniformPMF (M sec)).map
              (lpnBitsEquiv (rDim sec) (m sec))).map (B_single sec))) :=
    hneg_single.polynomiallyBounded_mul hℓ_poly
  refine Cslib.Crypto.negligible_of_le hneg_mul fun sec ↦ ?_
  have h0 : gameHyb sec 0 =
      ((matrixLpnSamplePMF (ℓ := ℓ sec) (M sec) (ε sec) (hε0 sec) (hε1 sec)).map
        (matPairBitsEquiv (rDim sec) (m sec) (ℓ sec) (m sec))).map (D sec) := by
    dsimp only [gameHyb]
    rw [matrixLpnHybridPMF_zero]
  have hL_end : gameHyb sec (ℓ sec) =
      ((matrixLpnUniformPMF (ℓ := ℓ sec) (M sec)).map
        (matPairBitsEquiv (rDim sec) (m sec) (ℓ sec) (m sec))).map (D sec) := by
    dsimp only [gameHyb]
    rw [matrixLpnHybridPMF_ell]
  change Cslib.Crypto.Game.advantage
      (((matrixLpnSamplePMF (ℓ := ℓ sec) (M sec) (ε sec) (hε0 sec) (hε1 sec)).map
        (matPairBitsEquiv (rDim sec) (m sec) (ℓ sec) (m sec))).map (D sec))
      (((matrixLpnUniformPMF (ℓ := ℓ sec) (M sec)).map
        (matPairBitsEquiv (rDim sec) (m sec) (ℓ sec) (m sec))).map (D sec)) ≤ _
  rw [← h0, ← hL_end]
  rcases Nat.eq_zero_or_pos (ℓ sec) with hℓz | hℓpos
  · rw [hℓz]
    simp
  · refine (htri_sum sec (ℓ sec)).trans ?_
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ Cslib.Crypto.Game.advantage (gameHyb sec k) (gameHyb sec (k + 1))) (ℓ sec)]
    dsimp only [B_single]
    rw [dite_eq_left hℓpos]
    set allChoices : Finset (Fin (ℓ sec)) := Finset.univ
    have hne : allChoices.Nonempty := ⟨⟨0, hℓpos⟩, Finset.mem_univ _⟩
    set kStar := Classical.choose (Finset.exists_max_image allChoices
      (fun k ↦ Cslib.Crypto.Game.advantage (gameHyb sec k.1) (gameHyb sec (k.1 + 1))) hne)
    have hkStar_spec := Classical.choose_spec (Finset.exists_max_image allChoices
      (fun k ↦ Cslib.Crypto.Game.advantage (gameHyb sec k.1) (gameHyb sec (k.1 + 1))) hne)
    set auxStar := Classical.choose (hstep_le sec kStar)
    have haux_spec := Classical.choose_spec (hstep_le sec kStar)
    calc
      (∑ k : Fin (ℓ sec), Cslib.Crypto.Game.advantage (gameHyb sec k.1) (gameHyb sec (k.1 + 1)))
          ≤ ∑ _k : Fin (ℓ sec),
              Cslib.Crypto.Game.advantage (gameHyb sec kStar.1) (gameHyb sec (kStar.1 + 1)) :=
            Finset.sum_le_sum fun k _ ↦ hkStar_spec.2 k (Finset.mem_univ k)
      _ = (ℓ sec : ℝ≥0) *
            Cslib.Crypto.Game.advantage (gameHyb sec kStar.1) (gameHyb sec (kStar.1 + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓ sec : ℝ≥0) * _ := mul_le_mul_of_nonneg_left haux_spec zero_le

end Papers.arxiv_2402_03633

end
