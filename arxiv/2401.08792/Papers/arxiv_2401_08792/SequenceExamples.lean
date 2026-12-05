module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import PaperLib.Analysis.SequenceSpace.Basic
public import Papers.arxiv_2401_08792.Characterizations
public import Papers.arxiv_2401_08792.EnvelopingNorm

import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Reflexive

/-!
# Sequence-Space Examples, Counterexamples, and the Section 2.1 AM-Space Erratum

Formalization of all sequence-space examples, counterexamples, and the Section 2.1 AM-space
remark erratum from Emelyanov, Erkurşun-Özcan, and Gorokhova, *d-Operators in Banach Lattices*
(`arXiv:2401.08792`), under standard Lean axioms:

1. **Canonical pointwise Banach lattice structure on `SequenceSpace.ConvergentSeq ℝ` (`c`)**:
   `Lattice`, `IsOrderedAddMonoid`, `PosSMulMono ℝ`, `HasSolidNorm`, and `HasAMNorm` on
   `SequenceSpace.ConvergentSeq ℝ`, with `SequenceSpace.cConstOne ℝ` as a strong order unit.
2. **Phillips's lemma (`phillips_lemma`) and Schur's property of `ℓ¹`**: self-contained
   sliding-hump proof yielding `tendsto_norm_zero_of_tendsto_toWeakSpace_lp_one` and
   Dunford–Pettis membership of bounded subsets of `C₀(ℕ, ℝ)` (`c₀`) and
   `SequenceSpace.ConvergentSeq ℝ` (`c`).
3. **Remark 1(c) & Section 2.4 (`I_{c₀}`)**:
   `I_{c₀} ∈ And(c₀) \ (Lim(c₀) ∪ W(c₀))` and `I_{c₀} ∉ d-Lim(c₀)`.
4. **Section 2.1 (`ℓ_ω^∞(Γ)` and AM-space remark erratum)**:
   - For uncountable `Γ`, `I_{ℓ_ω^∞(Γ)} ∈ σd-o \ d-semi`.
   - `SequenceSpace.cToC0CLM ℝ : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ)` is not d-order bounded.
5. **Examples 4 & 5 (`c₀ → ℓ^∞` and `I_{ℓ²}`)**:
   `c0ToLpInftyCLM ∈ Lim(c₀, ℓ^∞) \ d-K(c₀, ℓ^∞)` and `I_{ℓ²} ∈ W(ℓ²) \ d-Lim(ℓ²)`.
6. **Examples 7 & 8 (`S, T : ℓ¹ → c`) and Section 4.3 Property `(d)` counterexample on `c`**:
   `0 ≤ S ≤ T : ℓ¹ → c` with `T` compact (rank one),
   `S ∈ And(ℓ¹, c) \ (d-W(ℓ¹, c) ∪ d-Lim(ℓ¹, c))`, and `¬ HasPropertyD (ConvergentSeq ℝ)`.

## Source correspondence (`main.tex`)

- `\label{Andrews operators}` (Remark 1(c)) & Section 2.5:
  `isAndrewsOperator_id_zeroAtInfty_nat`, `not_isLimitedOperator_id_zeroAtInfty_nat`,
  `not_isWeaklyCompact_id_zeroAtInfty_nat`, `not_isDLimited_id_zeroAtInfty_nat`
- Section 2.1 (`ℓ_ω^∞(Γ)` & AM-space remark):
  `CountablySupportedBoundedFun`, `isSigmaDOrderBounded_id_countablySupportedBoundedFun`,
  `not_isDSemiCompact_id_countablySupportedBoundedFun`, `not_isDOrderBounded_cToC0CLM`
- `\label{example-d-L1}` (Example 4): `phillips_lemma`, `isLimitedOperator_c0ToLpInftyCLM`,
  `not_isDCompact_c0ToLpInftyCLM`
- `\label{example-d-L4}` (Example 5): `isWeaklyCompact_id_lp_two`, `not_isDLimited_id_lp_two`
- `\label{example-d-W5}` (Example 7) & `\label{example-d-LA1}` (Example 8):
  `dominationCounterexampleS`, `dominationCounterexampleT`,
  `isPositiveOperator_dominationCounterexampleS`, `operatorLe_dominationCounterexampleS_T`,
  `isCompactOperator_dominationCounterexampleT`,
  `not_isDWeaklyCompact_dominationCounterexampleS`,
  `not_isDLimited_dominationCounterexampleS`, `isAndrewsOperator_dominationCounterexampleS`
- Section 4.3 Property `(d)` counterexample on `c`: `not_hasPropertyD_convergentSeq`

## Formalization Notes

- Section 2.1 (lines 220-221) asserts `d-o(E, F) = L(E, F)` for all Banach lattices `F` whenever `E`
  is lattice isomorphic to an AM-space with a strong order unit. `not_isDOrderBounded_cToC0CLM`
  refutes this for `E = SequenceSpace.ConvergentSeq ℝ` (with unit `SequenceSpace.cConstOne ℝ`),
  `F = C₀(ℕ, ℝ)`, and `T = SequenceSpace.cToC0CLM ℝ`.
-/

public section

open Filter Set Topology
open scoped ENNReal Pointwise ZeroAtInfty

namespace Papers.arxiv_2401_08792

private lemma tendsto_toWeakDual_zero_iff {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℕ → StrongDual ℝ Y} :
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) ↔
      ∀ y : Y, Filter.Tendsto (fun n ↦ f n y) Filter.atTop (nhds 0) := by
  refine ⟨fun hf y ↦ ?_, fun h ↦ tendsto_iff_forall_eval_tendsto_topDualPairing.mpr h⟩
  change Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n) y)
    Filter.atTop (nhds ((0 : WeakDual ℝ Y) y))
  exact ((WeakDual.eval_continuous y).tendsto 0).comp hf

/-! ### Section 1: Pointwise Banach Lattice Structure on `lp` and `ConvergentSeq ℝ` -/

section LpAndSubmoduleLattices

variable {ι : Type*} {p : ℝ≥0∞}

/-- Coordinatewise partial order on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instPartialOrderLp : PartialOrder (lp (fun _ : ι ↦ ℝ) p) :=
  PartialOrder.lift (fun x : lp (fun _ : ι ↦ ℝ) p ↦ (x : ∀ _ : ι, ℝ)) Subtype.val_injective

/-- Coordinatewise lattice operations on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instLatticeLp : Lattice (lp (fun _ : ι ↦ ℝ) p) where
  sup x y := ⟨fun i ↦ max (x i) (y i), (x.2.norm.add y.2.norm).mono fun i ↦ by
    dsimp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_total (x i) (y i) with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)⟩
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h1 h2 i := max_le (h1 i) (h2 i)
  inf x y := ⟨fun i ↦ min (x i) (y i), (x.2.norm.add y.2.norm).mono fun i ↦ by
    dsimp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_total (x i) (y i) with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [min_eq_right h]; exact le_add_of_nonneg_left (abs_nonneg _)⟩
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h1 h2 i := le_min (h1 i) (h2 i)

scoped instance instIsOrderedAddMonoidLp : IsOrderedAddMonoid (lp (fun _ : ι ↦ ℝ) p) where
  add_le_add_left _ _ h _ i := add_le_add_left (h i) _

scoped instance instPosSMulMonoLp : PosSMulMono ℝ (lp (fun _ : ι ↦ ℝ) p) where
  smul_le_smul_of_nonneg_left _ hc _ _ h i := smul_le_smul_of_nonneg_left (h i) hc

scoped instance instHasSolidNormLp [Fact (1 ≤ p)] : HasSolidNorm (lp (fun _ : ι ↦ ℝ) p) where
  solid {x y} hxy := by
    refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ ?_
    have hi : max (x i) ((-x) i) ≤ max (y i) ((-y) i) := hxy i
    rw [lp.coeFn_neg, lp.coeFn_neg, Pi.neg_apply, Pi.neg_apply,
      ← abs_eq_max_neg, ← abs_eq_max_neg] at hi
    rwa [Real.norm_eq_abs, Real.norm_eq_abs]

private lemma submodule_lp_infty_solid {S : Submodule ℝ (lp (fun _ : ι ↦ ℝ) ∞)}
    [Lattice S] (hsup : ∀ (x y : S) (i : ι), ((x ⊔ y : S) : lp (fun _ : ι ↦ ℝ) ∞) i =
      max ((x : lp (fun _ : ι ↦ ℝ) ∞) i) ((y : lp (fun _ : ι ↦ ℝ) ∞) i))
    {x y : S} (hxy : ∀ i : ι, ((|x| : S) : lp (fun _ : ι ↦ ℝ) ∞) i ≤
      ((|y| : S) : lp (fun _ : ι ↦ ℝ) ∞) i) :
    ‖x‖ ≤ ‖y‖ := by
  change ‖(x : lp (fun _ : ι ↦ ℝ) ∞)‖ ≤ ‖(y : lp (fun _ : ι ↦ ℝ) ∞)‖
  refine lp.norm_mono ENNReal.top_ne_zero fun i ↦ ?_
  have hi : ((x ⊔ -x : S) : lp (fun _ : ι ↦ ℝ) ∞) i ≤ ((y ⊔ -y : S) : lp (fun _ : ι ↦ ℝ) ∞) i :=
    hxy i
  dsimp only at hi
  rw [hsup, hsup, Submodule.coe_neg, Submodule.coe_neg, lp.coeFn_neg, lp.coeFn_neg,
    Pi.neg_apply, Pi.neg_apply, ← abs_eq_max_neg, ← abs_eq_max_neg] at hi
  rwa [Real.norm_eq_abs, Real.norm_eq_abs]

private lemma submodule_lp_infty_am_norm {S : Submodule ℝ (lp (fun _ : ι ↦ ℝ) ∞)}
    [Lattice S] (hsup : ∀ (x y : S) (i : ι), ((x ⊔ y : S) : lp (fun _ : ι ↦ ℝ) ∞) i =
      max ((x : lp (fun _ : ι ↦ ℝ) ∞) i) ((y : lp (fun _ : ι ↦ ℝ) ∞) i))
    {x y : S} (hx : ∀ i : ι, (0 : ℝ) ≤ (x : lp (fun _ : ι ↦ ℝ) ∞) i)
    (hy : ∀ i : ι, (0 : ℝ) ≤ (y : lp (fun _ : ι ↦ ℝ) ∞) i) :
    ‖x ⊔ y‖ = max ‖x‖ ‖y‖ := by
  change ‖((x ⊔ y : S) : lp (fun _ : ι ↦ ℝ) ∞)‖ =
    max ‖(x : lp (fun _ : ι ↦ ℝ) ∞)‖ ‖(y : lp (fun _ : ι ↦ ℝ) ∞)‖
  apply le_antisymm
  · refine lp.norm_le_of_forall_le (le_max_of_le_left (norm_nonneg _)) fun i ↦ ?_
    rw [Real.norm_eq_abs, hsup x y i, abs_of_nonneg (le_max_of_le_left (hx i))]
    exact max_le_max
      ((Real.le_norm_self _).trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp (fun _ : ι ↦ ℝ) ∞) i))
      ((Real.le_norm_self _).trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (y : lp (fun _ : ι ↦ ℝ) ∞) i))
  · exact max_le
      (lp.norm_mono ENNReal.top_ne_zero fun i ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hsup x y i,
          abs_of_nonneg (hx i), abs_of_nonneg (le_max_of_le_left (hx i))]
        exact le_max_left _ _)
      (lp.norm_mono ENNReal.top_ne_zero fun i ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hsup x y i,
          abs_of_nonneg (hy i), abs_of_nonneg (le_max_of_le_left (hx i))]
        exact le_max_right _ _)

end LpAndSubmoduleLattices

section ConvergentSeqLattice

/-- Pointwise partial order on `SequenceSpace.ConvergentSeq ℝ`. -/
instance SequenceSpace.ConvergentSeq.instPartialOrder :
    PartialOrder (SequenceSpace.ConvergentSeq ℝ) :=
  PartialOrder.lift (fun x : SequenceSpace.ConvergentSeq ℝ ↦ ((x : lp (fun _ : ℕ ↦ ℝ) ∞) : ℕ → ℝ))
    fun _ _ h ↦ Subtype.ext (lp.ext h)

/-- Pointwise lattice operations on `SequenceSpace.ConvergentSeq ℝ`. -/
noncomputable instance SequenceSpace.ConvergentSeq.instLattice :
    Lattice (SequenceSpace.ConvergentSeq ℝ) where
  sup x y :=
    ⟨(x : lp (fun _ : ℕ ↦ ℝ) ∞) ⊔ (y : lp (fun _ : ℕ ↦ ℝ) ∞),
      (SequenceSpace.mem_convergentSeq_iff ℝ _).mpr <|
        (SequenceSpace.memConvergentSeq_def _).mpr
          ⟨max (SequenceSpace.cLimCLM ℝ x) (SequenceSpace.cLimCLM ℝ y),
            (SequenceSpace.tendsto_cLimCLM ℝ x).max (SequenceSpace.tendsto_cLimCLM ℝ y)⟩⟩
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h1 h2 n := max_le (h1 n) (h2 n)
  inf x y :=
    ⟨(x : lp (fun _ : ℕ ↦ ℝ) ∞) ⊓ (y : lp (fun _ : ℕ ↦ ℝ) ∞),
      (SequenceSpace.mem_convergentSeq_iff ℝ _).mpr <|
        (SequenceSpace.memConvergentSeq_def _).mpr
          ⟨min (SequenceSpace.cLimCLM ℝ x) (SequenceSpace.cLimCLM ℝ y),
            (SequenceSpace.tendsto_cLimCLM ℝ x).min (SequenceSpace.tendsto_cLimCLM ℝ y)⟩⟩
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h1 h2 n := le_min (h1 n) (h2 n)

/-- `SequenceSpace.ConvergentSeq ℝ` is an ordered additive group. -/
instance SequenceSpace.ConvergentSeq.instIsOrderedAddMonoid :
    IsOrderedAddMonoid (SequenceSpace.ConvergentSeq ℝ) where
  add_le_add_left _ _ h _ n := add_le_add_left (h n) _

/-- `SequenceSpace.ConvergentSeq ℝ` has monotone nonnegative scalar multiplication. -/
instance SequenceSpace.ConvergentSeq.instPosSMulMono :
    PosSMulMono ℝ (SequenceSpace.ConvergentSeq ℝ) where
  smul_le_smul_of_nonneg_left _ hc _ _ h n := smul_le_smul_of_nonneg_left (h n) hc

/-- `SequenceSpace.ConvergentSeq ℝ` has a solid lattice norm. -/
instance SequenceSpace.ConvergentSeq.instHasSolidNorm :
    HasSolidNorm (SequenceSpace.ConvergentSeq ℝ) where
  solid {_ _} hxy := submodule_lp_infty_solid (fun _ _ _ ↦ rfl) hxy

/-- `SequenceSpace.ConvergentSeq ℝ` is an AM-space under the supremum norm. -/
instance SequenceSpace.ConvergentSeq.instHasAMNorm :
    HasAMNorm (SequenceSpace.ConvergentSeq ℝ) where
  norm_sup_eq_max {_ _} hx hy := submodule_lp_infty_am_norm (fun _ _ _ ↦ rfl) hx hy

/-- The constant-one sequence `SequenceSpace.cConstOne ℝ` is positive in `ConvergentSeq ℝ`. -/
theorem cConstOne_nonneg : (0 : SequenceSpace.ConvergentSeq ℝ) ≤ SequenceSpace.cConstOne ℝ :=
  fun n ↦ by
    change (0 : ℝ) ≤ ((SequenceSpace.cConstOne ℝ : SequenceSpace.ConvergentSeq ℝ) :
      lp (fun _ : ℕ ↦ ℝ) ∞) n
    rw [SequenceSpace.cConstOne_apply]
    exact zero_le_one

/-- Every `x ∈ SequenceSpace.ConvergentSeq ℝ` satisfies `|x| ≤ ‖x‖ • cConstOne ℝ`. -/
theorem abs_le_norm_smul_cConstOne (x : SequenceSpace.ConvergentSeq ℝ) :
    |x| ≤ ‖x‖ • SequenceSpace.cConstOne ℝ := fun n ↦ by
  change max ((x : lp (fun _ : ℕ ↦ ℝ) ∞) n) (-((x : lp (fun _ : ℕ ↦ ℝ) ∞) n)) ≤
    ‖(x : lp (fun _ : ℕ ↦ ℝ) ∞)‖ * ((SequenceSpace.cConstOne ℝ : SequenceSpace.ConvergentSeq ℝ) :
      lp (fun _ : ℕ ↦ ℝ) ∞) n
  rw [← abs_eq_max_neg, SequenceSpace.cConstOne_apply, mul_one]
  simpa only [Real.norm_eq_abs] using
    lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp (fun _ : ℕ ↦ ℝ) ∞) n

/-- `SequenceSpace.cConstOne ℝ` is a strong order unit in `SequenceSpace.ConvergentSeq ℝ`. -/
theorem exists_smul_cConstOne_ge (x : SequenceSpace.ConvergentSeq ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • SequenceSpace.cConstOne ℝ :=
  ⟨‖x‖, norm_nonneg x, abs_le_norm_smul_cConstOne x⟩

end ConvergentSeqLattice

/-! ### Section 2: Phillips's Lemma, Schur's Property of `ℓ¹`, and Dunford–Pettis Sets -/

section PhillipsAndSchur

private noncomputable def indicatorLp (S : Set ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun k ↦ by classical exact if k ∈ S then (1 : ℝ) else 0,
   memℓp_infty ⟨1, by classical rintro _ ⟨k, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩

private lemma indicatorLp_apply_of_mem {S : Set ℕ} {k : ℕ} (hk : k ∈ S) : indicatorLp S k = 1 := by
  classical
  change (if k ∈ S then (1 : ℝ) else 0) = 1
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

private lemma indicatorLp_apply_of_notMem {S : Set ℕ} {k : ℕ} (hk : k ∉ S) :
    indicatorLp S k = 0 := by
  classical
  change (if k ∈ S then (1 : ℝ) else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

private lemma sum_abs_apply_single_le (ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (F : Finset ℕ) :
    ∑ k ∈ F, |ψ (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| ≤ ‖ψ‖ := by
  let sgn : ℕ → ℝ := fun k ↦ if 0 ≤ ψ (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1) then 1 else -1
  let x : lp (fun _ : ℕ ↦ ℝ) ∞ := ∑ k ∈ F, sgn k • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1
  have hx_norm : ‖x‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
    dsimp [x]; rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hj : j ∈ F
    · rw [Finset.sum_eq_single j]
      · dsimp [sgn]; rw [Pi.single_eq_same, mul_one]; split_ifs <;> norm_num
      · intro k _ hkj
        rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ hkj.symm, smul_zero]
      · intro h; exact absurd hj h
    · rw [Finset.sum_eq_zero]
      · simp
      · intro k hk
        rw [lp.coeFn_smul, Pi.smul_apply,
          lp.single_apply_ne _ _ _ (by rintro rfl; exact hj hk), smul_zero]
  have hψx : ψ x = ∑ k ∈ F, |ψ (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| := by
    dsimp [x]; rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]; dsimp [sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  calc ∑ k ∈ F, |ψ (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| = ψ x := hψx.symm
    _ ≤ |ψ x| := le_abs_self _
    _ ≤ ‖ψ‖ * ‖x‖ := by simpa only [Real.norm_eq_abs] using ψ.le_opNorm x
    _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg ψ)
    _ = ‖ψ‖ := mul_one _

/-- Every continuous linear functional on `ℓ^∞` is absolutely summable along the standard unit
vectors. -/
theorem summable_abs_apply_single (ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :
    Summable fun k : ℕ ↦ |ψ (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| :=
  summable_of_sum_range_le (fun _ ↦ abs_nonneg _) fun n ↦
    sum_abs_apply_single_le ψ (Finset.range n)

private lemma exists_infinite_subpartition_small_indicator
    (ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (F : ℕ → Finset ℕ)
    (hF_disj : Pairwise fun i j ↦ Disjoint (F i) (F j))
    {N : Set ℕ} (hN_inf : N.Infinite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N' : Set ℕ, N' ⊆ N ∧ N'.Infinite ∧
      ∀ C : Set ℕ, C ⊆ ⋃ m ∈ N', (F m : Set ℕ) → |ψ (indicatorLp C)| < δ := by
  let e : ℕ ↪ N := hN_inf.natEmbedding
  let subN : ℕ → Set ℕ := fun p ↦ {m : ℕ | ∃ q : ℕ, m = (e (Nat.pair p q)).1}
  have hsubN_sub : ∀ p, subN p ⊆ N := by rintro p m ⟨q, rfl⟩; exact (e (Nat.pair p q)).2
  have hsubN_inf : ∀ p, (subN p).Infinite := fun p ↦ by
    have hinj : Function.Injective fun q : ℕ ↦ (e (Nat.pair p q)).1 := fun q₁ q₂ hq ↦
      (Nat.pair_eq_pair.mp (e.injective (Subtype.ext hq))).2
    exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  have hsubN_disj : Pairwise fun p₁ p₂ ↦ Disjoint (subN p₁) (subN p₂) := fun p₁ p₂ hpne ↦
    Set.disjoint_left.mpr fun m ⟨q₁, h1⟩ ⟨q₂, h2⟩ ↦
      hpne (Nat.pair_eq_pair.mp (e.injective (Subtype.ext (h1.symm.trans h2)))).1
  let B : ℕ → Set ℕ := fun p ↦ ⋃ m ∈ subN p, (F m : Set ℕ)
  have hB_disj : Pairwise fun p₁ p₂ ↦ Disjoint (B p₁) (B p₂) := fun p₁ p₂ hpne ↦
    Set.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      obtain ⟨m₁, hm₁, hkF₁⟩ := Set.mem_iUnion₂.mp hk₁
      obtain ⟨m₂, hm₂, hkF₂⟩ := Set.mem_iUnion₂.mp hk₂
      have hm_ne : m₁ ≠ m₂ := by
        rintro rfl; exact Set.disjoint_left.mp (hsubN_disj hpne) hm₁ hm₂
      exact Finset.disjoint_left.mp (hF_disj hm_ne) hkF₁ hkF₂
  by_contra hno; push Not at hno
  choose C hC_sub hC_ge using fun p : ℕ ↦ hno (subN p) (hsubN_sub p) (hsubN_inf p)
  obtain ⟨P, hP⟩ := exists_nat_gt (‖ψ‖ / δ)
  let sgn : ℕ → ℝ := fun p ↦ if 0 ≤ ψ (indicatorLp (C p)) then 1 else -1
  let x : lp (fun _ : ℕ ↦ ℝ) ∞ := ∑ p ∈ Finset.range P, sgn p • indicatorLp (C p)
  have hx_norm : ‖x‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
    dsimp [x]; rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hex : ∃ p ∈ Finset.range P, k ∈ C p
    · obtain ⟨p₀, hp₀, hkC₀⟩ := hex
      rw [Finset.sum_eq_single p₀]
      · dsimp [sgn]; rw [indicatorLp_apply_of_mem hkC₀, mul_one]; split_ifs <;> norm_num
      · intro p _ hpne
        have hkCp : k ∉ C p := fun hkCp ↦
          Set.disjoint_left.mp (hB_disj hpne.symm) (hC_sub p₀ hkC₀) (hC_sub p hkCp)
        rw [lp.coeFn_smul, Pi.smul_apply, indicatorLp_apply_of_notMem hkCp, smul_zero]
      · intro h; exact absurd hp₀ h
    · push Not at hex; rw [Finset.sum_eq_zero]
      · simp
      · intro p hp
        rw [lp.coeFn_smul, Pi.smul_apply, indicatorLp_apply_of_notMem (hex p hp), smul_zero]
  have hψx : ψ x = ∑ p ∈ Finset.range P, |ψ (indicatorLp (C p))| := by
    dsimp [x]; rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, smul_eq_mul]; dsimp [sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hge_sum : (P : ℝ) * δ ≤ ∑ p ∈ Finset.range P, |ψ (indicatorLp (C p))| :=
    (by simp : (P : ℝ) * δ = ∑ _ ∈ Finset.range P, δ).trans_le (Finset.sum_le_sum fun p _ ↦ hC_ge p)
  have hle_norm : ∑ p ∈ Finset.range P, |ψ (indicatorLp (C p))| ≤ ‖ψ‖ := by
    calc ∑ p ∈ Finset.range P, |ψ (indicatorLp (C p))| = ψ x := hψx.symm
      _ ≤ |ψ x| := le_abs_self _
      _ ≤ ‖ψ‖ * ‖x‖ := by simpa only [Real.norm_eq_abs] using ψ.le_opNorm x
      _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg ψ)
      _ = ‖ψ‖ := mul_one _
  have : ‖ψ‖ < (P : ℝ) * δ := (div_lt_iff₀ hδ).mp hP
  linarith

private lemma finset_double_sum_single_apply {F : ℕ → Finset ℕ}
    (hF_disj : Pairwise fun i j ↦ Disjoint (F i) (F j))
    (mSeq : ℕ → ℕ) (hmSeq : Function.Injective mSeq)
    (S : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ S, ∑ i ∈ F (mSeq j), (c i) • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ i 1) k =
      by classical exact if ∃ j ∈ S, k ∈ F (mSeq j) then c k else 0 := by
  classical
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hex : ∃ j ∈ S, k ∈ F (mSeq j)
  · obtain ⟨j₀, hj₀, hk₀⟩ := hex
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨j₀, hj₀, hk₀⟩ h, Finset.sum_eq_single j₀]
    · rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik.symm]
      · intro h; exact absurd hk₀ h
    · intro j _ hjj₀
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_zero]
      intro i hi
      have hki : k ≠ i := fun h ↦
        Finset.disjoint_left.mp (hF_disj (hmSeq.ne hjj₀.symm)) hk₀ (h ▸ hi)
      simp [hki]
    · intro h; exact absurd hj₀ h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex, Finset.sum_eq_zero]
    intro j hj
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_zero]
    intro i hi
    have hki : k ≠ i := fun h ↦ hex ⟨j, hj, h ▸ hi⟩
    simp [hki]

/-- **Phillips's lemma**: every weak*-null sequence `(φ_n)` in `(ℓ^∞)*` satisfies
`∑' k, |φ_n(e_k)| → 0` as `n → ∞`. -/
theorem phillips_lemma {φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hφ : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (φ n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑' k : ℕ, |φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)|)
      Filter.atTop (nhds 0) := by
  classical
  let a : ℕ → ℕ → ℝ := fun n k ↦ φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)
  have ha_pt : ∀ k : ℕ, Filter.Tendsto (fun n ↦ a n k) Filter.atTop (nhds 0) :=
    fun k ↦ (tendsto_toWeakDual_zero_iff.mp hφ) (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  let ε : ℝ := ε₀ / 5
  have hε : 0 < ε := by positivity
  have hfreq_ge : ∀ N : ℕ, ∃ n ≥ N, 5 * ε ≤ ∑' k : ℕ, |a n k| := fun N ↦ by
    obtain ⟨n, hn, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hdist
    exact ⟨n, hn, by linarith [show ε₀ = 5 * ε by dsimp [ε]; ring]⟩
  have hstep : ∀ (p : ℕ × Finset ℕ),
      ∃ q : ℕ × Finset ℕ, p.1 < q.1 ∧ Disjoint p.2 q.2 ∧
        (∑ k ∈ p.2, |a q.1 k|) < ε ∧ 3 * ε < ∑ k ∈ q.2, |a q.1 k| := by
    rintro ⟨nPrev, G⟩
    have hG_tendsto : Filter.Tendsto (fun n ↦ ∑ k ∈ G, |a n k|) Filter.atTop (nhds 0) := by
      induction G using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih => simpa [Finset.sum_insert hks] using (ha_pt k).abs.add ih
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hG_tendsto ε hε
    obtain ⟨n, hn_ge, htsum_ge⟩ := hfreq_ge (max (nPrev + 1) N₁)
    have hn_gt : nPrev < n := Nat.lt_of_succ_le ((le_max_left _ _).trans hn_ge)
    have hG_lt : ∑ k ∈ G, |a n k| < ε := by
      have h1 := hN₁ n ((le_max_right _ _).trans hn_ge)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h1
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      ((summable_abs_apply_single (φ n)).hasSum.tendsto_sum_nat) (ε / 2) (half_pos hε)
    have hK0 : (∑' k, |a n k|) - ∑ k ∈ Finset.range K, |a n k| < ε / 2 := by
      have h1 := hK K le_rfl
      rwa [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((summable_abs_apply_single (φ n)).sum_le_tsum
          (Finset.range K) fun _ _ ↦ abs_nonneg _))] at h1
    let F : Finset ℕ := Finset.range K \ G
    have hdisj : Disjoint G F := Finset.disjoint_sdiff
    have hunion_eq :
        (∑ k ∈ G, |a n k|) + (∑ k ∈ F, |a n k|) = ∑ k ∈ Finset.range K ∪ G, |a n k| :=
      (Finset.sum_union hdisj).symm.trans
        (by rw [Finset.union_sdiff_self_eq_union, Finset.union_comm])
    have hrange_le : (∑ k ∈ Finset.range K, |a n k|) ≤ ∑ k ∈ Finset.range K ∪ G, |a n k| :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ abs_nonneg _
    refine ⟨⟨n, F⟩, hn_gt, hdisj, hG_lt, ?_⟩
    dsimp only; linarith
  let state : ℕ → ℕ × Finset ℕ × Finset ℕ := fun m ↦
    Nat.rec
      (let q := Classical.choose (hstep ⟨0, ∅⟩); ⟨q.1, q.2, q.2⟩)
      (fun _ ih ↦
        let q := Classical.choose (hstep ⟨ih.1, ih.2.2⟩)
        ⟨q.1, q.2, ih.2.2 ∪ q.2⟩) m
  let nSeq : ℕ → ℕ := fun m ↦ (state m).1
  let F : ℕ → Finset ℕ := fun m ↦ (state m).2.1
  let G : ℕ → Finset ℕ := fun m ↦ (state m).2.2
  have hn_mono : StrictMono nSeq := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hstep ⟨(state m).1, (state m).2.2⟩)).1
  have hF_sub_G : ∀ m, F m ⊆ G m := fun m ↦ by
    cases m with | zero => exact Finset.Subset.refl _ | succ _ => exact Finset.subset_union_right
  have hG_mono : Monotone G := monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left
  have hF_disj : Pairwise fun i j ↦ Disjoint (F i) (F j) := by
    suffices hlt : ∀ i j, i < j → Disjoint (F i) (F j) from fun i j hij ↦
      (lt_or_gt_of_ne hij).elim (hlt i j) fun h ↦ (hlt j i h).symm
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (Classical.choose_spec (hstep ⟨(state k).1, (state k).2.2⟩)).2.1.mono_left
      ((hF_sub_G i).trans (hG_mono (Nat.lt_succ_iff.mp hij)))
  have hF_large : ∀ m, 3 * ε < ∑ k ∈ F m, |a (nSeq m) k| := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hstep ⟨0, ∅⟩)).2.2.2
    | succ m => exact (Classical.choose_spec (hstep ⟨(state m).1, (state m).2.2⟩)).2.2.2
  have hG_prev_small : ∀ m, (∑ k ∈ G m, |a (nSeq (m + 1)) k|) < ε := fun m ↦
    (Classical.choose_spec (hstep ⟨(state m).1, (state m).2.2⟩)).2.2.1
  let SubState := {N : Set ℕ // N.Infinite}
  have subStep : ∀ s : SubState,
      ∃ (m : ℕ) (s' : SubState), m ∈ s.1 ∧ (∀ j ∈ s'.1, m < j) ∧ s'.1 ⊆ s.1 ∧
        ∀ C : Set ℕ, C ⊆ ⋃ j ∈ s'.1, (F j : Set ℕ) → |φ (nSeq m) (indicatorLp C)| < ε / 2 := by
    rintro ⟨N, hN⟩
    let m : ℕ := Nat.find hN.nonempty
    obtain ⟨N', hN'_sub, hN'_inf, hN'_small⟩ :=
      exists_infinite_subpartition_small_indicator (φ (nSeq m)) F hF_disj
        (hN.sdiff (Set.finite_singleton m)) (half_pos hε)
    refine ⟨m, ⟨N', hN'_inf⟩, Nat.find_spec hN.nonempty, fun j hj ↦ ?_,
      fun j hj ↦ (hN'_sub hj).1, hN'_small⟩
    exact lt_of_le_of_ne (Nat.find_min' hN.nonempty (hN'_sub hj).1)
      (fun h ↦ (hN'_sub hj).2 (Set.mem_singleton_iff.mpr h.symm))
  let chain : ℕ → Σ' (m : ℕ), SubState := fun r ↦
    Nat.rec
      (let w := Classical.choose (subStep ⟨Set.univ, Set.infinite_univ⟩)
       ⟨w, Classical.choose (Classical.choose_spec (subStep ⟨Set.univ, Set.infinite_univ⟩))⟩)
      (fun _ ih ↦
        let w := Classical.choose (subStep ih.2)
        ⟨w, Classical.choose (Classical.choose_spec (subStep ih.2))⟩) r
  let mSeq : ℕ → ℕ := fun r ↦ (chain r).1
  have hmSeq_zero : mSeq 0 ∈ (Set.univ : Set ℕ) ∧ (∀ j ∈ (chain 0).2.1, mSeq 0 < j) ∧
      (chain 0).2.1 ⊆ Set.univ ∧
      ∀ C : Set ℕ, C ⊆ ⋃ j ∈ (chain 0).2.1, (F j : Set ℕ) →
        |φ (nSeq (mSeq 0)) (indicatorLp C)| < ε / 2 :=
    Classical.choose_spec (Classical.choose_spec (subStep ⟨Set.univ, Set.infinite_univ⟩))
  have hmSeq_succ : ∀ r : ℕ, mSeq (r + 1) ∈ (chain r).2.1 ∧
      (∀ j ∈ (chain (r + 1)).2.1, mSeq (r + 1) < j) ∧ (chain (r + 1)).2.1 ⊆ (chain r).2.1 ∧
      ∀ C : Set ℕ, C ⊆ ⋃ j ∈ (chain (r + 1)).2.1, (F j : Set ℕ) →
        |φ (nSeq (mSeq (r + 1))) (indicatorLp C)| < ε / 2 := fun r ↦
    Classical.choose_spec (Classical.choose_spec (subStep (chain r).2))
  have hmSeq_mono : StrictMono mSeq := strictMono_nat_of_lt_succ fun r ↦ by
    cases r with
    | zero => exact hmSeq_zero.2.1 (mSeq 1) (hmSeq_succ 0).1
    | succ r => exact (hmSeq_succ r).2.1 (mSeq (r + 2)) (hmSeq_succ (r + 1)).1
  have hchain_sub : ∀ r₁ r₂, r₁ ≤ r₂ → (chain r₂).2.1 ⊆ (chain r₁).2.1 := by
    intro r₁ r₂ hr; induction hr with
    | refl => exact Set.Subset.refl _
    | @step k _ ih => exact (hmSeq_succ k).2.2.1.trans ih
  have hmSeq_mem_chain : ∀ r j, r < j → mSeq j ∈ (chain r).2.1 := fun r j hrj ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact hchain_sub r k (Nat.lt_succ_iff.mp hrj) (hmSeq_succ k).1
  let xFun : ℕ → ℝ := fun k ↦
    if h : ∃ r : ℕ, k ∈ F (mSeq r) then
      if 0 ≤ a (nSeq (mSeq (Classical.choose h))) k then 1 else -1
    else 0
  let x : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨xFun, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩; dsimp [xFun]; split_ifs <;> simp⟩⟩
  have hx_on_F : ∀ (r k : ℕ), k ∈ F (mSeq r) →
      x k = if 0 ≤ a (nSeq (mSeq r)) k then 1 else -1 := by
    intro r k hk
    have hex : ∃ r' : ℕ, k ∈ F (mSeq r') := ⟨r, hk⟩
    change (if h : ∃ r' : ℕ, k ∈ F (mSeq r') then
      if 0 ≤ a (nSeq (mSeq (Classical.choose h))) k then 1 else -1 else 0) = _
    rw [dite_eq_left]
    · have hr_eq : Classical.choose hex = r := by
        by_contra hne
        exact Finset.disjoint_left.mp (hF_disj (hmSeq_mono.injective.ne hne))
          (Classical.choose_spec hex) hk
      rw [hr_eq]
    · exact hex
  have hx_outside : ∀ k : ℕ, (∀ r : ℕ, k ∉ F (mSeq r)) → x k = 0 := by
    intro k hk
    have hnex : ¬ ∃ r' : ℕ, k ∈ F (mSeq r') := fun ⟨r, hr⟩ ↦ hk r hr
    change (if h : ∃ r' : ℕ, k ∈ F (mSeq r') then
      if 0 ≤ a (nSeq (mSeq (Classical.choose h))) k then 1 else -1 else 0) = 0
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hnex
  have hlower : ∀ r : ℕ, ε ≤ |φ (nSeq (mSeq (r + 1))) x| := by
    intro r
    let idx := r + 1
    let xHead : lp (fun _ : ℕ ↦ ℝ) ∞ :=
      ∑ j ∈ Finset.range idx, ∑ k ∈ F (mSeq j), (x k) • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1
    let xMid : lp (fun _ : ℕ ↦ ℝ) ∞ :=
      ∑ j ∈ {idx}, ∑ k ∈ F (mSeq j), (x k) • lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1
    let C_pos : Set ℕ := {k : ℕ | ∃ j > idx, k ∈ F (mSeq j) ∧ 0 ≤ a (nSeq (mSeq j)) k}
    let C_neg : Set ℕ := {k : ℕ | ∃ j > idx, k ∈ F (mSeq j) ∧ ¬ 0 ≤ a (nSeq (mSeq j)) k}
    let xTail : lp (fun _ : ℕ ↦ ℝ) ∞ := indicatorLp C_pos - indicatorLp C_neg
    have hC_pos_sub : C_pos ⊆ ⋃ j ∈ (chain idx).2.1, (F j : Set ℕ) := by
      rintro k ⟨j, hj, hkF, _⟩
      exact Set.mem_iUnion₂.mpr ⟨mSeq j, hmSeq_mem_chain idx j hj, Finset.mem_coe.mpr hkF⟩
    have hC_neg_sub : C_neg ⊆ ⋃ j ∈ (chain idx).2.1, (F j : Set ℕ) := by
      rintro k ⟨j, hj, hkF, _⟩
      exact Set.mem_iUnion₂.mpr ⟨mSeq j, hmSeq_mem_chain idx j hj, Finset.mem_coe.mpr hkF⟩
    have hxHead_apply : ∀ k : ℕ,
        xHead k = if ∃ j ∈ Finset.range idx, k ∈ F (mSeq j) then x k else 0 :=
      finset_double_sum_single_apply hF_disj mSeq hmSeq_mono.injective (Finset.range idx)
        (fun k ↦ x k)
    have hxMid_apply : ∀ k : ℕ,
        xMid k = if ∃ j ∈ ({idx} : Finset ℕ), k ∈ F (mSeq j) then x k else 0 :=
      finset_double_sum_single_apply hF_disj mSeq hmSeq_mono.injective {idx} (fun k ↦ x k)
    have hx_split : x = xHead + xMid + xTail := by
      ext k
      rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, hxHead_apply, hxMid_apply]
      change x k = _ + _ + (indicatorLp C_pos k - indicatorLp C_neg k)
      by_cases hex : ∃ j : ℕ, k ∈ F (mSeq j)
      · obtain ⟨j, hj⟩ := hex
        have huniq : ∀ j', k ∈ F (mSeq j') → j' = j := fun j' hj' ↦ by
          by_contra hne
          exact Finset.disjoint_left.mp (hF_disj (hmSeq_mono.injective.ne hne)) hj' hj
        rcases lt_trichotomy j idx with hj_lt | rfl | hj_gt
        · have h1 : ∃ j' ∈ Finset.range idx, k ∈ F (mSeq j') := ⟨j, Finset.mem_range.mpr hj_lt, hj⟩
          have h2 : ¬ ∃ j' ∈ ({idx} : Finset ℕ), k ∈ F (mSeq j') := by
            rintro ⟨j', hj', hkj'⟩; simp [huniq j' hkj'] at hj'; omega
          have hnp : k ∉ C_pos := by rintro ⟨j', hj', hkj', _⟩; have := huniq j' hkj'; omega
          have hnn : k ∉ C_neg := by rintro ⟨j', hj', hkj', _⟩; have := huniq j' hkj'; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            indicatorLp_apply_of_notMem hnp, indicatorLp_apply_of_notMem hnn]; ring
        · have h1 : ¬ ∃ j' ∈ Finset.range idx, k ∈ F (mSeq j') := by
            rintro ⟨j', hj', hkj'⟩; simp [huniq j' hkj'] at hj'
          have h2 : ∃ j' ∈ ({idx} : Finset ℕ), k ∈ F (mSeq j') :=
            ⟨idx, Finset.mem_singleton_self _, hj⟩
          have hnp : k ∉ C_pos := by rintro ⟨j', hj', hkj', _⟩; have := huniq j' hkj'; omega
          have hnn : k ∉ C_neg := by rintro ⟨j', hj', hkj', _⟩; have := huniq j' hkj'; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            indicatorLp_apply_of_notMem hnp, indicatorLp_apply_of_notMem hnn]; ring
        · have h1 : ¬ ∃ j' ∈ Finset.range idx, k ∈ F (mSeq j') := by
            rintro ⟨j', hj', hkj'⟩; simp [huniq j' hkj'] at hj'; omega
          have h2 : ¬ ∃ j' ∈ ({idx} : Finset ℕ), k ∈ F (mSeq j') := by
            rintro ⟨j', hj', hkj'⟩; simp [huniq j' hkj'] at hj'; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            hx_on_F j k hj]
          by_cases ha0 : 0 ≤ a (nSeq (mSeq j)) k
          · have hp : k ∈ C_pos := ⟨j, hj_gt, hj, ha0⟩
            have hnn : k ∉ C_neg := by
              rintro ⟨j', _, hkj', hna⟩; rw [huniq j' hkj'] at hna; exact hna ha0
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ha0 h,
              indicatorLp_apply_of_mem hp, indicatorLp_apply_of_notMem hnn]; ring
          · have hnp : k ∉ C_pos := by
              rintro ⟨j', _, hkj', ha'⟩; rw [huniq j' hkj'] at ha'; exact ha0 ha'
            have hn : k ∈ C_neg := ⟨j, hj_gt, hj, ha0⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
              indicatorLp_apply_of_notMem hnp, indicatorLp_apply_of_mem hn]; ring
      · push Not at hex
        have h1 : ¬ ∃ j' ∈ Finset.range idx, k ∈ F (mSeq j') := fun ⟨j', _, h⟩ ↦ hex j' h
        have h2 : ¬ ∃ j' ∈ ({idx} : Finset ℕ), k ∈ F (mSeq j') := fun ⟨j', _, h⟩ ↦ hex j' h
        have hnp : k ∉ C_pos := fun ⟨j', _, h, _⟩ ↦ hex j' h
        have hnn : k ∉ C_neg := fun ⟨j', _, h, _⟩ ↦ hex j' h
        rw [hx_outside k hex, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          indicatorLp_apply_of_notMem hnp, indicatorLp_apply_of_notMem hnn]; ring
    have hMid_val : φ (nSeq (mSeq idx)) xMid = ∑ k ∈ F (mSeq idx), |a (nSeq (mSeq idx)) k| := by
      dsimp [xMid]; rw [Finset.sum_singleton, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_smul, smul_eq_mul, hx_on_F idx k hk]
      change (if 0 ≤ a (nSeq (mSeq idx)) k then 1 else -1) * a (nSeq (mSeq idx)) k = _
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hHead_bound : |φ (nSeq (mSeq idx)) xHead| < ε := by
      have hm_pos : 1 ≤ mSeq idx :=
        Nat.succ_le_of_lt ((Nat.zero_le (mSeq 0)).trans_lt (hmSeq_mono (Nat.zero_lt_succ r)))
      obtain ⟨m₀, hm₀⟩ : ∃ m₀, mSeq idx = m₀ + 1 := ⟨mSeq idx - 1, by omega⟩
      let S_head : Finset ℕ := (Finset.range idx).biUnion (fun j ↦ F (mSeq j))
      have hS_sub : S_head ⊆ G m₀ := fun k hk ↦ by
        obtain ⟨j, hj, hkF⟩ := Finset.mem_biUnion.mp hk
        have hmj_le : mSeq j ≤ m₀ := by have := hmSeq_mono (Finset.mem_range.mp hj); omega
        exact hG_mono hmj_le (hF_sub_G (mSeq j) hkF)
      have hHead_sum : φ (nSeq (mSeq idx)) xHead = ∑ k ∈ S_head, x k * a (nSeq (mSeq idx)) k := by
        dsimp [xHead, S_head]
        rw [map_sum, Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hF_disj (hmSeq_mono.injective.ne hne)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
      calc |φ (nSeq (mSeq idx)) xHead|
          = |∑ k ∈ S_head, x k * a (nSeq (mSeq idx)) k| := by rw [hHead_sum]
        _ ≤ ∑ k ∈ S_head, |x k * a (nSeq (mSeq idx)) k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ S_head, |x k| * |a (nSeq (mSeq idx)) k| := by simp_rw [abs_mul]
        _ ≤ ∑ k ∈ S_head, 1 * |a (nSeq (mSeq idx)) k| := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            obtain ⟨j, _, hkF⟩ := Finset.mem_biUnion.mp hk
            have hxk1 : |x k| = 1 := by rw [hx_on_F j k hkF]; split_ifs <;> norm_num
            rw [hxk1]
        _ = ∑ k ∈ S_head, |a (nSeq (mSeq idx)) k| := by simp
        _ ≤ ∑ k ∈ G m₀, |a (nSeq (mSeq idx)) k| :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ abs_nonneg _
        _ < ε := by rw [hm₀]; exact hG_prev_small m₀
    have hTail_bound : |φ (nSeq (mSeq idx)) xTail| < ε := by
      dsimp [xTail]; rw [map_sub]
      calc |φ (nSeq (mSeq idx)) (indicatorLp C_pos) - φ (nSeq (mSeq idx)) (indicatorLp C_neg)|
          ≤ |φ (nSeq (mSeq idx)) (indicatorLp C_pos)| +
              |φ (nSeq (mSeq idx)) (indicatorLp C_neg)| := abs_sub _ _
        _ < ε / 2 + ε / 2 :=
            add_lt_add ((hmSeq_succ r).2.2.2 C_pos hC_pos_sub)
              ((hmSeq_succ r).2.2.2 C_neg hC_neg_sub)
        _ = ε := add_halves ε
    have hMid_ge : 3 * ε < φ (nSeq (mSeq idx)) xMid := by rw [hMid_val]; exact hF_large (mSeq idx)
    rw [hx_split, map_add, map_add]
    set H := φ (nSeq (mSeq idx)) xHead
    set M := φ (nSeq (mSeq idx)) xMid
    set T := φ (nSeq (mSeq idx)) xTail
    have h1 : M ≤ |H + M + T| + |H| + |T| := by
      calc M = (H + M + T) - (H + T) := by ring
        _ ≤ |(H + M + T) - (H + T)| := le_abs_self _
        _ ≤ |H + M + T| + |H + T| := abs_sub _ _
        _ ≤ |H + M + T| + (|H| + |T|) := add_le_add_right (abs_add_le H T) |H + M + T|
        _ = |H + M + T| + |H| + |T| := by ring
    linarith
  have hx_tendsto : Filter.Tendsto (fun r : ℕ ↦ φ (nSeq (mSeq (r + 1))) x) Filter.atTop (nhds 0) :=
    ((tendsto_toWeakDual_zero_iff.mp hφ) x).comp
      (hn_mono.comp (hmSeq_mono.comp
        (strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _))).tendsto_atTop
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hx_tendsto ε hε
  have hR0 : |φ (nSeq (mSeq (R + 1))) x| < ε := by
    have h1 := hR R le_rfl; rwa [Real.dist_eq, sub_zero] at h1
  linarith [hlower R]

/-- **Schur's property of `ℓ¹`**: every weakly null sequence in `lp (fun _ : ℕ ↦ ℝ) 1` converges
to `0` in norm. -/
theorem tendsto_norm_zero_of_tendsto_toWeakSpace_lp_one {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 1}
    (hx : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (x n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ‖x n‖) Filter.atTop (nhds 0) := by
  let J := lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top
  let φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := fun n ↦
    { toLinearMap :=
        { toFun y := J y (x n)
          map_add' _ _ := by simp
          map_smul' _ _ := by simp }
      cont :=
        ((ContinuousLinearMap.apply ℝ ℝ (x n)).comp
          J.toContinuousLinearEquiv.toContinuousLinearMap).continuous }
  have hφ_apply : ∀ (n : ℕ) (y : lp (fun _ : ℕ ↦ ℝ) ∞), φ n y = J y (x n) := fun _ _ ↦ rfl
  have hφ_ws : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (φ n)) Filter.atTop (nhds 0) :=
    tendsto_toWeakDual_zero_iff.mpr fun y ↦ by
      simp_rw [hφ_apply]
      have hf0 : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (x n))
          Filter.atTop (nhds (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) 0)) := by rwa [map_zero]
      simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto
        (𝕜 := ℝ) (E := lp (fun _ : ℕ ↦ ℝ) 1) (x := 0)).mp hf0 (J y)
  have hφ_single : ∀ (n k : ℕ), φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1) = x n k := by
    intro n k
    rw [hφ_apply, lp.dualEquiv_apply (p := ∞) (q := 1), tsum_eq_single k]
    · simp
    · intro j hjk; simp [hjk]
  have hnorm_eq : ∀ n : ℕ, ‖x n‖ = ∑' k : ℕ, |φ n (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1)| := by
    intro n
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, div_self one_ne_zero, hφ_single]
  simp_rw [hnorm_eq]
  exact phillips_lemma hφ_ws

/-- Every bounded subset of `c₀ = C₀(ℕ, ℝ)` is a Dunford–Pettis set. -/
theorem isDunfordPettisSet_of_isBounded_zeroAtInfty_nat {A : Set C₀(ℕ, ℝ)}
    (hA : Bornology.IsBounded A) : IsDunfordPettisSet A := by
  rw [isDunfordPettisSet_iff]
  refine ⟨hA, fun f hf ↦ tendstoUniformlyZeroOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hA
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let E :=
    (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let a : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ E (f n)
  have ha_weak : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (a n))
      Filter.atTop (nhds 0) := by
    have h0 := ((WeakSpace.map E).continuous.tendsto 0).comp hf
    rwa [map_zero] at h0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_norm_zero_of_tendsto_toWeakSpace_lp_one ha_weak) (ε / R) (div_pos hε hR)
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  have hfn_norm : ‖f n‖ = ‖a n‖ :=
    ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm.norm_map (f n)).symm
  have ha_lt : ‖a n‖ < ε / R := by
    have h1 := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  calc ‖f n x‖ ≤ ‖f n‖ * ‖x‖ := (f n).le_opNorm x
    _ = ‖a n‖ * ‖x‖ := by rw [hfn_norm]
    _ ≤ ‖a n‖ * R := mul_le_mul_of_nonneg_left ((hR₀ x hx).trans (le_max_left R₀ 1)) (norm_nonneg _)
    _ < (ε / R) * R := mul_lt_mul_of_pos_right ha_lt hR
    _ = ε := div_mul_cancel₀ ε hR.ne'

/-- Every bounded subset of `c = SequenceSpace.ConvergentSeq ℝ` is a Dunford–Pettis set. -/
theorem isDunfordPettisSet_of_isBounded_convergentSeq {A : Set (SequenceSpace.ConvergentSeq ℝ)}
    (hA : Bornology.IsBounded A) : IsDunfordPettisSet A := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hA
  let R : ℝ := max R₀ 0
  let A₁ : Set (SequenceSpace.ConvergentSeq ℝ) :=
    (fun r : ℝ ↦ r • SequenceSpace.cConstOne ℝ) '' Metric.closedBall 0 R
  let A₂ : Set (SequenceSpace.ConvergentSeq ℝ) :=
    (SequenceSpace.c0ToConvergentSeqLI ℝ).toContinuousLinearMap ''
      (SequenceSpace.cToC0CLM ℝ '' A)
  have hA₁_comp : IsCompact A₁ :=
    (isCompact_closedBall (0 : ℝ) R).image (continuous_id.smul continuous_const)
  have hA₁ : IsDunfordPettisSet A₁ :=
    isDunfordPettisSet_of_isCompact_closure (by rwa [hA₁_comp.isClosed.closure_eq])
  have hA₂ : IsDunfordPettisSet A₂ :=
    (isDunfordPettisSet_of_isBounded_zeroAtInfty_nat
      ((SequenceSpace.cToC0CLM ℝ).lipschitzWith.isBounded_image hA)).image_clm
      (SequenceSpace.c0ToConvergentSeqLI ℝ).toContinuousLinearMap
  refine (hA₁.add hA₂).subset fun x hx ↦ ?_
  have hlim_le : ‖SequenceSpace.cLimCLM ℝ x‖ ≤ R := by
    calc ‖SequenceSpace.cLimCLM ℝ x‖ ≤ ‖SequenceSpace.cLimCLM ℝ‖ * ‖x‖ :=
          (SequenceSpace.cLimCLM ℝ).le_opNorm x
      _ = ‖x‖ := by rw [SequenceSpace.norm_cLimCLM, one_mul]
      _ ≤ R := (hR₀ x hx).trans (le_max_left R₀ 0)
  refine ⟨SequenceSpace.cLimCLM ℝ x • SequenceSpace.cConstOne ℝ,
    ⟨SequenceSpace.cLimCLM ℝ x,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hlim_le, rfl⟩,
    SequenceSpace.c0ToConvergentSeqLI ℝ (SequenceSpace.cToC0CLM ℝ x),
    ⟨SequenceSpace.cToC0CLM ℝ x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
  exact (SequenceSpace.eq_cLimCLM_smul_add_cToC0CLM ℝ x).symm

end PhillipsAndSchur

/-! ### Section 3: Identity Operator on `c₀` (Remark 1(c) & Section 2.4) -/

section SharedDisjointWitnesses

/-- The standard basis family in `C₀(ℕ, ℝ)` is disjoint bounded. -/
theorem isDisjointBounded_range_c0_single :
    IsDisjointBounded (Set.range fun n : ℕ ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)) := by
  rw [isDisjointBounded_iff]
  refine ⟨isPairwiseDisjoint_iff.mpr ?_, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩⟩
  · rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (by rw [h])
    rw [VectorLattice.disjoint_iff]; ext k
    change min |(ZeroAtInftyContinuousMap.single m (1 : ℝ)) k|
      |(ZeroAtInftyContinuousMap.single n (1 : ℝ)) k| = 0
    by_cases hkm : k = m
    · subst hkm; simp [hmn]
    · simp [hkm]
  · rintro _ ⟨n, rfl⟩; simp

/-- Any injective family of standard basis vectors in `ℓ^p` is disjoint bounded. -/
theorem isDisjointBounded_range_lp_single (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    IsDisjointBounded (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) p (f n) 1) := by
  rw [isDisjointBounded_iff]
  refine ⟨isPairwiseDisjoint_iff.mpr ?_, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩⟩
  · rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩ hne
    have hmn : f m ≠ f n := hf.ne fun h ↦ hne (by rw [h])
    rw [VectorLattice.disjoint_iff]; ext k
    have hmin : (|lp.single (E := fun _ : ℕ ↦ ℝ) p (f m) 1| ⊓
        |lp.single (E := fun _ : ℕ ↦ ℝ) p (f n) 1|) k =
        min |(lp.single (E := fun _ : ℕ ↦ ℝ) p (f m) 1) k|
          |(lp.single (E := fun _ : ℕ ↦ ℝ) p (f n) 1) k| := rfl
    rw [hmin, lp.coeFn_zero, Pi.zero_apply]
    by_cases hkm : k = f m
    · subst hkm; simp [hmn]
    · simp [hkm]
  · rintro _ ⟨n, rfl⟩
    rw [lp.norm_single (zero_lt_one.trans_le Fact.out), Real.norm_eq_abs, abs_one]

end SharedDisjointWitnesses

section IdentityC0Examples

/-- **Remark 1(c)**: `I_{c₀}` is an Andrews operator. -/
theorem isAndrewsOperator_id_zeroAtInfty_nat :
    IsAndrewsOperator (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) := by
  rw [isAndrewsOperator_iff]
  simpa using isDunfordPettisSet_of_isBounded_zeroAtInfty_nat
    (Metric.isBounded_closedBall (x := (0 : C₀(ℕ, ℝ))) (r := 1))

/-- **Section 2.4 / Section 2.5**: `I_{c₀}` is not d-limited. -/
theorem not_isDLimited_id_zeroAtInfty_nat :
    ¬ IsDLimited (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) := by
  intro hid
  let D : Set C₀(ℕ, ℝ) := Set.range fun n : ℕ ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)
  let f : ℕ → StrongDual ℝ C₀(ℕ, ℝ) := fun n ↦ ZeroAtInftyContinuousMap.evalCLM ℝ n
  have hf_ws : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) :=
    tendsto_toWeakDual_zero_iff.mpr fun g ↦ by
      simp_rw [f, ZeroAtInftyContinuousMap.evalCLM_apply, ← Nat.cofinite_eq_atTop]
      exact g.tendsto_cofinite
  obtain ⟨N, hN⟩ := tendstoUniformlyZeroOn_iff.mp
    ((isLimitedSet_iff.mp ((isDLimited_iff.mp hid) D isDisjointBounded_range_c0_single)).2 f hf_ws)
    (1 / 2 : ℝ) (by norm_num)
  have hval := hN N le_rfl (ZeroAtInftyContinuousMap.single N (1 : ℝ))
    (mem_image_of_mem _ (mem_range_self N))
  simp [f] at hval
  linarith

/-- **Remark 1(c)**: `I_{c₀}` is not a limited operator. -/
theorem not_isLimitedOperator_id_zeroAtInfty_nat :
    ¬ IsLimitedOperator (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) := fun hlim ↦
  not_isDLimited_id_zeroAtInfty_nat hlim.isDLimited

/-- **Remark 1(c)**: `I_{c₀}` is not weakly compact. -/
theorem not_isWeaklyCompact_id_zeroAtInfty_nat :
    ¬ (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)).IsWeaklyCompact := by
  rw [ContinuousLinearMap.isWeaklyCompact_id_iff]
  exact ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual

end IdentityC0Examples

/-! ### Section 4: Countably Supported Bounded Functions `ℓ_ω^∞(Γ)` and AM-Space Erratum -/

section CountablySupportedAndErratum

/-- The Banach lattice `ℓ_ω^∞(Γ)` of bounded real-valued functions on `Γ` with countable support. -/
def CountablySupportedBoundedFun (Γ : Type*) : Submodule ℝ (lp (fun _ : Γ ↦ ℝ) ∞) where
  carrier := {x : lp (fun _ : Γ ↦ ℝ) ∞ | (Function.support (x : Γ → ℝ)).Countable}
  add_mem' {x y} hx hy := (hx.union hy).mono fun γ hγ ↦ by
    simp only [Function.mem_support, lp.coeFn_add, Pi.add_apply, ne_eq] at hγ
    by_cases hx0 : x γ = 0
    · exact Or.inr fun hy0 ↦ hγ (by simp [hx0, hy0])
    · exact Or.inl hx0
  zero_mem' := by change (Function.support (0 : Γ → ℝ)).Countable; simp
  smul_mem' _ {x} hx := hx.mono fun _ hγ ↦ by
    simp only [Function.mem_support, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      mul_ne_zero_iff] at hγ
    exact hγ.2

@[simp]
lemma mem_countablySupportedBoundedFun_iff {Γ : Type*} (x : lp (fun _ : Γ ↦ ℝ) ∞) :
    x ∈ CountablySupportedBoundedFun Γ ↔ (Function.support (x : Γ → ℝ)).Countable := Iff.rfl

theorem isClosed_countablySupportedBoundedFun (Γ : Type*) :
    IsClosed (CountablySupportedBoundedFun Γ : Set (lp (fun _ : Γ ↦ ℝ) ∞)) := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  rw [SetLike.mem_coe, mem_countablySupportedBoundedFun_iff]
  refine (Set.countable_iUnion fun n ↦ hu n).mono fun γ hγ ↦ ?_
  simp only [Function.mem_support, ne_eq] at hγ
  have hev : Filter.Tendsto (fun n ↦ u n γ) Filter.atTop (nhds (x γ)) :=
    ((lp.lipschitzWith_one_eval ∞ γ).continuous.tendsto x).comp hlim
  obtain ⟨n, hn⟩ := (hev.eventually_ne hγ).exists
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

instance instCompleteSpaceCountablySupportedBoundedFun (Γ : Type*) :
    CompleteSpace (CountablySupportedBoundedFun Γ) :=
  (isClosed_countablySupportedBoundedFun Γ).completeSpace_coe

instance instPartialOrderCountablySupportedBoundedFun (Γ : Type*) :
    PartialOrder (CountablySupportedBoundedFun Γ) :=
  PartialOrder.lift (fun x : CountablySupportedBoundedFun Γ ↦ ((x : lp (fun _ : Γ ↦ ℝ) ∞) : Γ → ℝ))
    fun _ _ h ↦ Subtype.ext (lp.ext h)

instance instLatticeCountablySupportedBoundedFun (Γ : Type*) :
    Lattice (CountablySupportedBoundedFun Γ) where
  sup x y :=
    ⟨(x : lp (fun _ : Γ ↦ ℝ) ∞) ⊔ (y : lp (fun _ : Γ ↦ ℝ) ∞),
      (mem_countablySupportedBoundedFun_iff _).mpr <|
        (((mem_countablySupportedBoundedFun_iff _).mp x.2).union
          ((mem_countablySupportedBoundedFun_iff _).mp y.2)).mono fun γ hγ ↦ by
            change max ((x : lp (fun _ : Γ ↦ ℝ) ∞) γ) ((y : lp (fun _ : Γ ↦ ℝ) ∞) γ) ≠ 0 at hγ
            rcases le_total ((x : lp (fun _ : Γ ↦ ℝ) ∞) γ) ((y : lp (fun _ : Γ ↦ ℝ) ∞) γ) with h | h
            · rw [max_eq_right h] at hγ; exact Or.inr hγ
            · rw [max_eq_left h] at hγ; exact Or.inl hγ⟩
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h1 h2 γ := max_le (h1 γ) (h2 γ)
  inf x y :=
    ⟨(x : lp (fun _ : Γ ↦ ℝ) ∞) ⊓ (y : lp (fun _ : Γ ↦ ℝ) ∞),
      (mem_countablySupportedBoundedFun_iff _).mpr <|
        (((mem_countablySupportedBoundedFun_iff _).mp x.2).union
          ((mem_countablySupportedBoundedFun_iff _).mp y.2)).mono fun γ hγ ↦ by
            change min ((x : lp (fun _ : Γ ↦ ℝ) ∞) γ) ((y : lp (fun _ : Γ ↦ ℝ) ∞) γ) ≠ 0 at hγ
            rcases le_total ((x : lp (fun _ : Γ ↦ ℝ) ∞) γ) ((y : lp (fun _ : Γ ↦ ℝ) ∞) γ) with h | h
            · rw [min_eq_left h] at hγ; exact Or.inl hγ
            · rw [min_eq_right h] at hγ; exact Or.inr hγ⟩
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h1 h2 γ := le_min (h1 γ) (h2 γ)

instance instIsOrderedAddMonoidCountablySupportedBoundedFun (Γ : Type*) :
    IsOrderedAddMonoid (CountablySupportedBoundedFun Γ) where
  add_le_add_left _ _ h _ γ := add_le_add_left (h γ) _

instance instPosSMulMonoCountablySupportedBoundedFun (Γ : Type*) :
    PosSMulMono ℝ (CountablySupportedBoundedFun Γ) where
  smul_le_smul_of_nonneg_left _ hc _ _ h γ := smul_le_smul_of_nonneg_left (h γ) hc

instance instHasSolidNormCountablySupportedBoundedFun (Γ : Type*) :
    HasSolidNorm (CountablySupportedBoundedFun Γ) where
  solid {_ _} hxy := submodule_lp_infty_solid (fun _ _ _ ↦ rfl) hxy

instance instHasAMNormCountablySupportedBoundedFun (Γ : Type*) :
    HasAMNorm (CountablySupportedBoundedFun Γ) where
  norm_sup_eq_max {_ _} hx hy := submodule_lp_infty_am_norm (fun _ _ _ ↦ rfl) hx hy

/-- Point-mass element `e_γ` in `CountablySupportedBoundedFun Γ`. -/
noncomputable def singleCountablySupportedBoundedFun {Γ : Type*} (γ : Γ) (a : ℝ) :
    CountablySupportedBoundedFun Γ := by
  classical
  exact ⟨lp.single (E := fun _ : Γ ↦ ℝ) ∞ γ a,
    (mem_countablySupportedBoundedFun_iff _).mpr <|
      (Set.finite_singleton γ).countable.mono fun η hη ↦ by
        simp only [Function.mem_support, lp.single_apply, ne_eq] at hη
        by_contra hne
        exact hη (Pi.single_eq_of_ne (M := fun _ : Γ ↦ ℝ) hne a)⟩

@[simp]
lemma singleCountablySupportedBoundedFun_apply_self {Γ : Type*} (γ : Γ) (a : ℝ) :
    ((singleCountablySupportedBoundedFun γ a : CountablySupportedBoundedFun Γ) :
      lp (fun _ : Γ ↦ ℝ) ∞) γ = a := by
  classical
  change lp.single (E := fun _ : Γ ↦ ℝ) ∞ γ a γ = a
  exact lp.single_apply_self (E := fun _ : Γ ↦ ℝ) ∞ γ a

lemma singleCountablySupportedBoundedFun_apply_ne {Γ : Type*} {γ η : Γ} (h : η ≠ γ) (a : ℝ) :
    ((singleCountablySupportedBoundedFun γ a : CountablySupportedBoundedFun Γ) :
      lp (fun _ : Γ ↦ ℝ) ∞) η = 0 := by
  classical
  change lp.single (E := fun _ : Γ ↦ ℝ) ∞ γ a η = 0
  exact lp.single_apply_ne (E := fun _ : Γ ↦ ℝ) ∞ γ a h

lemma norm_singleCountablySupportedBoundedFun {Γ : Type*} (γ : Γ) (a : ℝ) :
    ‖singleCountablySupportedBoundedFun γ a‖ = |a| := by
  classical
  change ‖lp.single (E := fun _ : Γ ↦ ℝ) ∞ γ a‖ = |a|
  simpa only [Real.norm_eq_abs] using lp.norm_single (E := fun _ : Γ ↦ ℝ) ENNReal.zero_lt_top γ a

/-- **Section 2.1 (`ℓ_ω^∞(Γ)`)**: `I_{ℓ_ω^∞(Γ)}` is `σd`-order bounded for every index set `Γ`. -/
theorem isSigmaDOrderBounded_id_countablySupportedBoundedFun (Γ : Type*) :
    IsSigmaDOrderBounded (ContinuousLinearMap.id ℝ (CountablySupportedBoundedFun Γ)) := by
  rw [isSigmaDOrderBounded_iff]
  intro D hD hD_count
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hD.isBounded
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  let S : Set Γ := ⋃ x ∈ D, Function.support ((x : lp (fun _ : Γ ↦ ℝ) ∞) : Γ → ℝ)
  have hS_count : S.Countable := hD_count.biUnion fun x _ ↦
    (mem_countablySupportedBoundedFun_iff (x : lp (fun _ : Γ ↦ ℝ) ∞)).mp x.2
  let uLp : lp (fun _ : Γ ↦ ℝ) ∞ :=
    ⟨fun γ ↦ by classical exact if γ ∈ S then R else 0,
     memℓp_infty ⟨R, by
       classical rintro _ ⟨γ, rfl⟩; dsimp only; split_ifs <;> simp [abs_of_nonneg hR, hR]⟩⟩
  have hu_supp : (Function.support (uLp : Γ → ℝ)).Countable := by
    refine hS_count.mono fun γ hγ ↦ ?_
    simp only [Function.mem_support, ne_eq] at hγ
    by_contra hnot
    classical
    change (if γ ∈ S then R else 0) ≠ 0 at hγ
    exact hγ (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  let u : CountablySupportedBoundedFun Γ :=
    ⟨uLp, (mem_countablySupportedBoundedFun_iff uLp).mpr hu_supp⟩
  refine isOrderBoundedSet_iff_exists_nonneg_abs_le.mpr ⟨u, fun γ ↦ ?_, ?_⟩
  · classical
    change 0 ≤ if γ ∈ S then R else 0
    split_ifs <;> linarith
  · rintro _ ⟨x, hx, rfl⟩ γ
    change max ((x : lp (fun _ : Γ ↦ ℝ) ∞) γ) (-((x : lp (fun _ : Γ ↦ ℝ) ∞) γ)) ≤
      (u : lp (fun _ : Γ ↦ ℝ) ∞) γ
    rw [← abs_eq_max_neg]
    classical
    change |(x : lp (fun _ : Γ ↦ ℝ) ∞) γ| ≤ if γ ∈ S then R else 0
    by_cases hγ : γ ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hγ h]
      exact (by simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp (fun _ : Γ ↦ ℝ) ∞) γ :
        |(x : lp (fun _ : Γ ↦ ℝ) ∞) γ| ≤ ‖(x : lp (fun _ : Γ ↦ ℝ) ∞)‖).trans
        ((hR₀ x hx).trans (le_max_left R₀ 0))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hγ]
      have hx0 : (x : lp (fun _ : Γ ↦ ℝ) ∞) γ = 0 := by
        by_contra hne; exact hγ (Set.mem_iUnion₂.mpr ⟨x, hx, hne⟩)
      simp [hx0]

/-- **Section 2.1 (`ℓ_ω^∞(Γ)`)**: for an uncountable set `Γ`, `I_{ℓ_ω^∞(Γ)}` is not
d-semi-compact (and hence not d-order bounded). -/
theorem not_isDSemiCompact_id_countablySupportedBoundedFun {Γ : Type*} (hΓ : ¬ Countable Γ) :
    ¬ IsDSemiCompact (ContinuousLinearMap.id ℝ (CountablySupportedBoundedFun Γ)) := by
  intro hsemi
  let D : Set (CountablySupportedBoundedFun Γ) :=
    Set.range fun γ : Γ ↦ singleCountablySupportedBoundedFun γ 1
  have hD : IsDisjointBounded D := by
    rw [isDisjointBounded_iff]
    refine ⟨isPairwiseDisjoint_iff.mpr ?_, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩⟩
    · rintro x y ⟨γ₁, rfl⟩ ⟨γ₂, rfl⟩ hne
      have hγ : γ₁ ≠ γ₂ := fun h ↦ hne (by rw [h])
      rw [VectorLattice.disjoint_iff]; ext η
      change min |((singleCountablySupportedBoundedFun γ₁ 1 : CountablySupportedBoundedFun Γ) :
        lp (fun _ : Γ ↦ ℝ) ∞) η|
        |((singleCountablySupportedBoundedFun γ₂ 1 : CountablySupportedBoundedFun Γ) :
          lp (fun _ : Γ ↦ ℝ) ∞) η| = 0
      by_cases h1 : η = γ₁
      · subst h1; simp [singleCountablySupportedBoundedFun_apply_ne hγ 1]
      · simp [singleCountablySupportedBoundedFun_apply_ne h1 1]
    · rintro _ ⟨γ, rfl⟩; rw [norm_singleCountablySupportedBoundedFun, abs_one]
  rw [isDSemiCompact_iff] at hsemi
  obtain ⟨a, b, hab⟩ := (isAlmostOrderBoundedSet_iff.mp (hsemi D hD)) (1 / 2 : ℝ) (by norm_num)
  let S : Set Γ := Function.support ((a : lp (fun _ : Γ ↦ ℝ) ∞) : Γ → ℝ) ∪
    Function.support ((b : lp (fun _ : Γ ↦ ℝ) ∞) : Γ → ℝ)
  have hS_count : S.Countable :=
    ((mem_countablySupportedBoundedFun_iff _).mp a.2).union
      ((mem_countablySupportedBoundedFun_iff _).mp b.2)
  have hex_notMem : ∃ γ₀ : Γ, γ₀ ∉ S := by
    by_contra hall; push Not at hall
    exact hΓ ((Set.countable_univ_iff).mp (hS_count.mono fun γ _ ↦ hall γ))
  obtain ⟨γ₀, hγ₀⟩ := hex_notMem
  have ha0 : (a : lp (fun _ : Γ ↦ ℝ) ∞) γ₀ = 0 := by by_contra hne; exact hγ₀ (Or.inl hne)
  have hb0 : (b : lp (fun _ : Γ ↦ ℝ) ∞) γ₀ = 0 := by by_contra hne; exact hγ₀ (Or.inr hne)
  obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, hyz⟩ := hab (mem_image_of_mem _ (mem_range_self γ₀))
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hy_eval : (y : lp (fun _ : Γ ↦ ℝ) ∞) γ₀ = 0 :=
    le_antisymm ((hy.2 γ₀).trans_eq hb0) (ha0.symm.trans_le (hy.1 γ₀))
  have hz_eval : |(z : lp (fun _ : Γ ↦ ℝ) ∞) γ₀| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (z : lp (fun _ : Γ ↦ ℝ) ∞) γ₀).trans hz
  have heval :=
    congrArg (fun w : CountablySupportedBoundedFun Γ ↦ (w : lp (fun _ : Γ ↦ ℝ) ∞) γ₀) hyz
  change (y : lp (fun _ : Γ ↦ ℝ) ∞) γ₀ + (1 / 2 : ℝ) * (z : lp (fun _ : Γ ↦ ℝ) ∞) γ₀ =
    ((singleCountablySupportedBoundedFun γ₀ 1 : CountablySupportedBoundedFun Γ) :
      lp (fun _ : Γ ↦ ℝ) ∞) γ₀ at heval
  rw [hy_eval, singleCountablySupportedBoundedFun_apply_self, zero_add] at heval
  have hle : (1 / 2 : ℝ) * (z : lp (fun _ : Γ ↦ ℝ) ∞) γ₀ ≤ 1 / 2 := by
    nlinarith [(abs_le.mp hz_eval).2]
  linarith

/-- **Section 2.1 AM-space erratum counterexample**: `SequenceSpace.ConvergentSeq ℝ` is an AM-space
with strong order unit `SequenceSpace.cConstOne ℝ`, yet the continuous projection
`SequenceSpace.cToC0CLM ℝ : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ)` is not d-order bounded. -/
theorem not_isDOrderBounded_cToC0CLM :
    ¬ IsDOrderBounded (SequenceSpace.cToC0CLM ℝ) := by
  intro hdo
  let D : Set (SequenceSpace.ConvergentSeq ℝ) :=
    Set.range fun k : ℕ ↦ SequenceSpace.cSingle ℝ k 1
  have hD : IsDisjointBounded D := by
    rw [isDisjointBounded_iff]
    refine ⟨isPairwiseDisjoint_iff.mpr ?_, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩⟩
    · rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩ hne
      have hmn : m ≠ n := fun h ↦ hne (by rw [h])
      rw [VectorLattice.disjoint_iff]; ext k
      change min |((SequenceSpace.cSingle ℝ m 1 : SequenceSpace.ConvergentSeq ℝ) :
        lp (fun _ : ℕ ↦ ℝ) ∞) k|
        |((SequenceSpace.cSingle ℝ n 1 : SequenceSpace.ConvergentSeq ℝ) :
          lp (fun _ : ℕ ↦ ℝ) ∞) k| = 0
      by_cases hkm : k = m
      · subst hkm; simp [hmn]
      · simp [hkm]
    · rintro _ ⟨k, rfl⟩; simp
  rw [isDOrderBounded_iff] at hdo
  obtain ⟨a, b, hab⟩ := isOrderBoundedSet_iff.mp (hdo D hD)
  have hb_ge : ∀ k : ℕ, 1 ≤ b k := fun k ↦ by
    have hmem : SequenceSpace.cToC0CLM ℝ (SequenceSpace.cSingle ℝ k 1) ∈ Set.Icc a b :=
      hab (mem_image_of_mem _ (mem_range_self k))
    have hk := ZeroAtInftyContinuousMap.le_def.mp hmem.2 k
    simpa [SequenceSpace.cToC0CLM_apply] using hk
  have hb_atTop : Filter.Tendsto (fun k : ℕ ↦ b k) Filter.atTop (nhds 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact b.tendsto_cofinite
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto' hb_atTop hb_ge
  linarith

end CountablySupportedAndErratum


end Papers.arxiv_2401_08792
