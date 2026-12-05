module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.Model
public import Papers.arxiv_2406_10319.RankGenerating
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Coordinate Splitting and Off-Diagonal Fiber Measures

Internal measure-theoretic decomposition separating the first `ℓ` diagonal entries from all
off-diagonal entries of `ModelSpace n`, used to derive the conditional rank-generating integral
formulas (`arXiv:2406.10319`, Eqs. `(4)` and `(6.6)`):

1. `edgeLaw`, `IsDiagEntry`, `OffDiagPair`, `splitDiagCoords`, `splitDiagLaw`,
   `measurePreserving_splitDiagCoords`.
2. `goodOff`, `rankBit`, `isStable_and_totalRankLeft_iff_split`, `offDiag_fiber_measure`.
3. `pi_uniformMeasure_zero_one_eq_restrict`, `integrableOn_integral_cube`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open MeasureTheory ProbabilityTheory TauCeti.Probability Polynomial
open scoped ENNReal BigOperators

/-- Single-edge law `(X_{i,j}, Y_{i,j}, A_{i,j})` under `Uniform(0, 1]^2 × Bernoulli(p)`. -/
noncomputable def edgeLaw (p : unitInterval) : Measure (ℝ × ℝ × Bool) :=
  (uniformMeasure 0 1).prod ((uniformMeasure 0 1).prod (bernoulliMeasure true false p))

theorem edgeLaw_def (p : unitInterval) :
    edgeLaw p =
      (uniformMeasure 0 1).prod ((uniformMeasure 0 1).prod (bernoulliMeasure true false p)) := by
  rfl

instance instIsProbabilityMeasureEdgeLaw (p : unitInterval) :
    IsProbabilityMeasure (edgeLaw p) := by unfold edgeLaw; infer_instance

/-- Probability that an edge fails the admissibility test (`A_{i,j} = false`). -/
theorem bernoulliMeasure_true (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide)]
  exact ENNReal.ofReal_coe_nnreal.symm

private theorem bernoulliMeasure_false (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by decide) rfl,
    ← ENNReal.ofReal_coe_nnreal]
  rfl

private theorem uniformMeasure_Ioi_zero_one {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    uniformMeasure 0 1 (Set.Ioi b) = ENNReal.ofReal (1 - b) := by
  have hun : Set.Ioi b ∪ {b} = Set.Ici b := by ext t; simp [le_iff_lt_or_eq]
  have hs : uniformMeasure 0 1 {b} = 0 := by
    rw [uniformMeasure_apply]
    exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left (measure_singleton b))
  have heq : uniformMeasure 0 1 (Set.Ioi b) = uniformMeasure 0 1 (Set.Ici b) := by
    rw [← hun, measure_union (by simp) (measurableSet_singleton b), hs, add_zero]
  rw [heq, uniformMeasure_Ici zero_lt_one hb.1, sub_zero, div_one]

private theorem edgeLaw_not_adm (p : unitInterval) :
    edgeLaw p {t : ℝ × ℝ × Bool | t.2.2 ≠ true} = ENNReal.ofReal (1 - (p : ℝ)) := by
  have hset : {t : ℝ × ℝ × Bool | t.2.2 ≠ true} =
      (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) := by
    ext ⟨u, v, b⟩; cases b <;> simp
  rw [hset, edgeLaw, Measure.prod_prod, Measure.prod_prod, bernoulliMeasure_false]; simp

private theorem edgeLaw_not_adm_and_lt_left (p : unitInterval) {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    edgeLaw p {t : ℝ × ℝ × Bool | ¬ (t.2.2 = true ∧ t.1 < a)} =
      ENNReal.ofReal (1 - (p : ℝ) * a) := by
  have hset : {t : ℝ × ℝ × Bool | ¬ (t.2.2 = true ∧ t.1 < a)} =
      ((Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool))) ∪
        (Set.Ici a ×ˢ ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool))) := by
    ext ⟨u, v, b⟩; cases b <;> simp [not_lt]
  have hdisj : Disjoint
      ((Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)))
      (Set.Ici a ×ˢ ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool))) := by
    rw [Set.disjoint_left]; rintro ⟨u, v, b⟩ ⟨_, _, h1⟩ ⟨_, _, h2⟩; simp_all
  rw [hset, measure_union hdisj
      (measurableSet_Ici.prod (MeasurableSet.univ.prod (measurableSet_singleton true))),
    edgeLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    bernoulliMeasure_false, bernoulliMeasure_true, uniformMeasure_Ici zero_lt_one ha.1]
  simp only [measure_univ, sub_zero, div_one, one_mul]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ha.2), ← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2)
    (mul_nonneg (sub_nonneg.mpr ha.2) p.2.1)]
  congr 1; ring

private theorem edgeLaw_not_adm_and_lt_right (p : unitInterval) {b : ℝ} (hb : b ∈ Set.Icc 0 1) :
    edgeLaw p {t : ℝ × ℝ × Bool | ¬ (t.2.2 = true ∧ t.2.1 < b)} =
      ENNReal.ofReal (1 - (p : ℝ) * b) := by
  have hset : {t : ℝ × ℝ × Bool | ¬ (t.2.2 = true ∧ t.2.1 < b)} =
      ((Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool))) ∪
        ((Set.univ : Set ℝ) ×ˢ (Set.Ici b ×ˢ ({true} : Set Bool))) := by
    ext ⟨u, v, c⟩; cases c <;> simp [not_lt]
  have hdisj : Disjoint
      ((Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)))
      ((Set.univ : Set ℝ) ×ˢ (Set.Ici b ×ˢ ({true} : Set Bool))) := by
    rw [Set.disjoint_left]; rintro ⟨u, v, c⟩ ⟨_, _, h1⟩ ⟨_, _, h2⟩; simp_all
  rw [hset, measure_union hdisj
      (MeasurableSet.univ.prod (measurableSet_Ici.prod (measurableSet_singleton true))),
    edgeLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    bernoulliMeasure_false, bernoulliMeasure_true, uniformMeasure_Ici zero_lt_one hb.1]
  simp only [measure_univ, sub_zero, div_one, one_mul]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hb.2), ← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2)
    (mul_nonneg (sub_nonneg.mpr hb.2) p.2.1)]
  congr 1; ring

private theorem edgeLaw_adm_and_lt_left_and_gt_right (p : unitInterval)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    edgeLaw p {t : ℝ × ℝ × Bool | t.2.2 = true ∧ t.1 < a ∧ b < t.2.1} =
      ENNReal.ofReal ((p : ℝ) * a * (1 - b)) := by
  have hset : {t : ℝ × ℝ × Bool | t.2.2 = true ∧ t.1 < a ∧ b < t.2.1} =
      Set.Iio a ×ˢ (Set.Ioi b ×ˢ ({true} : Set Bool)) := by
    ext ⟨u, v, c⟩; cases c <;> simp [and_comm]
  rw [hset, edgeLaw, Measure.prod_prod, Measure.prod_prod, uniformMeasure_Iio zero_lt_one ha.2,
    uniformMeasure_Ioi_zero_one hb, bernoulliMeasure_true]
  simp only [sub_zero, div_one]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hb.2), ← ENNReal.ofReal_mul ha.1]
  congr 1; ring

/-- Predicate characterizing entries on the first `ℓ` diagonal positions of `Fin n × Fin n`. -/
def IsDiagEntry (n ℓ : ℕ) (ij : Fin n × Fin n) : Prop :=
  ij.1 = ij.2 ∧ (ij.1 : ℕ) < ℓ

theorem isDiagEntry_def (n ℓ : ℕ) (ij : Fin n × Fin n) :
    IsDiagEntry n ℓ ij ↔ ij.1 = ij.2 ∧ (ij.1 : ℕ) < ℓ := Iff.rfl

instance instDecidablePredIsDiagEntry (n ℓ : ℕ) : DecidablePred (IsDiagEntry n ℓ) :=
  fun ij ↦ inferInstanceAs (Decidable (ij.1 = ij.2 ∧ (ij.1 : ℕ) < ℓ))

/-- Type of matrix entries outside the first `ℓ` diagonal positions. -/
abbrev OffDiagPair (n ℓ : ℕ) := {ij : Fin n × Fin n // ¬ IsDiagEntry n ℓ ij}

private def diagEquiv (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    Fin ℓ ≃ {ij : Fin n × Fin n // IsDiagEntry n ℓ ij} where
  toFun i := ⟨(Fin.castLE hℓ i, Fin.castLE hℓ i), ⟨rfl, i.isLt⟩⟩
  invFun d := ⟨d.1.1, d.2.2⟩
  left_inv _ := Fin.ext rfl
  right_inv d := Subtype.ext (Prod.ext rfl d.2.1)

/-- Decomposition of `ModelSpace n` into the first `ℓ` diagonal scores/admissibilities and the
remaining off-diagonal edge triples. -/
def splitDiagCoords (n ℓ : ℕ) (hℓ : ℓ ≤ n) (z : ModelSpace n) :
    (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) × (OffDiagPair n ℓ → ℝ × ℝ × Bool) :=
  (fun i ↦ z.1 (Fin.castLE hℓ i, Fin.castLE hℓ i),
   fun j ↦ z.2.1 (Fin.castLE hℓ j, Fin.castLE hℓ j),
   fun i ↦ z.2.2 (Fin.castLE hℓ i, Fin.castLE hℓ i),
   fun e ↦ (z.1 e.1, z.2.1 e.1, z.2.2 e.1))

theorem splitDiagCoords_def (n ℓ : ℕ) (hℓ : ℓ ≤ n) (z : ModelSpace n) :
    splitDiagCoords n ℓ hℓ z =
      (fun i ↦ z.1 (Fin.castLE hℓ i, Fin.castLE hℓ i),
       fun j ↦ z.2.1 (Fin.castLE hℓ j, Fin.castLE hℓ j),
       fun i ↦ z.2.2 (Fin.castLE hℓ i, Fin.castLE hℓ i),
       fun e ↦ (z.1 e.1, z.2.1 e.1, z.2.2 e.1)) := by
  rfl

/-- Product probability measure on the split `(diag_X, diag_Y, diag_A, offDiag)` space. -/
noncomputable def splitDiagLaw (n ℓ : ℕ) (p : unitInterval) :
    Measure ((Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
      (OffDiagPair n ℓ → ℝ × ℝ × Bool)) :=
  (Measure.pi fun _ : Fin ℓ ↦ uniformMeasure 0 1).prod
    ((Measure.pi fun _ : Fin ℓ ↦ uniformMeasure 0 1).prod
      ((Measure.pi fun _ : Fin ℓ ↦ bernoulliMeasure true false p).prod
        (Measure.pi fun _ : OffDiagPair n ℓ ↦ edgeLaw p)))

theorem splitDiagLaw_def (n ℓ : ℕ) (p : unitInterval) :
    splitDiagLaw n ℓ p =
      (Measure.pi fun _ : Fin ℓ ↦ uniformMeasure 0 1).prod
        ((Measure.pi fun _ : Fin ℓ ↦ uniformMeasure 0 1).prod
          ((Measure.pi fun _ : Fin ℓ ↦ bernoulliMeasure true false p).prod
            (Measure.pi fun _ : OffDiagPair n ℓ ↦ edgeLaw p))) := by
  rfl

instance instIsProbabilityMeasureSplitDiagLaw (n ℓ : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (splitDiagLaw n ℓ p) := by unfold splitDiagLaw; infer_instance

private def offProdEquiv (n ℓ : ℕ) :
    (OffDiagPair n ℓ → ℝ × ℝ × Bool) ≃ᵐ
      (OffDiagPair n ℓ → ℝ) × (OffDiagPair n ℓ → ℝ) × (OffDiagPair n ℓ → Bool) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ × Bool) (OffDiagPair n ℓ)).trans
    ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool (OffDiagPair n ℓ)))

private theorem measurePreserving_offProdEquiv (n ℓ : ℕ) (p : unitInterval) :
    MeasurePreserving (offProdEquiv n ℓ) (Measure.pi fun _ : OffDiagPair n ℓ ↦ edgeLaw p)
      ((Measure.pi fun _ : OffDiagPair n ℓ ↦ uniformMeasure 0 1).prod
        ((Measure.pi fun _ : OffDiagPair n ℓ ↦ uniformMeasure 0 1).prod
          (Measure.pi fun _ : OffDiagPair n ℓ ↦ bernoulliMeasure true false p))) := by
  unfold offProdEquiv edgeLaw
  exact ((MeasurePreserving.id _).prod (measurePreserving_arrowProdEquivProdArrow _ _ _ _ _)).comp
    (measurePreserving_arrowProdEquivProdArrow _ _ _ _ _)

private theorem measurePreserving_pi_split_diag {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    MeasurePreserving
      (fun f : Fin n × Fin n → α ↦
        (fun i : Fin ℓ ↦ f (Fin.castLE hℓ i, Fin.castLE hℓ i), fun e : OffDiagPair n ℓ ↦ f e.1))
      (Measure.pi fun _ : Fin n × Fin n ↦ μ)
      ((Measure.pi fun _ : Fin ℓ ↦ μ).prod (Measure.pi fun _ : OffDiagPair n ℓ ↦ μ)) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin n ↦ μ) (IsDiagEntry n ℓ)
  have h2 := (measurePreserving_piCongrLeft
    (fun _ : {ij : Fin n × Fin n // IsDiagEntry n ℓ ij} ↦ μ) (diagEquiv n ℓ hℓ)).symm
    (MeasurableEquiv.piCongrLeft _ (diagEquiv n ℓ hℓ))
  convert (h2.prod (MeasurePreserving.id _)).comp h1 using 1
  funext f
  refine Prod.ext (funext fun i ↦ ?_) rfl
  exact (Equiv.piCongrLeft_symm_apply (fun _ ↦ α) (diagEquiv n ℓ hℓ) (fun d ↦ f d.1) i).symm

private theorem measurePreserving_prodSwapMiddle {α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (ν₁ : Measure β₁) (μ₂ : Measure α₂) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    MeasurePreserving (fun q : (α₁ × β₁) × (α₂ × β₂) ↦ (q.1.1, q.2.1, q.1.2, q.2.2))
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) (μ₁.prod (μ₂.prod (ν₁.prod ν₂))) := by
  have h1 := measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)
  have h2 := (measurePreserving_prodAssoc ν₁ μ₂ ν₂).symm MeasurableEquiv.prodAssoc
  have h3 := (Measure.measurePreserving_swap (μ := ν₁) (ν := μ₂)).prod (MeasurePreserving.id ν₂)
  have h4 := measurePreserving_prodAssoc μ₂ ν₁ ν₂
  convert ((MeasurePreserving.id μ₁).prod ((h4.comp h3).comp h2)).comp h1 using 1
  funext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private theorem measurePreserving_rearrange {α₁ β₁ α₂ β₂ α₃ β₃ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂]
    [MeasurableSpace β₂] [MeasurableSpace α₃] [MeasurableSpace β₃]
    (μ₁ : Measure α₁) (ν₁ : Measure β₁) (μ₂ : Measure α₂) (ν₂ : Measure β₂)
    (μ₃ : Measure α₃) (ν₃ : Measure β₃)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₂] [IsProbabilityMeasure μ₃] [IsProbabilityMeasure ν₃] :
    MeasurePreserving
      (fun q : (α₁ × β₁) × (α₂ × β₂) × (α₃ × β₃) ↦
        (q.1.1, q.2.1.1, q.2.2.1, q.1.2, q.2.1.2, q.2.2.2))
      ((μ₁.prod ν₁).prod ((μ₂.prod ν₂).prod (μ₃.prod ν₃)))
      (μ₁.prod (μ₂.prod (μ₃.prod (ν₁.prod (ν₂.prod ν₃))))) := by
  have hA := (MeasurePreserving.id (μ₁.prod ν₁)).prod (measurePreserving_prodSwapMiddle μ₂ ν₂ μ₃ ν₃)
  have hB := (MeasurePreserving.id (μ₁.prod ν₁)).prod
    ((measurePreserving_prodAssoc μ₂ μ₃ (ν₂.prod ν₃)).symm MeasurableEquiv.prodAssoc)
  have hC := measurePreserving_prodSwapMiddle μ₁ ν₁ (μ₂.prod μ₃) (ν₂.prod ν₃)
  have hD := (MeasurePreserving.id μ₁).prod
    (measurePreserving_prodAssoc μ₂ μ₃ (ν₁.prod (ν₂.prod ν₃)))
  convert (hD.comp (hC.comp (hB.comp hA))) using 1
  funext ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- `splitDiagCoords n ℓ hℓ` pushes `constrainedModelLaw n p` forward to `splitDiagLaw n ℓ p`. -/
theorem measurePreserving_splitDiagCoords (n ℓ : ℕ) (hℓ : ℓ ≤ n) (p : unitInterval) :
    MeasurePreserving (splitDiagCoords n ℓ hℓ) (constrainedModelLaw n p) (splitDiagLaw n ℓ p) := by
  let eFull := ((MeasurableEquiv.refl (Fin ℓ → ℝ)).prodCongr
    ((MeasurableEquiv.refl (Fin ℓ → ℝ)).prodCongr
      ((MeasurableEquiv.refl (Fin ℓ → Bool)).prodCongr (offProdEquiv n ℓ))))
  have hFull : MeasurePreserving (eFull ∘ splitDiagCoords n ℓ hℓ) (constrainedModelLaw n p)
      ((Measure.pi fun _ : Fin ℓ ↦ uniformMeasure 0 1).prod
        ((Measure.pi fun _ : Fin ℓ ↦ uniformMeasure 0 1).prod
          ((Measure.pi fun _ : Fin ℓ ↦ bernoulliMeasure true false p).prod
            ((Measure.pi fun _ : OffDiagPair n ℓ ↦ uniformMeasure 0 1).prod
              ((Measure.pi fun _ : OffDiagPair n ℓ ↦ uniformMeasure 0 1).prod
                (Measure.pi fun _ : OffDiagPair n ℓ ↦ bernoulliMeasure true false p)))))) := by
    rw [constrainedModelLaw_def]
    have hX := measurePreserving_pi_split_diag (uniformMeasure 0 1) n ℓ hℓ
    have hA := measurePreserving_pi_split_diag (bernoulliMeasure true false p) n ℓ hℓ
    convert (measurePreserving_rearrange _ _ _ _ _ _).comp (hX.prod (hX.prod hA)) using 1
    funext ⟨_, _, _⟩; rfl
  have heFull_mp : MeasurePreserving eFull (splitDiagLaw n ℓ p) _ :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
      ((MeasurePreserving.id _).prod (measurePreserving_offProdEquiv n ℓ p)))
  have hcomp : splitDiagCoords n ℓ hℓ = eFull.symm ∘ (eFull ∘ splitDiagCoords n ℓ hℓ) := by
    ext z <;> simp [eFull, splitDiagCoords]
  rw [hcomp]
  exact (heFull_mp.symm eFull).comp hFull

private abbrev isInOff {n ℓ : ℕ} (e : OffDiagPair n ℓ) : Prop :=
  (e.1.1 : ℕ) < ℓ ∧ (e.1.2 : ℕ) < ℓ

/-- Non-blocking condition at off-diagonal entry `e` given diagonal scores `x, y`. -/
def goodOff {n ℓ : ℕ} (x y : Fin ℓ → ℝ) (e : OffDiagPair n ℓ) (t : ℝ × ℝ × Bool) : Prop :=
  if hu : (e.1.1 : ℕ) < ℓ then
    if hv : (e.1.2 : ℕ) < ℓ then
      ¬ (t.2.2 = true ∧ t.1 < x ⟨e.1.1, hu⟩) ∨
        (t.2.2 = true ∧ t.1 < x ⟨e.1.1, hu⟩ ∧ y ⟨e.1.2, hv⟩ < t.2.1)
    else ¬ (t.2.2 = true ∧ t.1 < x ⟨e.1.1, hu⟩)
  else if hv : (e.1.2 : ℕ) < ℓ then ¬ (t.2.2 = true ∧ t.2.1 < y ⟨e.1.2, hv⟩) else t.2.2 ≠ true

theorem goodOff_def {n ℓ : ℕ} (x y : Fin ℓ → ℝ) (e : OffDiagPair n ℓ) (t : ℝ × ℝ × Bool) :
    goodOff x y e t ↔
      if hu : (e.1.1 : ℕ) < ℓ then
        if hv : (e.1.2 : ℕ) < ℓ then
          ¬ (t.2.2 = true ∧ t.1 < x ⟨e.1.1, hu⟩) ∨
            (t.2.2 = true ∧ t.1 < x ⟨e.1.1, hu⟩ ∧ y ⟨e.1.2, hv⟩ < t.2.1)
        else ¬ (t.2.2 = true ∧ t.1 < x ⟨e.1.1, hu⟩)
      else if hv : (e.1.2 : ℕ) < ℓ then ¬ (t.2.2 = true ∧ t.2.1 < y ⟨e.1.2, hv⟩)
      else t.2.2 ≠ true := by
  exact Iff.rfl

/-- Indicator bit counting admissible preferred off-diagonal pairs in the matched `ℓ × ℓ` block. -/
noncomputable def rankBit {n ℓ : ℕ} (x : Fin ℓ → ℝ) (e : OffDiagPair n ℓ)
    (t : ℝ × ℝ × Bool) : ℕ :=
  if hu : (e.1.1 : ℕ) < ℓ then
    if _ : (e.1.2 : ℕ) < ℓ then if t.2.2 = true ∧ t.1 < x ⟨e.1.1, hu⟩ then 1 else 0 else 0
  else 0

theorem rankBit_def {n ℓ : ℕ} (x : Fin ℓ → ℝ) (e : OffDiagPair n ℓ) (t : ℝ × ℝ × Bool) :
    rankBit x e t =
      if hu : (e.1.1 : ℕ) < ℓ then
        if _ : (e.1.2 : ℕ) < ℓ then if t.2.2 = true ∧ t.1 < x ⟨e.1.1, hu⟩ then 1 else 0 else 0
      else 0 := by
  rfl

private def inOffEquiv (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    {ij : Fin ℓ × Fin ℓ // ij.1 ≠ ij.2} ≃ {e : OffDiagPair n ℓ // isInOff e} where
  toFun p := ⟨⟨(Fin.castLE hℓ p.1.1, Fin.castLE hℓ p.1.2),
    fun hd ↦ p.2 (Fin.castLE_injective hℓ hd.1)⟩, ⟨p.1.1.isLt, p.1.2.isLt⟩⟩
  invFun q := ⟨(⟨q.1.1.1, q.2.1⟩, ⟨q.1.1.2, q.2.2⟩),
    fun heq ↦ q.1.2 ⟨Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) heq), q.2.1⟩⟩
  left_inv _ := Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  right_inv _ := Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))

/-- Coordinate-split equivalence for stability and left total rank `k` of `diagPartialMatching`. -/
theorem isStable_and_totalRankLeft_iff_split {n ℓ : ℕ} (hℓ : ℓ ≤ n) (k : ℕ) (hk : ℓ ≤ k)
    {z : ModelSpace n} (hX : tieFreeRows (Function.curry z.1))
    (hY : tieFreeCols (Function.curry z.2.1)) :
    (StableMatching.IsStable (rowPref (Function.curry z.1)) (colPref (Function.curry z.2.1))
        (admRel (Function.curry z.2.2)) (diagPartialMatching n ℓ hℓ) ∧
      StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) (diagPartialMatching n ℓ hℓ) = k) ↔
    let s := splitDiagCoords n ℓ hℓ z
    (∀ i : Fin ℓ, s.2.2.1 i = true) ∧
    (∀ e : OffDiagPair n ℓ, goodOff s.1 s.2.1 e (s.2.2.2 e)) ∧
    (∑ e : OffDiagPair n ℓ, rankBit s.1 e (s.2.2.2 e)) = k - ℓ := by
  classical
  set D := diagPartialMatching n ℓ hℓ
  set s := splitDiagCoords n ℓ hℓ z
  have hmemD : ∀ u v : Fin n, (u, v) ∈ D ↔ u = v ∧ (u : ℕ) < ℓ := fun u v ↦
    mem_diagPartialMatching_iff n ℓ hℓ (u, v)
  have hscore := isStable_iff_isScoreStable_of_tieFree hX hY (admRel (Function.curry z.2.2)) D
  have hadm_iff : StableMatching.IsAdmissible (admRel (Function.curry z.2.2)) D ↔
      ∀ i : Fin ℓ, s.2.2.1 i = true := by
    simp only [StableMatching.isAdmissible_iff, hmemD, admRel_iff, Function.curry_apply, s,
      splitDiagCoords]
    exact ⟨fun h i ↦ h _ _ ⟨rfl, i.isLt⟩, fun h u v ⟨huv, hu⟩ ↦ huv ▸ h ⟨u, hu⟩⟩
  have hnoblock_iff : (∀ u v : Fin n,
      ¬ StableMatching.IsScoreBlocking (admRel (Function.curry z.2.2))
          (Function.curry z.1) (Function.curry z.2.1) D u v) ↔
      ∀ e : OffDiagPair n ℓ, goodOff s.1 s.2.1 e (s.2.2.2 e) := by
    simp only [StableMatching.isScoreBlocking_iff, admRel_iff, Function.curry_apply, hmemD]
    refine ⟨fun h e ↦ ?_, fun h u v hb ↦ ?_⟩
    · have hb' := h e.1.1 e.1.2
      dsimp only [goodOff, s, splitDiagCoords]
      split_ifs with hu hv hv
      · rw [show Fin.castLE hℓ ⟨e.1.1, hu⟩ = e.1.1 from Fin.ext rfl,
          show Fin.castLE hℓ ⟨e.1.2, hv⟩ = e.1.2 from Fin.ext rfl]
        by_cases h1 : z.2.2 e.1 = true ∧ z.1 e.1 < z.1 (e.1.1, e.1.1)
        · refine Or.inr ⟨h1.1, h1.2, ?_⟩
          have hne_uv : e.1.1 ≠ e.1.2 := fun heq ↦ e.2 ⟨heq, hu⟩
          have hne_sc : z.2.1 e.1 ≠ z.2.1 (e.1.2, e.1.2) :=
            fun heq ↦ hne_uv ((tieFreeCols_iff _).mp hY e.1.2 heq)
          rcases lt_trichotomy (z.2.1 (e.1.2, e.1.2)) (z.2.1 e.1) with hlt | heq | hgt
          · exact hlt
          · exact absurd heq.symm hne_sc
          · exfalso; refine hb' ⟨h1.1, fun ⟨heq, _⟩ ↦ hne_uv heq, ?_, ?_⟩
            · rintro v' ⟨heq, _⟩; subst heq; exact h1.2
            · rintro u' ⟨heq, _⟩; subst heq; exact hgt
        · exact Or.inl h1
      · rw [show Fin.castLE hℓ ⟨e.1.1, hu⟩ = e.1.1 from Fin.ext rfl]
        intro ⟨ha, hlt⟩; refine hb' ⟨ha, fun ⟨heq, _⟩ ↦ hv (heq ▸ hu), ?_, ?_⟩
        · rintro v' ⟨heq, _⟩; subst heq; exact hlt
        · rintro u' ⟨heq, hu'⟩; subst heq; exact absurd hu' hv
      · rw [show Fin.castLE hℓ ⟨e.1.2, hv⟩ = e.1.2 from Fin.ext rfl]
        intro ⟨ha, hlt⟩; refine hb' ⟨ha, fun ⟨_, hu'⟩ ↦ hu hu', ?_, ?_⟩
        · rintro v' ⟨_, hu'⟩; exact absurd hu' hu
        · rintro u' ⟨heq, _⟩; subst heq; exact hlt
      · intro ha; refine hb' ⟨ha, fun ⟨_, hu'⟩ ↦ hu hu', ?_, ?_⟩
        · rintro v' ⟨_, hu'⟩; exact absurd hu' hu
        · rintro u' ⟨heq, hu'⟩; subst heq; exact absurd hu' hv
    · by_cases hd : IsDiagEntry n ℓ (u, v)
      · exact hb.2.1 hd
      · have he := h ⟨(u, v), hd⟩
        dsimp only [goodOff, s, splitDiagCoords] at he
        split_ifs at he with hu hv hv
        · rw [show Fin.castLE hℓ ⟨u, hu⟩ = u from Fin.ext rfl,
            show Fin.castLE hℓ ⟨v, hv⟩ = v from Fin.ext rfl] at he
          rcases he with h1 | ⟨_, _, hgt⟩
          · exact h1 ⟨hb.1, hb.2.2.1 u ⟨rfl, hu⟩⟩
          · linarith [hb.2.2.2 v ⟨rfl, hv⟩]
        · rw [show Fin.castLE hℓ ⟨u, hu⟩ = u from Fin.ext rfl] at he
          exact he ⟨hb.1, hb.2.2.1 u ⟨rfl, hu⟩⟩
        · rw [show Fin.castLE hℓ ⟨v, hv⟩ = v from Fin.ext rfl] at he
          exact he ⟨hb.1, hb.2.2.2 v ⟨rfl, hv⟩⟩
        · exact he hb.1
  have hsum_eq_of_stab : StableMatching.IsStable (rowPref (Function.curry z.1))
      (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D →
      StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) D =
        ℓ + ∑ e : OffDiagPair n ℓ, rankBit s.1 e (s.2.2.2 e) := by
    intro hstab
    rw [StableMatching.totalRankLeft_eq_matchedRight hstab, card_diagPartialMatching]
    congr 1
    have hD_img : D = Finset.univ.image (fun i : Fin ℓ ↦ (Fin.castLE hℓ i, Fin.castLE hℓ i)) :=
      diagPartialMatching_def n ℓ hℓ
    have hmr : StableMatching.matchedRight D = Finset.univ.image (Fin.castLE hℓ) := by
      ext v; simp only [StableMatching.mem_matchedRight_iff, hmemD, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, huv, hu⟩ ↦ ⟨⟨u, hu⟩, huv⟩, fun ⟨j, hj⟩ ↦ ⟨Fin.castLE hℓ j, hj, j.isLt⟩⟩
    rw [hmr, hD_img,
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hℓ (Prod.mk.inj h).1)]
    trans (∑ q ∈ Finset.univ.sigma (fun i : Fin ℓ ↦ Finset.univ.erase i),
        if z.2.2 (Fin.castLE hℓ q.1, Fin.castLE hℓ q.2) = true ∧
          z.1 (Fin.castLE hℓ q.1, Fin.castLE hℓ q.2) <
            z.1 (Fin.castLE hℓ q.1, Fin.castLE hℓ q.1) then 1 else 0)
    · rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      let _ := (rowPref (Function.curry z.1) (Fin.castLE hℓ i)).toDecidableLT
      rw [Finset.card_filter, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hℓ h),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hself : ¬ (admRel (Function.curry z.2.2) (Fin.castLE hℓ i) (Fin.castLE hℓ i) ∧
          (rowPref (Function.curry z.1) (Fin.castLE hℓ i)).lt
            (Fin.castLE hℓ i) (Fin.castLE hℓ i)) := by
        rw [rowPref_lt_iff_of_tieFreeRows hX]; simp
      simp only [hself, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [admRel_iff, Function.curry_apply, rowPref_lt_iff_of_tieFreeRows hX]
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (@isInOff n ℓ)]
      have hzero : ∑ e ∈ Finset.univ.filter (fun e : OffDiagPair n ℓ ↦ ¬ isInOff e),
          rankBit s.1 e (s.2.2.2 e) = 0 := Finset.sum_eq_zero fun e he ↦ by
        have hnot := (Finset.mem_filter.mp he).2
        dsimp only [rankBit]
        by_cases hu : (e.1.1 : ℕ) < ℓ
        · have hv : ¬ (e.1.2 : ℕ) < ℓ := fun hv ↦ hnot ⟨hu, hv⟩
          simp only [hu, hv, ↓reduceDIte]
        · simp only [hu, ↓reduceDIte]
      rw [hzero, add_zero]
      refine Finset.sum_bij
        (fun (q : Σ _ : Fin ℓ, Fin ℓ) hq ↦ ⟨(Fin.castLE hℓ q.1, Fin.castLE hℓ q.2),
          fun hd ↦ (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
            (Fin.castLE_injective hℓ hd.1.symm)⟩)
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q.1.isLt, q.2.isLt⟩⟩)
        (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by
          have hp := Prod.mk.inj (Subtype.mk.inj h)
          dsimp at hp
          rw [Fin.castLE_injective hℓ hp.1, Fin.castLE_injective hℓ hp.2])
        (fun e he ↦ by
          obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp he).2
          exact ⟨⟨⟨e.1.1, hu⟩, ⟨e.1.2, hv⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_erase.mpr
              ⟨fun heq ↦ e.2 ⟨Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) heq).symm, hu⟩,
              Finset.mem_univ _⟩⟩, Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))⟩)
        (fun q _ ↦ by
          dsimp only [rankBit, s, splitDiagCoords]
          have hu : ((Fin.castLE hℓ q.1 : Fin n) : ℕ) < ℓ := q.1.isLt
          have hv : ((Fin.castLE hℓ q.2 : Fin n) : ℕ) < ℓ := q.2.isLt
          have hcu : (⟨(Fin.castLE hℓ q.1 : ℕ), hu⟩ : Fin ℓ) = q.1 := Fin.ext rfl
          simp only [hu, hv, ↓reduceDIte, hcu])
  refine ⟨fun ⟨hstab, hrank⟩ ↦ ?_, fun ⟨hadm, hgood, hsum⟩ ↦ ?_⟩
  · have hsc := (StableMatching.isScoreStable_iff _ _ _ _).mp (hscore.mp hstab)
    have hse := hsum_eq_of_stab hstab
    exact ⟨hadm_iff.mp hsc.2.1, hnoblock_iff.mp hsc.2.2, by omega⟩
  · have hstab := hscore.mpr ((StableMatching.isScoreStable_iff _ _ _ _).mpr
      ⟨isMatching_diagPartialMatching n ℓ hℓ, hadm_iff.mpr hadm, hnoblock_iff.mpr hgood⟩)
    exact ⟨hstab, by rw [hsum_eq_of_stab hstab, hsum, Nat.add_sub_of_le hk]⟩

private theorem card_fin_not_lt {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    (Finset.univ.filter fun q : Fin n ↦ ¬ (q : ℕ) < ℓ).card = n - ℓ := by
  rw [show (Finset.univ.filter fun q : Fin n ↦ ¬ (q : ℕ) < ℓ).card =
      (Finset.univ : Finset (Fin (n - ℓ))).card from
    Finset.card_bij (fun q hq ↦ ⟨(q : ℕ) - ℓ, by have := (Finset.mem_filter.mp hq).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q₁ h₁ q₂ h₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
        have := congrArg Fin.val h; dsimp at this; omega))
      (fun k _ ↦ ⟨⟨ℓ + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩), Finset.card_fin]

/-- Conditional product measure of the non-blocking and rank-`r` off-diagonal fiber given
diagonal scores `x, y ∈ [0, 1]^ℓ`. -/
theorem offDiag_fiber_measure {n ℓ : ℕ} (hℓ : ℓ ≤ n) (p : unitInterval)
    {x y : Fin ℓ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) :
    (Measure.pi fun _ : OffDiagPair n ℓ ↦ edgeLaw p)
      {w : OffDiagPair n ℓ → ℝ × ℝ × Bool |
        (∀ e, goodOff x y e (w e)) ∧ (∑ e, rankBit x e (w e)) = r} =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
        (rankGenPoly ℓ (p : ℝ) x y).coeff r *
        (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
        (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))) := by
  classical
  let InOff := {ij : Fin ℓ × Fin ℓ // ij.1 ≠ ij.2}
  let E_in (S : Finset InOff) (ij : InOff) : Set (ℝ × ℝ × Bool) :=
    if ij ∈ S then {t | t.2.2 = true ∧ t.1 < x ij.1.1 ∧ y ij.1.2 < t.2.1}
    else {t | ¬ (t.2.2 = true ∧ t.1 < x ij.1.1)}
  let box (S : Finset InOff) (e : OffDiagPair n ℓ) : Set (ℝ × ℝ × Bool) :=
    if hu : (e.1.1 : ℕ) < ℓ then
      if hv : (e.1.2 : ℕ) < ℓ then
        E_in S ⟨(⟨e.1.1, hu⟩, ⟨e.1.2, hv⟩),
          fun heq ↦ e.2 ⟨Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) heq), hu⟩⟩
      else {t | ¬ (t.2.2 = true ∧ t.1 < x ⟨e.1.1, hu⟩)}
    else if hv : (e.1.2 : ℕ) < ℓ then {t | ¬ (t.2.2 = true ∧ t.2.1 < y ⟨e.1.2, hv⟩)}
    else {t | t.2.2 ≠ true}
  have hbox_in : ∀ S (ij : InOff), box S (inOffEquiv n ℓ hℓ ij).1 = E_in S ij := fun S ij ↦ by
    have h1 : ((inOffEquiv n ℓ hℓ ij).1.1.1 : ℕ) < ℓ := ij.1.1.isLt
    have h2 : ((inOffEquiv n ℓ hℓ ij).1.1.2 : ℕ) < ℓ := ij.1.2.isLt
    dsimp only [box]
    simp only [h1, h2, ↓reduceDIte]
    rfl
  have hrankBit_in : ∀ (w : OffDiagPair n ℓ → ℝ × ℝ × Bool) (ij : InOff),
      rankBit x (inOffEquiv n ℓ hℓ ij).1 (w (inOffEquiv n ℓ hℓ ij).1) =
        if (w (inOffEquiv n ℓ hℓ ij).1).2.2 = true ∧
          (w (inOffEquiv n ℓ hℓ ij).1).1 < x ij.1.1 then 1 else 0 := fun w ij ↦ by
    have h1 : ((inOffEquiv n ℓ hℓ ij).1.1.1 : ℕ) < ℓ := ij.1.1.isLt
    have h2 : ((inOffEquiv n ℓ hℓ ij).1.1.2 : ℕ) < ℓ := ij.1.2.isLt
    have hcu : (⟨((inOffEquiv n ℓ hℓ ij).1.1.1 : ℕ), h1⟩ : Fin ℓ) = ij.1.1 := Fin.ext rfl
    simp only [rankBit, h1, h2, ↓reduceDIte, hcu]
  have hzero_out : ∀ w : OffDiagPair n ℓ → ℝ × ℝ × Bool,
      ∑ e ∈ Finset.univ.filter (fun e : OffDiagPair n ℓ ↦ ¬ isInOff e), rankBit x e (w e) = 0 :=
    fun w ↦ Finset.sum_eq_zero fun e he ↦ by
      have hnot := (Finset.mem_filter.mp he).2
      dsimp only [rankBit]
      by_cases hu : (e.1.1 : ℕ) < ℓ
      · have hv : ¬ (e.1.2 : ℕ) < ℓ := fun hv ↦ hnot ⟨hu, hv⟩
        simp only [hu, hv, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte]
  have hin_sum : ∀ f : OffDiagPair n ℓ → ℕ,
      ∑ e ∈ Finset.univ.filter (@isInOff n ℓ), f e =
        ∑ ij : InOff, f (inOffEquiv n ℓ hℓ ij).1 := fun f ↦
    (Finset.sum_bij (fun ij _ ↦ (inOffEquiv n ℓ hℓ ij).1)
      (fun ij _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inOffEquiv n ℓ hℓ ij).2⟩)
      (fun _ _ _ _ h ↦ (inOffEquiv n ℓ hℓ).injective (Subtype.ext h))
      (fun e he ↦ ⟨(inOffEquiv n ℓ hℓ).symm ⟨e, (Finset.mem_filter.mp he).2⟩,
        Finset.mem_univ _, congrArg Subtype.val ((inOffEquiv n ℓ hℓ).apply_symm_apply _)⟩)
      (fun _ _ ↦ rfl)).symm
  have hpart : {w : OffDiagPair n ℓ → ℝ × ℝ × Bool |
      (∀ e, goodOff x y e (w e)) ∧ (∑ e, rankBit x e (w e)) = r} =
      ⋃ S ∈ (Finset.univ : Finset InOff).powersetCard r, Set.univ.pi (box S) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun ⟨hg, hsum⟩ ↦ ?_, fun ⟨S, hcard, hmem⟩ ↦ ?_⟩
    · let S : Finset InOff := Finset.univ.filter fun ij ↦
        (w (inOffEquiv n ℓ hℓ ij).1).2.2 = true ∧ (w (inOffEquiv n ℓ hℓ ij).1).1 < x ij.1.1
      refine ⟨S, ?_, fun e ↦ ?_⟩
      · rw [← hsum, Finset.card_filter,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (@isInOff n ℓ),
          hzero_out, add_zero, hin_sum]
        exact Finset.sum_congr rfl fun ij _ ↦ (hrankBit_in w ij).symm
      · have hge := hg e
        dsimp only [box, goodOff] at hge ⊢
        split_ifs at hge ⊢ with hu hv hv
        · let ij : InOff := ⟨(⟨e.1.1, hu⟩, ⟨e.1.2, hv⟩),
            fun heq ↦ e.2 ⟨Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) heq), hu⟩⟩
          have he_eq : (inOffEquiv n ℓ hℓ ij).1 = e :=
            Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          by_cases hmemS : ij ∈ S
          · change w e ∈ if ij ∈ S then {t | t.2.2 = true ∧ t.1 < x ij.1.1 ∧ y ij.1.2 < t.2.1}
              else _
            simp only [hmemS, ↓reduceIte]
            exact hge.elim (fun hnot ↦ absurd (by
              have hm := (Finset.mem_filter.mp hmemS).2; rwa [he_eq] at hm) hnot) id
          · change w e ∈ if ij ∈ S then _ else {t | ¬ (t.2.2 = true ∧ t.1 < x ij.1.1)}
            simp only [hmemS, ↓reduceIte]
            exact fun hc ↦ hmemS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [he_eq]⟩)
        · exact hge
        · exact hge
        · exact hge
    · refine ⟨fun e ↦ ?_, ?_⟩
      · have hme := hmem e
        dsimp only [goodOff, box] at hme ⊢
        split_ifs at hme ⊢ with hu hv hv
        · dsimp only [E_in] at hme; split_ifs at hme; exacts [Or.inr hme, Or.inl hme]
        · exact hme
        · exact hme
        · exact hme
      · rw [← hcard, ← Finset.sum_filter_add_sum_filter_not Finset.univ (@isInOff n ℓ),
          hzero_out, add_zero, hin_sum]
        have h1 : ∑ ij : InOff, rankBit x (inOffEquiv n ℓ hℓ ij).1 (w (inOffEquiv n ℓ hℓ ij).1) =
            ∑ ij : InOff, if ij ∈ S then 1 else 0 := Finset.sum_congr rfl fun ij _ ↦ by
          have hm : w (inOffEquiv n ℓ hℓ ij).1 ∈ E_in S ij := by
            rw [← hbox_in S ij]; exact hmem (inOffEquiv n ℓ hℓ ij).1
          rw [hrankBit_in w ij]; dsimp only [E_in] at hm
          by_cases hS : ij ∈ S
          · simp only [hS, ↓reduceIte] at hm ⊢
            exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hm.1, hm.2.1⟩ hnot
          · simp only [hS, ↓reduceIte] at hm ⊢
            exact ite_eq_right_iff.mpr fun hyes ↦ absurd hyes hm
        rw [h1, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset InOff).powersetCard r : Set _) (fun S ↦ Set.univ.pi (box S)) := by
    intro S₁ _ S₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro w hw₁ hw₂
    have hne' : ∃ ij, (ij ∈ S₁ ∧ ij ∉ S₂) ∨ (ij ∈ S₂ ∧ ij ∉ S₁) := by
      by_contra hall; push Not at hall
      exact hne (Finset.ext fun ij ↦ ⟨fun h1 ↦ (hall ij).1 h1, fun h2 ↦ (hall ij).2 h2⟩)
    obtain ⟨ij, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ := hne'
    · have hm1 : w (inOffEquiv n ℓ hℓ ij).1 ∈ E_in S₁ ij := hbox_in S₁ ij ▸ hw₁ _ trivial
      have hm2 : w (inOffEquiv n ℓ hℓ ij).1 ∈ E_in S₂ ij := hbox_in S₂ ij ▸ hw₂ _ trivial
      dsimp only [E_in] at hm1 hm2; simp only [h1, h2, ↓reduceIte] at hm1 hm2
      exact hm2 ⟨hm1.1, hm1.2.1⟩
    · have hm1 : w (inOffEquiv n ℓ hℓ ij).1 ∈ E_in S₁ ij := hbox_in S₁ ij ▸ hw₁ _ trivial
      have hm2 : w (inOffEquiv n ℓ hℓ ij).1 ∈ E_in S₂ ij := hbox_in S₂ ij ▸ hw₂ _ trivial
      dsimp only [E_in] at hm1 hm2; simp only [h1, h2, ↓reduceIte] at hm1 hm2
      exact hm1 ⟨hm2.1, hm2.2.1⟩
  have hmeas_box : ∀ S, MeasurableSet (Set.univ.pi (box S)) := fun S ↦
    MeasurableSet.univ_pi fun e ↦ by
      dsimp only [box, E_in]
      have hm_adm : MeasurableSet {t : ℝ × ℝ × Bool | t.2.2 = true} :=
        (measurable_snd.comp measurable_snd) (measurableSet_singleton true)
      split_ifs
      · exact hm_adm.inter ((measurableSet_lt measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)))
      · exact (hm_adm.inter (measurableSet_lt measurable_fst measurable_const)).compl
      · exact (hm_adm.inter (measurableSet_lt measurable_fst measurable_const)).compl
      · exact (hm_adm.inter
          (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const)).compl
      · exact hm_adm.compl
  have hpx : ∀ i, 0 ≤ 1 - (p : ℝ) * x i := fun i ↦
    sub_nonneg.mpr (by nlinarith [p.2.1, p.2.2, (hx i).1, (hx i).2])
  have hpy : ∀ j, 0 ≤ 1 - (p : ℝ) * y j := fun j ↦
    sub_nonneg.mpr (by nlinarith [p.2.1, p.2.2, (hy j).1, (hy j).2])
  rw [hpart, measure_biUnion_finset hdisj fun S _ ↦ hmeas_box S]
  have hbox_eval : ∀ S ∈ (Finset.univ : Finset InOff).powersetCard r,
      (Measure.pi fun _ : OffDiagPair n ℓ ↦ edgeLaw p) (Set.univ.pi (box S)) =
      ENNReal.ofReal (((∏ ij ∈ S, (p : ℝ) * x ij.1.1 * (1 - y ij.1.2)) *
          (∏ ij ∈ Finset.univ \ S, (1 - (p : ℝ) * x ij.1.1))) *
        ((1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) * (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
          (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)))) := by
    intro S _
    rw [Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (@isInOff n ℓ)]
    have hin : ∏ e ∈ Finset.univ.filter (@isInOff n ℓ), edgeLaw p (box S e) =
        ENNReal.ofReal ((∏ ij ∈ S, (p : ℝ) * x ij.1.1 * (1 - y ij.1.2)) *
          (∏ ij ∈ Finset.univ \ S, (1 - (p : ℝ) * x ij.1.1))) := by
      have hbij : ∏ e ∈ Finset.univ.filter (@isInOff n ℓ), edgeLaw p (box S e) =
          ∏ ij : InOff, edgeLaw p (E_in S ij) :=
        (Finset.prod_bij (fun ij _ ↦ (inOffEquiv n ℓ hℓ ij).1)
          (fun ij _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inOffEquiv n ℓ hℓ ij).2⟩)
          (fun _ _ _ _ h ↦ (inOffEquiv n ℓ hℓ).injective (Subtype.ext h))
          (fun e he ↦ ⟨(inOffEquiv n ℓ hℓ).symm ⟨e, (Finset.mem_filter.mp he).2⟩,
            Finset.mem_univ _, congrArg Subtype.val ((inOffEquiv n ℓ hℓ).apply_symm_apply _)⟩)
          (fun ij _ ↦ by rw [hbox_in S ij])).symm
      rw [hbij, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S),
        (by ext ij; simp : Finset.univ.filter (· ∈ S) = S),
        (by ext ij; simp : Finset.univ.filter (fun ij ↦ ij ∉ S) = Finset.univ \ S)]
      have hp1 : ∏ ij ∈ S, edgeLaw p (E_in S ij) =
          ENNReal.ofReal (∏ ij ∈ S, (p : ℝ) * x ij.1.1 * (1 - y ij.1.2)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun ij _ ↦
          mul_nonneg (mul_nonneg p.2.1 (hx ij.1.1).1) (sub_nonneg.mpr (hy ij.1.2).2)]
        exact Finset.prod_congr rfl fun ij hij ↦ by
          dsimp only [E_in]; simp only [hij, ↓reduceIte]
          exact edgeLaw_adm_and_lt_left_and_gt_right p (hx ij.1.1) (hy ij.1.2)
      have hp2 : ∏ ij ∈ Finset.univ \ S, edgeLaw p (E_in S ij) =
          ENNReal.ofReal (∏ ij ∈ Finset.univ \ S, (1 - (p : ℝ) * x ij.1.1)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun ij _ ↦ hpx ij.1.1]
        exact Finset.prod_congr rfl fun ij hij ↦ by
          dsimp only [E_in]; simp only [(Finset.mem_sdiff.mp hij).2, ↓reduceIte]
          exact edgeLaw_not_adm_and_lt_left p (hx ij.1.1)
      rw [hp1, hp2, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun ij _ ↦
        mul_nonneg (mul_nonneg p.2.1 (hx ij.1.1).1) (sub_nonneg.mpr (hy ij.1.2).2))]
    have hout : ∏ e ∈ Finset.univ.filter (fun e : OffDiagPair n ℓ ↦ ¬ isInOff e),
        edgeLaw p (box S e) =
        ENNReal.ofReal ((1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
          (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
          (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))) := by
      let rowP (e : OffDiagPair n ℓ) : Prop := (e.1.1 : ℕ) < ℓ
      let colP (e : OffDiagPair n ℓ) : Prop := (e.1.2 : ℕ) < ℓ
      let F := Finset.univ.filter fun e : OffDiagPair n ℓ ↦ ¬ isInOff e
      have hsplit : ∏ e ∈ F, edgeLaw p (box S e) =
          (∏ e ∈ F.filter rowP, edgeLaw p (box S e)) *
          ((∏ e ∈ (F.filter fun e ↦ ¬ rowP e).filter colP, edgeLaw p (box S e)) *
            (∏ e ∈ (F.filter fun e ↦ ¬ rowP e).filter fun e ↦ ¬ colP e,
              edgeLaw p (box S e))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not F rowP,
          ← Finset.prod_filter_mul_prod_filter_not (F.filter fun e ↦ ¬ rowP e) colP]
      have hrow_card := card_fin_not_lt hℓ
      have hrow : ∏ e ∈ F.filter rowP, edgeLaw p (box S e) =
          ENNReal.ofReal (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) := by
        rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ.image (Fin.castLE hℓ))
          (g := fun e : OffDiagPair n ℓ ↦ e.1.1)
          (fun e he ↦ Finset.mem_image.mpr ⟨⟨e.1.1, (Finset.mem_filter.mp he).2⟩,
            Finset.mem_univ _, rfl⟩),
          Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hℓ h),
          ENNReal.ofReal_prod_of_nonneg fun i _ ↦ pow_nonneg (hpx i) _]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hcard_i : ((F.filter rowP).filter fun e ↦ e.1.1 = Fin.castLE hℓ i).card = n - ℓ := by
          rw [← hrow_card]
          refine Finset.card_bij (fun e _ ↦ e.1.2)
            (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hv ↦
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
                ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2, hv⟩⟩)
            (fun e₁ h₁ e₂ h₂ heq ↦ Subtype.ext (Prod.ext
              ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq))
            (fun v hv ↦ ⟨⟨(Fin.castLE hℓ i, v), fun hd ↦
                (Finset.mem_filter.mp hv).2 ((congrArg Fin.val hd.1.symm) ▸ i.isLt)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, fun ⟨_, hvv⟩ ↦ (Finset.mem_filter.mp hv).2 hvv⟩, i.isLt⟩,
                rfl⟩, rfl⟩)
        rw [Finset.prod_eq_pow_card, hcard_i, ENNReal.ofReal_pow (hpx i)]
        intro e he
        have hu := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have hnot := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
        have hv : ¬ (e.1.2 : ℕ) < ℓ := fun hv ↦ hnot ⟨hu, hv⟩
        have hcu : (⟨(e.1.1 : ℕ), hu⟩ : Fin ℓ) = i :=
          Fin.ext (congrArg (Fin.val : Fin n → ℕ) (Finset.mem_filter.mp he).2)
        dsimp only [box]; simp only [hu, hv, ↓reduceDIte, hcu]
        exact edgeLaw_not_adm_and_lt_left p (hx i)
      have hcol : ∏ e ∈ (F.filter fun e ↦ ¬ rowP e).filter colP, edgeLaw p (box S e) =
          ENNReal.ofReal (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) := by
        rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ.image (Fin.castLE hℓ))
          (g := fun e : OffDiagPair n ℓ ↦ e.1.2)
          (fun e he ↦ Finset.mem_image.mpr ⟨⟨e.1.2, (Finset.mem_filter.mp he).2⟩,
            Finset.mem_univ _, rfl⟩),
          Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hℓ h),
          ENNReal.ofReal_prod_of_nonneg fun j _ ↦ pow_nonneg (hpy j) _]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hcard_j : (((F.filter fun e ↦ ¬ rowP e).filter colP).filter
            fun e ↦ e.1.2 = Fin.castLE hℓ j).card = n - ℓ := by
          rw [← hrow_card]
          refine Finset.card_bij (fun e _ ↦ e.1.1)
            (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2⟩)
            (fun e₁ h₁ e₂ h₂ heq ↦ Subtype.ext (Prod.ext heq
              ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)))
            (fun u hu ↦ ⟨⟨(u, Fin.castLE hℓ j), fun hd ↦
                (Finset.mem_filter.mp hu).2 ((congrArg Fin.val hd.1) ▸ j.isLt)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun ⟨huu, _⟩ ↦ (Finset.mem_filter.mp hu).2 huu⟩,
                (Finset.mem_filter.mp hu).2⟩, j.isLt⟩, rfl⟩, rfl⟩)
        rw [Finset.prod_eq_pow_card, hcard_j, ENNReal.ofReal_pow (hpy j)]
        intro e he
        have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have hnu : ¬ (e.1.1 : ℕ) < ℓ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
        have hcv : (⟨(e.1.2 : ℕ), hv⟩ : Fin ℓ) = j :=
          Fin.ext (congrArg (Fin.val : Fin n → ℕ) (Finset.mem_filter.mp he).2)
        have hbox_eq : box S e = {t | ¬ (t.2.2 = true ∧ t.2.1 < y j)} := by
          dsimp only [box]
          simp only [hnu, hv, ↓reduceDIte, hcv]
        rw [hbox_eq]
        exact edgeLaw_not_adm_and_lt_right p (hy j)
      have hbot : ∏ e ∈ (F.filter fun e ↦ ¬ rowP e).filter fun e ↦ ¬ colP e,
          edgeLaw p (box S e) = ENNReal.ofReal ((1 - (p : ℝ)) ^ ((n - ℓ) ^ 2)) := by
        have hcard : ((F.filter fun e ↦ ¬ rowP e).filter fun e ↦ ¬ colP e).card = (n - ℓ) ^ 2 := by
          have hbij : ((F.filter fun e ↦ ¬ rowP e).filter fun e ↦ ¬ colP e).card =
              (Finset.univ.filter (fun q : Fin n ↦ ¬ (q : ℕ) < ℓ) ×ˢ
                Finset.univ.filter (fun q : Fin n ↦ ¬ (q : ℕ) < ℓ)).card := by
            symm
            refine Finset.card_bij
              (fun (q : Fin n × Fin n) hq ↦ ⟨q, fun hd ↦
                (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2 hd.2⟩)
              (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _,
                  fun ⟨hu, _⟩ ↦ (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2 hu⟩,
                (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2⟩,
                (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2⟩)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun e he ↦ ⟨e.1, Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩,
                Subtype.ext rfl⟩)
          rw [hbij, Finset.card_product, hrow_card, sq]
        rw [Finset.prod_eq_pow_card fun e he ↦ ?_, hcard, ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
        have hnv : ¬ (e.1.2 : ℕ) < ℓ := (Finset.mem_filter.mp he).2
        have hnu : ¬ (e.1.1 : ℕ) < ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have hbox_eq : box S e = {t | t.2.2 ≠ true} := by
          dsimp only [box]
          simp only [hnu, hnv, ↓reduceDIte]
        rw [hbox_eq]
        exact edgeLaw_not_adm p
      rw [hsplit, hrow, hcol, hbot, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ pow_nonneg
          (hpy j) _), ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hpx i) _)]
      congr 1; ring
    rw [hin, hout, ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun ij _ ↦ mul_nonneg
      (mul_nonneg p.2.1 (hx ij.1.1).1) (sub_nonneg.mpr (hy ij.1.2).2))
      (Finset.prod_nonneg fun ij _ ↦ hpx ij.1.1))]
  rw [Finset.sum_congr rfl hbox_eval,
    ← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ mul_nonneg
      (mul_nonneg (Finset.prod_nonneg fun ij _ ↦ mul_nonneg (mul_nonneg p.2.1 (hx ij.1.1).1)
        (sub_nonneg.mpr (hy ij.1.2).2)) (Finset.prod_nonneg fun ij _ ↦ hpx ij.1.1))
      (mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hpx i) _))
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hpy j) _)),
    ← Finset.sum_mul, ← coeff_rankGenPoly_eq_sum_powersetCard]
  congr 1; ring

/-- The product measure of `uniformMeasure 0 1` on `Fin ℓ` equals Lebesgue volume restricted to
the unit cube `[0, 1]^ℓ`. -/
theorem pi_uniformMeasure_zero_one_eq_restrict (ℓ : ℕ) :
    (Measure.pi fun _ : Fin ℓ ↦ uniformMeasure 0 1) =
      volume.restrict (Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1) := by
  have hunif : uniformMeasure 0 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul]; simp [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp_rw [hunif]
  exact (Measure.restrict_pi_pi (μ := fun _ : Fin ℓ ↦ (volume : Measure ℝ))
    (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1)).symm

/-- Any jointly continuous function on `(Fin n → ℝ) × (Fin n → ℝ)` has an `IntegrableOn` outer
integral over `[a, b]^n`. -/
theorem integrableOn_integral_cube {n : ℕ} {a b : ℝ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : Continuous fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦ f xy.1 xy.2) :
    IntegrableOn
      (fun x : Fin n → ℝ ↦ ∫ y in Set.univ.pi (fun _ : Fin n ↦ Set.Icc a b), f x y)
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc a b) volume := by
  let C : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc a b
  have hp : IntegrableOn (fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦ f xy.1 xy.2) (C ×ˢ C) :=
    hf.continuousOn.integrableOn_compact
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
  exact hp.integral_prod_left

end Papers.arxiv_2406_10319
