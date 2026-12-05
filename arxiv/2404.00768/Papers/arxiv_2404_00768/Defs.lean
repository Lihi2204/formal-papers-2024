module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel B. Hopkins, Anqi Li,
   "Adversarially-Robust Inference on Trees via Belief Propagation", arXiv:2404.00768 (v1),
   https://arxiv.org/abs/2404.00768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.TreeBroadcasting
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Broadcast Tree Adversary Models, Joint Laws, and Subtree BP Variables

Core definitions, joint broadcast-coin probability laws, subtree Markov factorizations, adversary
worst-case operators (`advMax`, `cFlipAdvMax`, `spreadAdvMax`), misspecified inference, and
subtree belief propagation variables for `arXiv:2404.00768v1`.

## Main declarations
* `Papers.arxiv_2404_00768.LeafVec`, `coinFlipBitPMF`, `coinFlipPMF`, `coinFlipMeasure`:
  leaf configurations `(Fin t → Fin d) → Bool`, i.i.d. `Ber(ρ)` coins, and marginals.
* `broadcastCoinsPMF`, `broadcastCoinsMeasure`, `rootLeafCoinsPMF`, `rootLeafCoinsMeasure`,
  `childSubtreeCoinsPMF`, `childSubtreeCoinsMeasure`, `condTrueSubtreeCoinsMeasure`:
  joint tree-coin laws, subtree child independence, and spin-flip symmetry lemmas.
* `SemirandomAdmissible`, `IsSemirandomAdversary`, `IsDetSemirandomAdversary`, `advMax`,
  `expectedAdvMax`, `expectedAdvMaxSubtreeCondTrue`: semirandom model and TV error bounds.
* `SolvesMisspecifiedInference`, `subtreeAt`, `SpreadAdmissible`, `IsSpreadAdversary`,
  `IsCFlipAdversary`, `IsFractionAdversary`, `cFlipAdvMax`, `spreadAdvMax`:
  `S`-misspecified inference, `(c, k)`-spread, `c`-flip, and `ρ`-fraction adversary models.
* `subtreeBelief`, `truncLow`, `truncHigh`, `untruncLow`, `untruncHigh`: subtree BP biases
  `X_{u,r}` and worst-case perturbations `Y_{u,r}, Y'_{u,r}`.

## Source correspondence
* Broadcast tree (`main.tex:275-280`), `ρ`-semirandom adversary (`337-341`, `643-649`),
  `\label{def:intro-S-robust}` (`395-401`), subtree BP (`629-632`, `678-680`), perturbations
  (`793-797`, `1406-1410`), `(c, k)`-spread (`1692-1694`), `c`-flip (`1705-1707`), `ρ`-fraction
  (`1868-1870`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2404_00768

open ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Leaf configurations, coin-flip laws, and joint broadcast-coin measures -/

/-- Boolean spin configurations on the leaves `(Fin t → Fin d)` of a depth-`t` `d`-ary tree. -/
abbrev LeafVec (d t : ℕ) : Type := (Fin t → Fin d) → Bool

/-- Single-site `Ber(ρ)` coin-flip PMF on `Bool` (`true` with probability `clamp_{[0,1]} ρ`). -/
noncomputable def coinFlipBitPMF (ρ : ℝ) : PMF Bool := biasPMF (2 * ρ - 1)
theorem coinFlipBitPMF_def (ρ : ℝ) : coinFlipBitPMF ρ = biasPMF (2 * ρ - 1) := by rfl
@[simp] theorem coinFlipBitPMF_apply_true (ρ : ℝ) :
    coinFlipBitPMF ρ true = ENNReal.ofReal (edgeKeepProb (2 * ρ - 1) : ℝ) := by
  rw [coinFlipBitPMF_def, biasPMF_apply_true]
@[simp] theorem coinFlipBitPMF_apply_false (ρ : ℝ) :
    coinFlipBitPMF ρ false = ENNReal.ofReal (1 - (edgeKeepProb (2 * ρ - 1) : ℝ)) := by
  rw [coinFlipBitPMF_def, biasPMF_apply_false]
theorem toReal_coinFlipBitPMF_true {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (coinFlipBitPMF ρ true).toReal = ρ := by
  rw [coinFlipBitPMF_apply_true, edgeKeepProb_coe (by linarith [hρ.1]) (by linarith [hρ.2]),
    show (1 + (2 * ρ - 1)) / 2 = ρ by ring, ENNReal.toReal_ofReal hρ.1]
theorem toReal_coinFlipBitPMF_false {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (coinFlipBitPMF ρ false).toReal = 1 - ρ := by
  rw [coinFlipBitPMF_apply_false, edgeKeepProb_coe (by linarith [hρ.1]) (by linarith [hρ.2]),
    show 1 - (1 + (2 * ρ - 1)) / 2 = 1 - ρ by ring, ENNReal.toReal_ofReal (by linarith [hρ.2])]

/-- Product `Ber(ρ)` PMF for semirandom corruption-location coins on `LeafVec d t`. -/
noncomputable def coinFlipPMF (d t : ℕ) (ρ : ℝ) : PMF (LeafVec d t) :=
  PMF.pi (fun _ : Fin t → Fin d ↦ coinFlipBitPMF ρ)
theorem coinFlipPMF_def (d t : ℕ) (ρ : ℝ) :
    coinFlipPMF d t ρ = PMF.pi (fun _ : Fin t → Fin d ↦ coinFlipBitPMF ρ) := by rfl
@[simp] theorem coinFlipPMF_apply (d t : ℕ) (ρ : ℝ) (x : LeafVec d t) :
    coinFlipPMF d t ρ x = ∏ v : Fin t → Fin d, coinFlipBitPMF ρ (x v) := by
  rw [coinFlipPMF_def, PMF.pi_apply]

/-- Product `Ber(ρ)` probability measure on `LeafVec d t`. -/
noncomputable def coinFlipMeasure (d t : ℕ) (ρ : ℝ) : Measure (LeafVec d t) :=
  (coinFlipPMF d t ρ).toMeasure
theorem coinFlipMeasure_def (d t : ℕ) (ρ : ℝ) :
    coinFlipMeasure d t ρ = (coinFlipPMF d t ρ).toMeasure := by rfl
/-- `coinFlipMeasure d t ρ` is a probability measure. -/
instance instIsProbabilityMeasureCoinFlipMeasure (d t : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (coinFlipMeasure d t ρ) := PMF.toMeasure.isProbabilityMeasure _

private lemma pmf_map_pi_comp_injective {α β γ : Type*} [Fintype α] [Fintype β] [Finite γ]
    (p : β → PMF γ) {f : α → β} (hf : Function.Injective f) :
    (PMF.pi p).map (fun x a ↦ x (f a)) = PMF.pi (fun a ↦ p (f a)) := by
  classical
  let _ : Fintype γ := Fintype.ofFinite γ
  let β' := {b : β // b ∉ Set.range f}
  let e : α ⊕ β' ≃ β :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl β')).trans (Equiv.Set.sumCompl (Set.range f))
  let E : (β → γ) ≃ (α → γ) × (β' → γ) :=
    (Equiv.piCongrLeft' (fun _ ↦ γ) e.symm).trans (Equiv.sumArrowEquivProdArrow α β' γ)
  have hel (a : α) : e (Sum.inl a) = f a := by rfl
  have her (b : β') : e (Sum.inr b) = b.1 := by rfl
  have hE1 (x : β → γ) (a : α) : (E x).1 a = x (f a) := by simp [E, hel]
  have hE2 (y' : α → γ) (z : β' → γ) (s : α ⊕ β') : E.symm (y', z) (e s) = Sum.elim y' z s := by
    simp [E]; rfl
  ext y
  rw [PMF.map_apply, tsum_fintype, ← E.symm.sum_comp, Fintype.sum_prod_type]
  have hprod (y' : α → γ) (z : β' → γ) :
      PMF.pi p (E.symm (y', z)) = (∏ a : α, p (f a) (y' a)) * (∏ b : β', p b.1 (z b)) := by
    rw [PMF.pi_apply, ← e.prod_comp, Fintype.prod_sum_type]
    simp_rw [hE2, hel, her, Sum.elim_inl, Sum.elim_inr]
  have hterm (y' : α → γ) : (∑ z : β' → γ,
      if y = (fun a ↦ E.symm (y', z) (f a)) then PMF.pi p (E.symm (y', z)) else 0) =
      if y = y' then (∏ a : α, p (f a) (y' a)) * ∑ z : β' → γ, ∏ b : β', p b.1 (z b) else 0 := by
    have heq (z : β' → γ) : (fun a ↦ E.symm (y', z) (f a)) = y' :=
      funext fun a ↦ by rw [← hE1 (E.symm (y', z)) a, E.apply_symm_apply]
    simp_rw [heq]
    split_ifs with hy
    · simp [hprod, ← Finset.mul_sum]
    · simp
  have hsum (b : β') : ∑ c : γ, p b.1 c = 1 := (tsum_fintype _).symm.trans (p b.1).tsum_coe
  rw [Finset.sum_congr rfl fun y' _ ↦ by convert hterm y']
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    rw [← Fintype.prod_sum (fun (b : β') (c : γ) ↦ p b.1 c)]
    simp [hsum, PMF.pi_apply]
  · intro y' _ hy'; simp [hy'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Splitting depth-`(t + 1)` `coinFlipPMF` across `d` children gives an i.i.d. product. -/
theorem coinFlipPMF_succ_eq_pi (d t : ℕ) (ρ : ℝ) :
    (coinFlipPMF d (t + 1) ρ).map (leafConsEquiv (Fin d) Bool t) =
      PMF.pi (fun _ : Fin d ↦ coinFlipPMF d t ρ) := by
  ext g
  rw [PMF.map_apply, tsum_eq_single ((leafConsEquiv (Fin d) Bool t).symm g)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, coinFlipPMF_apply, PMF.pi_apply]
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Fin d)).prod_comp, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ by simp [Fin.consEquiv]
  · intro x hx; rw [ite_eq_right]; exact fun hEq ↦ (hx (by rw [hEq, Equiv.symm_apply_apply])).elim

@[simp] theorem map_childLeafSlice_coinFlipPMF (d t : ℕ) (ρ : ℝ) (i : Fin d) :
    (coinFlipPMF d (t + 1) ρ).map (fun x ↦ childLeafSlice x i) = coinFlipPMF d t ρ := by
  rw [coinFlipPMF_def, coinFlipPMF_def]
  exact pmf_map_pi_comp_injective _ fun _ _ h ↦ by simpa using congrArg Fin.tail h

@[simp] theorem map_subtreeLeaves_coinFlipPMF (d s r : ℕ) (ρ : ℝ) (u : Fin s → Fin d) :
    (coinFlipPMF d (s + r) ρ).map (fun x ↦ subtreeLeaves x u) = coinFlipPMF d r ρ := by
  rw [coinFlipPMF_def, coinFlipPMF_def]
  exact pmf_map_pi_comp_injective _ fun w₁ w₂ h ↦ funext fun j ↦ by
    simpa [Fin.append_right] using congrFun h (Fin.natAdd s j)

private lemma pmf_bind_map_pair {α β : Type*} [Finite α] [Finite β] (p : PMF α) (q : PMF β) :
    p.bind (fun a ↦ q.map (Prod.mk a)) = p.prod q := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; simp [show (a, b) ≠ (a, b') from fun h ↦ hb' (congrArg Prod.snd h).symm]
  · intro a' _ ha'
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero fun b' _ ↦ by
      simp [show (a, b) ≠ (a', b') from fun h ↦ ha' (congrArg Prod.fst h).symm], mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Joint PMF of the broadcast tree configuration `ω` and independent coin flips `x`. -/
noncomputable def broadcastCoinsPMF (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    PMF ((TreeNode (Fin d) t → Bool) × LeafVec d t) :=
  (treeBroadcastPMF (Fin d) ε t).bind fun ω ↦ (coinFlipPMF d t ρ).map fun x ↦ (ω, x)
theorem broadcastCoinsPMF_def (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    broadcastCoinsPMF d ε ρ t =
      (treeBroadcastPMF (Fin d) ε t).bind fun ω ↦ (coinFlipPMF d t ρ).map fun x ↦ (ω, x) := by
  rfl
theorem broadcastCoinsPMF_eq_prod (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    broadcastCoinsPMF d ε ρ t = (treeBroadcastPMF (Fin d) ε t).prod (coinFlipPMF d t ρ) :=
  pmf_bind_map_pair _ _
@[simp] theorem broadcastCoinsPMF_apply (d : ℕ) (ε ρ : ℝ) (t : ℕ)
    (ω : TreeNode (Fin d) t → Bool) (x : LeafVec d t) :
    broadcastCoinsPMF d ε ρ t (ω, x) = treeBroadcastPMF (Fin d) ε t ω * coinFlipPMF d t ρ x := by
  rw [broadcastCoinsPMF_eq_prod, PMF.prod_apply]

/-- Joint probability measure of the broadcast tree configuration and independent coin flips. -/
noncomputable def broadcastCoinsMeasure (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    Measure ((TreeNode (Fin d) t → Bool) × LeafVec d t) := (broadcastCoinsPMF d ε ρ t).toMeasure
theorem broadcastCoinsMeasure_def (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    broadcastCoinsMeasure d ε ρ t = (broadcastCoinsPMF d ε ρ t).toMeasure := by rfl
/-- `broadcastCoinsMeasure d ε ρ t` is a probability measure. -/
instance instIsProbabilityMeasureBroadcastCoinsMeasure (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    IsProbabilityMeasure (broadcastCoinsMeasure d ε ρ t) := PMF.toMeasure.isProbabilityMeasure _

/-- Joint PMF of `(σ_R, σ_L, x)` where `(σ_R, σ_L) ~ D_{d,ε,t}` and `x ~ Ber(ρ)^{d^t}`. -/
noncomputable def rootLeafCoinsPMF (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    PMF (Bool × LeafVec d t × LeafVec d t) :=
  (rootLeafBroadcastPMF (Fin d) ε t).bind fun p ↦ (coinFlipPMF d t ρ).map fun x ↦ (p.1, p.2, x)
theorem rootLeafCoinsPMF_def (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    rootLeafCoinsPMF d ε ρ t = (rootLeafBroadcastPMF (Fin d) ε t).bind fun p ↦
      (coinFlipPMF d t ρ).map fun x ↦ (p.1, p.2, x) := by rfl
@[simp] theorem rootLeafCoinsPMF_apply (d : ℕ) (ε ρ : ℝ) (t : ℕ) (b : Bool)
    (σ_L x : LeafVec d t) :
    rootLeafCoinsPMF d ε ρ t (b, σ_L, x) =
      (1 / 2 : ℝ≥0∞) * leafBroadcastCondPMF (Fin d) ε t b σ_L * coinFlipPMF d t ρ x := by
  classical
  rw [rootLeafCoinsPMF_def, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (b, σ_L)]
  · rw [PMF.map_apply, tsum_eq_single x]
    · simp [rootLeafBroadcastPMF_apply]
    · intro x' hx'; simp [show (b, σ_L, x) ≠ (b, σ_L, x') from fun h ↦ hx' (by cases h; rfl)]
  · intro p _ hp
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero fun x' _ ↦ by
      simp [show (b, σ_L, x) ≠ (p.1, p.2, x') from fun h ↦ hp (by cases h; rfl)], mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Joint probability measure of `(σ_R, σ_L, x)`. -/
noncomputable def rootLeafCoinsMeasure (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    Measure (Bool × LeafVec d t × LeafVec d t) := (rootLeafCoinsPMF d ε ρ t).toMeasure
theorem rootLeafCoinsMeasure_def (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    rootLeafCoinsMeasure d ε ρ t = (rootLeafCoinsPMF d ε ρ t).toMeasure := by rfl
/-- `rootLeafCoinsMeasure d ε ρ t` is a probability measure. -/
instance instIsProbabilityMeasureRootLeafCoinsMeasure (d : ℕ) (ε ρ : ℝ) (t : ℕ) :
    IsProbabilityMeasure (rootLeafCoinsMeasure d ε ρ t) := PMF.toMeasure.isProbabilityMeasure _

/-- Single-child subtree `(σ_{ui}, x_{ui})` PMF conditioned on parent spin `σ_u = true`. -/
noncomputable def childSubtreeCoinsPMF (d : ℕ) (ε ρ : ℝ) (r : ℕ) :
    PMF (LeafVec d r × LeafVec d r) :=
  ((edgeStepPMF ε true).bind (leafBroadcastCondPMF (Fin d) ε r)).prod (coinFlipPMF d r ρ)
theorem childSubtreeCoinsPMF_def (d : ℕ) (ε ρ : ℝ) (r : ℕ) :
    childSubtreeCoinsPMF d ε ρ r =
      ((edgeStepPMF ε true).bind (leafBroadcastCondPMF (Fin d) ε r)).prod (coinFlipPMF d r ρ) :=
  by rfl
@[simp] theorem childSubtreeCoinsPMF_apply (d : ℕ) (ε ρ : ℝ) (r : ℕ)
    (q : LeafVec d r × LeafVec d r) :
    childSubtreeCoinsPMF d ε ρ r q =
      ((edgeStepPMF ε true).bind (leafBroadcastCondPMF (Fin d) ε r)) q.1 *
        coinFlipPMF d r ρ q.2 := by
  rw [childSubtreeCoinsPMF_def, PMF.prod_apply]

/-- Single-child subtree `(σ_{ui}, x_{ui})` probability measure conditioned on `σ_u = true`. -/
noncomputable def childSubtreeCoinsMeasure (d : ℕ) (ε ρ : ℝ) (r : ℕ) :
    Measure (LeafVec d r × LeafVec d r) := (childSubtreeCoinsPMF d ε ρ r).toMeasure
theorem childSubtreeCoinsMeasure_def (d : ℕ) (ε ρ : ℝ) (r : ℕ) :
    childSubtreeCoinsMeasure d ε ρ r = (childSubtreeCoinsPMF d ε ρ r).toMeasure := by rfl
/-- `childSubtreeCoinsMeasure d ε ρ r` is a probability measure. -/
instance instIsProbabilityMeasureChildSubtreeCoinsMeasure (d : ℕ) (ε ρ : ℝ) (r : ℕ) :
    IsProbabilityMeasure (childSubtreeCoinsMeasure d ε ρ r) := PMF.toMeasure.isProbabilityMeasure _

/-- Subtree `(σ_u, x_u)` probability measure conditioned directly on its own root `σ_u = true`. -/
noncomputable def condTrueSubtreeCoinsMeasure (d : ℕ) (ε ρ : ℝ) (r : ℕ) :
    Measure (LeafVec d r × LeafVec d r) :=
  ((leafBroadcastCondPMF (Fin d) ε r true).prod (coinFlipPMF d r ρ)).toMeasure
theorem condTrueSubtreeCoinsMeasure_def (d : ℕ) (ε ρ : ℝ) (r : ℕ) :
    condTrueSubtreeCoinsMeasure d ε ρ r =
      ((leafBroadcastCondPMF (Fin d) ε r true).prod (coinFlipPMF d r ρ)).toMeasure := by rfl
/-- `condTrueSubtreeCoinsMeasure d ε ρ r` is a probability measure. -/
instance instIsProbabilityMeasureCondTrueSubtreeCoinsMeasure (d : ℕ) (ε ρ : ℝ) (r : ℕ) :
    IsProbabilityMeasure (condTrueSubtreeCoinsMeasure d ε ρ r) :=
  PMF.toMeasure.isProbabilityMeasure _

/-! ### 2. Subtree Markov factorization, independence, and flip-symmetry lemmas -/

private lemma pmf_prod_toMeasure_apply_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : PMF α) (q : PMF β) {A : Set α} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (p.prod q).toMeasure (A ×ˢ B) = p.toMeasure A * q.toMeasure B := by
  classical
  rw [(p.prod q).toMeasure_apply (hA.prod hB), p.toMeasure_apply hA, q.toMeasure_apply hB,
    _root_.tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a ↦ (ENNReal.tsum_mul_left.symm.trans (tsum_congr fun b ↦ ?_)).symm
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;> simp [ha, hb]

private lemma cond_prod_toMeasure_map_pair {α β α' β' : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    [Countable α'] [MeasurableSingletonClass α'] [Countable β'] [MeasurableSingletonClass β']
    (p : PMF α) (q : PMF β) {E : Set α} (hE : MeasurableSet E)
    {f : α → α'} {g : β → β'} (hf : Measurable f) (hg : Measurable g)
    {p' : PMF α'} {q' : PMF β'} (hp' : ((p.toMeasure)[|E]).map f = p'.toMeasure)
    (hq' : q.toMeasure.map g = q'.toMeasure) :
    (((p.prod q).toMeasure)[|Prod.fst ⁻¹' E]).map (fun z ↦ (f z.1, g z.2)) =
      (p'.prod q').toMeasure := by
  have hfg : Measurable (fun z : α × β ↦ (f z.1, g z.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  refine Measure.ext_of_singleton fun ⟨a', b'⟩ ↦ ?_
  rw [Measure.map_apply hfg (measurableSet_singleton _), ProbabilityTheory.cond_apply
    (measurable_fst hE), show Prod.fst ⁻¹' E = E ×ˢ Set.univ by ext z; simp,
    pmf_prod_toMeasure_apply_prod p q hE MeasurableSet.univ, measure_univ, mul_one,
    show (E ×ˢ Set.univ) ∩ ((fun z : α × β ↦ (f z.1, g z.2)) ⁻¹' {(a', b')}) =
      (E ∩ f ⁻¹' {a'}) ×ˢ (g ⁻¹' {b'}) by ext ⟨a, b⟩; simp [Prod.ext_iff, and_assoc],
    pmf_prod_toMeasure_apply_prod p q (hE.inter (hf (measurableSet_singleton a')))
      (hg (measurableSet_singleton b')),
    ← mul_assoc, ← ProbabilityTheory.cond_apply hE,
    ← Measure.map_apply hf (measurableSet_singleton a'),
    ← Measure.map_apply hg (measurableSet_singleton b'), hp', hq',
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a'),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b'),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a', b')), PMF.prod_apply]

/-- **Subtree Markov restriction (joint leaves & coins):** conditioning `broadcastCoinsMeasure` on
`ω(s, u) = true` and restricting to `u` gives `condTrueSubtreeCoinsMeasure`. -/
theorem map_subtreeLeaves_cond_true_broadcastCoinsMeasure (d : ℕ) (ε ρ : ℝ) (s r : ℕ)
    (u : Fin s → Fin d) :
    ((broadcastCoinsMeasure d ε ρ (s + r))[|{p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}]).map
        (fun p ↦ (subtreeLeaves (leafConfigOfTree p.1) u, subtreeLeaves p.2 u)) =
      condTrueSubtreeCoinsMeasure d ε ρ r := by
  rw [broadcastCoinsMeasure_def, broadcastCoinsPMF_eq_prod, condTrueSubtreeCoinsMeasure_def]
  have hp' : ((treeBroadcastMeasure (Fin d) ε (s + r))[|{ω | ω ⟨⟨s, by omega⟩, u⟩ = true}]).map
      (fun ω ↦ subtreeLeaves (leafConfigOfTree ω) u) =
      (leafBroadcastCondPMF (Fin d) ε r true).toMeasure := by
    rw [map_subtreeLeaves_cond_treeBroadcastMeasure (Fin d) ε s r u true,
      leafBroadcastCondMeasure_def]
  have hq' : (coinFlipPMF d (s + r) ρ).toMeasure.map (fun x ↦ subtreeLeaves x u) =
      (coinFlipPMF d r ρ).toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), map_subtreeLeaves_coinFlipPMF]
  exact cond_prod_toMeasure_map_pair (treeBroadcastPMF (Fin d) ε (s + r)) (coinFlipPMF d (s + r) ρ)
    (measurable_pi_apply _ (measurableSet_singleton true)) (measurable_of_finite _)
    (measurable_of_finite _) hp' hq'

/-- **Subtree child independence (leaves & coins):** conditioned on `ω(s, u) = true`, the `d`
child subtree pairs `(σ_{ui}, x_{ui})` are independent draws from `childSubtreeCoinsPMF`. -/
theorem map_children_cond_true_broadcastCoinsMeasure (d : ℕ) (ε ρ : ℝ) (s r : ℕ)
    (u : Fin s → Fin d) :
    ((broadcastCoinsMeasure d ε ρ (s + (r + 1)))[|{p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}]).map
        (fun p (i : Fin d) ↦ (childLeafSlice (subtreeLeaves (leafConfigOfTree p.1) u) i,
          childLeafSlice (subtreeLeaves p.2 u) i)) =
      (PMF.pi (fun _ : Fin d ↦ childSubtreeCoinsPMF d ε ρ r)).toMeasure := by
  let Φ₁ : (TreeNode (Fin d) (s + (r + 1)) → Bool) × LeafVec d (s + (r + 1)) →
      LeafVec d (r + 1) × LeafVec d (r + 1) :=
    fun p ↦ (subtreeLeaves (leafConfigOfTree p.1) u, subtreeLeaves p.2 u)
  let E : LeafVec d (r + 1) × LeafVec d (r + 1) ≃ (Fin d → LeafVec d r × LeafVec d r) :=
    { toFun := fun q i ↦ (childLeafSlice q.1 i, childLeafSlice q.2 i)
      invFun := fun g ↦ ((leafConsEquiv (Fin d) Bool r).symm (fun i ↦ (g i).1),
        (leafConsEquiv (Fin d) Bool r).symm (fun i ↦ (g i).2))
      left_inv := fun ⟨σ, x⟩ ↦ Prod.ext
        ((leafConsEquiv (Fin d) Bool r).left_inv σ) ((leafConsEquiv (Fin d) Bool r).left_inv x)
      right_inv := fun g ↦ funext fun i ↦ Prod.ext rfl rfl }
  change ((broadcastCoinsMeasure d ε ρ (s + (r + 1)))[|{p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}]).map
      (E ∘ Φ₁) = _
  rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    map_subtreeLeaves_cond_true_broadcastCoinsMeasure, condTrueSubtreeCoinsMeasure_def,
    PMF.toMeasure_map _ _ (measurable_of_finite _)]
  refine congrArg PMF.toMeasure (PMF.ext fun g ↦ ?_)
  rw [PMF.map_apply, tsum_eq_single (E.symm g)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.prod_apply, PMF.pi_apply,
      childSubtreeCoinsPMF_apply]
    have hs : leafBroadcastCondPMF (Fin d) ε (r + 1) true (E.symm g).1 =
        ∏ i : Fin d, ((edgeStepPMF ε true).bind (leafBroadcastCondPMF (Fin d) ε r)) (g i).1 := by
      change leafBroadcastCondPMF (Fin d) ε (r + 1) true
          ((leafConsEquiv (Fin d) Bool r).symm fun i ↦ (g i).1) = _
      rw [leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_apply, tsum_eq_single (fun i ↦ (g i).1)]
      · simp
      · intro h hh; rw [ite_eq_right]
        exact fun hEq ↦ (hh ((leafConsEquiv (Fin d) Bool r).symm.injective hEq).symm).elim
    have hx : coinFlipPMF d (r + 1) ρ (E.symm g).2 = ∏ i : Fin d, coinFlipPMF d r ρ (g i).2 := by
      change coinFlipPMF d (r + 1) ρ ((leafConsEquiv (Fin d) Bool r).symm fun i ↦ (g i).2) = _
      have h1 := congrFun (congrArg DFunLike.coe (coinFlipPMF_succ_eq_pi d r ρ)) (fun i ↦ (g i).2)
      rw [PMF.map_apply, tsum_eq_single ((leafConsEquiv (Fin d) Bool r).symm (fun i ↦ (g i).2))]
        at h1
      · simpa using h1
      · intro h hh; rw [ite_eq_right]
        exact fun hEq ↦ (hh (by rw [hEq, Equiv.symm_apply_apply])).elim
    rw [hs, hx, ← Finset.prod_mul_distrib]
  · intro q hq; rw [ite_eq_right]
    exact fun hEq ↦ (hq (E.injective (hEq.symm.trans (E.apply_symm_apply g).symm))).elim

/-- Product expectation over any finite `PMF.pi` factorizes into marginal expectations. -/
theorem integral_prod_pi_pmf {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : ∀ i, PMF (α i)) (g : ∀ i, α i → ℝ) :
    ∫ w, (∏ i : ι, g i (w i)) ∂(PMF.pi p).toMeasure = ∏ i : ι, ∫ a, g i a ∂(p i).toMeasure := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun i a ↦ (p i a).toReal * g i a)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [PMF.integral_eq_sum]; simp only [smul_eq_mul]

/-- **Subtree product factorization (`Finset` form):** conditioned on `ω(s, u) = true`, the
expectation of a product over `i ∈ I ⊆ Fin d` of child observables factorizes across children. -/
theorem integral_finset_prod_children_cond_true (d : ℕ) (ε ρ : ℝ) (s r : ℕ) (u : Fin s → Fin d)
    (I : Finset (Fin d)) (g : Fin d → LeafVec d r → LeafVec d r → ℝ) :
    ∫ p, (∏ i ∈ I, g i (childLeafSlice (subtreeLeaves (leafConfigOfTree p.1) u) i)
        (childLeafSlice (subtreeLeaves p.2 u) i))
      ∂((broadcastCoinsMeasure d ε ρ (s + (r + 1)))[|{p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}]) =
      ∏ i ∈ I, ∫ q, g i q.1 q.2 ∂(childSubtreeCoinsMeasure d ε ρ r) := by
  classical
  let μ := (broadcastCoinsMeasure d ε ρ (s + (r + 1)))[|{p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}]
  let Φ : (TreeNode (Fin d) (s + (r + 1)) → Bool) × LeafVec d (s + (r + 1)) →
      Fin d → LeafVec d r × LeafVec d r :=
    fun p i ↦ (childLeafSlice (subtreeLeaves (leafConfigOfTree p.1) u) i,
      childLeafSlice (subtreeLeaves p.2 u) i)
  let h : Fin d → LeafVec d r × LeafVec d r → ℝ := fun i q ↦ if i ∈ I then g i q.1 q.2 else 1
  have himg := integral_map (measurable_of_finite Φ).aemeasurable
    (AEStronglyMeasurable.of_discrete (μ := μ.map Φ)) (f := fun w ↦ ∏ i : Fin d, h i (w i))
  have h1 (i : Fin d) : (∫ q, h i q ∂childSubtreeCoinsMeasure d ε ρ r) =
      if i ∈ I then ∫ q, g i q.1 q.2 ∂childSubtreeCoinsMeasure d ε ρ r else 1 := by
    by_cases hi : i ∈ I <;> simp [h, hi]
  calc
    ∫ p, (∏ i ∈ I, g i (childLeafSlice (subtreeLeaves (leafConfigOfTree p.1) u) i)
        (childLeafSlice (subtreeLeaves p.2 u) i)) ∂μ
        = ∫ p, (fun w ↦ ∏ i : Fin d, h i (w i)) (Φ p) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          simp [h, Φ, Finset.prod_ite_mem]
    _ = ∫ w, (∏ i : Fin d, h i (w i))
        ∂(PMF.pi (fun _ : Fin d ↦ childSubtreeCoinsPMF d ε ρ r)).toMeasure := by
          rw [← himg, map_children_cond_true_broadcastCoinsMeasure]
    _ = ∏ i : Fin d, ∫ q, h i q ∂childSubtreeCoinsMeasure d ε ρ r := by
          rw [integral_prod_pi_pmf]; simp_rw [← childSubtreeCoinsMeasure_def]
    _ = ∏ i ∈ I, ∫ q, g i q.1 q.2 ∂childSubtreeCoinsMeasure d ε ρ r := by
          simp_rw [h1, Finset.prod_ite_mem, Finset.univ_inter]

/-- **Subtree product factorization:** conditioned on `ω(s, u) = true`, the expectation of a
product over `i : Fin d` of child observables factorizes across children. -/
theorem integral_prod_children_cond_true (d : ℕ) (ε ρ : ℝ) (s r : ℕ) (u : Fin s → Fin d)
    (g : Fin d → LeafVec d r → LeafVec d r → ℝ) :
    ∫ p, (∏ i : Fin d, g i (childLeafSlice (subtreeLeaves (leafConfigOfTree p.1) u) i)
        (childLeafSlice (subtreeLeaves p.2 u) i))
      ∂((broadcastCoinsMeasure d ε ρ (s + (r + 1)))[|{p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}]) =
      ∏ i : Fin d, ∫ q, g i q.1 q.2 ∂(childSubtreeCoinsMeasure d ε ρ r) :=
  integral_finset_prod_children_cond_true d ε ρ s r u Finset.univ g

/-- Single-child marginal expectation conditioned on `ω(s, u) = true`. -/
theorem integral_child_cond_true (d : ℕ) (ε ρ : ℝ) (s r : ℕ) (u : Fin s → Fin d) (i : Fin d)
    (f : LeafVec d r → LeafVec d r → ℝ) :
    ∫ p, f (childLeafSlice (subtreeLeaves (leafConfigOfTree p.1) u) i)
        (childLeafSlice (subtreeLeaves p.2 u) i)
      ∂((broadcastCoinsMeasure d ε ρ (s + (r + 1)))[|{p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}]) =
      ∫ q, f q.1 q.2 ∂(childSubtreeCoinsMeasure d ε ρ r) := by
  simpa using integral_finset_prod_children_cond_true d ε ρ s r u {i} (fun _ ↦ f)

/-- Expectation under `childSubtreeCoinsMeasure` decomposes over the child root spin. -/
theorem integral_childSubtreeCoinsMeasure (d : ℕ) (ε ρ : ℝ) (r : ℕ)
    (f : LeafVec d r → LeafVec d r → ℝ) :
    ∫ q, f q.1 q.2 ∂(childSubtreeCoinsMeasure d ε ρ r) =
      (edgeKeepProb ε : ℝ) * (∫ q, f q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r)) +
      (1 - (edgeKeepProb ε : ℝ)) * (∫ q, f q.1 q.2
        ∂(((leafBroadcastCondPMF (Fin d) ε r false).prod (coinFlipPMF d r ρ)).toMeasure)) := by
  classical
  rw [childSubtreeCoinsMeasure_def, condTrueSubtreeCoinsMeasure_def, PMF.integral_eq_sum,
    PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, childSubtreeCoinsPMF_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    edgeStepPMF_self, show edgeStepPMF ε true false = ENNReal.ofReal (1 - (edgeKeepProb ε : ℝ))
      from edgeStepPMF_not_self ε true, PMF.prod_apply]
  have h1 (σ x : LeafVec d r) :
      ((ENNReal.ofReal (edgeKeepProb ε : ℝ) * leafBroadcastCondPMF (Fin d) ε r true σ +
        ENNReal.ofReal (1 - (edgeKeepProb ε : ℝ)) * leafBroadcastCondPMF (Fin d) ε r false σ) *
        coinFlipPMF d r ρ x).toReal * f σ x =
      (edgeKeepProb ε : ℝ) *
        ((leafBroadcastCondPMF (Fin d) ε r true σ * coinFlipPMF d r ρ x).toReal * f σ x) +
      (1 - (edgeKeepProb ε : ℝ)) *
        ((leafBroadcastCondPMF (Fin d) ε r false σ * coinFlipPMF d r ρ x).toReal * f σ x) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (edgeKeepProb ε).2.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (edgeKeepProb ε).2.2)]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma integral_prod_false_eq_flip_true {d r : ℕ} (ε ρ : ℝ)
    (f : LeafVec d r → LeafVec d r → ℝ) :
    ∫ q, f q.1 q.2
        ∂(((leafBroadcastCondPMF (Fin d) ε r false).prod (coinFlipPMF d r ρ)).toMeasure) =
      ∫ q, f (flipConfig q.1) q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) := by
  let flipFirst : LeafVec d r × LeafVec d r → LeafVec d r × LeafVec d r :=
    fun q ↦ (flipConfig q.1, q.2)
  have hmap : ((leafBroadcastCondPMF (Fin d) ε r true).prod (coinFlipPMF d r ρ)).map flipFirst =
      (leafBroadcastCondPMF (Fin d) ε r false).prod (coinFlipPMF d r ρ) := by
    ext ⟨σ, x⟩
    rw [PMF.map_apply, tsum_eq_single (flipConfig σ, x)]
    · simp only [flipFirst, flipConfig_flipConfig, ↓reduceIte, PMF.prod_apply,
        ← leafBroadcastCondPMF_false_eq_map_flipConfig]
      rw [PMF.map_apply, tsum_eq_single (flipConfig σ)]
      · simp [flipConfig_flipConfig]
      · intro τ hτ; rw [ite_eq_right]
        exact fun hEq ↦ (hτ (by rw [hEq, flipConfig_flipConfig])).elim
    · intro ⟨τ, y⟩ hne; rw [ite_eq_right]
      intro hEq
      have h1 : σ = flipConfig τ := congrArg Prod.fst hEq
      have h2 : x = y := congrArg Prod.snd hEq
      exact (hne (Prod.ext (by rw [h1, flipConfig_flipConfig]) h2.symm)).elim
  have himg := integral_map (measurable_of_finite flipFirst).aemeasurable
    (AEStronglyMeasurable.of_discrete (μ :=
      (condTrueSubtreeCoinsMeasure d ε ρ r).map flipFirst)) (f := fun q ↦ f q.1 q.2)
  rw [condTrueSubtreeCoinsMeasure_def, PMF.toMeasure_map _ _ (measurable_of_finite _), hmap]
    at himg
  simpa [flipFirst, ← condTrueSubtreeCoinsMeasure_def] using himg

/-- For spin-flip invariant `f (flipConfig σ) x = f σ x`, integrating under
`childSubtreeCoinsMeasure` equals integrating under `condTrueSubtreeCoinsMeasure`. -/
theorem integral_childSubtreeCoins_of_flip_invariant (d : ℕ) (ε ρ : ℝ) (r : ℕ)
    {f : LeafVec d r → LeafVec d r → ℝ} (hf : ∀ σ x, f (flipConfig σ) x = f σ x) :
    ∫ q, f q.1 q.2 ∂(childSubtreeCoinsMeasure d ε ρ r) =
      ∫ q, f q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) := by
  rw [integral_childSubtreeCoinsMeasure, integral_prod_false_eq_flip_true]; simp_rw [hf]; ring

/-- For spin-flip odd `f (flipConfig σ) x = -f σ x` and `ε ∈ [-1, 1]`, integrating under
`childSubtreeCoinsMeasure` scales the `condTrueSubtreeCoinsMeasure` integral by `ε`. -/
theorem integral_childSubtreeCoins_of_flip_neg (d : ℕ) (ε ρ : ℝ) (r : ℕ)
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {f : LeafVec d r → LeafVec d r → ℝ}
    (hf : ∀ σ x, f (flipConfig σ) x = -f σ x) :
    ∫ q, f q.1 q.2 ∂(childSubtreeCoinsMeasure d ε ρ r) =
      ε * ∫ q, f q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) := by
  rw [integral_childSubtreeCoinsMeasure, integral_prod_false_eq_flip_true]
  simp_rw [hf, integral_neg, edgeKeepProb_coe_of_mem_Icc hε]; ring

/-- For spin-flip invariant `f (flipConfig σ) x = f σ x`, expectation under
`rootLeafCoinsMeasure` equals expectation under `condTrueSubtreeCoinsMeasure`. -/
theorem integral_rootLeafCoinsMeasure_of_flip_invariant (d : ℕ) (ε ρ : ℝ) (r : ℕ)
    {f : LeafVec d r → LeafVec d r → ℝ} (hf : ∀ σ x, f (flipConfig σ) x = f σ x) :
    ∫ p, f p.2.1 p.2.2 ∂(rootLeafCoinsMeasure d ε ρ r) =
      ∫ q, f q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) := by
  classical
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hsum_eq (b : Bool) : ∑ σ : LeafVec d r,
      (leafBroadcastCondPMF (Fin d) ε r b σ).toReal * ∑ x : LeafVec d r,
        (coinFlipPMF d r ρ x).toReal * f σ x =
      ∫ q, f q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) := by
    cases b
    · have hfalse := integral_prod_false_eq_flip_true (d := d) (r := r) ε ρ f
      simp_rw [hf] at hfalse
      rw [← hfalse, PMF.integral_eq_sum, Fintype.sum_prod_type]
      simp [smul_eq_mul, PMF.prod_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
    · rw [condTrueSubtreeCoinsMeasure_def, PMF.integral_eq_sum, Fintype.sum_prod_type]
      simp [smul_eq_mul, PMF.prod_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
  rw [rootLeafCoinsMeasure_def, PMF.integral_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [Fintype.sum_prod_type, smul_eq_mul, rootLeafCoinsPMF_apply, ENNReal.toReal_mul, hhalf,
    mul_assoc, ← Finset.mul_sum, hsum_eq]
  ring

theorem integral_fst_condTrueSubtreeCoinsMeasure (d : ℕ) (ε ρ : ℝ) (r : ℕ) (f : LeafVec d r → ℝ) :
    ∫ q, f q.1 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) =
      ∫ σ, f σ ∂(leafBroadcastCondMeasure (Fin d) ε r true) := by
  classical
  rw [condTrueSubtreeCoinsMeasure_def, leafBroadcastCondMeasure_def, PMF.integral_eq_sum,
    PMF.integral_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [smul_eq_mul, PMF.prod_apply, ENNReal.toReal_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one]

theorem integral_snd_condTrueSubtreeCoinsMeasure (d : ℕ) (ε ρ : ℝ) (r : ℕ) (f : LeafVec d r → ℝ) :
    ∫ q, f q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) = ∫ x, f x ∂(coinFlipMeasure d r ρ) := by
  classical
  rw [condTrueSubtreeCoinsMeasure_def, coinFlipMeasure_def, PMF.integral_eq_sum,
    PMF.integral_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [smul_eq_mul, PMF.prod_apply, ENNReal.toReal_mul, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul]

/-- Unconditional expectation of a spin-flip invariant leaf observable under
`rootLeafBroadcastMeasure` equals its expectation conditioned on root `true`. -/
theorem integral_rootLeafBroadcastMeasure_of_flip_invariant (d : ℕ) (ε : ℝ) (r : ℕ)
    {f : LeafVec d r → ℝ} (hf : ∀ σ, f (flipConfig σ) = f σ) :
    ∫ p, f p.2 ∂(rootLeafBroadcastMeasure (Fin d) ε r) =
      ∫ σ, f σ ∂(leafBroadcastCondMeasure (Fin d) ε r true) := by
  classical
  have hrc := integral_rootLeafCoinsMeasure_of_flip_invariant d ε 0 r
    (f := fun σ _ ↦ f σ) (fun σ _ ↦ hf σ)
  rw [integral_fst_condTrueSubtreeCoinsMeasure] at hrc
  rw [← hrc, rootLeafBroadcastMeasure_def, rootLeafCoinsMeasure_def, PMF.integral_eq_sum,
    PMF.integral_eq_sum]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [smul_eq_mul, rootLeafCoinsPMF_apply, ← rootLeafBroadcastPMF_apply, ENNReal.toReal_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-! ### 3. Semirandom, `(c, k)`-spread, `c`-flip, `ρ`-fraction, and misspecification models -/

private lemma integral_pmf_le_sup {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF β) (f : β → ℝ) {M : ℝ}
    (hM : ∀ y ∈ p.support, f y ≤ M) : ∫ y, f y ∂p.toMeasure ≤ M := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rw [PMF.integral_eq_sum]
  calc
    ∑ y, (p y).toReal • f y ≤ ∑ y, (p y).toReal • M := Finset.sum_le_sum fun y _ ↦ by
      by_cases hy : y ∈ p.support
      · exact smul_le_smul_of_nonneg_left (hM y hy) ENNReal.toReal_nonneg
      · simp only [PMF.mem_support_iff, not_not] at hy; simp [hy]
    _ = M := by simp_rw [smul_eq_mul, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma filter_sup'_const_mul {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    (hne : (Finset.univ.filter P).Nonempty) {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    (Finset.univ.filter P).sup' hne (fun x ↦ c * f x) = c * (Finset.univ.filter P).sup' hne f := by
  refine le_antisymm (Finset.sup'_le _ _ fun x hx ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc) ?_
  obtain ⟨x, hx, hEq⟩ := Finset.exists_mem_eq_sup' hne f
  rw [hEq]; exact Finset.le_sup' (fun y ↦ c * f y) hx

private lemma filter_sup'_max {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    (hne : (Finset.univ.filter P).Nonempty) (f g : α → ℝ) :
    (Finset.univ.filter P).sup' hne (fun x ↦ max (f x) (g x)) =
      max ((Finset.univ.filter P).sup' hne f) ((Finset.univ.filter P).sup' hne g) :=
  le_antisymm
    (Finset.sup'_le _ _ fun _ hx ↦ max_le_max (Finset.le_sup' f hx) (Finset.le_sup' g hx))
    (max_le (Finset.sup'_le _ _ fun _ hx ↦ (le_max_left _ _).trans
        (Finset.le_sup' (fun x ↦ max (f x) (g x)) hx))
      (Finset.sup'_le _ _ fun _ hx ↦ (le_max_right _ _).trans
        (Finset.le_sup' (fun x ↦ max (f x) (g x)) hx)))

private lemma filter_sup'_flip {d t : ℕ} {P Q : LeafVec d t → Prop} [DecidablePred P]
    [DecidablePred Q] (hP : (Finset.univ.filter P).Nonempty)
    (hQ : (Finset.univ.filter Q).Nonempty) (hPQ : ∀ τ, P τ ↔ Q (flipConfig τ))
    (f : LeafVec d t → ℝ) :
    (Finset.univ.filter P).sup' hP (fun τ ↦ f (flipConfig τ)) =
      (Finset.univ.filter Q).sup' hQ f := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun τ hτ ↦ Finset.le_sup' f
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ τ).mp (Finset.mem_filter.mp hτ).2⟩))
    (Finset.sup'_le _ _ fun τ' hτ' ↦ ?_)
  have hmem : flipConfig τ' ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (hPQ (flipConfig τ')).mpr (by simpa [flipConfig_flipConfig] using (Finset.mem_filter.mp hτ').2)⟩
  have h := Finset.le_sup' (fun τ ↦ f (flipConfig τ)) hmem
  rw [flipConfig_flipConfig] at h
  exact h

/-- A configuration `σ_L'` is semirandom-admissible for `(σ_L, x)` if it agrees with `σ_L`
wherever `x v = false`. -/
def SemirandomAdmissible {d t : ℕ} (σ_L x σ_L' : LeafVec d t) : Prop :=
  ∀ v, x v = false → σ_L' v = σ_L v
@[simp] theorem semirandomAdmissible_iff {d t : ℕ} (σ_L x σ_L' : LeafVec d t) :
    SemirandomAdmissible σ_L x σ_L' ↔ ∀ v, x v = false → σ_L' v = σ_L v := by rfl
theorem semirandomAdmissible_self {d t : ℕ} (σ_L x : LeafVec d t) :
    SemirandomAdmissible σ_L x σ_L := by intro _ _; rfl
/-- Decidability of `SemirandomAdmissible σ_L x σ_L'`. -/
instance instDecidableSemirandomAdmissible {d t : ℕ} (σ_L x σ_L' : LeafVec d t) :
    Decidable (SemirandomAdmissible σ_L x σ_L') :=
  inferInstanceAs (Decidable (∀ v, x v = false → σ_L' v = σ_L v))
theorem semirandomAdmissible_flipConfig_iff {d t : ℕ} (σ_L x τ' : LeafVec d t) :
    SemirandomAdmissible (flipConfig σ_L) x τ' ↔ SemirandomAdmissible σ_L x (flipConfig τ') := by
  simp [semirandomAdmissible_iff, Bool.not_eq_eq_eq_not]
theorem semirandomAdmissible_childLeafSlice {d t : ℕ} {σ_L x σ_L' : LeafVec d (t + 1)}
    (h : SemirandomAdmissible σ_L x σ_L') (i : Fin d) :
    SemirandomAdmissible (childLeafSlice σ_L i) (childLeafSlice x i) (childLeafSlice σ_L' i) :=
  fun w hw ↦ h (Fin.cons i w) hw
theorem semirandomAdmissible_succ_iff {d t : ℕ} (σ_L x σ_L' : LeafVec d (t + 1)) :
    SemirandomAdmissible σ_L x σ_L' ↔
      ∀ i : Fin d, SemirandomAdmissible (childLeafSlice σ_L i) (childLeafSlice x i)
        (childLeafSlice σ_L' i) := by
  refine ⟨fun h ↦ semirandomAdmissible_childLeafSlice h, fun h v hv ↦ ?_⟩
  simpa [Fin.cons_self_tail] using h (v 0) (Fin.tail v) (by simpa [Fin.cons_self_tail] using hv)
theorem semirandomAdmissible_subtreeLeaves {d s r : ℕ} {σ_L x σ_L' : LeafVec d (s + r)}
    (h : SemirandomAdmissible σ_L x σ_L') (u : Fin s → Fin d) :
    SemirandomAdmissible (subtreeLeaves σ_L u) (subtreeLeaves x u) (subtreeLeaves σ_L' u) :=
  fun w hw ↦ h (Fin.append u w) hw

/-- A randomized adversary `A` is semirandom if every `σ_L'` in its support is admissible. -/
def IsSemirandomAdversary {d t : ℕ} (A : LeafVec d t → LeafVec d t → PMF (LeafVec d t)) : Prop :=
  ∀ σ_L x σ_L', σ_L' ∈ (A σ_L x).support → SemirandomAdmissible σ_L x σ_L'
@[simp] theorem isSemirandomAdversary_iff {d t : ℕ}
    (A : LeafVec d t → LeafVec d t → PMF (LeafVec d t)) :
    IsSemirandomAdversary A ↔
      ∀ σ_L x σ_L', σ_L' ∈ (A σ_L x).support → SemirandomAdmissible σ_L x σ_L' := by rfl

/-- Deterministic semirandom adversary predicate. -/
def IsDetSemirandomAdversary {d t : ℕ} (A : LeafVec d t → LeafVec d t → LeafVec d t) : Prop :=
  ∀ σ_L x, SemirandomAdmissible σ_L x (A σ_L x)
@[simp] theorem isDetSemirandomAdversary_iff {d t : ℕ}
    (A : LeafVec d t → LeafVec d t → LeafVec d t) :
    IsDetSemirandomAdversary A ↔ ∀ σ_L x, SemirandomAdmissible σ_L x (A σ_L x) := by rfl

/-- Worst-case value `\max_{\sf adversary} f(\sigma_L')` over semirandom-admissible `σ_L'`. -/
noncomputable def advMax {d t : ℕ} (f : LeafVec d t → ℝ) (σ_L x : LeafVec d t) : ℝ :=
  (Finset.univ.filter (SemirandomAdmissible σ_L x)).sup'
    ⟨σ_L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, semirandomAdmissible_self σ_L x⟩⟩ f
theorem advMax_def {d t : ℕ} (f : LeafVec d t → ℝ) (σ_L x : LeafVec d t) :
    advMax f σ_L x = (Finset.univ.filter (SemirandomAdmissible σ_L x)).sup'
      ⟨σ_L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, semirandomAdmissible_self σ_L x⟩⟩ f := by
  rfl
theorem le_advMax {d t : ℕ} {f : LeafVec d t → ℝ} {σ_L x σ_L' : LeafVec d t}
    (h : SemirandomAdmissible σ_L x σ_L') : f σ_L' ≤ advMax f σ_L x :=
  Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
theorem advMax_le_iff {d t : ℕ} {f : LeafVec d t → ℝ} {σ_L x : LeafVec d t} {M : ℝ} :
    advMax f σ_L x ≤ M ↔ ∀ σ_L', SemirandomAdmissible σ_L x σ_L' → f σ_L' ≤ M := by
  simp [advMax_def]
theorem advMax_le {d t : ℕ} {f : LeafVec d t → ℝ} {σ_L x : LeafVec d t} {M : ℝ}
    (h : ∀ σ_L', SemirandomAdmissible σ_L x σ_L' → f σ_L' ≤ M) : advMax f σ_L x ≤ M :=
  advMax_le_iff.mpr h
theorem self_le_advMax {d t : ℕ} (f : LeafVec d t → ℝ) (σ_L x : LeafVec d t) :
    f σ_L ≤ advMax f σ_L x := le_advMax (semirandomAdmissible_self σ_L x)
theorem exists_eq_advMax {d t : ℕ} (f : LeafVec d t → ℝ) (σ_L x : LeafVec d t) :
    ∃ σ_L', SemirandomAdmissible σ_L x σ_L' ∧ advMax f σ_L x = f σ_L' := by
  obtain ⟨σ_L', hmem, hEq⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ.filter
    (SemirandomAdmissible σ_L x)) ⟨σ_L, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    semirandomAdmissible_self σ_L x⟩⟩ f
  exact ⟨σ_L', (Finset.mem_filter.mp hmem).2, hEq⟩
@[simp] theorem advMax_const {d t : ℕ} (c : ℝ) (σ_L x : LeafVec d t) :
    advMax (fun _ ↦ c) σ_L x = c :=
  le_antisymm (advMax_le fun _ _ ↦ le_rfl) (self_le_advMax (fun _ ↦ c) σ_L x)
theorem advMax_mono {d t : ℕ} {f g : LeafVec d t → ℝ} {σ_L x : LeafVec d t}
    (hfg : ∀ σ_L', SemirandomAdmissible σ_L x σ_L' → f σ_L' ≤ g σ_L') :
    advMax f σ_L x ≤ advMax g σ_L x := advMax_le fun σ_L' h ↦ (hfg σ_L' h).trans (le_advMax h)
theorem advMax_nonneg {d t : ℕ} {f : LeafVec d t → ℝ} {σ_L x : LeafVec d t}
    (hf : ∀ σ_L', SemirandomAdmissible σ_L x σ_L' → 0 ≤ f σ_L') : 0 ≤ advMax f σ_L x :=
  (hf σ_L (semirandomAdmissible_self σ_L x)).trans (self_le_advMax f σ_L x)
theorem advMax_add_le {d t : ℕ} (f g : LeafVec d t → ℝ) (σ_L x : LeafVec d t) :
    advMax (fun σ_L' ↦ f σ_L' + g σ_L') σ_L x ≤ advMax f σ_L x + advMax g σ_L x :=
  advMax_le fun _ h ↦ add_le_add (le_advMax h) (le_advMax h)
theorem advMax_finset_sum_le {d t : ℕ} {ι : Type*} (I : Finset ι) (f : ι → LeafVec d t → ℝ)
    (σ_L x : LeafVec d t) :
    advMax (fun σ_L' ↦ ∑ i ∈ I, f i σ_L') σ_L x ≤ ∑ i ∈ I, advMax (f i) σ_L x :=
  advMax_le fun _ h ↦ Finset.sum_le_sum fun _ _ ↦ le_advMax h
theorem advMax_const_mul {d t : ℕ} {c : ℝ} (hc : 0 ≤ c) (f : LeafVec d t → ℝ)
    (σ_L x : LeafVec d t) : advMax (fun σ_L' ↦ c * f σ_L') σ_L x = c * advMax f σ_L x :=
  filter_sup'_const_mul _ hc f
theorem advMax_max {d t : ℕ} (f g : LeafVec d t → ℝ) (σ_L x : LeafVec d t) :
    advMax (fun σ_L' ↦ max (f σ_L') (g σ_L')) σ_L x = max (advMax f σ_L x) (advMax g σ_L x) :=
  filter_sup'_max _ f g
theorem advMax_flipConfig {d t : ℕ} (f : LeafVec d t → ℝ) (σ_L x : LeafVec d t) :
    advMax (fun τ ↦ f (flipConfig τ)) (flipConfig σ_L) x = advMax f σ_L x :=
  filter_sup'_flip _ _ (semirandomAdmissible_flipConfig_iff σ_L x) f
theorem advMax_child_eq {d t : ℕ} (g : LeafVec d t → ℝ) (σ_L x : LeafVec d (t + 1)) (i : Fin d) :
    advMax (fun σ_L' ↦ g (childLeafSlice σ_L' i)) σ_L x =
      advMax g (childLeafSlice σ_L i) (childLeafSlice x i) := by
  classical
  refine le_antisymm (advMax_le fun _ h ↦ le_advMax (semirandomAdmissible_childLeafSlice h i))
    (advMax_le fun τ' hτ' ↦ ?_)
  let σ_L' : LeafVec d (t + 1) :=
    (leafConsEquiv (Fin d) Bool t).symm (Function.update (leafConsEquiv (Fin d) Bool t σ_L) i τ')
  have hadm : SemirandomAdmissible σ_L x σ_L' := by
    rw [semirandomAdmissible_succ_iff]
    intro j; rcases eq_or_ne j i with rfl | hji
    · simpa [σ_L'] using hτ'
    · simp [σ_L', hji]
  simpa [σ_L'] using le_advMax (f := fun s ↦ g (childLeafSlice s i)) hadm
theorem advMax_finset_prod_le {d t : ℕ} (I : Finset (Fin d)) (f : Fin d → LeafVec d t → ℝ)
    (σ_L x : LeafVec d (t + 1))
    (hf : ∀ i ∈ I, ∀ τ', SemirandomAdmissible (childLeafSlice σ_L i) (childLeafSlice x i) τ' →
      0 ≤ f i τ') :
    advMax (fun σ_L' ↦ ∏ i ∈ I, f i (childLeafSlice σ_L' i)) σ_L x ≤
      ∏ i ∈ I, advMax (f i) (childLeafSlice σ_L i) (childLeafSlice x i) :=
  advMax_le fun _ h ↦ Finset.prod_le_prod₀
    (fun i hi ↦ hf i hi _ (semirandomAdmissible_childLeafSlice h i))
    (fun i _ ↦ le_advMax (semirandomAdmissible_childLeafSlice h i))
theorem advMax_prod_le_prod_advMax {d t : ℕ} (f : Fin d → LeafVec d t → ℝ)
    (σ_L x : LeafVec d (t + 1))
    (hf : ∀ i τ', SemirandomAdmissible (childLeafSlice σ_L i) (childLeafSlice x i) τ' →
      0 ≤ f i τ') :
    advMax (fun σ_L' ↦ ∏ i : Fin d, f i (childLeafSlice σ_L' i)) σ_L x ≤
      ∏ i : Fin d, advMax (f i) (childLeafSlice σ_L i) (childLeafSlice x i) :=
  advMax_finset_prod_le Finset.univ f σ_L x (fun i _ ↦ hf i)

/-- Expected worst-case semirandom error `\EE \max_{\sf adversary} f(\sigma_L, \sigma_L')` under
`rootLeafCoinsMeasure d ε ρ t`. -/
noncomputable def expectedAdvMax (d : ℕ) (ε ρ : ℝ) (t : ℕ)
    (f : LeafVec d t → LeafVec d t → ℝ) : ℝ :=
  ∫ p, advMax (fun σ_L' ↦ f p.2.1 σ_L') p.2.1 p.2.2 ∂(rootLeafCoinsMeasure d ε ρ t)
theorem expectedAdvMax_def (d : ℕ) (ε ρ : ℝ) (t : ℕ) (f : LeafVec d t → LeafVec d t → ℝ) :
    expectedAdvMax d ε ρ t f =
      ∫ p, advMax (fun σ_L' ↦ f p.2.1 σ_L') p.2.1 p.2.2 ∂(rootLeafCoinsMeasure d ε ρ t) := by
  rfl

/-- Conditional expected worst-case semirandom error in the subtree at `u` given
`ω(s, u) = true`. -/
noncomputable def expectedAdvMaxSubtreeCondTrue (d : ℕ) (ε ρ : ℝ) (s r : ℕ)
    (u : Fin s → Fin d) (f : LeafVec d r → LeafVec d r → ℝ) : ℝ :=
  ∫ p, advMax (fun τ' ↦ f (subtreeLeaves (leafConfigOfTree p.1) u) τ')
      (subtreeLeaves (leafConfigOfTree p.1) u) (subtreeLeaves p.2 u)
    ∂((broadcastCoinsMeasure d ε ρ (s + r))[|{p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}])
theorem expectedAdvMaxSubtreeCondTrue_def (d : ℕ) (ε ρ : ℝ) (s r : ℕ) (u : Fin s → Fin d)
    (f : LeafVec d r → LeafVec d r → ℝ) :
    expectedAdvMaxSubtreeCondTrue d ε ρ s r u f =
      ∫ p, advMax (fun τ' ↦ f (subtreeLeaves (leafConfigOfTree p.1) u) τ')
          (subtreeLeaves (leafConfigOfTree p.1) u) (subtreeLeaves p.2 u)
        ∂((broadcastCoinsMeasure d ε ρ (s + r))[|{p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}]) := by
  rfl

/-- Subtree invariance: `expectedAdvMaxSubtreeCondTrue` depends only on `r`, not on `s` or `u`. -/
theorem expectedAdvMaxSubtreeCondTrue_eq_condTrue (d : ℕ) (ε ρ : ℝ) (s r : ℕ)
    (u : Fin s → Fin d) (f : LeafVec d r → LeafVec d r → ℝ) :
    expectedAdvMaxSubtreeCondTrue d ε ρ s r u f =
      ∫ q, advMax (fun τ' ↦ f q.1 τ') q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) := by
  let Φ : (TreeNode (Fin d) (s + r) → Bool) × LeafVec d (s + r) → LeafVec d r × LeafVec d r :=
    fun p ↦ (subtreeLeaves (leafConfigOfTree p.1) u, subtreeLeaves p.2 u)
  have himg := integral_map (measurable_of_finite Φ).aemeasurable
    (AEStronglyMeasurable.of_discrete (μ := ((broadcastCoinsMeasure d ε ρ (s + r))[|
      {p | p.1 ⟨⟨s, by omega⟩, u⟩ = true}]).map Φ))
    (f := fun q : LeafVec d r × LeafVec d r ↦ advMax (fun τ' ↦ f q.1 τ') q.1 q.2)
  rw [expectedAdvMaxSubtreeCondTrue_def]
  change ∫ p, (fun q : LeafVec d r × LeafVec d r ↦
      advMax (fun τ' ↦ f q.1 τ') q.1 q.2) (Φ p) ∂_ = _
  rw [← himg, map_subtreeLeaves_cond_true_broadcastCoinsMeasure]

/-- For spin-flip invariant `f (flipConfig σ) (flipConfig τ) = f σ τ`, `expectedAdvMax` equals
the root-`true` conditional expectation. -/
theorem expectedAdvMax_eq_condTrue_of_flip (d : ℕ) (ε ρ : ℝ) (r : ℕ)
    {f : LeafVec d r → LeafVec d r → ℝ}
    (hf : ∀ σ τ, f (flipConfig σ) (flipConfig τ) = f σ τ) :
    expectedAdvMax d ε ρ r f =
      ∫ q, advMax (fun τ' ↦ f q.1 τ') q.1 q.2 ∂(condTrueSubtreeCoinsMeasure d ε ρ r) := by
  rw [expectedAdvMax_def]
  refine integral_rootLeafCoinsMeasure_of_flip_invariant d ε ρ r (f := fun σ x ↦
    advMax (fun τ' ↦ f σ τ') σ x) fun σ x ↦ ?_
  have h1 : (fun τ' ↦ f (flipConfig σ) τ') =
      fun τ' ↦ (fun τ ↦ f (flipConfig σ) (flipConfig τ)) (flipConfig τ') :=
    funext fun τ' ↦ by dsimp; rw [flipConfig_flipConfig]
  have h2 : (fun τ ↦ f (flipConfig σ) (flipConfig τ)) = fun τ ↦ f σ τ := funext (hf σ)
  rw [h1, advMax_flipConfig (fun τ ↦ f (flipConfig σ) (flipConfig τ)) σ x, h2]

/-- Expected TV error of any semirandom adversary is bounded by `expectedAdvMax`. -/
theorem expectedSemirandomError_le_expectedAdvMax {d t : ℕ} (ε ρ : ℝ)
    {A : LeafVec d t → LeafVec d t → PMF (LeafVec d t)} (hA : IsSemirandomAdversary A)
    (ALG : LeafVec d t → Measure Bool) :
    ∫ p, (∫ σ_L', probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2.1) (ALG σ_L')
        ∂(A p.2.1 p.2.2).toMeasure) ∂(rootLeafCoinsMeasure d ε ρ t) ≤
      expectedAdvMax d ε ρ t (fun σ_L σ_L' ↦
        probTvDist (posteriorRootGivenLeaves (Fin d) ε t σ_L) (ALG σ_L')) :=
  integral_mono .of_finite .of_finite fun p ↦ integral_pmf_le_sup (A p.2.1 p.2.2) _
    fun σ_L' hmem ↦ le_advMax (f := fun τ' ↦
      probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2.1) (ALG τ')) (hA p.2.1 p.2.2 σ_L' hmem)

/-- For belief propagation `biasMeasure (bpBelief ε t ·)` and `ε ∈ (-1, 1)`, expected semirandom
TV error is at most `(1 / 2) * expectedAdvMax` of `|bpBelief ε t σ_L - bpBelief ε t σ_L'|`. -/
theorem expectedSemirandomError_bpBelief_le_expectedAdvMax {d t : ℕ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (-1 : ℝ) 1) (ρ : ℝ)
    {A : LeafVec d t → LeafVec d t → PMF (LeafVec d t)} (hA : IsSemirandomAdversary A) :
    ∫ p, (∫ σ_L', probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2.1)
        (biasMeasure (bpBelief ε t σ_L')) ∂(A p.2.1 p.2.2).toMeasure)
        ∂(rootLeafCoinsMeasure d ε ρ t) ≤
      (1 / 2 : ℝ) *
        expectedAdvMax d ε ρ t (fun σ_L σ_L' ↦ |bpBelief ε t σ_L - bpBelief ε t σ_L'|) := by
  refine (expectedSemirandomError_le_expectedAdvMax ε ρ hA _).trans_eq ?_
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨hε.1.le, hε.2.le⟩
  have heq (σ_L σ_L' : LeafVec d t) :
      probTvDist (posteriorRootGivenLeaves (Fin d) ε t σ_L) (biasMeasure (bpBelief ε t σ_L')) =
        (1 / 2 : ℝ) * |bpBelief ε t σ_L - bpBelief ε t σ_L'| := by
    rw [posteriorRootGivenLeaves_eq_biasMeasure (Fin d) hε t σ_L,
      probTvDist_biasMeasure (bpBelief_mem_Icc hε_icc t σ_L) (bpBelief_mem_Icc hε_icc t σ_L')]
    ring
  rw [expectedAdvMax_def, expectedAdvMax_def]
  simp_rw [heq, advMax_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact integral_const_mul (1 / 2 : ℝ) _

/-- `ALG` solves the `S_fam`-misspecified inference problem for joint law `μ` with error `δ` if
for every `S ∈ S_fam` and every probability distribution `μ'` with `μ'|_S = μ|_S`, the expected
TV distance between `ALG(X_L)` and `{X_0 | X_S}` under `μ'` is at most `δ`. -/
def SolvesMisspecifiedInference {d t : ℕ} (μ : Measure (Bool × LeafVec d t))
    (S_fam : Set (Set (Fin t → Fin d))) (ALG : LeafVec d t → Measure Bool) (δ : ℝ) : Prop :=
  ∀ S ∈ S_fam, ∀ μ' : Measure (Bool × LeafVec d t), IsProbabilityMeasure μ' →
    μ'.map (fun p (v : S) ↦ p.2 v.1) = μ.map (fun p (v : S) ↦ p.2 v.1) →
    ∫ p, probTvDist (ALG p.2) ((μ[|{q | ∀ v : S, q.2 v.1 = p.2 v.1}]).map Prod.fst) ∂μ' ≤ δ
@[simp] theorem solvesMisspecifiedInference_iff {d t : ℕ} (μ : Measure (Bool × LeafVec d t))
    (S_fam : Set (Set (Fin t → Fin d))) (ALG : LeafVec d t → Measure Bool) (δ : ℝ) :
    SolvesMisspecifiedInference μ S_fam ALG δ ↔
      ∀ S ∈ S_fam, ∀ μ' : Measure (Bool × LeafVec d t), IsProbabilityMeasure μ' →
        μ'.map (fun p (v : S) ↦ p.2 v.1) = μ.map (fun p (v : S) ↦ p.2 v.1) →
        ∫ p, probTvDist (ALG p.2) ((μ[|{q | ∀ v : S, q.2 v.1 = p.2 v.1}]).map Prod.fst) ∂μ' ≤
          δ := by rfl

/-- Height-`k` subtree leaf restriction at node `u : Fin (t - k) → Fin d` for `hk : k ≤ t`. -/
def subtreeAt {d t k : ℕ} (hk : k ≤ t) (σ : LeafVec d t) (u : Fin (t - k) → Fin d) :
    LeafVec d k := subtreeLeaves (fun v ↦ σ (v ∘ Fin.cast (Nat.sub_add_cancel hk).symm)) u
theorem subtreeAt_def {d t k : ℕ} (hk : k ≤ t) (σ : LeafVec d t) (u : Fin (t - k) → Fin d) :
    subtreeAt hk σ u =
      subtreeLeaves (fun v ↦ σ (v ∘ Fin.cast (Nat.sub_add_cancel hk).symm)) u := by rfl
@[simp] theorem subtreeAt_apply {d t k : ℕ} (hk : k ≤ t) (σ : LeafVec d t)
    (u : Fin (t - k) → Fin d) (w : Fin k → Fin d) :
    subtreeAt hk σ u w = σ ((Fin.append u w) ∘ Fin.cast (Nat.sub_add_cancel hk).symm) := by rfl
@[simp] theorem subtreeAt_flipConfig {d t k : ℕ} (hk : k ≤ t) (σ : LeafVec d t)
    (u : Fin (t - k) → Fin d) :
    subtreeAt hk (flipConfig σ) u = flipConfig (subtreeAt hk σ u) := by rfl

theorem subtreeAt_add_left {d s k : ℕ} (σ : LeafVec d (s + k)) (u : Fin s → Fin d) :
    subtreeAt (Nat.le_add_left k s) σ (u ∘ Fin.cast (Nat.add_sub_cancel s k)) =
      subtreeLeaves σ u := by
  ext w; rw [subtreeAt_apply, subtreeLeaves_apply]
  refine congrArg σ (funext (Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_)))
  · rw [Function.comp_apply,
      show Fin.cast (Nat.sub_add_cancel (Nat.le_add_left k s)).symm (Fin.castAdd k l) =
        Fin.castAdd k (Fin.cast (Nat.add_sub_cancel s k).symm l) from Fin.ext rfl,
      Fin.append_left, Fin.append_left]; simp
  · conv_rhs => rw [Fin.append_right]
    rw [Function.comp_apply,
      show Fin.cast (Nat.sub_add_cancel (Nat.le_add_left k s)).symm (Fin.natAdd s r) =
        Fin.natAdd (s + k - k) r by ext; simp, Fin.append_right]

theorem subtreeAt_childLeafSlice {d t k : ℕ} (hk : k ≤ t) (σ : LeafVec d (t + 1)) (i : Fin d)
    (u : Fin (t - k) → Fin d) :
    subtreeAt (Nat.le_succ_of_le hk) σ
        ((Fin.cons i u) ∘ Fin.cast (by omega : t + 1 - k = (t - k) + 1)) =
      subtreeAt hk (childLeafSlice σ i) u := by
  ext w; rw [subtreeAt_apply, subtreeAt_apply, childLeafSlice_apply]
  refine congrArg σ (funext (Fin.cases ?_ fun j ↦ ?_))
  · simp only [Function.comp_apply, Fin.cons_zero]
    rw [show Fin.cast (Nat.sub_add_cancel (Nat.le_succ_of_le hk)).symm (0 : Fin (t + 1)) =
      Fin.castAdd k ⟨0, by omega⟩ from Fin.ext rfl, Fin.append_left]; rfl
  · have hj : j = Fin.cast (Nat.sub_add_cancel hk) (Fin.cast (Nat.sub_add_cancel hk).symm j) := by
      simp
    rw [hj]; generalize Fin.cast (Nat.sub_add_cancel hk).symm j = m
    simp only [Function.comp_apply, Fin.cons_succ, Fin.cast_cast, Fin.cast_eq_self]
    induction m using Fin.addCases with
    | left l =>
      rw [Fin.append_left,
        show Fin.cast (Nat.sub_add_cancel (Nat.le_succ_of_le hk)).symm
            (Fin.cast (Nat.sub_add_cancel hk) (Fin.castAdd k l)).succ =
          Fin.castAdd k (Fin.cast (by omega : (t - k) + 1 = t + 1 - k) l.succ) from Fin.ext rfl,
        Fin.append_left]; simp
    | right r =>
      rw [Fin.append_right,
        show Fin.cast (Nat.sub_add_cancel (Nat.le_succ_of_le hk)).symm
            (Fin.cast (Nat.sub_add_cancel hk) (Fin.natAdd (t - k) r)).succ =
          Fin.natAdd (t + 1 - k) r by ext; simp; omega, Fin.append_right]

/-- `σ_L'` is `(c, k)`-spread admissible for `σ_L` if it flips `≤ c` leaves per height-`k`
subtree. -/
def SpreadAdmissible (c k : ℕ) {d t : ℕ} (hk : k ≤ t) (σ_L σ_L' : LeafVec d t) : Prop :=
  ∀ u : Fin (t - k) → Fin d, hammingDist (subtreeAt hk σ_L u) (subtreeAt hk σ_L' u) ≤ c
@[simp] theorem spreadAdmissible_iff (c k : ℕ) {d t : ℕ} (hk : k ≤ t) (σ_L σ_L' : LeafVec d t) :
    SpreadAdmissible c k hk σ_L σ_L' ↔
      ∀ u : Fin (t - k) → Fin d, hammingDist (subtreeAt hk σ_L u) (subtreeAt hk σ_L' u) ≤ c := by
  rfl
theorem spreadAdmissible_self (c k : ℕ) {d t : ℕ} (hk : k ≤ t) (σ_L : LeafVec d t) :
    SpreadAdmissible c k hk σ_L σ_L := by simp
/-- Decidability of `SpreadAdmissible c k hk σ_L σ_L'`. -/
instance instDecidableSpreadAdmissible (c k : ℕ) {d t : ℕ} (hk : k ≤ t)
    (σ_L σ_L' : LeafVec d t) : Decidable (SpreadAdmissible c k hk σ_L σ_L') :=
  inferInstanceAs (Decidable (∀ u : Fin (t - k) → Fin d,
    hammingDist (subtreeAt hk σ_L u) (subtreeAt hk σ_L' u) ≤ c))
theorem spreadAdmissible_flipConfig_iff (c k : ℕ) {d t : ℕ} (hk : k ≤ t)
    (σ_L τ' : LeafVec d t) :
    SpreadAdmissible c k hk (flipConfig σ_L) τ' ↔
      SpreadAdmissible c k hk σ_L (flipConfig τ') := by
  have hhd (a b : LeafVec d k) : hammingDist (flipConfig a) b = hammingDist a (flipConfig b) := by
    have hc := hammingDist_comp (fun _ ↦ Bool.not) (x := a) (y := flipConfig b)
      (fun _ ↦ Bool.involutive_not.injective)
    simpa [← flipConfig_def, flipConfig_flipConfig] using hc
  simp [spreadAdmissible_iff, hhd]
theorem spreadAdmissible_add_left_iff (c : ℕ) {d s k : ℕ} (σ_L σ_L' : LeafVec d (s + k)) :
    SpreadAdmissible c k (Nat.le_add_left k s) σ_L σ_L' ↔
      ∀ u : Fin s → Fin d, hammingDist (subtreeLeaves σ_L u) (subtreeLeaves σ_L' u) ≤ c := by
  refine ⟨fun h u ↦ ?_, fun h u' ↦ ?_⟩
  · simpa [subtreeAt_add_left] using h (u ∘ Fin.cast (Nat.add_sub_cancel s k))
  · have hu' : u' = (u' ∘ Fin.cast (Nat.add_sub_cancel s k).symm) ∘
        Fin.cast (Nat.add_sub_cancel s k) := by funext j; simp
    rw [hu', subtreeAt_add_left, subtreeAt_add_left]; exact h _
theorem spreadAdmissible_succ_iff (c k : ℕ) {d t : ℕ} (hk : k ≤ t)
    (σ_L σ_L' : LeafVec d (t + 1)) :
    SpreadAdmissible c k (Nat.le_succ_of_le hk) σ_L σ_L' ↔
      ∀ i : Fin d, SpreadAdmissible c k hk (childLeafSlice σ_L i) (childLeafSlice σ_L' i) := by
  refine ⟨fun h i u ↦ ?_, fun h u' ↦ ?_⟩
  · rw [← subtreeAt_childLeafSlice hk σ_L i u, ← subtreeAt_childLeafSlice hk σ_L' i u]; exact h _
  · let hcast : (t - k) + 1 = t + 1 - k := by omega
    let u₀ := u' ∘ Fin.cast hcast
    have hu' : u' = (Fin.cons (u₀ 0) (Fin.tail u₀)) ∘ Fin.cast hcast.symm := by
      funext m; rw [Function.comp_apply, Fin.cons_self_tail]; simp [u₀]
    rw [hu', subtreeAt_childLeafSlice hk σ_L, subtreeAt_childLeafSlice hk σ_L']
    exact h (u₀ 0) (Fin.tail u₀)

/-- `(c, k)`-spread adversary predicate: at most `c` flips in every height-`k` subtree. -/
def IsSpreadAdversary (c k : ℕ) {d t : ℕ} (hk : k ≤ t) (A : LeafVec d t → PMF (LeafVec d t)) :
    Prop := ∀ σ_L σ_L', σ_L' ∈ (A σ_L).support → SpreadAdmissible c k hk σ_L σ_L'
@[simp] theorem isSpreadAdversary_iff (c k : ℕ) {d t : ℕ} (hk : k ≤ t)
    (A : LeafVec d t → PMF (LeafVec d t)) :
    IsSpreadAdversary c k hk A ↔
      ∀ σ_L σ_L', σ_L' ∈ (A σ_L).support → SpreadAdmissible c k hk σ_L σ_L' := by rfl

/-- `c`-flip adversary predicate: at most `c` leaf flips globally. -/
def IsCFlipAdversary (c : ℕ) {d t : ℕ} (A : LeafVec d t → PMF (LeafVec d t)) : Prop :=
  ∀ σ_L σ_L', σ_L' ∈ (A σ_L).support → hammingDist σ_L σ_L' ≤ c
@[simp] theorem isCFlipAdversary_iff (c : ℕ) {d t : ℕ} (A : LeafVec d t → PMF (LeafVec d t)) :
    IsCFlipAdversary c A ↔ ∀ σ_L σ_L', σ_L' ∈ (A σ_L).support → hammingDist σ_L σ_L' ≤ c := by
  rfl

/-- `ρ`-fraction adversary predicate: at most `ρ * d ^ t` leaf flips globally. -/
def IsFractionAdversary (ρ : ℝ) {d t : ℕ} (A : LeafVec d t → PMF (LeafVec d t)) : Prop :=
  ∀ σ_L σ_L', σ_L' ∈ (A σ_L).support → (hammingDist σ_L σ_L' : ℝ) ≤ ρ * (d : ℝ) ^ t
@[simp] theorem isFractionAdversary_iff (ρ : ℝ) {d t : ℕ} (A : LeafVec d t → PMF (LeafVec d t)) :
    IsFractionAdversary ρ A ↔
      ∀ σ_L σ_L', σ_L' ∈ (A σ_L).support → (hammingDist σ_L σ_L' : ℝ) ≤ ρ * (d : ℝ) ^ t := by
  rfl

/-- Worst-case value over all `σ_L'` within Hamming distance `≤ c` of `σ_L`. -/
noncomputable def cFlipAdvMax {d t : ℕ} (c : ℕ) (f : LeafVec d t → ℝ) (σ_L : LeafVec d t) : ℝ :=
  (Finset.univ.filter (fun σ_L' : LeafVec d t ↦ hammingDist σ_L σ_L' ≤ c)).sup'
    ⟨σ_L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ f
theorem cFlipAdvMax_def {d t : ℕ} (c : ℕ) (f : LeafVec d t → ℝ) (σ_L : LeafVec d t) :
    cFlipAdvMax c f σ_L =
      (Finset.univ.filter (fun σ_L' : LeafVec d t ↦ hammingDist σ_L σ_L' ≤ c)).sup'
        ⟨σ_L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ f := by rfl
theorem le_cFlipAdvMax {d t : ℕ} {c : ℕ} {f : LeafVec d t → ℝ} {σ_L σ_L' : LeafVec d t}
    (h : hammingDist σ_L σ_L' ≤ c) : f σ_L' ≤ cFlipAdvMax c f σ_L :=
  Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
theorem cFlipAdvMax_le_iff {d t : ℕ} {c : ℕ} {f : LeafVec d t → ℝ} {σ_L : LeafVec d t} {M : ℝ} :
    cFlipAdvMax c f σ_L ≤ M ↔ ∀ σ_L', hammingDist σ_L σ_L' ≤ c → f σ_L' ≤ M := by
  rw [cFlipAdvMax_def]
  exact ⟨fun h _ h' ↦ (le_cFlipAdvMax h').trans h,
    fun h ↦ Finset.sup'_le _ _ fun _ h' ↦ h _ (Finset.mem_filter.mp h').2⟩

/-- Expected TV error of any `c`-flip adversary is bounded by expected `cFlipAdvMax`. -/
theorem expectedCFlipError_le_expectedCFlipAdvMax {d t c : ℕ} (ε : ℝ)
    {A : LeafVec d t → PMF (LeafVec d t)} (hA : IsCFlipAdversary c A)
    (ALG : LeafVec d t → Measure Bool) :
    ∫ p, (∫ σ_L', probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG σ_L')
        ∂(A p.2).toMeasure) ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤
      ∫ p, cFlipAdvMax c (fun σ_L' ↦
          probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG σ_L')) p.2
        ∂(rootLeafBroadcastMeasure (Fin d) ε t) :=
  integral_mono .of_finite .of_finite fun p ↦ integral_pmf_le_sup (A p.2) _
    fun σ_L' hmem ↦ le_cFlipAdvMax (f := fun τ' ↦
      probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG τ')) (hA p.2 σ_L' hmem)

/-- Worst-case value over all `(c, k)`-spread admissible configurations `σ_L'` for `σ_L`. -/
noncomputable def spreadAdvMax {d t : ℕ} (c k : ℕ) (hk : k ≤ t) (f : LeafVec d t → ℝ)
    (σ_L : LeafVec d t) : ℝ :=
  (Finset.univ.filter (SpreadAdmissible c k hk σ_L)).sup'
    ⟨σ_L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, spreadAdmissible_self c k hk σ_L⟩⟩ f
theorem spreadAdvMax_def {d t : ℕ} (c k : ℕ) (hk : k ≤ t) (f : LeafVec d t → ℝ)
    (σ_L : LeafVec d t) :
    spreadAdvMax c k hk f σ_L = (Finset.univ.filter (SpreadAdmissible c k hk σ_L)).sup'
      ⟨σ_L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, spreadAdmissible_self c k hk σ_L⟩⟩ f := by
  rfl
theorem le_spreadAdvMax {d t : ℕ} {c k : ℕ} {hk : k ≤ t} {f : LeafVec d t → ℝ}
    {σ_L σ_L' : LeafVec d t} (h : SpreadAdmissible c k hk σ_L σ_L') :
    f σ_L' ≤ spreadAdvMax c k hk f σ_L :=
  Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
theorem spreadAdvMax_le_iff {d t : ℕ} {c k : ℕ} {hk : k ≤ t} {f : LeafVec d t → ℝ}
    {σ_L : LeafVec d t} {M : ℝ} :
    spreadAdvMax c k hk f σ_L ≤ M ↔ ∀ σ_L', SpreadAdmissible c k hk σ_L σ_L' → f σ_L' ≤ M := by
  simp [spreadAdvMax_def]
theorem spreadAdvMax_le {d t : ℕ} {c k : ℕ} {hk : k ≤ t} {f : LeafVec d t → ℝ}
    {σ_L : LeafVec d t} {M : ℝ} (h : ∀ σ_L', SpreadAdmissible c k hk σ_L σ_L' → f σ_L' ≤ M) :
    spreadAdvMax c k hk f σ_L ≤ M := spreadAdvMax_le_iff.mpr h
theorem spreadAdvMax_mono {d t : ℕ} {c k : ℕ} {hk : k ≤ t} {f g : LeafVec d t → ℝ}
    {σ_L : LeafVec d t} (hfg : ∀ σ_L', SpreadAdmissible c k hk σ_L σ_L' → f σ_L' ≤ g σ_L') :
    spreadAdvMax c k hk f σ_L ≤ spreadAdvMax c k hk g σ_L :=
  spreadAdvMax_le fun σ_L' h ↦ (hfg σ_L' h).trans (le_spreadAdvMax h)
theorem spreadAdvMax_nonneg {d t : ℕ} {c k : ℕ} {hk : k ≤ t} {f : LeafVec d t → ℝ}
    {σ_L : LeafVec d t} (hf : ∀ σ_L', SpreadAdmissible c k hk σ_L σ_L' → 0 ≤ f σ_L') :
    0 ≤ spreadAdvMax c k hk f σ_L :=
  (hf σ_L (spreadAdmissible_self c k hk σ_L)).trans
    (le_spreadAdvMax (spreadAdmissible_self c k hk σ_L))
theorem spreadAdvMax_flipConfig {d t : ℕ} (c k : ℕ) (hk : k ≤ t) (f : LeafVec d t → ℝ)
    (σ_L : LeafVec d t) :
    spreadAdvMax c k hk (fun τ ↦ f (flipConfig τ)) (flipConfig σ_L) =
      spreadAdvMax c k hk f σ_L :=
  filter_sup'_flip _ _ (spreadAdmissible_flipConfig_iff c k hk σ_L) f
theorem spreadAdvMax_const_mul {d t : ℕ} (c k : ℕ) (hk : k ≤ t) {a : ℝ} (ha : 0 ≤ a)
    (f : LeafVec d t → ℝ) (σ_L : LeafVec d t) :
    spreadAdvMax c k hk (fun σ_L' ↦ a * f σ_L') σ_L = a * spreadAdvMax c k hk f σ_L :=
  filter_sup'_const_mul _ ha f
theorem spreadAdvMax_add_le {d t : ℕ} (c k : ℕ) (hk : k ≤ t) (f g : LeafVec d t → ℝ)
    (σ_L : LeafVec d t) :
    spreadAdvMax c k hk (fun σ_L' ↦ f σ_L' + g σ_L') σ_L ≤
      spreadAdvMax c k hk f σ_L + spreadAdvMax c k hk g σ_L :=
  spreadAdvMax_le fun _ h ↦ add_le_add (le_spreadAdvMax h) (le_spreadAdvMax h)
theorem spreadAdvMax_max {d t : ℕ} (c k : ℕ) (hk : k ≤ t) (f g : LeafVec d t → ℝ)
    (σ_L : LeafVec d t) :
    spreadAdvMax c k hk (fun σ_L' ↦ max (f σ_L') (g σ_L')) σ_L =
      max (spreadAdvMax c k hk f σ_L) (spreadAdvMax c k hk g σ_L) :=
  filter_sup'_max _ f g
theorem spreadAdvMax_child_eq {d t : ℕ} (c k : ℕ) (hk : k ≤ t) (g : LeafVec d t → ℝ)
    (σ_L : LeafVec d (t + 1)) (i : Fin d) :
    spreadAdvMax c k (Nat.le_succ_of_le hk) (fun σ_L' ↦ g (childLeafSlice σ_L' i)) σ_L =
      spreadAdvMax c k hk g (childLeafSlice σ_L i) := by
  classical
  refine le_antisymm
    (spreadAdvMax_le fun _ h ↦ le_spreadAdvMax ((spreadAdmissible_succ_iff c k hk _ _).mp h i))
    (spreadAdvMax_le fun τ' hτ' ↦ ?_)
  let σ_L' : LeafVec d (t + 1) :=
    (leafConsEquiv (Fin d) Bool t).symm (Function.update (leafConsEquiv (Fin d) Bool t σ_L) i τ')
  have hadm : SpreadAdmissible c k (Nat.le_succ_of_le hk) σ_L σ_L' := by
    rw [spreadAdmissible_succ_iff c k hk]
    intro j; rcases eq_or_ne j i with rfl | hji
    · simpa [σ_L'] using hτ'
    · simp [σ_L', hji]
  simpa [σ_L'] using le_spreadAdvMax (f := fun s ↦ g (childLeafSlice s i)) hadm
theorem spreadAdvMax_prod_le_prod_spreadAdvMax {d t : ℕ} (c k : ℕ) (hk : k ≤ t)
    (f : Fin d → LeafVec d t → ℝ) (σ_L : LeafVec d (t + 1))
    (hf : ∀ i τ', SpreadAdmissible c k hk (childLeafSlice σ_L i) τ' → 0 ≤ f i τ') :
    spreadAdvMax c k (Nat.le_succ_of_le hk)
        (fun σ_L' ↦ ∏ i : Fin d, f i (childLeafSlice σ_L' i)) σ_L ≤
      ∏ i : Fin d, spreadAdvMax c k hk (f i) (childLeafSlice σ_L i) :=
  spreadAdvMax_le fun _ h ↦ Finset.prod_le_prod₀
    (fun i _ ↦ hf i _ ((spreadAdmissible_succ_iff c k hk _ _).mp h i))
    (fun i _ ↦ le_spreadAdvMax ((spreadAdmissible_succ_iff c k hk _ _).mp h i))

/-- Expected TV error of any `(c, k)`-spread adversary is bounded by expected `spreadAdvMax`. -/
theorem expectedSpreadError_le_expectedSpreadAdvMax {d t c k : ℕ} (hk : k ≤ t) (ε : ℝ)
    {A : LeafVec d t → PMF (LeafVec d t)} (hA : IsSpreadAdversary c k hk A)
    (ALG : LeafVec d t → Measure Bool) :
    ∫ p, (∫ σ_L', probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG σ_L')
        ∂(A p.2).toMeasure) ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤
      ∫ p, spreadAdvMax c k hk (fun σ_L' ↦
          probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG σ_L')) p.2
        ∂(rootLeafBroadcastMeasure (Fin d) ε t) :=
  integral_mono .of_finite .of_finite fun p ↦ integral_pmf_le_sup (A p.2) _
    fun σ_L' hmem ↦ le_spreadAdvMax (f := fun τ' ↦
      probTvDist (posteriorRootGivenLeaves (Fin d) ε t p.2) (ALG τ')) (hA p.2 σ_L' hmem)

/-! ### 4. Subtree BP variables `X_{u,r}, Z_{u,r}, Y_{u,r}, Y'_{u,r}` -/

/-- Exact belief propagation bias `X_{u,r}` (or `Z_{u,r}`) on the depth-`r` subtree at `u`. -/
noncomputable def subtreeBelief (d : ℕ) (ε : ℝ) {s r : ℕ} (σ : LeafVec d (s + r))
    (u : Fin s → Fin d) : ℝ := bpBelief ε r (subtreeLeaves σ u)
theorem subtreeBelief_def (d : ℕ) (ε : ℝ) {s r : ℕ} (σ : LeafVec d (s + r)) (u : Fin s → Fin d) :
    subtreeBelief d ε σ u = bpBelief ε r (subtreeLeaves σ u) := by rfl
theorem subtreeBelief_mem_Icc (d : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {s r : ℕ}
    (σ : LeafVec d (s + r)) (u : Fin s → Fin d) :
    subtreeBelief d ε σ u ∈ Set.Icc (-1 : ℝ) 1 := bpBelief_mem_Icc hε r (subtreeLeaves σ u)
@[simp] theorem subtreeBelief_flipConfig (d : ℕ) (ε : ℝ) {s r : ℕ} (σ : LeafVec d (s + r))
    (u : Fin s → Fin d) : subtreeBelief d ε (flipConfig σ) u = -subtreeBelief d ε σ u := by
  rw [subtreeBelief_def, show subtreeLeaves (flipConfig σ) u = flipConfig (subtreeLeaves σ u) by
    rfl, bpBelief_flipConfig, ← subtreeBelief_def]
theorem bpBelief_subtreeLeaves_succ (d : ℕ) (ε : ℝ) {s r : ℕ} (σ : LeafVec d (s + (r + 1)))
    (u : Fin s → Fin d) :
    bpBelief ε (r + 1) (subtreeLeaves σ u) =
      bpStep ε (fun i ↦ bpBelief ε r (childLeafSlice (subtreeLeaves σ u) i)) := by
  simp only [bpBelief_def, bpFromLeaves_succ]; rfl

/-- Lower truncated worst-case sign-aligned value `max (-1) (x - |x - z|)`. -/
noncomputable def truncLow (x z : ℝ) : ℝ := max (-1) (x - |x - z|)
theorem truncLow_def (x z : ℝ) : truncLow x z = max (-1) (x - |x - z|) := by rfl
/-- Upper truncated worst-case sign-aligned value `min 1 (x + |x - z|)`. -/
noncomputable def truncHigh (x z : ℝ) : ℝ := min 1 (x + |x - z|)
theorem truncHigh_def (x z : ℝ) : truncHigh x z = min 1 (x + |x - z|) := by rfl
/-- Lower untruncated worst-case sign-aligned value `x - |x - z|`. -/
noncomputable def untruncLow (x z : ℝ) : ℝ := x - |x - z|
theorem untruncLow_def (x z : ℝ) : untruncLow x z = x - |x - z| := by rfl
/-- Upper untruncated worst-case sign-aligned value `x + |x - z|`. -/
noncomputable def untruncHigh (x z : ℝ) : ℝ := x + |x - z|
theorem untruncHigh_def (x z : ℝ) : untruncHigh x z = x + |x - z| := by rfl

@[simp] theorem untruncLow_self (x : ℝ) : untruncLow x x = x := by simp [untruncLow_def]
@[simp] theorem untruncHigh_self (x : ℝ) : untruncHigh x x = x := by simp [untruncHigh_def]
@[simp] theorem truncLow_neg_neg (x z : ℝ) : truncLow (-x) (-z) = -truncHigh x z := by
  rw [truncLow_def, truncHigh_def, show |-x - -z| = |x - z| by
    rw [← neg_add', ← sub_eq_add_neg, abs_neg]]
  rcases le_total 1 (x + |x - z|) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring
@[simp] theorem truncHigh_neg_neg (x z : ℝ) : truncHigh (-x) (-z) = -truncLow x z := by
  simpa using (neg_eq_iff_eq_neg.mpr (truncLow_neg_neg (-x) (-z))).symm
@[simp] theorem untruncLow_neg_neg (x z : ℝ) : untruncLow (-x) (-z) = -untruncHigh x z := by
  rw [untruncLow_def, untruncHigh_def, show |-x - -z| = |x - z| by
    rw [← neg_add', ← sub_eq_add_neg, abs_neg]]; ring
@[simp] theorem untruncHigh_neg_neg (x z : ℝ) : untruncHigh (-x) (-z) = -untruncLow x z := by
  rw [untruncHigh_def, untruncLow_def, show |-x - -z| = |x - z| by
    rw [← neg_add', ← sub_eq_add_neg, abs_neg]]; ring

theorem abs_truncLow_sub_le {x z : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |truncLow x z - x| ≤ |x - z| := by
  rw [truncLow_def]
  have h1 : x - |x - z| ≤ max (-1) (x - |x - z|) := le_max_right _ _
  have h2 : max (-1) (x - |x - z|) ≤ x := max_le hx.1 (sub_le_self x (abs_nonneg _))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem abs_truncHigh_sub_le {x z : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |truncHigh x z - x| ≤ |x - z| := by
  rw [truncHigh_def]
  have h1 : x ≤ min 1 (x + |x - z|) := le_min hx.2 (le_add_of_nonneg_right (abs_nonneg _))
  have h2 : min 1 (x + |x - z|) ≤ x + |x - z| := min_le_right _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem truncLow_mem_Icc {x z : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    truncLow x z ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [truncLow_def]
  exact ⟨le_max_left _ _, max_le (by linarith) ((sub_le_self x (abs_nonneg _)).trans hx.2)⟩
theorem truncHigh_mem_Icc {x z : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    truncHigh x z ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [truncHigh_def]
  exact ⟨le_min (by linarith) (hx.1.trans (le_add_of_nonneg_right (abs_nonneg _))), min_le_left _ _⟩
theorem untruncLow_mem_Icc_three {x z : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) : untruncLow x z ∈ Set.Icc (-3 : ℝ) 3 := by
  rw [untruncLow_def]
  have hxz : |x - z| ≤ 2 :=
    (abs_sub x z).trans ((add_le_add (abs_le.mpr hx) (abs_le.mpr hz)).trans_eq (by norm_num))
  exact ⟨by linarith [hx.1], by linarith [hx.2, abs_nonneg (x - z)]⟩
theorem untruncHigh_mem_Icc_three {x z : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) : untruncHigh x z ∈ Set.Icc (-3 : ℝ) 3 := by
  rw [untruncHigh_def]
  have hxz : |x - z| ≤ 2 :=
    (abs_sub x z).trans ((add_le_add (abs_le.mpr hx) (abs_le.mpr hz)).trans_eq (by norm_num))
  exact ⟨by linarith [hx.1, abs_nonneg (x - z)], by linarith [hx.2]⟩

end Papers.arxiv_2404_00768
