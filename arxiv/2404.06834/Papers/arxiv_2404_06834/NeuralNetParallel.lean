module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanhang Lei, Zhen Lei, Lei Shi, Chenyu
   Zeng, "An Efficient Deep Learning Approach for Approximating Parameter-to-Solution Maps of
   PDEs", arXiv:2404.06834, https://arxiv.org/abs/2404.06834. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06834.NeuralNetOps

/-!
# Sparse ReLU Concatenation and General Parallelization

This module builds on `Papers.arxiv_2404_06834.NeuralNetOps` to formalize sparse concatenation,
depth extension, and parallelization of ReLU neural networks under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_06834.sparseConcat`, `Papers.arxiv_2404_06834.length_sparseConcat`,
  `Papers.arxiv_2404_06834.realizeRelu_sparseConcat`,
  `Papers.arxiv_2404_06834.realizeReluAt_sparseConcat`,
  `Papers.arxiv_2404_06834.nnzCount_sparseConcat_sharp_le`,
  `Papers.arxiv_2404_06834.nnzCount_sparseConcat_le`:
  sparse concatenation $\Phi^1 \odot \Phi^2 := \Phi^1 \circ \Phi_{n, 2}^{\mathrm{Id}} \circ
  \Phi^2$ with exact depth additivity, Euclidean ReLU functoriality, and sharp/linear $\ell_0$
  parameter bounds.
* `Papers.arxiv_2404_06834.length_eq_one_of_realizeRelu_id_nnz_le`,
  `Papers.arxiv_2404_06834.errata_def3_reluId_one_disproof`:
  depth-1 characterization of identity networks with at most $2 n$ nonzero parameters and explicit
  disproof of the $L = 1$ identity subscript.
* `Papers.arxiv_2404_06834.extendLayers`, `Papers.arxiv_2404_06834.length_extendLayers`,
  `Papers.arxiv_2404_06834.realizeReluAt_extendLayers`,
  `Papers.arxiv_2404_06834.nnzCount_extendLayers_le`:
  depth extension $E_L(\Phi)$ to target depth $L \ge L(\Phi)$.
* `Papers.arxiv_2404_06834.maxNetLength`, `Papers.arxiv_2404_06834.parallelNet`,
  `Papers.arxiv_2404_06834.parallelNet₂`, `Papers.arxiv_2404_06834.length_parallelNet`,
  `Papers.arxiv_2404_06834.realizeReluAt_parallelNet`,
  `Papers.arxiv_2404_06834.realizeReluAt_parallelNet_constIn`,
  `Papers.arxiv_2404_06834.nnzCount_parallelNet_le`,
  `Papers.arxiv_2404_06834.nnzCount_parallelNet_of_length_eq`,
  `Papers.arxiv_2404_06834.nnzCount_parallelNet₂_sharp_le`:
  $k$-ary and binary parallelization of ReLU networks with arbitrary input/output dimensions.

## Source correspondence

* Section 4.1, Definition 3 and Lemma 3 (`lemma: sparse concatenation`): `sparseConcat`,
  `realizeRelu_sparseConcat`, `length_sparseConcat`, `nnzCount_sparseConcat_le`,
  `nnzCount_sparseConcat_sharp_le`.
* Section 4.1, Definition 4 and Lemma 4 (`lemma: parallelization`): `extendLayers`, `parallelNet`,
  `parallelNet₂`, `realizeReluAt_parallelNet`, `length_parallelNet`, `nnzCount_parallelNet_le`,
  `nnzCount_parallelNet_of_length_eq`.

## Formalization Notes

* Definition 3 writes $\Phi^1 \odot \Phi^2 := \Phi^1 \circ \Phi_{n, 1}^{\mathrm{Id}} \circ \Phi^2$
  with subscript $L = 1$ instead of $L = 2$ (compare Kutyniok et al. 2022, Definition 2.5).
  Theorem `length_eq_one_of_realizeRelu_id_nnz_le` proves that any ReLU network realizing the
  identity on $\mathbb{R}^n$ ($n \ge 1$) with at most $2 n$ nonzero parameters has depth $1$, and
  `errata_def3_reluId_one_disproof` proves that splicing any such network between the $5 \times 1$
  all-ones column network and the $1 \times 5$ all-ones row network produces depth $1 \ne 1 + 1$
  and $25 > 20$ nonzero parameters, contradicting Lemma 3(2)–(3). Defining `sparseConcat` via
  `reluIdNet Φ₂.outDim 2` restores all properties of Lemma 3 and every downstream estimate.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2404_06834

/-! ### Sparse Concatenation and Source-Errata Counterexample -/

/-- Sparse concatenation $\Phi^1 \odot \Phi^2 := \Phi^1 \circ \Phi_{n, 2}^{\mathrm{Id}} \circ
\Phi^2$ of compatible neural networks (`h : Φ₁.inDim = Φ₂.outDim`). -/
def sparseConcat (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) : NeuralNetwork.ANN :=
  (Φ₁.comp (reluIdNet Φ₂.outDim 2)
    (h.trans (outDim_reluIdNet Φ₂.outDim 2).symm)).comp Φ₂
    (inDim_reluIdNet Φ₂.outDim 2)

lemma sparseConcat_def (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    sparseConcat Φ₁ Φ₂ h =
      (Φ₁.comp (reluIdNet Φ₂.outDim 2)
        (h.trans (outDim_reluIdNet Φ₂.outDim 2).symm)).comp Φ₂
        (inDim_reluIdNet Φ₂.outDim 2) := rfl

@[simp, grind =] lemma inDim_sparseConcat (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (sparseConcat Φ₁ Φ₂ h).inDim = Φ₂.inDim := rfl

@[simp, grind =] lemma outDim_sparseConcat (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (sparseConcat Φ₁ Φ₂ h).outDim = Φ₁.outDim := rfl

/-- Depth of `sparseConcat Φ₁ Φ₂ h` equals the sum `Φ₁.length + Φ₂.length`. -/
@[simp, grind =] theorem length_sparseConcat (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (h : Φ₁.inDim = Φ₂.outDim) : (sparseConcat Φ₁ Φ₂ h).length = Φ₁.length + Φ₂.length := by
  have := Φ₁.one_le_length; have := Φ₂.one_le_length
  rw [sparseConcat_def]
  have h1 : (Φ₁.comp (reluIdNet Φ₂.outDim 2)
      (h.trans (outDim_reluIdNet Φ₂.outDim 2).symm)).length =
      Φ₁.length + (reluIdNet Φ₂.outDim 2).length - 1 :=
    NeuralNetwork.ANN.length_comp _ _ _
  have h2 : ((Φ₁.comp (reluIdNet Φ₂.outDim 2)
        (h.trans (outDim_reluIdNet Φ₂.outDim 2).symm)).comp Φ₂
        (inDim_reluIdNet Φ₂.outDim 2)).length =
      (Φ₁.comp (reluIdNet Φ₂.outDim 2)
        (h.trans (outDim_reluIdNet Φ₂.outDim 2).symm)).length + Φ₂.length - 1 :=
    NeuralNetwork.ANN.length_comp _ _ _
  rw [h2, h1, length_reluIdNet _ _ (by decide)]; omega

/-- Coordinate ReLU realization of `sparseConcat Φ₁ Φ₂ h` equals composition of realizations. -/
@[simp, grind =] theorem realize_sparseConcat (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (h : Φ₁.inDim = Φ₂.outDim) (x : Fin (sparseConcat Φ₁ Φ₂ h).inDim → ℝ) :
    (sparseConcat Φ₁ Φ₂ h).realize NeuralNetwork.relu x =
      NeuralNetwork.castVec (outDim_sparseConcat Φ₁ Φ₂ h)
        (Φ₁.realize NeuralNetwork.relu
          (NeuralNetwork.castVec h
            (Φ₂.realize NeuralNetwork.relu
              (NeuralNetwork.castVec (inDim_sparseConcat Φ₁ Φ₂ h).symm x)))) := by
  let R := reluIdNet Φ₂.outDim 2
  have h1 := NeuralNetwork.ANN.realize_comp (Φ₁.comp R
    (h.trans (outDim_reluIdNet Φ₂.outDim 2).symm))
    Φ₂ (inDim_reluIdNet Φ₂.outDim 2) NeuralNetwork.relu x
  have h2 := NeuralNetwork.ANN.realize_comp Φ₁ R
    (h.trans (outDim_reluIdNet Φ₂.outDim 2).symm) NeuralNetwork.relu
    (NeuralNetwork.castVec (inDim_reluIdNet Φ₂.outDim 2)
      (Φ₂.realize NeuralNetwork.relu x))
  have hR : R.realize NeuralNetwork.relu
      (NeuralNetwork.castVec (inDim_reluIdNet Φ₂.outDim 2)
        (Φ₂.realize NeuralNetwork.relu x)) =
      Φ₂.realize NeuralNetwork.relu x :=
    realize_reluIdNet Φ₂.outDim 2 (Φ₂.realize NeuralNetwork.relu x)
  have h3 : (Φ₁.comp R (h.trans (outDim_reluIdNet Φ₂.outDim 2).symm)).realize
      NeuralNetwork.relu
      (NeuralNetwork.castVec (inDim_reluIdNet Φ₂.outDim 2)
        (Φ₂.realize NeuralNetwork.relu x)) =
      Φ₁.realize NeuralNetwork.relu (NeuralNetwork.castVec h (Φ₂.realize NeuralNetwork.relu x)) :=
    h2.trans (congrArg (Φ₁.realize NeuralNetwork.relu)
      (by rw [hR]; rfl))
  exact h1.trans h3

/-- Euclidean ReLU realization of `sparseConcat Φ₁ Φ₂ h` equals composition of Euclidean
realizations. -/
@[simp, grind =] theorem realizeRelu_sparseConcat (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (h : Φ₁.inDim = Φ₂.outDim) (x : EuclideanSpace ℝ (Fin Φ₂.inDim)) :
    realizeRelu (sparseConcat Φ₁ Φ₂ h) x =
      realizeRelu Φ₁ (WithLp.toLp 2 (NeuralNetwork.castVec h (realizeRelu Φ₂ x).ofLp)) := by
  apply PiLp.ext; intro i
  exact congrFun (realize_sparseConcat Φ₁ Φ₂ h x.ofLp) i

/-- Dimension-transported Euclidean ReLU functoriality for `sparseConcat`. -/
theorem realizeReluAt_sparseConcat (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim)
    {d₀ d₁ d₂ : ℕ} (hin₂ : Φ₂.inDim = d₀) (hout₂ : Φ₂.outDim = d₁)
    (hin₁ : Φ₁.inDim = d₁) (hout₁ : Φ₁.outDim = d₂) (x : EuclideanSpace ℝ (Fin d₀)) :
    realizeReluAt (sparseConcat Φ₁ Φ₂ h) ((inDim_sparseConcat Φ₁ Φ₂ h).trans hin₂)
      ((outDim_sparseConcat Φ₁ Φ₂ h).trans hout₁) x =
      realizeReluAt Φ₁ hin₁ hout₁ (realizeReluAt Φ₂ hin₂ hout₂ x) := by
  subst hin₂; subst hout₁; subst hin₁
  apply PiLp.ext; intro i
  change ((sparseConcat Φ₁ Φ₂ h).realizeAt NeuralNetwork.relu
    ((inDim_sparseConcat Φ₁ Φ₂ h).trans rfl)
    ((outDim_sparseConcat Φ₁ Φ₂ h).trans rfl) x.ofLp) i = _
  rw [NeuralNetwork.ANN.realizeAt_def, realize_sparseConcat]
  simp [NeuralNetwork.ANN.realizeAt_def, NeuralNetwork.castVec_def]

private lemma layerNnz_posNegIn_comp {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    layerNnz ((⟨posNegInMatrix n, 0⟩ : NeuralNetwork.AffineLayer n (n + n)).comp L) =
      2 * layerNnz L := by
  classical
  have hW : nnzMatrix (posNegInMatrix n * L.weight) = 2 * nnzMatrix L.weight := by
    have h₁ : ∀ (i₁ : Fin n) (j : Fin m),
        (posNegInMatrix n * L.weight) (Fin.castAdd n i₁) j = L.weight i₁ j := fun i₁ j ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
      · simp
      · intro r _ hri; simp [hri.symm]
      · intro hi; exact (hi (Finset.mem_univ i₁)).elim
    have h₂ : ∀ (i₂ : Fin n) (j : Fin m),
        (posNegInMatrix n * L.weight) (Fin.natAdd n i₂) j = -L.weight i₂ j := fun i₂ j ↦ by
      rw [Matrix.mul_apply, Fin.natAdd_eq_addNat, Finset.sum_eq_single i₂]
      · simp
      · intro r _ hri; simp [hri.symm]
      · intro hi; exact (hi (Finset.mem_univ i₂)).elim
    rw [nnzMatrix_eq_sum_ite, Fin.sum_univ_add, nnzMatrix_eq_sum_ite, two_mul]
    have hs₁ : (∑ i₁ : Fin n, ∑ j : Fin m,
        if (posNegInMatrix n * L.weight) (Fin.castAdd n i₁) j ≠ 0 then 1 else 0) =
        ∑ i₁ : Fin n, ∑ j : Fin m, if L.weight i₁ j ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h₁ i₁ j]
    have hs₂ : (∑ i₂ : Fin n, ∑ j : Fin m,
        if (posNegInMatrix n * L.weight) (Fin.natAdd n i₂) j ≠ 0 then 1 else 0) =
        ∑ i₂ : Fin n, ∑ j : Fin m, if L.weight i₂ j ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h₂ i₂ j]; simp
    rw [hs₁, hs₂]
  have hb : nnzVec ((posNegInMatrix n).mulVec L.bias) = 2 * nnzVec L.bias := by
    rw [mulVec_posNegInMatrix, nnzVec_eq_sum_ite, Fin.sum_univ_add, nnzVec_eq_sum_ite, two_mul]
    have hb₁ : (∑ i₁ : Fin n,
        if Fin.append L.bias (-L.bias) (Fin.castAdd n i₁) ≠ 0 then 1 else 0) =
        ∑ i₁ : Fin n, if L.bias i₁ ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun i₁ _ ↦ by simp
    have hb₂ : (∑ i₂ : Fin n,
        if Fin.append L.bias (-L.bias) (i₂.addNat n) ≠ 0 then 1 else 0) =
        ∑ i₂ : Fin n, if L.bias i₂ ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun i₂ _ ↦ by rw [← Fin.natAdd_eq_addNat, Fin.append_right]; simp
    have hb₂' : (∑ i₂ : Fin n,
        if Fin.append L.bias (-L.bias) (Fin.natAdd n i₂) ≠ 0 then 1 else 0) =
        ∑ i₂ : Fin n, if Fin.append L.bias (-L.bias) (i₂.addNat n) ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun i₂ _ ↦ by rw [Fin.natAdd_eq_addNat]
    rw [hb₁, hb₂', hb₂]
  rw [layerNnz_def, NeuralNetwork.AffineLayer.weight_comp,
    NeuralNetwork.AffineLayer.bias_comp, add_zero, layerNnz_def, hW, hb]
  ring

private lemma layerNnz_comp_posNegOut_le {n r : ℕ} (L : NeuralNetwork.AffineLayer n r) :
    layerNnz (L.comp (⟨posNegOutMatrix n, 0⟩ : NeuralNetwork.AffineLayer (n + n) n)) ≤
      2 * layerNnz L := by
  classical
  have hW : nnzMatrix (L.weight * posNegOutMatrix n) = 2 * nnzMatrix L.weight := by
    have h₁ : ∀ (i : Fin r) (j₁ : Fin n),
        (L.weight * posNegOutMatrix n) i (Fin.castAdd n j₁) = L.weight i j₁ := fun i j₁ ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single j₁]
      · simp
      · intro s _ hsj
        have h0 : posNegOutMatrix n s (Fin.castAdd n j₁) = 0 := by simp [hsj]
        rw [h0, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j₁)).elim
    have h₂ : ∀ (i : Fin r) (j₂ : Fin n),
        (L.weight * posNegOutMatrix n) i (Fin.natAdd n j₂) = -L.weight i j₂ := fun i j₂ ↦ by
      rw [Matrix.mul_apply, Fin.natAdd_eq_addNat, Finset.sum_eq_single j₂]
      · simp
      · intro s _ hsj
        have h0 : posNegOutMatrix n s (j₂.addNat n) = 0 := by simp [hsj]
        rw [h0, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j₂)).elim
    rw [nnzMatrix_eq_sum_ite, nnzMatrix_eq_sum_ite, two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_add]
    have hs₁ : (∑ j₁ : Fin n,
        if (L.weight * posNegOutMatrix n) i (Fin.castAdd n j₁) ≠ 0 then 1 else 0) =
        ∑ j₁ : Fin n, if L.weight i j₁ ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun j₁ _ ↦ by rw [h₁ i j₁]
    have hs₂ : (∑ j₂ : Fin n,
        if (L.weight * posNegOutMatrix n) i (Fin.natAdd n j₂) ≠ 0 then 1 else 0) =
        ∑ j₂ : Fin n, if L.weight i j₂ ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun j₂ _ ↦ by rw [h₂ i j₂]; simp
    rw [hs₁, hs₂]
  rw [layerNnz_def, NeuralNetwork.AffineLayer.weight_comp,
    NeuralNetwork.AffineLayer.bias_comp, Matrix.mulVec_zero, zero_add, layerNnz_def, hW]
  omega

private lemma nnzLayer_prepend_posNegOut_zero_le {k m : ℕ} (c₁ : NeuralNetwork.ANNChain k m) :
    nnzLayer (NeuralNetwork.ANN.mk (k + k) m (c₁.prependComp ⟨posNegOutMatrix k, 0⟩)) 0 ≤
      2 * nnzLayer (NeuralNetwork.ANN.mk k m c₁) 0 := by
  cases c₁ with
  | single L => simpa using layerNnz_comp_posNegOut_le L
  | cons head _ => simpa using layerNnz_comp_posNegOut_le head

private lemma nnzLayer_prepend_posNegOut_succ {k m : ℕ} (c₁ : NeuralNetwork.ANNChain k m)
    (j : ℕ) :
    nnzLayer (NeuralNetwork.ANN.mk (k + k) m (c₁.prependComp ⟨posNegOutMatrix k, 0⟩)) (j + 1) =
      nnzLayer (NeuralNetwork.ANN.mk k m c₁) (j + 1) := by cases c₁ <;> simp

private lemma sparseConcat_eq_mk_chain {d k m : ℕ} (c₁ : NeuralNetwork.ANNChain k m)
    (c₂ : NeuralNetwork.ANNChain d k) :
    sparseConcat ⟨k, m, c₁⟩ ⟨d, k, c₂⟩ rfl =
      NeuralNetwork.ANN.mk d m
        ((NeuralNetwork.ANNChain.cons ⟨posNegInMatrix k, 0⟩
          (c₁.prependComp ⟨posNegOutMatrix k, 0⟩)).comp c₂) := rfl

private lemma nnzLayer_sparseConcatChain {d k m : ℕ} (c₁ : NeuralNetwork.ANNChain k m) :
    ∀ (c₂ : NeuralNetwork.ANNChain d k) (i : ℕ),
      nnzLayer (NeuralNetwork.ANN.mk d m
        ((NeuralNetwork.ANNChain.cons ⟨posNegInMatrix k, 0⟩
          (c₁.prependComp ⟨posNegOutMatrix k, 0⟩)).comp c₂)) i =
        if i + 1 < c₂.length then nnzLayer (NeuralNetwork.ANN.mk d k c₂) i
        else if i + 1 = c₂.length then 2 * nnzLayer (NeuralNetwork.ANN.mk d k c₂) i
        else nnzLayer (NeuralNetwork.ANN.mk (k + k) m
          (c₁.prependComp ⟨posNegOutMatrix k, 0⟩)) (i - c₂.length)
  | NeuralNetwork.ANNChain.single L₂, 0 => by simp [layerNnz_posNegIn_comp L₂]
  | NeuralNetwork.ANNChain.single _, _ + 1 => by simp
  | NeuralNetwork.ANNChain.cons _ tail₂, 0 => by
    have := tail₂.one_le_length; simp [show 1 < tail₂.length + 1 by omega]
  | NeuralNetwork.ANNChain.cons _ tail₂, i + 1 => by
    simp only [NeuralNetwork.ANNChain.comp_cons, nnzLayer_mk_cons_succ,
      NeuralNetwork.ANNChain.length_cons, nnzLayer_sparseConcatChain c₁ tail₂ i]
    by_cases hlt : i + 1 < tail₂.length
    · simp [hlt, show i + 1 + 1 < tail₂.length + 1 by omega]
    · by_cases heq : i + 1 = tail₂.length
      · simp [heq]
      · simp [hlt, heq, show ¬ (i + 1 + 1 < tail₂.length + 1) by omega,
          show i + 1 - (tail₂.length + 1) = i - tail₂.length by omega]

/-- Each layer strictly preceding the last layer of `Φ₂` keeps its $\ell_0$ count in
`sparseConcat Φ₁ Φ₂ h`. -/
theorem nnzLayer_sparseConcat_of_lt (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim)
    {i : ℕ} (hi : i + 1 < Φ₂.length) :
    nnzLayer (sparseConcat Φ₁ Φ₂ h) i = nnzLayer Φ₂ i := by
  rcases Φ₁ with ⟨k₁, m, c₁⟩; rcases Φ₂ with ⟨d, k, c₂⟩; change k₁ = k at h; subst h
  rw [sparseConcat_eq_mk_chain, nnzLayer_sparseConcatChain, ite_eq_left (by simpa using hi)]

/-- Layer `0` keeps its $\ell_0$ count in `sparseConcat Φ₁ Φ₂ h` whenever `2 ≤ Φ₂.length`. -/
theorem nnzLayer_sparseConcat_zero_of_two_le (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (h : Φ₁.inDim = Φ₂.outDim) (h₂ : 2 ≤ Φ₂.length) :
    nnzLayer (sparseConcat Φ₁ Φ₂ h) 0 = nnzLayer Φ₂ 0 :=
  nnzLayer_sparseConcat_of_lt Φ₁ Φ₂ h (by omega)

/-- Subsequent layers of `Φ₁` shift in index by `Φ₂.length` without $\ell_0$ inflation. -/
theorem nnzLayer_sparseConcat_add_succ (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim)
    (j : ℕ) : nnzLayer (sparseConcat Φ₁ Φ₂ h) (Φ₂.length + j + 1) = nnzLayer Φ₁ (j + 1) := by
  rcases Φ₁ with ⟨k₁, m, c₁⟩; rcases Φ₂ with ⟨d, k, c₂⟩; change k₁ = k at h; subst h
  rw [sparseConcat_eq_mk_chain, nnzLayer_sparseConcatChain]
  have hc₂ : (NeuralNetwork.ANN.mk d k₁ c₂).length = c₂.length := rfl
  rw [hc₂, ite_eq_right (by omega), ite_eq_right (by omega),
    show c₂.length + j + 1 - c₂.length = j + 1 by omega, nnzLayer_prepend_posNegOut_succ]

/-- The final layer keeps its $\ell_0$ count in `sparseConcat Φ₁ Φ₂ h` whenever `2 ≤ Φ₁.length`. -/
theorem nnzLayer_sparseConcat_last_of_two_le (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (h : Φ₁.inDim = Φ₂.outDim) (h₁ : 2 ≤ Φ₁.length) :
    nnzLayer (sparseConcat Φ₁ Φ₂ h) ((sparseConcat Φ₁ Φ₂ h).length - 1) =
      nnzLayer Φ₁ (Φ₁.length - 1) := by
  rw [show (sparseConcat Φ₁ Φ₂ h).length - 1 = Φ₂.length + (Φ₁.length - 2) + 1 by
      rw [length_sparseConcat]; omega,
    nnzLayer_sparseConcat_add_succ, show Φ₁.length - 2 + 1 = Φ₁.length - 1 by omega]

/-- **Sharp layerwise $\ell_0$ bound for sparse concatenation**: only the junction layers
`Φ₂.length - 1` and `0` of `Φ₁` are doubled. -/
theorem nnzCount_sparseConcat_sharp_le (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    nnzCount (sparseConcat Φ₁ Φ₂ h) ≤
      nnzCount Φ₂ + nnzLayer Φ₂ (Φ₂.length - 1) +
        2 * nnzLayer Φ₁ 0 + ∑ j ∈ Finset.Ico 1 Φ₁.length, nnzLayer Φ₁ j := by
  have hL₁ := Φ₁.one_le_length; have hL₂ := Φ₂.one_le_length
  rw [nnzCount_def, length_sparseConcat, add_comm Φ₁.length Φ₂.length, Finset.sum_range_add]
  have hpart₂ : ∑ i ∈ Finset.range Φ₂.length, nnzLayer (sparseConcat Φ₁ Φ₂ h) i =
      nnzCount Φ₂ + nnzLayer Φ₂ (Φ₂.length - 1) := by
    have hsplit : Φ₂.length = (Φ₂.length - 1) + 1 := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_succ]
    have hcount₂ : nnzCount Φ₂ =
        (∑ i ∈ Finset.range (Φ₂.length - 1), nnzLayer Φ₂ i) + nnzLayer Φ₂ (Φ₂.length - 1) := by
      rw [nnzCount_def]; conv_lhs => rw [hsplit, Finset.sum_range_succ]
    have hinit : ∑ i ∈ Finset.range (Φ₂.length - 1), nnzLayer (sparseConcat Φ₁ Φ₂ h) i =
        ∑ i ∈ Finset.range (Φ₂.length - 1), nnzLayer Φ₂ i :=
      Finset.sum_congr rfl fun i hi ↦
        nnzLayer_sparseConcat_of_lt Φ₁ Φ₂ h (by rw [Finset.mem_range] at hi; omega)
    have hlast : nnzLayer (sparseConcat Φ₁ Φ₂ h) (Φ₂.length - 1) =
        2 * nnzLayer Φ₂ (Φ₂.length - 1) := by
      rcases Φ₁ with ⟨k₁, m, c₁⟩; rcases Φ₂ with ⟨d, k, c₂⟩; change k₁ = k at h; subst h
      have hc₂ := c₂.one_le_length
      change nnzLayer (sparseConcat ⟨k₁, m, c₁⟩ ⟨d, k₁, c₂⟩ rfl) (c₂.length - 1) = _
      rw [sparseConcat_eq_mk_chain, nnzLayer_sparseConcatChain, ite_eq_right (by omega),
        ite_eq_left (by omega)]
      rfl
    rw [hinit, hlast, hcount₂]; ring
  have hpart₁ : ∑ j ∈ Finset.range Φ₁.length, nnzLayer (sparseConcat Φ₁ Φ₂ h) (Φ₂.length + j) ≤
      2 * nnzLayer Φ₁ 0 + ∑ j ∈ Finset.Ico 1 Φ₁.length, nnzLayer Φ₁ j := by
    have hsplit : Φ₁.length = (Φ₁.length - 1) + 1 := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_succ']
    have h0 : nnzLayer (sparseConcat Φ₁ Φ₂ h) (Φ₂.length + 0) ≤ 2 * nnzLayer Φ₁ 0 := by
      rcases Φ₁ with ⟨k₁, m, c₁⟩; rcases Φ₂ with ⟨d, k, c₂⟩; change k₁ = k at h; subst h
      change nnzLayer (sparseConcat ⟨k₁, m, c₁⟩ ⟨d, k₁, c₂⟩ rfl) (c₂.length + 0) ≤ _
      rw [Nat.add_zero, sparseConcat_eq_mk_chain, nnzLayer_sparseConcatChain,
        ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_self]
      exact nnzLayer_prepend_posNegOut_zero_le c₁
    have hrest : ∑ x ∈ Finset.range (Φ₁.length - 1),
        nnzLayer (sparseConcat Φ₁ Φ₂ h) (Φ₂.length + (x + 1)) =
        ∑ j ∈ Finset.Ico 1 Φ₁.length, nnzLayer Φ₁ j := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show Φ₂.length + (x + 1) = Φ₂.length + x + 1 by omega,
        nnzLayer_sparseConcat_add_succ, Nat.one_add]
    rw [add_comm, hrest]; omega
  omega

/-- Refined $\ell_0$ bound for sparse concatenation separating the final layer of `Φ₂`. -/
theorem nnzCount_sparseConcat_le_add_two_mul (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (h : Φ₁.inDim = Φ₂.outDim) :
    nnzCount (sparseConcat Φ₁ Φ₂ h) ≤
      nnzCount Φ₂ + nnzLayer Φ₂ (Φ₂.length - 1) + 2 * nnzCount Φ₁ := by
  have hL₁ := Φ₁.one_le_length
  have hsplit : nnzCount Φ₁ = nnzLayer Φ₁ 0 + ∑ j ∈ Finset.Ico 1 Φ₁.length, nnzLayer Φ₁ j := by
    rw [nnzCount_def, Finset.sum_Ico_eq_sum_range]
    conv_lhs => rw [show Φ₁.length = (Φ₁.length - 1) + 1 by omega, Finset.sum_range_succ']
    rw [add_comm]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ by rw [Nat.one_add]
  have := nnzCount_sparseConcat_sharp_le Φ₁ Φ₂ h; omega

/-- Coarse linear $\ell_0$ bound `nnzCount (sparseConcat Φ₁ Φ₂ h) ≤
2 * nnzCount Φ₁ + 2 * nnzCount Φ₂`. -/
theorem nnzCount_sparseConcat_le (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    nnzCount (sparseConcat Φ₁ Φ₂ h) ≤ 2 * nnzCount Φ₁ + 2 * nnzCount Φ₂ := by
  have hlast : nnzLayer Φ₂ (Φ₂.length - 1) ≤ nnzCount Φ₂ :=
    Finset.single_le_sum (f := nnzLayer Φ₂) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.sub_lt Φ₂.one_le_length Nat.zero_lt_one))
  have := nnzCount_sparseConcat_le_add_two_mul Φ₁ Φ₂ h; omega

/-! #### Source-Errata Disproof for Subscript $L = 1$ in Definition 3 -/

private lemma chain_realize_const_of_layerNnz_zero :
    ∀ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) {r : ℕ},
      r < c.length → layerNnz (c.layerAt r) = 0 →
      ∀ x y : Fin m → ℝ, c.realize NeuralNetwork.relu x = c.realize NeuralNetwork.relu y
  | _, _, NeuralNetwork.ANNChain.single L, 0, _, hzero, _, _ => by
    have hz : layerNnz L = 0 := hzero
    have hW : L.weight = 0 := by
      ext i j; by_contra hne
      have hpos : 0 < nnzMatrix L.weight := (Set.ncard_pos).mpr ⟨(i, j), hne⟩
      rw [layerNnz_def] at hz; omega
    simp [NeuralNetwork.AffineLayer.eval_def, hW]
  | _, _, NeuralNetwork.ANNChain.single _, _ + 1, hr, _, _, _ => by simp at hr
  | _, _, NeuralNetwork.ANNChain.cons head _, 0, _, hzero, _, _ => by
    have hz : layerNnz head = 0 := hzero
    have hW : head.weight = 0 := by
      ext i j; by_contra hne
      have hpos : 0 < nnzMatrix head.weight := (Set.ncard_pos).mpr ⟨(i, j), hne⟩
      rw [layerNnz_def] at hz; omega
    simp [NeuralNetwork.AffineLayer.eval_def, hW]
  | _, _, NeuralNetwork.ANNChain.cons _ tail, r + 1, hr, hzero, _, _ => by
    simp only [NeuralNetwork.ANNChain.realize_cons]
    exact chain_realize_const_of_layerNnz_zero tail (by simp at hr; omega) (by simpa using hzero)
      _ _

private lemma chain_has_pos_and_neg_col {n k : ℕ} (head : NeuralNetwork.AffineLayer n k)
    (tail : NeuralNetwork.ANNChain k n)
    (hId : ∀ x : Fin n → ℝ,
      (NeuralNetwork.ANNChain.cons head tail).realize NeuralNetwork.relu x = x)
    (c : Fin n) :
    (∃ j : Fin k, 0 < head.weight j c) ∧ (∃ j : Fin k, head.weight j c < 0) := by
  let B : ℝ := 1 + ∑ j : Fin k, |head.bias j| / |head.weight j c|
  have hB_ge : ∀ j : Fin k, head.weight j c ≠ 0 → |head.bias j| / |head.weight j c| ≤ B - 1 := by
    intro j _
    have hle := Finset.single_le_sum (f := fun r : Fin k ↦ |head.bias r| / |head.weight r c|)
      (fun r _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
    linarith
  have hB_pos : 1 ≤ B := by
    have hsum : 0 ≤ ∑ j : Fin k, |head.bias j| / |head.weight j c| :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  constructor
  · by_contra hno; push Not at hno
    let x₁ : Fin n → ℝ := Pi.single c B
    let x₂ : Fin n → ℝ := Pi.single c (B + 1)
    have hact : NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval x₁) =
        NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval x₂) := by
      ext j
      simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct, x₁, x₂, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rcases lt_or_eq_of_le (hno j) with hneg | hzero
      · have habs : |head.weight j c| = -head.weight j c := abs_of_neg hneg
        have hmul := mul_le_mul_of_nonneg_right (hB_ge j (ne_of_lt hneg))
          (abs_nonneg (head.weight j c))
        rw [div_mul_cancel₀ _ (abs_ne_zero.mpr (ne_of_lt hneg))] at hmul
        have hb_le : head.bias j ≤ |head.bias j| := le_abs_self _
        rw [NeuralNetwork.relu_eq_zero_of_nonpos (by nlinarith),
          NeuralNetwork.relu_eq_zero_of_nonpos (by nlinarith)]
      · rw [hzero]; simp
    have heq : (NeuralNetwork.ANNChain.cons head tail).realize NeuralNetwork.relu x₁ =
        (NeuralNetwork.ANNChain.cons head tail).realize NeuralNetwork.relu x₂ := by simp [hact]
    rw [hId x₁, hId x₂] at heq
    have hc := congrFun heq c; simp only [x₁, x₂, Pi.single_eq_same] at hc; linarith
  · by_contra hno; push Not at hno
    let x₁ : Fin n → ℝ := Pi.single c (-B)
    let x₂ : Fin n → ℝ := Pi.single c (-(B + 1))
    have hact : NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval x₁) =
        NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval x₂) := by
      ext j
      simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct, x₁, x₂, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rcases lt_or_eq_of_le (hno j) with hpos | hzero
      · have habs : |head.weight j c| = head.weight j c := abs_of_pos hpos
        have hmul := mul_le_mul_of_nonneg_right (hB_ge j (ne_of_gt hpos))
          (abs_nonneg (head.weight j c))
        rw [div_mul_cancel₀ _ (abs_ne_zero.mpr (ne_of_gt hpos))] at hmul
        have hb_le : head.bias j ≤ |head.bias j| := le_abs_self _
        rw [NeuralNetwork.relu_eq_zero_of_nonpos (by nlinarith),
          NeuralNetwork.relu_eq_zero_of_nonpos (by nlinarith)]
      · rw [← hzero]; simp
    have heq : (NeuralNetwork.ANNChain.cons head tail).realize NeuralNetwork.relu x₁ =
        (NeuralNetwork.ANNChain.cons head tail).realize NeuralNetwork.relu x₂ := by simp [hact]
    rw [hId x₁, hId x₂] at heq
    have hc := congrFun heq c; simp only [x₁, x₂, Pi.single_eq_same] at hc; linarith

/-- Any ReLU network $\Psi$ on $\mathbb{R}^n$ ($n \ge 1$) realizing the identity with
$M(\Psi) \le 2 n$ necessarily has depth $L(\Psi) = 1$. -/
theorem length_eq_one_of_realizeRelu_id_nnz_le {n : ℕ} (hn : 1 ≤ n) (Ψ : NeuralNetwork.ANN)
    (hin : Ψ.inDim = n) (hout : Ψ.outDim = n)
    (hId : ∀ x : EuclideanSpace ℝ (Fin n), realizeReluAt Ψ hin hout x = x)
    (hM : nnzCount Ψ ≤ 2 * n) : Ψ.length = 1 := by
  classical
  rcases Ψ with ⟨m₁, m₂, ch⟩
  change m₁ = n at hin; change m₂ = n at hout
  cases hin; cases hout
  have hId_coord : ∀ x : Fin n → ℝ, ch.realize NeuralNetwork.relu x = x := fun x ↦ by
    ext i; exact congrFun (congrArg WithLp.ofLp (hId (WithLp.toLp 2 x))) i
  cases ch with
  | single _ => rfl
  | cons head tail =>
    exfalso
    have hge2_head : 2 * n ≤ nnzMatrix head.weight := by
      rw [nnzMatrix_eq_sum_ite, Finset.sum_comm]
      have hcol : ∀ c : Fin n, 2 ≤ ∑ j : Fin _, if head.weight j c ≠ 0 then 1 else 0 :=
          fun c ↦ by
        obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := chain_has_pos_and_neg_col head tail hId_coord c
        have hne : j₁ ≠ j₂ := fun h ↦ by subst h; linarith
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j₁, j₂} : Finset _))
          (f := fun j ↦ if head.weight j c ≠ 0 then 1 else 0) (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair hne, ite_eq_left (ne_of_gt hj₁), ite_eq_left (ne_of_lt hj₂)] at hle
      calc 2 * n = ∑ _c : Fin n, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ c : Fin n, ∑ j : Fin _, if head.weight j c ≠ 0 then 1 else 0 :=
            Finset.sum_le_sum fun c _ ↦ hcol c
    have htail_pos : 1 ≤ nnzCount (NeuralNetwork.ANN.mk _ n tail) := by
      rw [nnzCount_def]
      have h0_pos : 1 ≤ nnzLayer (NeuralNetwork.ANN.mk _ n tail) 0 := by
        by_contra h0
        have hz : layerNnz (tail.layerAt 0) = 0 := by
          rw [nnzLayer_of_lt tail.one_le_length] at h0; exact Nat.eq_zero_of_not_pos h0
        let c₀ : Fin n := ⟨0, hn⟩
        have hlen_lt : 1 < (NeuralNetwork.ANNChain.cons head tail).length := by
          have := tail.one_le_length
          rw [NeuralNetwork.ANNChain.length_cons]
          omega
        have hconst := chain_realize_const_of_layerNnz_zero
          (NeuralNetwork.ANNChain.cons head tail) hlen_lt
          (by simpa using hz) 0 (Pi.single c₀ 1)
        rw [hId_coord 0, hId_coord (Pi.single c₀ 1)] at hconst
        have hc := congrFun hconst c₀; simp at hc
      have hmem : 0 ∈ Finset.range (NeuralNetwork.ANN.mk _ n tail).length :=
        Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one tail.one_le_length)
      exact le_trans h0_pos (Finset.single_le_sum (f := nnzLayer (NeuralNetwork.ANN.mk _ n tail))
        (fun _ _ ↦ Nat.zero_le _) hmem)
    rw [nnzCount_mk_cons, layerNnz_def] at hM; omega

private lemma ann_realizeAt_congr {A B : NeuralNetwork.ANN} (h : A = B)
    {m n : ℕ} (hmA : A.inDim = m) (hnA : A.outDim = n)
    (hmB : B.inDim = m) (hnB : B.outDim = n) (x : Fin m → ℝ) :
    A.realizeAt NeuralNetwork.relu hmA hnA x = B.realizeAt NeuralNetwork.relu hmB hnB x := by
  subst h; rfl

/-- Counterexample for depth-1 identity splicing: for *every* ReLU network $\Psi$ realizing the
identity on $\mathbb{R}$ with at most $2$ nonzero parameters, splicing $\Psi$ between the
$5 \times 1$ all-ones column network and the $1 \times 5$ all-ones row network yields depth
$1 \ne 1 + 1$ and $25 > 20$ nonzero parameters. -/
theorem errata_def3_reluId_one_disproof (Ψ : NeuralNetwork.ANN)
    (hin : Ψ.inDim = 1) (hout : Ψ.outDim = 1)
    (hId : ∀ x : EuclideanSpace ℝ (Fin 1), realizeReluAt Ψ hin hout x = x)
    (hM : nnzCount Ψ ≤ 2 * 1) :
    Ψ.length = 1 ∧
    ∃ (Φ₁ Φ₂ : NeuralNetwork.ANN) (h₁ : Φ₁.inDim = Ψ.outDim) (h₂ : Ψ.inDim = Φ₂.outDim),
      Φ₁.length = 1 ∧ Φ₂.length = 1 ∧ nnzCount Φ₁ = 5 ∧ nnzCount Φ₂ = 5 ∧
      ((Φ₁.comp Ψ h₁).comp Φ₂ h₂).length = 1 ∧
      nnzCount ((Φ₁.comp Ψ h₁).comp Φ₂ h₂) = 25 ∧
      2 * nnzCount Φ₁ + 2 * nnzCount Φ₂ < nnzCount ((Φ₁.comp Ψ h₁).comp Φ₂ h₂) := by
  have hlenΨ : Ψ.length = 1 := length_eq_one_of_realizeRelu_id_nnz_le le_rfl Ψ hin hout hId hM
  refine ⟨hlenΨ, ?_⟩
  rcases Ψ with ⟨m₁, m₂, chΨ⟩
  change m₁ = 1 at hin; change m₂ = 1 at hout; subst hin; subst hout
  let W₁ : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let W₂ : Matrix (Fin 1) (Fin 5) ℝ := Matrix.of fun _ _ ↦ 1
  let Φ₁ : NeuralNetwork.ANN := NeuralNetwork.ANN.matrixANN W₁
  let Φ₂ : NeuralNetwork.ANN := NeuralNetwork.ANN.matrixANN W₂
  have hnnz₁ : nnzCount Φ₁ = 5 := by rw [nnzCount_matrixANN, nnzMatrix_eq_sum_ite]; simp [W₁]
  have hnnz₂ : nnzCount Φ₂ = 5 := by rw [nnzCount_matrixANN, nnzMatrix_eq_sum_ite]; simp [W₂]
  have h₁ : Φ₁.inDim = (⟨1, 1, chΨ⟩ : NeuralNetwork.ANN).outDim := rfl
  have h₂ : (⟨1, 1, chΨ⟩ : NeuralNetwork.ANN).inDim = Φ₂.outDim := rfl
  have h₁' : (Φ₁.comp ⟨1, 1, chΨ⟩ h₁).inDim = Φ₂.outDim := h₂
  have hlenC : ((Φ₁.comp ⟨1, 1, chΨ⟩ h₁).comp Φ₂ h₁').length = 1 := by
    have h1 := NeuralNetwork.ANN.length_comp Φ₁ ⟨1, 1, chΨ⟩ h₁
    have h2 := NeuralNetwork.ANN.length_comp (Φ₁.comp ⟨1, 1, chΨ⟩ h₁) Φ₂ h₁'
    have hlenΨ' : (⟨1, 1, chΨ⟩ : NeuralNetwork.ANN).length = 1 := hlenΨ
    rw [h2, h1, hlenΨ']; rfl
  have hrealC : ∀ x : Fin 5 → ℝ,
      ((Φ₁.comp ⟨1, 1, chΨ⟩ h₁).comp Φ₂ h₁').realize NeuralNetwork.relu x =
        fun _ : Fin 5 ↦ ∑ j : Fin 5, x j := fun x ↦ by
    have hΨid : ∀ y : Fin 1 → ℝ, chΨ.realize NeuralNetwork.relu y = y := fun y ↦ by
      ext i; exact congrFun (congrArg WithLp.ofLp (hId (WithLp.toLp 2 y))) i
    have h1 := NeuralNetwork.ANN.realize_comp Φ₁ ⟨1, 1, chΨ⟩ h₁ NeuralNetwork.relu
      (Φ₂.realize NeuralNetwork.relu x)
    have h2 := NeuralNetwork.ANN.realize_comp (Φ₁.comp ⟨1, 1, chΨ⟩ h₁) Φ₂ h₁'
      NeuralNetwork.relu x
    change ((Φ₁.comp ⟨1, 1, chΨ⟩ h₁).comp Φ₂ h₁').realize NeuralNetwork.relu x = _
    rw [h2, show NeuralNetwork.castVec h₁' (Φ₂.realize NeuralNetwork.relu x) =
      Φ₂.realize NeuralNetwork.relu x from rfl, h1]
    change Φ₁.realize NeuralNetwork.relu
      (chΨ.realize NeuralNetwork.relu (Φ₂.realize NeuralNetwork.relu x)) = _
    rw [hΨid (Φ₂.realize NeuralNetwork.relu x)]
    ext i
    change ∑ k : Fin 1, W₁ i k * (∑ j : Fin 5, W₂ k j * x j + 0) + 0 = ∑ j : Fin 5, x j
    have hW₁ : W₁ i 0 = 1 := rfl
    have hW₂ : ∀ j : Fin 5, W₂ 0 j = 1 := fun _ ↦ rfl
    simp [hW₁, hW₂]
  have hnnzC : nnzCount ((Φ₁.comp ⟨1, 1, chΨ⟩ h₁).comp Φ₂ h₁') = 25 := by
    rcases hC : (Φ₁.comp ⟨1, 1, chΨ⟩ h₁).comp Φ₂ h₁' with ⟨mC, nC, cC⟩
    have hmC : mC = 5 := congrArg NeuralNetwork.ANN.inDim hC.symm
    have hnC : nC = 5 := congrArg NeuralNetwork.ANN.outDim hC.symm
    subst hmC; subst hnC
    have hlenC'' : ({ inDim := 5, outDim := 5, chain := cC } : NeuralNetwork.ANN).length = 1 :=
      hC ▸ hlenC
    have hrealC'' : ∀ x : Fin 5 → ℝ, cC.realize NeuralNetwork.relu x =
        fun _ : Fin 5 ↦ ∑ j : Fin 5, x j := fun x ↦ by
      have hcon := ann_realizeAt_congr hC rfl rfl rfl rfl x
      have hr : ((Φ₁.comp ⟨1, 1, chΨ⟩ h₁).comp Φ₂ h₁').realizeAt NeuralNetwork.relu rfl rfl x =
          fun _ : Fin 5 ↦ ∑ j : Fin 5, x j := hrealC x
      exact hcon.symm.trans hr
    cases cC with
    | cons _ tail =>
      have := tail.one_le_length
      simp only [NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cons] at hlenC''
      omega
    | single LC =>
      have hb : LC.bias = 0 := by
        have h0 := hrealC'' 0
        ext i; simpa [NeuralNetwork.AffineLayer.eval_def] using congrFun h0 i
      have hW : LC.weight = Matrix.of fun _ _ ↦ 1 := by
        ext i j
        have hj := congrFun (hrealC'' (Pi.single j 1)) i
        simp only [NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_def, hb,
          add_zero, Matrix.mulVec, dotProduct] at hj
        rw [Finset.sum_eq_single j] at hj
        · simpa using hj
        · intro s _ hsj; simp [Pi.single_eq_of_ne hsj]
        · intro hjmem; exact (hjmem (Finset.mem_univ j)).elim
      rw [nnzCount_mk_single, layerNnz_def, hW, hb, nnzVec_zero, add_zero, nnzMatrix_eq_sum_ite]
      simp
  exact ⟨Φ₁, Φ₂, h₁, h₂, rfl, rfl, hnnz₁, hnnz₂, hlenC, hnnzC, by omega⟩

/-! ### Depth Extension and General Parallelization -/

/-- Extend a ReLU neural network $\Phi$ to target depth $L$ (matching $L$ when $L \ge L(\Phi)$)
via $E_L(\Phi) := \Phi$ if $L(\Phi) = L$, and $\Phi_{n_L, L - L(\Phi)}^{\mathrm{Id}} \odot \Phi$
otherwise. -/
def extendLayers (Φ : NeuralNetwork.ANN) (L : ℕ) : NeuralNetwork.ANN :=
  if Φ.length = L then Φ
  else sparseConcat (reluIdNet Φ.outDim (L - Φ.length)) Φ
    (inDim_reluIdNet Φ.outDim (L - Φ.length))

lemma extendLayers_of_eq (Φ : NeuralNetwork.ANN) {L : ℕ} (heq : Φ.length = L) :
    extendLayers Φ L = Φ := ite_eq_left heq

lemma extendLayers_of_lt (Φ : NeuralNetwork.ANN) {L : ℕ} (hlt : Φ.length < L) :
    extendLayers Φ L =
      sparseConcat (reluIdNet Φ.outDim (L - Φ.length)) Φ
        (inDim_reluIdNet Φ.outDim (L - Φ.length)) :=
  ite_eq_right (Nat.ne_of_lt hlt)

@[simp, grind =] lemma inDim_extendLayers (Φ : NeuralNetwork.ANN) (L : ℕ) :
    (extendLayers Φ L).inDim = Φ.inDim := by unfold extendLayers; split_ifs <;> rfl

@[simp, grind =] lemma outDim_extendLayers (Φ : NeuralNetwork.ANN) (L : ℕ) :
    (extendLayers Φ L).outDim = Φ.outDim := by unfold extendLayers; split_ifs <;> rfl

/-- Extending `Φ` to target depth `L ≥ Φ.length` yields depth `L`. -/
@[simp, grind =] theorem length_extendLayers (Φ : NeuralNetwork.ANN) {L : ℕ} (hL : Φ.length ≤ L) :
    (extendLayers Φ L).length = L := by
  by_cases h : Φ.length = L
  · rw [extendLayers_of_eq Φ h, h]
  · rw [extendLayers_of_lt Φ (lt_of_le_of_ne hL h), length_sparseConcat,
      length_reluIdNet _ _ (by omega)]
    omega

/-- Depth extension preserves coordinatewise ReLU realization. -/
@[simp, grind =] theorem realize_extendLayers (Φ : NeuralNetwork.ANN) (L : ℕ)
    (x : Fin Φ.inDim → ℝ) :
    (extendLayers Φ L).realize NeuralNetwork.relu
      (NeuralNetwork.castVec (inDim_extendLayers Φ L) x) =
      NeuralNetwork.castVec (outDim_extendLayers Φ L)
        (Φ.realize NeuralNetwork.relu x) := by
  by_cases h : Φ.length = L
  · have hex := extendLayers_of_eq Φ h
    have hcon := ann_realizeAt_congr hex (inDim_extendLayers Φ L) (outDim_extendLayers Φ L)
      rfl rfl x
    rw [NeuralNetwork.ANN.realizeAt_def, NeuralNetwork.ANN.realizeAt_def,
      NeuralNetwork.castVec_rfl] at hcon
    ext i
    have hi := congrFun hcon (i.cast (outDim_extendLayers Φ L))
    simpa [NeuralNetwork.castVec_apply] using hi
  · have hex : extendLayers Φ L =
        sparseConcat (reluIdNet Φ.outDim (L - Φ.length)) Φ
          (inDim_reluIdNet Φ.outDim (L - Φ.length)) := by
      unfold extendLayers; exact ite_eq_right h
    have hcon := ann_realizeAt_congr hex (inDim_extendLayers Φ L) (outDim_extendLayers Φ L)
      (inDim_sparseConcat _ _ _)
      ((outDim_sparseConcat _ _ _).trans (outDim_reluIdNet Φ.outDim (L - Φ.length))) x
    rw [NeuralNetwork.ANN.realizeAt_def, NeuralNetwork.ANN.realizeAt_def,
      realize_sparseConcat] at hcon
    simp only [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl] at hcon
    ext i
    have hi := congrFun hcon (i.cast (outDim_extendLayers Φ L))
    simpa [NeuralNetwork.castVec_apply, realize_reluIdNet] using hi

/-- Depth extension preserves dimension-transported Euclidean ReLU realization. -/
@[simp, grind =] theorem realizeReluAt_extendLayers (Φ : NeuralNetwork.ANN) (L : ℕ)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin m)) :
    realizeReluAt (extendLayers Φ L) ((inDim_extendLayers Φ L).trans hin)
      ((outDim_extendLayers Φ L).trans hout) x = realizeReluAt Φ hin hout x := by
  subst hin; subst hout
  apply PiLp.ext; intro i
  change ((extendLayers Φ L).realizeAt NeuralNetwork.relu
    ((inDim_extendLayers Φ L).trans rfl)
    ((outDim_extendLayers Φ L).trans rfl) x.ofLp) i = _
  rw [NeuralNetwork.ANN.realizeAt_def]
  simp [NeuralNetwork.castVec_apply]

/-- Sharp $\ell_0$ bound on `extendLayers Φ L` when `Φ.length < L`. -/
theorem nnzCount_extendLayers_of_lt_le (Φ : NeuralNetwork.ANN) {L : ℕ} (hlt : Φ.length < L) :
    nnzCount (extendLayers Φ L) ≤
      nnzCount Φ + nnzLayer Φ (Φ.length - 1) + 4 * Φ.outDim * (L - Φ.length) := by
  rw [extendLayers_of_lt Φ hlt]
  have h1 := nnzCount_sparseConcat_le_add_two_mul
    (reluIdNet Φ.outDim (L - Φ.length)) Φ
    (inDim_reluIdNet Φ.outDim (L - Φ.length))
  have h2 := nnzCount_reluIdNet_le Φ.outDim (L - Φ.length) (by omega)
  linarith

/-- Linear $\ell_0$ bound on `extendLayers Φ L`: at most `2 * nnzCount Φ + 4 * Φ.outDim * L`. -/
theorem nnzCount_extendLayers_le (Φ : NeuralNetwork.ANN) {L : ℕ} (hL : Φ.length ≤ L) :
    nnzCount (extendLayers Φ L) ≤ 2 * nnzCount Φ + 4 * Φ.outDim * L := by
  rcases eq_or_lt_of_le hL with rfl | hlt
  · rw [extendLayers_of_eq Φ rfl]; omega
  · have hlast : nnzLayer Φ (Φ.length - 1) ≤ nnzCount Φ :=
      Finset.single_le_sum (f := nnzLayer Φ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.sub_lt Φ.one_le_length Nat.zero_lt_one))
    have hsub : 4 * Φ.outDim * (L - Φ.length) ≤ 4 * Φ.outDim * L :=
      Nat.mul_le_mul_left _ (Nat.sub_le L Φ.length)
    have h1 := nnzCount_extendLayers_of_lt_le Φ hlt
    omega

private lemma layerNnz_parallelize {k : ℕ} {inDim outDim : Fin k → ℕ}
    (L : (r : Fin k) → NeuralNetwork.AffineLayer (inDim r) (outDim r)) :
    layerNnz (NeuralNetwork.AffineLayer.parallelize L) = ∑ r : Fin k, layerNnz (L r) := by
  classical
  have hW : nnzMatrix (NeuralNetwork.sigmaBlockDiagMatrix (fun r ↦ (L r).weight)) =
      ∑ r : Fin k, nnzMatrix (L r).weight := by
    rw [nnzMatrix_eq_sum_ite, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [nnzMatrix_eq_sum_ite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.sum_eq_single r]
    · simp
    · intro s _ hsr
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [NeuralNetwork.sigmaBlockDiagMatrix_apply_ne _ hsr.symm]; simp
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hb : nnzVec (NeuralNetwork.sigmaConcatVec (fun r ↦ (L r).bias)) =
      ∑ r : Fin k, nnzVec (L r).bias := by
    rw [nnzVec_eq_sum_ite, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [nnzVec_eq_sum_ite]; simp
  change nnzMatrix (NeuralNetwork.AffineLayer.parallelize L).weight +
      nnzVec (NeuralNetwork.AffineLayer.parallelize L).bias = _
  have hwt : (NeuralNetwork.AffineLayer.parallelize L).weight =
      NeuralNetwork.sigmaBlockDiagMatrix (fun r ↦ (L r).weight) := rfl
  have hbs : (NeuralNetwork.AffineLayer.parallelize L).bias =
      NeuralNetwork.sigmaConcatVec (fun r ↦ (L r).bias) := rfl
  rw [hwt, hbs, hW, hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ rfl

private lemma nnzCount_parallelizeAux {k : ℕ} (Ψ : Fin k → NeuralNetwork.ANN) :
    ∀ (j r : ℕ),
      nnzCount (NeuralNetwork.ANN.mk _ _ (NeuralNetwork.ANNChain.parallelizeAux Ψ j r)) =
        ∑ m ∈ Finset.range (r + 1), ∑ s : Fin k, nnzLayer (Ψ s) (j + m)
  | j, 0 => by
    simp only [NeuralNetwork.ANNChain.parallelizeAux, nnzCount_mk_single, Nat.zero_add,
      Finset.range_one, Finset.sum_singleton, layerNnz_parallelize]
    exact Finset.sum_congr rfl fun s _ ↦ (nnzLayer_eq_layerNnz (Ψ s) j).symm
  | j, r + 1 => by
    rw [NeuralNetwork.ANNChain.parallelizeAux, nnzCount_mk_cons, nnzCount_mk_cast,
      nnzCount_parallelizeAux Ψ (j + 1) r]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    congr 1
    · rw [layerNnz_parallelize]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [← nnzLayer_eq_layerNnz (Ψ s) j]
        rfl
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show j + 1 + m = j + (m + 1) by omega]

private lemma nnzCount_ann_parallelize {k L : ℕ} (hLpos : 1 ≤ L) (Ψ : Fin k → NeuralNetwork.ANN)
    (hL : ∀ r, (Ψ r).length = L) :
    nnzCount (NeuralNetwork.ANN.parallelize L Ψ) = ∑ r : Fin k, nnzCount (Ψ r) := by
  have hmk : NeuralNetwork.ANN.parallelize L Ψ =
      NeuralNetwork.ANN.mk
        (∑ k : Fin k, (Ψ k).inDim)
        (∑ k : Fin k, (Ψ k).dimAt ((L - 1) + 1))
        ((NeuralNetwork.ANNChain.parallelizeAux Ψ 0 (L - 1)).cast (by simp) (by simp)) := rfl
  rw [hmk, nnzCount_mk_cast, nnzCount_parallelizeAux, show L - 1 + 1 = L by omega, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [nnzCount_def, hL r]

private lemma blockDiag₂_left_left {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ)
    (i₁ : Fin n₁) (j₁ : Fin m₁) :
    NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁) = A i₁ j₁ := by
  have hmv := congrFun (NeuralNetwork.mulVec_blockDiag₂Matrix A B (Pi.single j₁ (1 : ℝ)) 0)
    (Fin.castAdd n₂ i₁)
  rw [Fin.append_left] at hmv
  have hlhs : (NeuralNetwork.blockDiag₂Matrix A B *ᵥ Fin.append (Pi.single j₁ (1 : ℝ)) 0)
      (Fin.castAdd n₂ i₁) =
      NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁) := by
    change ∑ s : Fin (m₁ + m₂), NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) s *
      Fin.append (Pi.single j₁ (1 : ℝ)) 0 s = _
    rw [Fin.sum_univ_add]
    have hs1 : ∑ s₁ : Fin m₁, NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁)
        (Fin.castAdd m₂ s₁) * Fin.append (Pi.single j₁ (1 : ℝ)) 0 (Fin.castAdd m₂ s₁) =
        NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁) := by
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hj; exact (hj (Finset.mem_univ j₁)).elim
    have hs2 : ∑ s₂ : Fin m₂, NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁)
        (Fin.natAdd m₁ s₂) * Fin.append (Pi.single j₁ (1 : ℝ)) 0 (Fin.natAdd m₁ s₂) = 0 :=
      Finset.sum_eq_zero fun s₂ _ ↦ by rw [Fin.append_right]; simp
    rw [hs1, hs2, add_zero]
  have hrhs : (A *ᵥ (Pi.single j₁ 1 : Fin m₁ → ℝ)) i₁ = A i₁ j₁ := by
    change ∑ s : Fin m₁, A i₁ s * (Pi.single j₁ 1 : Fin m₁ → ℝ) s = _
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro hj; exact (hj (Finset.mem_univ j₁)).elim
  exact hlhs.symm.trans (hmv.trans hrhs)

private lemma blockDiag₂_left_right {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ)
    (i₁ : Fin n₁) (j₂ : Fin m₂) :
    NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂) = 0 := by
  have hmv := congrFun (NeuralNetwork.mulVec_blockDiag₂Matrix A B 0 (Pi.single j₂ (1 : ℝ)))
    (Fin.castAdd n₂ i₁)
  rw [Fin.append_left, Matrix.mulVec_zero, Pi.zero_apply] at hmv
  have hlhs : (NeuralNetwork.blockDiag₂Matrix A B *ᵥ Fin.append 0 (Pi.single j₂ (1 : ℝ)))
      (Fin.castAdd n₂ i₁) =
      NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂) := by
    change ∑ s : Fin (m₁ + m₂), NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) s *
      Fin.append 0 (Pi.single j₂ (1 : ℝ)) s = _
    rw [Fin.sum_univ_add]
    have hs1 : ∑ s₁ : Fin m₁, NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁)
        (Fin.castAdd m₂ s₁) * Fin.append 0 (Pi.single j₂ (1 : ℝ)) (Fin.castAdd m₂ s₁) = 0 :=
      Finset.sum_eq_zero fun s₁ _ ↦ by simp
    have hs2 : ∑ s₂ : Fin m₂, NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁)
        (Fin.natAdd m₁ s₂) * Fin.append 0 (Pi.single j₂ (1 : ℝ)) (Fin.natAdd m₁ s₂) =
        NeuralNetwork.blockDiag₂Matrix A B (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂) := by
      rw [Finset.sum_eq_single j₂]
      · rw [Fin.append_right]; simp
      · intro s _ hs; rw [Fin.append_right]; simp [Pi.single_eq_of_ne hs]
      · intro hj; exact (hj (Finset.mem_univ j₂)).elim
    rw [hs1, zero_add, hs2]
  exact hlhs.symm.trans hmv

private lemma blockDiag₂_right_left {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ)
    (i₂ : Fin n₂) (j₁ : Fin m₁) :
    NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁) = 0 := by
  have hmv := congrFun (NeuralNetwork.mulVec_blockDiag₂Matrix A B (Pi.single j₁ (1 : ℝ)) 0)
    (Fin.natAdd n₁ i₂)
  rw [Fin.append_right, Matrix.mulVec_zero, Pi.zero_apply] at hmv
  have hlhs : (NeuralNetwork.blockDiag₂Matrix A B *ᵥ Fin.append (Pi.single j₁ (1 : ℝ)) 0)
      (Fin.natAdd n₁ i₂) =
      NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁) := by
    change ∑ s : Fin (m₁ + m₂), NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) s *
      Fin.append (Pi.single j₁ (1 : ℝ)) 0 s = _
    rw [Fin.sum_univ_add]
    have hs1 : ∑ s₁ : Fin m₁, NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂)
        (Fin.castAdd m₂ s₁) * Fin.append (Pi.single j₁ (1 : ℝ)) 0 (Fin.castAdd m₂ s₁) =
        NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁) := by
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hj; exact (hj (Finset.mem_univ j₁)).elim
    have hs2 : ∑ s₂ : Fin m₂, NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂)
        (Fin.natAdd m₁ s₂) * Fin.append (Pi.single j₁ (1 : ℝ)) 0 (Fin.natAdd m₁ s₂) = 0 :=
      Finset.sum_eq_zero fun s₂ _ ↦ by rw [Fin.append_right]; simp
    rw [hs1, hs2, add_zero]
  exact hlhs.symm.trans hmv

private lemma blockDiag₂_right_right {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) (B : Matrix (Fin n₂) (Fin m₂) ℝ)
    (i₂ : Fin n₂) (j₂ : Fin m₂) :
    NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂) = B i₂ j₂ := by
  have hmv := congrFun (NeuralNetwork.mulVec_blockDiag₂Matrix A B 0 (Pi.single j₂ (1 : ℝ)))
    (Fin.natAdd n₁ i₂)
  rw [Fin.append_right] at hmv
  have hlhs : (NeuralNetwork.blockDiag₂Matrix A B *ᵥ Fin.append 0 (Pi.single j₂ (1 : ℝ)))
      (Fin.natAdd n₁ i₂) =
      NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂) := by
    change ∑ s : Fin (m₁ + m₂), NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) s *
      Fin.append 0 (Pi.single j₂ (1 : ℝ)) s = _
    rw [Fin.sum_univ_add]
    have hs1 : ∑ s₁ : Fin m₁, NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂)
        (Fin.castAdd m₂ s₁) * Fin.append 0 (Pi.single j₂ (1 : ℝ)) (Fin.castAdd m₂ s₁) = 0 :=
      Finset.sum_eq_zero fun s₁ _ ↦ by simp
    have hs2 : ∑ s₂ : Fin m₂, NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂)
        (Fin.natAdd m₁ s₂) * Fin.append 0 (Pi.single j₂ (1 : ℝ)) (Fin.natAdd m₁ s₂) =
        NeuralNetwork.blockDiag₂Matrix A B (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂) := by
      rw [Finset.sum_eq_single j₂]
      · rw [Fin.append_right]; simp
      · intro s _ hs; rw [Fin.append_right]; simp [Pi.single_eq_of_ne hs]
      · intro hj; exact (hj (Finset.mem_univ j₂)).elim
    rw [hs1, zero_add, hs2]
  have hrhs : (B *ᵥ (Pi.single j₂ 1 : Fin m₂ → ℝ)) i₂ = B i₂ j₂ := by
    change ∑ s : Fin m₂, B i₂ s * (Pi.single j₂ 1 : Fin m₂ → ℝ) s = _
    rw [Finset.sum_eq_single j₂]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro hj; exact (hj (Finset.mem_univ j₂)).elim
  exact hlhs.symm.trans (hmv.trans hrhs)

private lemma layerNnz_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : NeuralNetwork.AffineLayer m₁ n₁)
    (L₂ : NeuralNetwork.AffineLayer m₂ n₂) :
    layerNnz (L₁.parallel₂ L₂) = layerNnz L₁ + layerNnz L₂ := by
  classical
  have hW : nnzMatrix (NeuralNetwork.blockDiag₂Matrix L₁.weight L₂.weight) =
      nnzMatrix L₁.weight + nnzMatrix L₂.weight := by
    rw [nnzMatrix_eq_sum_ite, Fin.sum_univ_add, nnzMatrix_eq_sum_ite, nnzMatrix_eq_sum_ite]
    congr 1
    · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Fin.sum_univ_add]
      have h₁ : (∑ j₁ : Fin m₁,
          if NeuralNetwork.blockDiag₂Matrix L₁.weight L₂.weight (Fin.castAdd n₂ i₁)
            (Fin.castAdd m₂ j₁) ≠ 0 then 1 else 0) =
          ∑ j₁ : Fin m₁, if L₁.weight i₁ j₁ ≠ 0 then 1 else 0 :=
        Finset.sum_congr rfl fun j₁ _ ↦ by rw [blockDiag₂_left_left]
      have h₂ : (∑ j₂ : Fin m₂,
          if NeuralNetwork.blockDiag₂Matrix L₁.weight L₂.weight (Fin.castAdd n₂ i₁)
            (Fin.natAdd m₁ j₂) ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j₂ _ ↦ by rw [blockDiag₂_left_right]; simp
      rw [h₁, h₂, add_zero]
    · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Fin.sum_univ_add]
      have h₁ : (∑ j₁ : Fin m₁,
          if NeuralNetwork.blockDiag₂Matrix L₁.weight L₂.weight (Fin.natAdd n₁ i₂)
            (Fin.castAdd m₂ j₁) ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j₁ _ ↦ by rw [blockDiag₂_right_left]; simp
      have h₂ : (∑ j₂ : Fin m₂,
          if NeuralNetwork.blockDiag₂Matrix L₁.weight L₂.weight (Fin.natAdd n₁ i₂)
            (Fin.natAdd m₁ j₂) ≠ 0 then 1 else 0) =
          ∑ j₂ : Fin m₂, if L₂.weight i₂ j₂ ≠ 0 then 1 else 0 :=
        Finset.sum_congr rfl fun j₂ _ ↦ by rw [blockDiag₂_right_right]
      rw [h₁, zero_add, h₂]
  have hb : nnzVec (Fin.append L₁.bias L₂.bias) = nnzVec L₁.bias + nnzVec L₂.bias := by
    rw [nnzVec_eq_sum_ite, Fin.sum_univ_add, nnzVec_eq_sum_ite, nnzVec_eq_sum_ite]
    have h₁ : (∑ x : Fin n₁, if Fin.append L₁.bias L₂.bias (Fin.castAdd n₂ x) ≠ 0 then 1 else 0) =
        ∑ x : Fin n₁, if L₁.bias x ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by simp
    have h₂ : (∑ x : Fin n₂, if Fin.append L₁.bias L₂.bias (Fin.natAdd n₁ x) ≠ 0 then 1 else 0) =
        ∑ x : Fin n₂, if L₂.bias x ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Fin.append_right]
    rw [h₁, h₂]
  have hw : (L₁.parallel₂ L₂).weight = NeuralNetwork.blockDiag₂Matrix L₁.weight L₂.weight := rfl
  have hbs : (L₁.parallel₂ L₂).bias = Fin.append L₁.bias L₂.bias := rfl
  rw [layerNnz_def, hw, hbs, hW, hb, layerNnz_def, layerNnz_def]
  omega

private lemma nnzLayer_chain_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : NeuralNetwork.ANNChain m₁ n₁)
    (c₂ : NeuralNetwork.ANNChain m₂ n₂) (h : c₁.length = c₂.length) (i : ℕ) :
    nnzLayer (NeuralNetwork.ANN.mk _ _ (c₁.parallel₂ c₂ h)) i =
      nnzLayer (NeuralNetwork.ANN.mk _ _ c₁) i + nnzLayer (NeuralNetwork.ANN.mk _ _ c₂) i := by
  induction c₁ generalizing m₂ n₂ i with
  | single L₁ =>
    cases c₂ with
    | single L₂ =>
      have hpar : (NeuralNetwork.ANNChain.single L₁).parallel₂
          (NeuralNetwork.ANNChain.single L₂) h =
          NeuralNetwork.ANNChain.single (L₁.parallel₂ L₂) := rfl
      cases i with
      | zero =>
        rw [hpar, nnzLayer_mk_single, nnzLayer_mk_single, nnzLayer_mk_single]
        simp [layerNnz_parallel₂]
      | succ _ =>
        rw [hpar, nnzLayer_mk_single, nnzLayer_mk_single, nnzLayer_mk_single]
        simp
    | cons _ t₂ => have := t₂.one_le_length; simp at h; omega
  | cons h₁ t₁ ih =>
    cases c₂ with
    | single _ => have := t₁.one_le_length; simp at h; omega
    | cons h₂ t₂ =>
      have hpar : (NeuralNetwork.ANNChain.cons h₁ t₁).parallel₂
          (NeuralNetwork.ANNChain.cons h₂ t₂) h =
          NeuralNetwork.ANNChain.cons (h₁.parallel₂ h₂) (t₁.parallel₂ t₂ (Nat.succ.inj h)) := rfl
      cases i with
      | zero =>
        rw [hpar, nnzLayer_mk_cons_zero, nnzLayer_mk_cons_zero, nnzLayer_mk_cons_zero,
          layerNnz_parallel₂]
      | succ i' =>
        rw [hpar, nnzLayer_mk_cons_succ, nnzLayer_mk_cons_succ, nnzLayer_mk_cons_succ]
        exact ih t₂ (Nat.succ.inj h) i'

/-- Maximum depth $\max_{i=1, \dots, k} L(\Phi^i)$ of a $k$-tuple of neural networks. -/
def maxNetLength {k : ℕ} (Φ : Fin k → NeuralNetwork.ANN) : ℕ :=
  (Finset.univ : Finset (Fin k)).sup fun i ↦ (Φ i).length

lemma le_maxNetLength {k : ℕ} (Φ : Fin k → NeuralNetwork.ANN) (i : Fin k) :
    (Φ i).length ≤ maxNetLength Φ :=
  Finset.le_sup (f := fun j : Fin k ↦ (Φ j).length) (Finset.mem_univ i)

lemma one_le_maxNetLength {k : ℕ} (hk : 1 ≤ k) (Φ : Fin k → NeuralNetwork.ANN) :
    1 ≤ maxNetLength Φ :=
  le_trans (Φ ⟨0, hk⟩).one_le_length (le_maxNetLength Φ ⟨0, hk⟩)

/-- Parallelization $P(\Phi^1, \dots, \Phi^k) := P(E_L(\Phi^1), \dots, E_L(\Phi^k))$ of $k$
ReLU networks with arbitrary input and output dimensions. -/
def parallelNet {k : ℕ} (Φ : Fin k → NeuralNetwork.ANN) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.parallelize (maxNetLength Φ)
    (fun i ↦ extendLayers (Φ i) (maxNetLength Φ))

@[simp, grind =] lemma inDim_parallelNet {k : ℕ} (Φ : Fin k → NeuralNetwork.ANN) :
    (parallelNet Φ).inDim = ∑ i : Fin k, (Φ i).inDim := by simp [parallelNet]

/-- Output dimension of `parallelNet Φ` equals `∑ i : Fin k, (Φ i).outDim`. -/
@[simp, grind =] theorem outDim_parallelNet {k : ℕ} (Φ : Fin k → NeuralNetwork.ANN) :
    (parallelNet Φ).outDim = ∑ i : Fin k, (Φ i).outDim := by
  rw [parallelNet, NeuralNetwork.ANN.outDim_parallelize
    (fun i ↦ length_extendLayers _ (le_maxNetLength Φ i))]
  simp

/-- Depth of `parallelNet Φ` for `1 ≤ k` equals `maxNetLength Φ`. -/
@[simp, grind =] theorem length_parallelNet {k : ℕ} (hk : 1 ≤ k) (Φ : Fin k → NeuralNetwork.ANN) :
    (parallelNet Φ).length = maxNetLength Φ :=
  NeuralNetwork.ANN.length_parallelize (one_le_maxNetLength hk Φ) _

private lemma finSigmaFinEquiv_cast {k : ℕ} {d₁ d₂ : Fin k → ℕ} (hd : ∀ r, d₁ r = d₂ r)
    (hsum : ∑ r, d₁ r = ∑ r, d₂ r) (i : Fin k) (j : Fin (d₁ i)) :
    (finSigmaFinEquiv ⟨i, j⟩).cast hsum = finSigmaFinEquiv ⟨i, j.cast (hd i)⟩ := by
  classical
  have hd_fun : d₁ = d₂ := funext hd
  subst hd_fun
  rfl

/-- Coordinatewise ReLU realization of `parallelNet Φ` evaluates each branch `Φ i` independently
on its sigma-concatenated input block. -/
theorem realize_parallelNet {k : ℕ} (Φ : Fin k → NeuralNetwork.ANN)
    (v : (i : Fin k) → Fin (Φ i).inDim → ℝ) :
    (parallelNet Φ).realize NeuralNetwork.relu
      (NeuralNetwork.castVec (inDim_parallelNet Φ) (NeuralNetwork.sigmaConcatVec v)) =
      NeuralNetwork.castVec (outDim_parallelNet Φ)
        (NeuralNetwork.sigmaConcatVec (fun i ↦ (Φ i).realize NeuralNetwork.relu (v i))) := by
  let E : Fin k → NeuralNetwork.ANN :=
    fun i ↦ extendLayers (Φ i) (maxNetLength Φ)
  have hL : ∀ i : Fin k, (E i).length = maxNetLength Φ :=
    fun i ↦ length_extendLayers _ (le_maxNetLength Φ i)
  let v' : (i : Fin k) → Fin (E i).inDim → ℝ :=
    fun i ↦ NeuralNetwork.castVec (inDim_extendLayers (Φ i) _) (v i)
  have hv_eq : NeuralNetwork.castVec (inDim_parallelNet Φ) (NeuralNetwork.sigmaConcatVec v) =
      NeuralNetwork.sigmaConcatVec v' := by
    ext idx
    change (NeuralNetwork.sigmaConcatVec v) (idx.cast (inDim_parallelNet Φ)) =
      NeuralNetwork.sigmaConcatVec v' idx
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    have hdim : ∀ r : Fin k, (E r).inDim = (Φ r).inDim := fun r ↦ inDim_extendLayers (Φ r) _
    have hcast : (finSigmaFinEquiv ⟨i, j⟩).cast (inDim_parallelNet Φ) =
        finSigmaFinEquiv ⟨i, j.cast (hdim i)⟩ :=
      finSigmaFinEquiv_cast hdim (inDim_parallelNet Φ) i j
    rw [hcast, NeuralNetwork.sigmaConcatVec_apply, NeuralNetwork.sigmaConcatVec_apply]
    rfl
  change (NeuralNetwork.ANN.parallelize (maxNetLength Φ) E).realize NeuralNetwork.relu _ = _
  rw [hv_eq, NeuralNetwork.ANN.realize_parallelize hL]
  ext idx
  change NeuralNetwork.sigmaConcatVec (fun i ↦ (E i).realize NeuralNetwork.relu (v' i))
      (idx.cast (NeuralNetwork.ANN.outDim_parallelize hL)) =
    NeuralNetwork.sigmaConcatVec (fun i ↦ (Φ i).realize NeuralNetwork.relu (v i))
      (idx.cast (outDim_parallelNet Φ))
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  have hdim_out : ∀ r : Fin k, (E r).dimAt (maxNetLength Φ - 1 + 1) = (E r).outDim := fun r ↦ by
    rw [← hL r, Nat.sub_add_cancel (E r).one_le_length, NeuralNetwork.ANN.dimAt_length]
  have h₁ : (finSigmaFinEquiv ⟨i, j⟩).cast (NeuralNetwork.ANN.outDim_parallelize hL) =
      finSigmaFinEquiv ⟨i, j.cast (hdim_out i)⟩ :=
    finSigmaFinEquiv_cast hdim_out (NeuralNetwork.ANN.outDim_parallelize hL) i j
  have hcast : ∀ r : Fin k, (E r).dimAt (maxNetLength Φ - 1 + 1) = (Φ r).outDim :=
    fun r ↦ (hdim_out r).trans (outDim_extendLayers (Φ r) _)
  have h₂ : (finSigmaFinEquiv ⟨i, j⟩).cast (outDim_parallelNet Φ) =
      finSigmaFinEquiv ⟨i, j.cast (hcast i)⟩ :=
    finSigmaFinEquiv_cast hcast (outDim_parallelNet Φ) i j
  rw [h₁, h₂, NeuralNetwork.sigmaConcatVec_apply, NeuralNetwork.sigmaConcatVec_apply]
  have hr := congrFun (realize_extendLayers (Φ i) _ (v i))
    (j.cast (hdim_out i))
  exact hr.trans (NeuralNetwork.castVec_apply _ _ _)

/-- Euclidean ReLU realization of `parallelNet Φ` on sigma-concatenated inputs. -/
theorem realizeReluAt_parallelNet {k : ℕ} (Φ : Fin k → NeuralNetwork.ANN)
    (v : (i : Fin k) → EuclideanSpace ℝ (Fin (Φ i).inDim)) :
    realizeReluAt (parallelNet Φ) (inDim_parallelNet Φ) (outDim_parallelNet Φ)
      (WithLp.toLp 2 (NeuralNetwork.sigmaConcatVec fun i ↦ (v i).ofLp)) =
      WithLp.toLp 2 (NeuralNetwork.sigmaConcatVec fun i ↦ (realizeRelu (Φ i) (v i)).ofLp) := by
  apply PiLp.ext; intro idx
  change ((parallelNet Φ).realizeAt NeuralNetwork.relu (inDim_parallelNet Φ)
    (outDim_parallelNet Φ) (NeuralNetwork.sigmaConcatVec fun i ↦ (v i).ofLp)) idx = _
  rw [NeuralNetwork.ANN.realizeAt_def, realize_parallelNet]
  simp

/-- Euclidean ReLU realization of `parallelNet Φ` on uniform-input-dimension blocks. -/
theorem realizeReluAt_parallelNet_constIn {k n : ℕ} (Φ : Fin k → NeuralNetwork.ANN)
    (hin : ∀ i, (Φ i).inDim = n) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    realizeReluAt (parallelNet Φ)
      ((inDim_parallelNet Φ).trans (by simp [hin] : ∑ i : Fin k, (Φ i).inDim = k * n))
      (outDim_parallelNet Φ)
      (WithLp.toLp 2 (NeuralNetwork.concatVec fun i ↦ (x i).ofLp)) =
      WithLp.toLp 2 (NeuralNetwork.sigmaConcatVec fun i ↦
        (realizeReluAt (Φ i) (hin i) rfl (x i)).ofLp) := by
  have hvec := NeuralNetwork.castVec_concatVec_eq_sigmaConcatVec hin
    (by simp [hin] : ∑ i : Fin k, (Φ i).inDim = k * n) (fun i ↦ (x i).ofLp)
  apply PiLp.ext; intro idx
  change ((parallelNet Φ).realizeAt NeuralNetwork.relu _ (outDim_parallelNet Φ)
    (NeuralNetwork.concatVec fun i ↦ (x i).ofLp)) idx = _
  rw [NeuralNetwork.ANN.realizeAt_def]
  have harg : NeuralNetwork.castVec
      ((inDim_parallelNet Φ).trans (by simp [hin] : ∑ i : Fin k, (Φ i).inDim = k * n))
      (NeuralNetwork.concatVec fun i ↦ (x i).ofLp) =
      NeuralNetwork.castVec (inDim_parallelNet Φ)
        (NeuralNetwork.sigmaConcatVec fun i ↦ NeuralNetwork.castVec (hin i) (x i).ofLp) := by
    rw [← hvec, NeuralNetwork.castVec_castVec]
  rw [harg, realize_parallelNet]
  simp only [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl]
  rfl

/-- Linear $\ell_0$ bound on `parallelNet Φ` for `1 ≤ k`. -/
theorem nnzCount_parallelNet_le {k : ℕ} (hk : 1 ≤ k) (Φ : Fin k → NeuralNetwork.ANN) :
    nnzCount (parallelNet Φ) ≤
      2 * (∑ i : Fin k, nnzCount (Φ i)) +
        4 * (∑ i : Fin k, (Φ i).outDim) * maxNetLength Φ := by
  rw [parallelNet, nnzCount_ann_parallelize (one_le_maxNetLength hk Φ) _
    (fun i ↦ length_extendLayers _ (le_maxNetLength Φ i))]
  calc ∑ i : Fin k, nnzCount (extendLayers (Φ i) (maxNetLength Φ))
      ≤ ∑ i : Fin k, (2 * nnzCount (Φ i) + 4 * (Φ i).outDim * maxNetLength Φ) :=
        Finset.sum_le_sum fun i _ ↦ nnzCount_extendLayers_le (Φ i) (le_maxNetLength Φ i)
    _ = 2 * (∑ i : Fin k, nnzCount (Φ i)) +
        4 * (∑ i : Fin k, (Φ i).outDim) * maxNetLength Φ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

/-- When all branches of `Φ` have equal depth (`1 ≤ k`), `nnzCount (parallelNet Φ)` is the exact
sum `∑ i, nnzCount (Φ i)`. -/
theorem nnzCount_parallelNet_of_length_eq {k : ℕ} (hk : 1 ≤ k) (Φ : Fin k → NeuralNetwork.ANN)
    (heq : ∀ i j, (Φ i).length = (Φ j).length) :
    nnzCount (parallelNet Φ) = ∑ i : Fin k, nnzCount (Φ i) := by
  have hmax : ∀ i : Fin k, (Φ i).length = maxNetLength Φ := fun i ↦
    le_antisymm (le_maxNetLength Φ i) (Finset.sup_le fun j _ ↦ le_of_eq (heq j i))
  rw [parallelNet, nnzCount_ann_parallelize (one_le_maxNetLength hk Φ) _
    (fun i ↦ length_extendLayers _ (le_maxNetLength Φ i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extendLayers_of_eq (Φ i) (hmax i)]

/-- Binary parallelization $P(\Phi^1, \Phi^2)$ extending both branches to
$\max(L(\Phi^1), L(\Phi^2))$ via `ANN.parallel₂`. -/
def parallelNet₂ (Φ₁ Φ₂ : NeuralNetwork.ANN) : NeuralNetwork.ANN :=
  (extendLayers Φ₁ (max Φ₁.length Φ₂.length)).parallel₂
    (extendLayers Φ₂ (max Φ₁.length Φ₂.length))
    (by rw [length_extendLayers _ (le_max_left _ _), length_extendLayers _ (le_max_right _ _)])

@[simp, grind =] lemma inDim_parallelNet₂ (Φ₁ Φ₂ : NeuralNetwork.ANN) :
    (parallelNet₂ Φ₁ Φ₂).inDim = Φ₁.inDim + Φ₂.inDim := by simp [parallelNet₂]

@[simp, grind =] lemma outDim_parallelNet₂ (Φ₁ Φ₂ : NeuralNetwork.ANN) :
    (parallelNet₂ Φ₁ Φ₂).outDim = Φ₁.outDim + Φ₂.outDim := by simp [parallelNet₂]

/-- Depth of binary parallelization `parallelNet₂ Φ₁ Φ₂` equals `max Φ₁.length Φ₂.length`. -/
@[simp, grind =] theorem length_parallelNet₂ (Φ₁ Φ₂ : NeuralNetwork.ANN) :
    (parallelNet₂ Φ₁ Φ₂).length = max Φ₁.length Φ₂.length := by
  simp [parallelNet₂, length_extendLayers _ (le_max_left Φ₁.length Φ₂.length)]

/-- Coordinatewise ReLU realization of `parallelNet₂ Φ₁ Φ₂` on `Fin.append x₁ x₂`. -/
theorem realize_parallelNet₂ (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (x₁ : Fin Φ₁.inDim → ℝ) (x₂ : Fin Φ₂.inDim → ℝ) :
    (parallelNet₂ Φ₁ Φ₂).realize NeuralNetwork.relu
      (NeuralNetwork.castVec (inDim_parallelNet₂ Φ₁ Φ₂) (Fin.append x₁ x₂)) =
      NeuralNetwork.castVec (outDim_parallelNet₂ Φ₁ Φ₂)
        (Fin.append (Φ₁.realize NeuralNetwork.relu x₁)
          (Φ₂.realize NeuralNetwork.relu x₂)) := by
  let L := max Φ₁.length Φ₂.length
  let E₁ := extendLayers Φ₁ L
  let E₂ := extendLayers Φ₂ L
  have hlen : E₁.length = E₂.length := by
    rw [length_extendLayers _ (le_max_left _ _), length_extendLayers _ (le_max_right _ _)]
  have hin_eq : NeuralNetwork.castVec (inDim_parallelNet₂ Φ₁ Φ₂) (Fin.append x₁ x₂) =
      Fin.append (NeuralNetwork.castVec (inDim_extendLayers Φ₁ L) x₁)
        (NeuralNetwork.castVec (inDim_extendLayers Φ₂ L) x₂) := by
    ext idx
    change Fin.append x₁ x₂ (idx.cast (inDim_parallelNet₂ Φ₁ Φ₂)) =
      Fin.append (NeuralNetwork.castVec (inDim_extendLayers Φ₁ L) x₁)
        (NeuralNetwork.castVec (inDim_extendLayers Φ₂ L) x₂) idx
    cases idx using Fin.addCases with
    | left i₁ =>
      have h : (Fin.castAdd E₂.inDim i₁).cast (inDim_parallelNet₂ Φ₁ Φ₂) =
          Fin.castAdd Φ₂.inDim (i₁.cast (inDim_extendLayers Φ₁ L)) := Fin.ext rfl
      rw [h, Fin.append_left, Fin.append_left]; rfl
    | right i₂ =>
      have h : (Fin.natAdd E₁.inDim i₂).cast (inDim_parallelNet₂ Φ₁ Φ₂) =
          Fin.natAdd Φ₁.inDim (i₂.cast (inDim_extendLayers Φ₂ L)) := by
        apply Fin.ext
        change (E₁.inDim + i₂.val) = Φ₁.inDim + i₂.val
        rw [inDim_extendLayers]
      rw [h, Fin.append_right, Fin.append_right]; rfl
  change (E₁.parallel₂ E₂ hlen).realize NeuralNetwork.relu _ = _
  rw [hin_eq, NeuralNetwork.ANN.realize_parallel₂, realize_extendLayers, realize_extendLayers]
  ext idx
  change Fin.append
      (NeuralNetwork.castVec (outDim_extendLayers Φ₁ L) (Φ₁.realize NeuralNetwork.relu x₁))
      (NeuralNetwork.castVec (outDim_extendLayers Φ₂ L) (Φ₂.realize NeuralNetwork.relu x₂))
      idx =
    Fin.append (Φ₁.realize NeuralNetwork.relu x₁) (Φ₂.realize NeuralNetwork.relu x₂)
      (idx.cast (outDim_parallelNet₂ Φ₁ Φ₂))
  cases idx using Fin.addCases with
  | left j₁ =>
    have h : (Fin.castAdd E₂.outDim j₁).cast (outDim_parallelNet₂ Φ₁ Φ₂) =
        Fin.castAdd Φ₂.outDim (j₁.cast (outDim_extendLayers Φ₁ L)) := Fin.ext rfl
    rw [h, Fin.append_left, Fin.append_left]; rfl
  | right j₂ =>
    have h : (Fin.natAdd E₁.outDim j₂).cast (outDim_parallelNet₂ Φ₁ Φ₂) =
        Fin.natAdd Φ₁.outDim (j₂.cast (outDim_extendLayers Φ₂ L)) := by
      apply Fin.ext
      change (E₁.outDim + j₂.val) = Φ₁.outDim + j₂.val
      rw [outDim_extendLayers]
    rw [h, Fin.append_right, Fin.append_right]; rfl

/-- Euclidean ReLU realization of `parallelNet₂ Φ₁ Φ₂` on appended inputs. -/
theorem realizeReluAt_parallelNet₂ (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (x₁ : EuclideanSpace ℝ (Fin Φ₁.inDim)) (x₂ : EuclideanSpace ℝ (Fin Φ₂.inDim)) :
    realizeReluAt (parallelNet₂ Φ₁ Φ₂) (inDim_parallelNet₂ Φ₁ Φ₂) (outDim_parallelNet₂ Φ₁ Φ₂)
      (WithLp.toLp 2 (Fin.append x₁.ofLp x₂.ofLp)) =
      WithLp.toLp 2 (Fin.append (realizeRelu Φ₁ x₁).ofLp (realizeRelu Φ₂ x₂).ofLp) := by
  apply PiLp.ext; intro idx
  change ((parallelNet₂ Φ₁ Φ₂).realizeAt NeuralNetwork.relu (inDim_parallelNet₂ Φ₁ Φ₂)
    (outDim_parallelNet₂ Φ₁ Φ₂) (Fin.append x₁.ofLp x₂.ofLp)) idx = _
  rw [NeuralNetwork.ANN.realizeAt_def, realize_parallelNet₂]
  simp

/-- Layerwise $\ell_0$ count of `parallelNet₂ Φ₁ Φ₂` is the sum of the extended branches. -/
theorem nnzLayer_parallelNet₂ (Φ₁ Φ₂ : NeuralNetwork.ANN) (i : ℕ) :
    nnzLayer (parallelNet₂ Φ₁ Φ₂) i =
      nnzLayer (extendLayers Φ₁ (max Φ₁.length Φ₂.length)) i +
        nnzLayer (extendLayers Φ₂ (max Φ₁.length Φ₂.length)) i :=
  nnzLayer_chain_parallel₂ _ _ _ i

/-- Total $\ell_0$ count of `parallelNet₂ Φ₁ Φ₂` is the sum of the extended branches. -/
theorem nnzCount_parallelNet₂_eq_add (Φ₁ Φ₂ : NeuralNetwork.ANN) :
    nnzCount (parallelNet₂ Φ₁ Φ₂) =
      nnzCount (extendLayers Φ₁ (max Φ₁.length Φ₂.length)) +
        nnzCount (extendLayers Φ₂ (max Φ₁.length Φ₂.length)) := by
  rw [nnzCount_def, nnzCount_def, nnzCount_def, length_parallelNet₂,
    length_extendLayers _ (le_max_left _ _),
    length_extendLayers _ (le_max_right _ _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ nnzLayer_parallelNet₂ Φ₁ Φ₂ i

/-- **Sharp binary parallelization $\ell_0$ bound**: at most the shorter branch is extended. -/
theorem nnzCount_parallelNet₂_sharp_le (Φ₁ Φ₂ : NeuralNetwork.ANN) :
    nnzCount (parallelNet₂ Φ₁ Φ₂) ≤
      nnzCount Φ₁ + nnzLayer Φ₁ (Φ₁.length - 1) +
        nnzCount Φ₂ + nnzLayer Φ₂ (Φ₂.length - 1) +
        4 * (Φ₁.outDim + Φ₂.outDim) * max Φ₁.length Φ₂.length := by
  rw [nnzCount_parallelNet₂_eq_add]
  have hb₁ : nnzCount (extendLayers Φ₁ (max Φ₁.length Φ₂.length)) ≤
      nnzCount Φ₁ + nnzLayer Φ₁ (Φ₁.length - 1) +
        4 * Φ₁.outDim * max Φ₁.length Φ₂.length := by
    rcases eq_or_lt_of_le (le_max_left Φ₁.length Φ₂.length) with h | hlt
    · rw [extendLayers_of_eq Φ₁ h]; omega
    · exact (nnzCount_extendLayers_of_lt_le Φ₁ hlt).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  have hb₂ : nnzCount (extendLayers Φ₂ (max Φ₁.length Φ₂.length)) ≤
      nnzCount Φ₂ + nnzLayer Φ₂ (Φ₂.length - 1) +
        4 * Φ₂.outDim * max Φ₁.length Φ₂.length := by
    rcases eq_or_lt_of_le (le_max_right Φ₁.length Φ₂.length) with h | hlt
    · rw [extendLayers_of_eq Φ₂ h]; omega
    · exact (nnzCount_extendLayers_of_lt_le Φ₂ hlt).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  linarith

/-- Linear $\ell_0$ bound for binary parallelization `parallelNet₂ Φ₁ Φ₂`. -/
theorem nnzCount_parallelNet₂_le (Φ₁ Φ₂ : NeuralNetwork.ANN) :
    nnzCount (parallelNet₂ Φ₁ Φ₂) ≤
      2 * (nnzCount Φ₁ + nnzCount Φ₂) +
        4 * (Φ₁.outDim + Φ₂.outDim) * max Φ₁.length Φ₂.length := by
  have h₁ : nnzLayer Φ₁ (Φ₁.length - 1) ≤ nnzCount Φ₁ :=
    Finset.single_le_sum (f := nnzLayer Φ₁) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.sub_lt Φ₁.one_le_length Nat.zero_lt_one))
  have h₂ : nnzLayer Φ₂ (Φ₂.length - 1) ≤ nnzCount Φ₂ :=
    Finset.single_le_sum (f := nnzLayer Φ₂) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.sub_lt Φ₂.one_le_length Nat.zero_lt_one))
  linarith [nnzCount_parallelNet₂_sharp_le Φ₁ Φ₂]

/-- Equal-depth binary parallelization preserves layerwise $\ell_0$ counts additively. -/
theorem nnzLayer_parallelNet₂_of_length_eq {Φ₁ Φ₂ : NeuralNetwork.ANN}
    (hL : Φ₁.length = Φ₂.length) (i : ℕ) :
    nnzLayer (parallelNet₂ Φ₁ Φ₂) i = nnzLayer Φ₁ i + nnzLayer Φ₂ i := by
  rw [nnzLayer_parallelNet₂, extendLayers_of_eq Φ₁ (by simp [hL]),
    extendLayers_of_eq Φ₂ (by simp [hL])]

/-- Equal-depth binary parallelization preserves total $\ell_0$ counts additively. -/
theorem nnzCount_parallelNet₂_of_length_eq {Φ₁ Φ₂ : NeuralNetwork.ANN}
    (hL : Φ₁.length = Φ₂.length) :
    nnzCount (parallelNet₂ Φ₁ Φ₂) = nnzCount Φ₁ + nnzCount Φ₂ := by
  rw [nnzCount_parallelNet₂_eq_add, extendLayers_of_eq Φ₁ (by simp [hL]),
    extendLayers_of_eq Φ₂ (by simp [hL])]

end Papers.arxiv_2404_06834
