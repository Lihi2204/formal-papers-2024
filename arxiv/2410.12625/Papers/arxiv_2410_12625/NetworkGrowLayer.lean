module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Ureña, "Activation functions
   enabling the addition of neurons and layers without altering outcomes", arXiv:2410.12625,
   https://arxiv.org/abs/2410.12625, DOI: https://doi.org/10.1016/j.cam.2025.116730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12625.NetworkChain
public import Papers.arxiv_2410_12625.NeuronSubdivision

/-!
# Algorithm 1: Widening an Existing Hidden Layer by Splitting Neurons

This module formalizes Algorithm 1 of Appendix A in
*Activation functions enabling the addition of neurons and layers without altering outcomes*
(`arXiv:2410.12625`), proving that splitting an arbitrary subset `Ω : Finset (Fin (nHat j.succ))`
of neurons in an interior hidden layer `j.succ` (`j.val + 1 < m_L`) into `A` subunits each via
`growLayerWidth` and `growLayerParams` preserves end-to-end multilayer perceptron evaluation
(`evalChain_growLayer`) and `MLPSpec.realize` (`mlpspec_realize_growLayer`).

## Main declarations

- `Papers.arxiv_2410_12625.growLayerWidth`, `Papers.arxiv_2410_12625.growLayerParams`,
  `Papers.arxiv_2410_12625.evalChain_growLayer_apply`,
  `Papers.arxiv_2410_12625.evalChain_growLayer`, `Papers.arxiv_2410_12625.growLayerSpec`,
  `Papers.arxiv_2410_12625.mlpspec_realize_growLayer`.

## Source correspondence

From `refinable_NN.tex` (`arXiv:2410.12625`):
- Appendix A (`\label{alg_grow_layer}`, lines 739–780): `growLayerWidth`, `growLayerParams`,
  `evalChain_growLayer`, `growLayerSpec`, `mlpspec_realize_growLayer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_12625

open Matrix TauCeti.Neuromanifold

section Reindex

private def reindexLayerParam {n₀ n₁ m₀ m₁ : ℕ} (h₀ : m₀ = n₀) (h₁ : m₁ = n₁)
    (p : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)) :
    Matrix (Fin m₁) (Fin m₀) ℝ × (Fin m₁ → ℝ) :=
  (p.1.submatrix (Fin.cast h₁) (Fin.cast h₀), p.2 ∘ Fin.cast h₁)

private lemma layerOp_reindexLayerParam {n₀ n₁ m₀ m₁ : ℕ} (h₀ : m₀ = n₀) (h₁ : m₁ = n₁)
    (σ : ℝ → ℝ) (p : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ))
    {x' : Fin m₀ → ℝ} {x : Fin n₀ → ℝ} (hx : ∀ i : Fin m₀, x' i = x (Fin.cast h₀ i))
    (r : Fin m₁) : layerOp σ (reindexLayerParam h₀ h₁ p).1 (reindexLayerParam h₀ h₁ p).2 x' r =
      layerOp σ p.1 p.2 x (Fin.cast h₁ r) := by
  subst h₀; subst h₁; rw [show x' = x from funext hx]; rfl

end Reindex

/-! ### Widening an Existing Hidden Layer by Splitting Neurons -/

section GrowLayer

variable {m_L A : ℕ}

/-- Updated width tuple obtained by splitting the neuron subset `Ω : Finset (Fin (nHat j.succ))`
in interior hidden layer `j.succ` (`j.val + 1 < m_L`) into `A` subunits each, updating the width
at `j.succ` to `splitSubsetWidth (nHat j.succ) A Ω` and preserving all other layer widths. -/
@[expose] def growLayerWidth (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (hj : j.val + 1 < m_L)
    (A : ℕ) (Ω : Finset (Fin (nHat j.succ))) (i : Fin (m_L + 1)) : ℕ :=
  if i = (⟨j.val + 1, hj⟩ : Fin m_L).castSucc then splitSubsetWidth (nHat j.succ) A Ω else nHat i

theorem growLayerWidth_def (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (hj : j.val + 1 < m_L)
    (A : ℕ) (Ω : Finset (Fin (nHat j.succ))) (i : Fin (m_L + 1)) : growLayerWidth nHat j hj A Ω i =
      if i = (⟨j.val + 1, hj⟩ : Fin m_L).castSucc then splitSubsetWidth (nHat j.succ) A Ω
      else nHat i := rfl

@[simp, grind =] theorem growLayerWidth_succ_self (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (hj : j.val + 1 < m_L) (A : ℕ) (Ω : Finset (Fin (nHat j.succ))) :
    growLayerWidth nHat j hj A Ω j.succ = splitSubsetWidth (nHat j.succ) A Ω := by
  have heq : j.succ = (⟨j.val + 1, hj⟩ : Fin m_L).castSucc := rfl; simp [growLayerWidth_def, heq]

@[simp, grind =] theorem growLayerWidth_of_ne (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (hj : j.val + 1 < m_L) (A : ℕ) (Ω : Finset (Fin (nHat j.succ)))
    {i : Fin (m_L + 1)} (hi : i ≠ j.succ) : growLayerWidth nHat j hj A Ω i = nHat i := by
  rw [growLayerWidth_def]; split_ifs with h; exacts [absurd h hi, rfl]

/-- Input width `0` is definitionally preserved by `growLayerWidth`. -/
theorem growLayerWidth_zero (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (hj : j.val + 1 < m_L)
    (A : ℕ) (Ω : Finset (Fin (nHat j.succ))) : growLayerWidth nHat j hj A Ω 0 = nHat 0 := rfl

@[simp, grind =] theorem growLayerWidth_last (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (hj : j.val + 1 < m_L) (A : ℕ) (Ω : Finset (Fin (nHat j.succ))) :
    growLayerWidth nHat j hj A Ω (Fin.last m_L) = nHat (Fin.last m_L) :=
  growLayerWidth_of_ne nHat j hj A Ω (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)

/-- Updated parameter family for `growLayerWidth nHat j hj A Ω`: replaces incoming layer `j` by
`(splitSubsetWeight0 A Ω (θ j).1, splitSubsetBias0 A Ω τ (θ j).2)`, replaces outgoing layer
`⟨j.val + 1, hj⟩` by `(splitSubsetWeight1 Ω a (θ ⟨j.val + 1, hj⟩).1, (θ ⟨j.val + 1, hj⟩).2)`, and
preserves all other layers. -/
def growLayerParams (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (hj : j.val + 1 < m_L)
    (τ : ℝ) (a : Fin A → ℝ) (Ω : Finset (Fin (nHat j.succ)))
    (θ : ChainParams nHat) : ChainParams (growLayerWidth nHat j hj A Ω) := fun r ↦
  if hr0 : r = j then
    reindexLayerParam
      (by
        rw [hr0]; exact growLayerWidth_of_ne nHat j hj A Ω
          (by intro h; have hv := congrArg Fin.val h; simp at hv))
      (by rw [hr0]; exact growLayerWidth_succ_self nHat j hj A Ω)
      (splitSubsetWeight0 A Ω (θ j).1, splitSubsetBias0 A Ω τ (θ j).2)
  else if hr1 : r = ⟨j.val + 1, hj⟩ then
    reindexLayerParam
      (by rw [hr1]; exact growLayerWidth_succ_self nHat j hj A Ω)
      (by
        rw [hr1]; exact growLayerWidth_of_ne nHat j hj A Ω
          (by intro h; have hv := congrArg Fin.val h; simp at hv))
      (splitSubsetWeight1 Ω a (θ ⟨j.val + 1, hj⟩).1, (θ ⟨j.val + 1, hj⟩).2)
  else
    reindexLayerParam
      (growLayerWidth_of_ne nHat j hj A Ω (fun h ↦ hr1 (Fin.ext (by
        have hv := congrArg Fin.val h; simpa using hv))))
      (growLayerWidth_of_ne nHat j hj A Ω (fun h ↦ hr0 (Fin.succ_inj.mp h))) (θ r)

@[simp, grind =] theorem growLayerParams_fst_self_apply (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (hj : j.val + 1 < m_L) (τ : ℝ) (a : Fin A → ℝ) (Ω : Finset (Fin (nHat j.succ)))
    (θ : ChainParams nHat) (u : Fin (growLayerWidth nHat j hj A Ω j.succ))
    (v : Fin (growLayerWidth nHat j hj A Ω j.castSucc)) :
    (growLayerParams nHat j hj τ a Ω θ j).1 u v =
      splitSubsetWeight0 A Ω (θ j).1 (Fin.cast (growLayerWidth_succ_self nHat j hj A Ω) u)
        (Fin.cast (growLayerWidth_of_ne nHat j hj A Ω
          (by intro h; have hv := congrArg Fin.val h; simp at hv)) v) := by
  simp [growLayerParams, reindexLayerParam]

@[simp, grind =] theorem growLayerParams_snd_self_apply (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (hj : j.val + 1 < m_L) (τ : ℝ) (a : Fin A → ℝ) (Ω : Finset (Fin (nHat j.succ)))
    (θ : ChainParams nHat) (u : Fin (growLayerWidth nHat j hj A Ω j.succ)) :
    (growLayerParams nHat j hj τ a Ω θ j).2 u =
      splitSubsetBias0 A Ω τ (θ j).2 (Fin.cast (growLayerWidth_succ_self nHat j hj A Ω) u) := by
  simp [growLayerParams, reindexLayerParam]

@[simp, grind =] theorem growLayerParams_fst_next_apply (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (hj : j.val + 1 < m_L) (τ : ℝ) (a : Fin A → ℝ) (Ω : Finset (Fin (nHat j.succ)))
    (θ : ChainParams nHat) (u : Fin (growLayerWidth nHat j hj A Ω (⟨j.val + 1, hj⟩ : Fin m_L).succ))
    (v : Fin (growLayerWidth nHat j hj A Ω (⟨j.val + 1, hj⟩ : Fin m_L).castSucc)) :
    (growLayerParams nHat j hj τ a Ω θ ⟨j.val + 1, hj⟩).1 u v =
      splitSubsetWeight1 Ω a (θ ⟨j.val + 1, hj⟩).1
        (Fin.cast (growLayerWidth_of_ne nHat j hj A Ω
          (by intro h; have hv := congrArg Fin.val h; simp at hv)) u)
        (Fin.cast (growLayerWidth_succ_self nHat j hj A Ω) v) := by
  have hne : (⟨j.val + 1, hj⟩ : Fin m_L) ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  simp [growLayerParams, reindexLayerParam, hne]

@[simp, grind =] theorem growLayerParams_snd_next_apply (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (hj : j.val + 1 < m_L) (τ : ℝ) (a : Fin A → ℝ) (Ω : Finset (Fin (nHat j.succ)))
    (θ : ChainParams nHat)
    (u : Fin (growLayerWidth nHat j hj A Ω (⟨j.val + 1, hj⟩ : Fin m_L).succ)) :
    (growLayerParams nHat j hj τ a Ω θ ⟨j.val + 1, hj⟩).2 u =
      (θ ⟨j.val + 1, hj⟩).2 (Fin.cast (growLayerWidth_of_ne nHat j hj A Ω
        (by intro h; have hv := congrArg Fin.val h; simp at hv)) u) := by
  have hne : (⟨j.val + 1, hj⟩ : Fin m_L) ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  simp [growLayerParams, reindexLayerParam, hne]

private lemma evalChainPrefix_growLayer_of_ne (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (hj : j.val + 1 < m_L) {τ : ℝ} {a : Fin A → ℝ}
    (hσ : IsRefinableWith (σ j) A τ a) (Ω : Finset (Fin (nHat j.succ))) (x : Fin (nHat 0) → ℝ) :
    ∀ (n : ℕ) (k : Fin (m_L + 1)), k.val = n → (hk : k ≠ j.succ) →
      ∀ (i : Fin (growLayerWidth nHat j hj A Ω k)),
        evalChainPrefix (growLayerWidth nHat j hj A Ω) σ
            (growLayerParams nHat j hj τ a Ω θ) x k i =
          evalChainPrefix nHat σ θ x k (Fin.cast (growLayerWidth_of_ne nHat j hj A Ω hk) i) := by
  let w := growLayerWidth nHat j hj A Ω
  let θ' := growLayerParams nHat j hj τ a Ω θ
  let x₀ : Fin (w 0) → ℝ := x
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hn hk i
    change evalChainPrefix w σ θ' x₀ k i =
      evalChainPrefix nHat σ θ x k (Fin.cast (growLayerWidth_of_ne nHat j hj A Ω hk) i)
    cases k using Fin.cases with
    | zero =>
      simp only [evalChainPrefix_zero]
      exact congrArg x (Fin.ext rfl)
    | succ r =>
      subst hn
      have hr0 : r ≠ j := fun h ↦ hk (congrArg Fin.succ h)
      by_cases hr1 : r = ⟨j.val + 1, hj⟩
      · let j' : Fin m_L := ⟨j.val + 1, hj⟩
        have hj_ne : j.castSucc ≠ j.succ := fun h ↦ by have hv := congrArg Fin.val h; simp at hv
        have hj_lt : j.castSucc.val < r.succ.val := by
          have hv := congrArg Fin.val hr1; dsimp [j'] at hv; simp [hv]
        have hprev := ih j.castSucc.val hj_lt j.castSucc rfl hj_ne
        have hmid : ∀ v : Fin (w j.succ),
            evalChainPrefix w σ θ' x₀ j.succ v =
              layerOp (σ j) (splitSubsetWeight0 A Ω (θ j).1) (splitSubsetBias0 A Ω τ (θ j).2)
                (evalChainPrefix nHat σ θ x j.castSucc)
                (Fin.cast (growLayerWidth_succ_self nHat j hj A Ω) v) := fun v ↦ by
          have hp0 : θ' j = reindexLayerParam (growLayerWidth_of_ne nHat j hj A Ω hj_ne)
              (growLayerWidth_succ_self nHat j hj A Ω)
              (splitSubsetWeight0 A Ω (θ j).1, splitSubsetBias0 A Ω τ (θ j).2) := by
            simp [θ', growLayerParams]
          rw [evalChainPrefix_succ, hp0]; exact layerOp_reindexLayerParam _ _ (σ j) _ hprev v
        cases hr1
        have hj'_ne_j : j' ≠ j := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j'] at hv; omega
        have hj'_succ_ne : j'.succ ≠ j.succ := fun h ↦ hj'_ne_j (Fin.succ_inj.mp h)
        have hparam1 : θ' j' = reindexLayerParam (growLayerWidth_succ_self nHat j hj A Ω)
            (growLayerWidth_of_ne nHat j hj A Ω hj'_succ_ne)
            (splitSubsetWeight1 Ω a (θ j').1, (θ j').2) := by
          simp [θ', growLayerParams, j', hj'_ne_j]
        have hstep := layerOp_reindexLayerParam (growLayerWidth_succ_self nHat j hj A Ω)
          (growLayerWidth_of_ne nHat j hj A Ω hj'_succ_ne) (σ j')
          (splitSubsetWeight1 Ω a (θ j').1, (θ j').2)
          (x' := evalChainPrefix w σ θ' x₀ j'.castSucc) (fun v ↦ hmid v) i
        have hcomp := congrFun
          (congrFun (layerOp_comp_splitSubset (σ₁ := σ j') Ω hσ
            (θ j).1 (θ j').1 (θ j).2 (θ j').2).symm (evalChainPrefix nHat σ θ x j.castSucc))
          (Fin.cast (growLayerWidth_of_ne nHat j hj A Ω hj'_succ_ne) i)
        rw [evalChainPrefix_succ, evalChainPrefix_succ,
          show evalChainPrefix nHat σ θ x j'.castSucc = evalChainPrefix nHat σ θ x j.succ from rfl,
          evalChainPrefix_succ]
        exact (congrArg (fun p ↦ layerOp (σ j') p.1 p.2 (evalChainPrefix w σ θ' x₀ j'.castSucc) i)
          hparam1).trans (hstep.trans hcomp)
      · have hrc_ne : r.castSucc ≠ j.succ := fun h ↦ hr1 (Fin.ext (by
          have hv := congrArg Fin.val h; simpa using hv))
        have hprev := ih r.castSucc.val (Nat.lt_succ_self r.val) r.castSucc rfl hrc_ne
        have hparam : θ' r = reindexLayerParam (growLayerWidth_of_ne nHat j hj A Ω hrc_ne)
            (growLayerWidth_of_ne nHat j hj A Ω hk) (θ r) := by simp [θ', growLayerParams, hr0, hr1]
        rw [evalChainPrefix_succ, evalChainPrefix_succ, hparam]
        exact layerOp_reindexLayerParam _ _ (σ r) (θ r) hprev i

/-- Coordinatewise evaluation of a multilayer perceptron after splitting neuron subset `Ω` in
interior hidden layer `j.succ` (`j.val + 1 < m_L`) equals the original network evaluation. -/
theorem evalChain_growLayer_apply (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (hj : j.val + 1 < m_L)
    {τ : ℝ} {a : Fin A → ℝ} (hσ : IsRefinableWith (σ j) A τ a)
    (Ω : Finset (Fin (nHat j.succ))) (x : Fin (nHat 0) → ℝ)
    (r : Fin (growLayerWidth nHat j hj A Ω (Fin.last m_L))) :
    evalChain (growLayerWidth nHat j hj A Ω) σ (growLayerParams nHat j hj τ a Ω θ) x r =
      evalChain nHat σ θ x (Fin.cast (growLayerWidth_last nHat j hj A Ω) r) := by
  let w := growLayerWidth nHat j hj A Ω
  let x₀ : Fin (w 0) → ℝ := x
  change evalChain w σ (growLayerParams nHat j hj τ a Ω θ) x₀ r =
    evalChain nHat σ θ x (Fin.cast (growLayerWidth_last nHat j hj A Ω) r)
  rw [← evalChainPrefix_last_eq_evalChain, ← evalChainPrefix_last_eq_evalChain]
  exact evalChainPrefix_growLayer_of_ne nHat σ θ j hj hσ Ω x m_L (Fin.last m_L) rfl
    (by intro h; have hv := congrArg Fin.val h; simp at hv; omega) r

/-- Splitting any subset `Ω` of neurons in interior hidden layer `j.succ` (`j.val + 1 < m_L`) into
`A` subunits via `growLayerWidth` and `growLayerParams` preserves the end-to-end multilayer
perceptron map identically whenever `IsRefinableWith (σ j) A τ a`. -/
theorem evalChain_growLayer (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (hj : j.val + 1 < m_L)
    {τ : ℝ} {a : Fin A → ℝ} (hσ : IsRefinableWith (σ j) A τ a)
    (Ω : Finset (Fin (nHat j.succ))) :
    (fun v ↦ v ∘ Fin.cast (growLayerWidth_last nHat j hj A Ω).symm) ∘
        evalChain (growLayerWidth nHat j hj A Ω) σ (growLayerParams nHat j hj τ a Ω θ) =
      evalChain nHat σ θ := by
  funext x r; let x' : Fin (nHat 0) → ℝ := x
  exact (evalChain_growLayer_apply nHat σ θ j hj hσ Ω x'
    (Fin.cast (growLayerWidth_last nHat j hj A Ω).symm r)).trans
    (congrArg (evalChain nHat σ θ x') (Fin.ext rfl))

/-- Multilayer perceptron specification obtained from `spec : MLPSpec ℝ m_L` by splitting neuron
subset `Ω` in hidden layer `j.succ` (`j.val + 1 < m_L`) into `A` subunits. -/
@[expose] def growLayerSpec (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L) (j : Fin m_L)
    (hj : j.val + 1 < m_L) (A : ℕ) (Ω : Finset (Fin (spec.width j.succ))) :
    TauCeti.Neuromanifold.MLPSpec ℝ m_L where
  width := growLayerWidth spec.width j hj A Ω
  activation := spec.activation

@[simp, grind =] theorem growLayerSpec_width (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (j : Fin m_L) (hj : j.val + 1 < m_L) (A : ℕ) (Ω : Finset (Fin (spec.width j.succ))) :
    (growLayerSpec spec j hj A Ω).width = growLayerWidth spec.width j hj A Ω := rfl

@[simp, grind =] theorem growLayerSpec_activation (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (j : Fin m_L) (hj : j.val + 1 < m_L) (A : ℕ) (Ω : Finset (Fin (spec.width j.succ))) :
    (growLayerSpec spec j hj A Ω).activation = spec.activation := rfl

@[simp, grind =] theorem growLayerSpec_layerActivation (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (j : Fin m_L) (hj : j.val + 1 < m_L) (A : ℕ) (Ω : Finset (Fin (spec.width j.succ))) :
    (growLayerSpec spec j hj A Ω).layerActivation = spec.layerActivation := by
  funext i; by_cases hi : i.val + 1 < m_L
  · rw [(growLayerSpec spec j hj A Ω).layerActivation_of_lt i hi, spec.layerActivation_of_lt i hi]
    rfl
  · rw [(growLayerSpec spec j hj A Ω).layerActivation_of_val_add_one_eq i (by omega),
      spec.layerActivation_of_val_add_one_eq i (by omega)]

/-- Specialization of `evalChain_growLayer` to `TauCeti.Neuromanifold.MLPSpec.realize`: splitting
neuron subset `Ω` in hidden layer `j.succ` (`j.val + 1 < m_L`) preserves `spec.realize θ`. -/
theorem mlpspec_realize_growLayer (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (θ : spec.Parameters) (j : Fin m_L) (hj : j.val + 1 < m_L)
    {τ : ℝ} {a : Fin A → ℝ} (hσ : IsRefinableWith (spec.activation ⟨j.val, by omega⟩) A τ a)
    (Ω : Finset (Fin (spec.width j.succ))) :
    (fun v ↦ v ∘ Fin.cast (growLayerWidth_last spec.width j hj A Ω).symm) ∘
        (growLayerSpec spec j hj A Ω).realize (growLayerParams spec.width j hj τ a Ω θ) =
      spec.realize θ := by
  have hlayer : IsRefinableWith (spec.layerActivation j) A τ a := by
    rwa [spec.layerActivation_of_lt j hj]
  let spec' := growLayerSpec spec j hj A Ω
  let θ' : spec'.Parameters := growLayerParams spec.width j hj τ a Ω θ
  change (fun v ↦ v ∘ Fin.cast (growLayerWidth_last spec.width j hj A Ω).symm) ∘
    spec'.realize θ' = spec.realize θ
  rw [mlpspec_realize_eq_evalChain spec' θ', mlpspec_realize_eq_evalChain spec θ,
    growLayerSpec_layerActivation]
  exact evalChain_growLayer spec.width spec.layerActivation θ j hj hlayer Ω

end GrowLayer

end Papers.arxiv_2410_12625
