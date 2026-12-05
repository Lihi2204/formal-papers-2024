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

public import Papers.arxiv_2410_12625.Basic
public import TauCeti.Geometry.Neuromanifold.Chain
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Multilayer Perceptron Chains and Prefix Evaluation

This module formalizes multilayer perceptron layer chains over `TauCeti.Neuromanifold.chain` and
`TauCeti.Neuromanifold.MLPSpec`, matching the network notation of Appendix A in
*Activation functions enabling the addition of neurons and layers without altering outcomes*
(`arXiv:2410.12625`):
1. Parameter families `ChainParams nHat` and end-to-end network evaluation `evalChain nHat σ θ`.
2. Layerwise forward prefix evaluation `evalChainPrefix nHat σ θ x k`, continuity under continuous
   layer activations (`continuous_evalChainPrefix`), and exact agreement with `MLPSpec.evalPrefix`
   and `MLPSpec.realize`.

## Main declarations

- `Papers.arxiv_2410_12625.ChainParams`, `Papers.arxiv_2410_12625.evalChain`,
  `Papers.arxiv_2410_12625.evalChain_zero`, `Papers.arxiv_2410_12625.evalChain_succ`,
  `Papers.arxiv_2410_12625.evalChain_succ_last`.
- `Papers.arxiv_2410_12625.evalChainPrefix`,
  `Papers.arxiv_2410_12625.evalChainPrefix_last_eq_evalChain`,
  `Papers.arxiv_2410_12625.continuous_evalChainPrefix`.
- `Papers.arxiv_2410_12625.mlpspec_evalPrefix_eq_evalChainPrefix`,
  `Papers.arxiv_2410_12625.mlpspec_realize_eq_evalChain`.

## Source correspondence

From `refinable_NN.tex` (`arXiv:2410.12625`):
- Appendix A (`\label{algorithms}`, lines 729–736): `ChainParams`, `evalChain`, `evalChainPrefix`,
  `mlpspec_evalPrefix_eq_evalChainPrefix`, `mlpspec_realize_eq_evalChain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_12625

open Matrix TauCeti.Neuromanifold

/-! ### Multilayer Perceptron Chains and `MLPSpec` Realization Bridge -/

section Chain

variable {m_L : ℕ}

/-- Affine parameter family of an `m_L`-layer multilayer perceptron with layer widths
`nHat : Fin (m_L + 1) → ℕ`, assigning to each layer index `j : Fin m_L` a weight matrix in
`ℝ^{nHat (j + 1) × nHat j}` and a bias vector in `ℝ^{nHat (j + 1)}`. -/
abbrev ChainParams (nHat : Fin (m_L + 1) → ℕ) : Type :=
  (j : Fin m_L) → Matrix (Fin (nHat j.succ)) (Fin (nHat j.castSucc)) ℝ × (Fin (nHat j.succ) → ℝ)

/-- End-to-end evaluation of an `m_L`-layer multilayer perceptron with layer widths `nHat`,
layerwise scalar activations `σ : Fin m_L → ℝ → ℝ`, and affine parameters `θ : ChainParams nHat`,
defined directly via `TauCeti.Neuromanifold.chain` of `layerOp`. -/
def evalChain (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ) (θ : ChainParams nHat) :
    (Fin (nHat 0) → ℝ) → (Fin (nHat (Fin.last m_L)) → ℝ) :=
  TauCeti.Neuromanifold.chain (X := fun i ↦ Fin (nHat i) → ℝ) (fun j p ↦ layerOp (σ j) p.1 p.2) θ

theorem evalChain_def (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ) (θ : ChainParams nHat) :
    evalChain nHat σ θ = TauCeti.Neuromanifold.chain (X := fun i ↦ Fin (nHat i) → ℝ)
      (fun j p ↦ layerOp (σ j) p.1 p.2) θ := by rfl

@[simp, grind =] theorem evalChain_zero (nHat : Fin 1 → ℕ) (σ : Fin 0 → ℝ → ℝ)
    (θ : ChainParams nHat) : evalChain nHat σ θ = id := by
  rw [evalChain_def]; exact TauCeti.Neuromanifold.chain_zero _ _

@[simp, grind =] theorem evalChain_succ (nHat : Fin (m_L + 2) → ℕ) (σ : Fin (m_L + 1) → ℝ → ℝ)
    (θ : ChainParams nHat) : evalChain nHat σ θ =
      evalChain (fun i ↦ nHat i.succ) (fun j ↦ σ j.succ) (fun j ↦ θ j.succ) ∘
        layerOp (σ 0) (θ 0).1 (θ 0).2 := by
  rw [evalChain_def, evalChain_def]; exact TauCeti.Neuromanifold.chain_succ _ _

/-- Factoring the final layer operator off `evalChain` on a positive-depth chain. -/
theorem evalChain_succ_last (nHat : Fin (m_L + 2) → ℕ) (σ : Fin (m_L + 1) → ℝ → ℝ)
    (θ : ChainParams nHat) : evalChain nHat σ θ =
      layerOp (σ (Fin.last m_L)) (θ (Fin.last m_L)).1 (θ (Fin.last m_L)).2 ∘
        evalChain (fun i ↦ nHat i.castSucc) (fun j ↦ σ j.castSucc) (fun j ↦ θ j.castSucc) := by
  rw [evalChain_def, evalChain_def]; exact TauCeti.Neuromanifold.chain_succ_last _ _

/-- Layerwise prefix evaluation of an `m_L`-layer multilayer perceptron at input `x` up to layer
index `k : Fin (m_L + 1)`, defined recursively by `h₀ = x` and
`h_{j+1} = layerOp (σ j) (θ j).1 (θ j).2 h_j`. -/
def evalChainPrefix (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ) (θ : ChainParams nHat)
    (x : Fin (nHat 0) → ℝ) : (k : Fin (m_L + 1)) → Fin (nHat k) → ℝ :=
  Fin.induction x fun j h ↦ layerOp (σ j) (θ j).1 (θ j).2 h

theorem evalChainPrefix_def (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (x : Fin (nHat 0) → ℝ) :
    evalChainPrefix nHat σ θ x = Fin.induction x fun j h ↦ layerOp (σ j) (θ j).1 (θ j).2 h := by
  rfl

@[simp, grind =] theorem evalChainPrefix_zero (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (x : Fin (nHat 0) → ℝ) : evalChainPrefix nHat σ θ x 0 = x :=
  Fin.induction_zero ..

@[simp, grind =] theorem evalChainPrefix_succ (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (x : Fin (nHat 0) → ℝ) (j : Fin m_L) :
    evalChainPrefix nHat σ θ x j.succ =
      layerOp (σ j) (θ j).1 (θ j).2 (evalChainPrefix nHat σ θ x j.castSucc) :=
  Fin.induction_succ ..

private lemma evalChainPrefix_castSucc_eq (nHat : Fin (m_L + 2) → ℕ) (σ : Fin (m_L + 1) → ℝ → ℝ)
    (θ : ChainParams nHat) (x : Fin (nHat 0) → ℝ) (k : Fin (m_L + 1)) :
    evalChainPrefix nHat σ θ x k.castSucc =
      evalChainPrefix (fun i ↦ nHat i.castSucc) (fun j ↦ σ j.castSucc)
        (fun j ↦ θ j.castSucc) x k := by
  let w : Fin (m_L + 1) → ℕ := fun i ↦ nHat i.castSucc
  let x₀ : Fin (w 0) → ℝ := x
  change evalChainPrefix nHat σ θ x k.castSucc =
    evalChainPrefix w (fun j ↦ σ j.castSucc) (fun j ↦ θ j.castSucc) x₀ k
  induction k using Fin.induction with
  | zero => rfl
  | succ j ih =>
    change evalChainPrefix nHat σ θ x j.castSucc.succ =
      evalChainPrefix w (fun j ↦ σ j.castSucc) (fun j ↦ θ j.castSucc) x₀ j.succ
    rw [evalChainPrefix_succ, evalChainPrefix_succ, ih]

/-- Evaluating `evalChainPrefix` at `Fin.last m_L` coincides with `evalChain`. -/
theorem evalChainPrefix_last_eq_evalChain (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (x : Fin (nHat 0) → ℝ) :
    evalChainPrefix nHat σ θ x (Fin.last m_L) = evalChain nHat σ θ x := by
  induction m_L with
  | zero => simp
  | succ m ih =>
    change evalChainPrefix nHat σ θ x (Fin.last m).succ = evalChain nHat σ θ x
    rw [evalChainPrefix_succ, evalChain_succ_last, evalChainPrefix_castSucc_eq]
    exact congrArg (layerOp (σ (Fin.last m)) (θ (Fin.last m)).1 (θ (Fin.last m)).2)
      (ih (fun i ↦ nHat i.castSucc) (fun j ↦ σ j.castSucc) (fun j ↦ θ j.castSucc) x)

private lemma continuous_layerOp {n₀ n₁ : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ) : Continuous (layerOp σ W b) := by
  refine continuous_pi fun i ↦ ?_
  have hlin : Continuous (fun x : Fin n₀ → ℝ ↦ (∑ j : Fin n₀, W i j * x j) + b i) := by fun_prop
  exact (hσ.comp hlin).congr fun x ↦ (layerOp_apply_sum σ W b x i).symm

/-- When every activation strictly preceding layer index `k` is continuous, the prefix map
`x ↦ evalChainPrefix nHat σ θ x k` is continuous. -/
theorem continuous_evalChainPrefix (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (k : Fin (m_L + 1))
    (hσ : ∀ r : Fin m_L, r.castSucc < k → Continuous (σ r)) :
    Continuous (fun x ↦ evalChainPrefix nHat σ θ x k) := by
  induction k using Fin.induction with
  | zero => simpa only [evalChainPrefix_zero] using continuous_id'
  | succ j ih =>
    simp only [evalChainPrefix_succ]
    exact (continuous_layerOp (hσ j Fin.castSucc_lt_succ) (θ j).1 (θ j).2).comp
      (ih fun r hr ↦ hσ r (hr.trans Fin.castSucc_lt_succ))

/-- Prefix evaluation `MLPSpec.evalPrefix` on a real multilayer perceptron specification coincides
with `evalChainPrefix` using `A.layerActivation`. -/
theorem mlpspec_evalPrefix_eq_evalChainPrefix (A : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) (k : Fin (m_L + 1)) :
    A.evalPrefix θ x k = evalChainPrefix A.width A.layerActivation θ x k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    ext i; rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, evalChainPrefix_succ, layerOp_apply,
      ih]

/-- Realization `MLPSpec.realize` on a real multilayer perceptron specification coincides with
`evalChain` using `A.layerActivation`. -/
theorem mlpspec_realize_eq_evalChain (A : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (θ : A.Parameters) : A.realize θ = evalChain A.width A.layerActivation θ := by
  funext x; rw [TauCeti.Neuromanifold.MLPSpec.realize_def, mlpspec_evalPrefix_eq_evalChainPrefix,
    evalChainPrefix_last_eq_evalChain]

end Chain

end Papers.arxiv_2410_12625
