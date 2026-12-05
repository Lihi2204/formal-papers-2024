module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Yucong Liu,
   "Attention is a smoothed cubic spline", arXiv:2408.09624 (v1),
   https://arxiv.org/abs/2408.09624v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09624.TransformerConstructions
public import Papers.arxiv_2408_09624.TransformersAreSplines

import Mathlib.Basic.Real.Basic

/-!
# Semialgebraic Splines as ReLU-Transformers (`arXiv:2408.09624v1`, Section 4.3)

This module formalizes Theorem `thm:main2`, its four-way equivalence Corollary, and Corollary
`cor:auto` of Lai, Lim, and Liu (*Attention is a smoothed cubic spline*, `arXiv:2408.09624v1`):

1. **Matrix-valued max-definable maps (`IsMatrixMaxDefinable`)**: entrywise max-definable
   polynomial maps `f : ℝ^{n × p} → ℝ^{r × p}`.
2. **Theorem `thm:main2` (`thm2_maxDefinable_is_encoder`,
   `thm2_spline_is_encoder_of_pierceBirkhoff`)**:
   - Every max-definable matrix function `f : ℝ^{n × p} → ℝ^{r × p}` is realized by a finite-depth
     ReLU encoder `E` whose feed-forward networks each have one hidden layer.
   - Assuming `PierceBirkhoffConjecture`, every degree-`k` matrix spline `f : ℝ^{n × p} → ℝ^{r × p}`
     is realized by a finite-depth ReLU encoder with one-hidden-layer feed-forward networks.
3. **Four-way equivalence Corollary (`cor_equivalence_of_pierceBirkhoff`)** (`(i)`–`(iv)`):
   Assuming `PierceBirkhoffConjecture`, for `f : ℝ^{n × p} → ℝ^{r × p}`, the four classes
   (i) matrix splines, (ii) ReLU encoders with one-hidden-layer feed-forward networks,
   (iii) max-definable matrix maps, and (iv) entrywise degree-`1` splines composed with the
   Veronese map all coincide.
4. **Corollary `cor:auto` (`cor_auto_maxDefinable_is_decoder`,
   `cor_auto_spline_is_decoder_of_pierceBirkhoff`)**:
   - Every autoregressive max-definable matrix function `f : ℝ^{n × p} → ℝ^{m × p}` is realized
     by a finite-depth ReLU decoder `D` whose feed-forward networks each have one hidden layer.
   - Assuming `PierceBirkhoffConjecture`, every degree-`k` autoregressive matrix spline
     `f : ℝ^{n × p} → ℝ^{m × p}` is realized by a finite-depth ReLU decoder with one-hidden-layer
     feed-forward networks.

## Source correspondence

- `\label{thm:main2}`: `IsMatrixMaxDefinable`, `thm2_maxDefinable_is_encoder`,
  `thm2_spline_is_encoder_of_pierceBirkhoff`.
- Corollary `(i)`–`(iv)` (after `\label{thm:main2}`): `cor_equivalence_of_pierceBirkhoff`.
- `\label{cor:auto}`: `cor_auto_maxDefinable_is_decoder`,
  `cor_auto_spline_is_decoder_of_pierceBirkhoff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09624

open NeuralNetwork NeuralNetwork.ANN NumericalAnalysis PaperLib.NumericalAnalysis

/-! ### Matrix-Valued Max-Definable Functions -/

section MaxDefinableMatrix

/-- A matrix-variate, matrix-valued map `f : ℝ^{n × p} → ℝ^{r × p}` is *max-definable* if each
`(i, j)` output entry is a max-definable polynomial function
(`PaperLib.NumericalAnalysis.IsMaxDefinablePoly`) in the `n * p` input coordinates. -/
def IsMatrixMaxDefinable {n p r : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ) : Prop :=
  ∀ (i : Fin r) (j : Fin p),
    IsMaxDefinablePoly
      (fun v : Fin (n * p) → ℝ ↦
        f (Matrix.of fun a b ↦ v (finProdFinEquiv (a, b))) i j)

theorem isMatrixMaxDefinable_iff_isMaxMinPoly {n p r : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ) :
    IsMatrixMaxDefinable f ↔
      ∀ (i : Fin r) (j : Fin p),
        IsMaxMinPoly
          (fun v : Fin (n * p) → ℝ ↦
            f (Matrix.of fun a b ↦ v (finProdFinEquiv (a, b))) i j) := by
  refine forall₂_congr fun i j ↦ ?_
  exact isMaxDefinablePoly_iff_isMaxMinPoly _

end MaxDefinableMatrix

/-! ### Unconditional Factorization via Max-Min Polynomials and Iterated Quadratic Veronese -/

section VeroneseReduction

private noncomputable def linPolyVeronese (N k : ℕ) (q : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (MonomialExp (Fin N) k) ℝ :=
  q.support.sum fun mExp ↦
    if hm : ∑ i : Fin N, mExp i ≤ k then
      MvPolynomial.C (q.coeff mExp) *
        MvPolynomial.X ⟨fun i ↦ ⟨mExp i, Nat.lt_succ_of_le ((Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hm)⟩, hm⟩
    else 0

private lemma totalDegree_linPolyVeronese (N k : ℕ) (q : MvPolynomial (Fin N) ℝ) :
    (linPolyVeronese N k q).totalDegree ≤ 1 := by
  classical
  unfold linPolyVeronese
  induction q.support using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
    split_ifs with hm
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · simp

private lemma eval_linPolyVeronese {N k : ℕ} {q : MvPolynomial (Fin N) ℝ}
    (hq : q.totalDegree ≤ k) (v : Fin N → ℝ) :
    MvPolynomial.eval (veronese N k v) (linPolyVeronese N k q) = MvPolynomial.eval v q := by
  classical
  unfold linPolyVeronese
  rw [map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun mExp hmExp ↦ ?_
  have hsum_le : ∑ i : Fin N, mExp i ≤ k := by
    have hdeg : mExp.sum (fun _ e ↦ e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hmExp
    have hsum_eq : (∑ i : Fin N, mExp i) = mExp.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype]
      intro _; rfl
    omega
  simp only [hsum_le, ↓reduceDIte, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    veronese_def, veroneseOn_def]

private lemma isSpline_inf'_eval {σ : Type*} {d : ℕ} :
    ∀ (p : ℕ) (f : Fin (p + 1) → MvPolynomial σ ℝ),
      (∀ j, (f j).totalDegree ≤ d) →
      IsSemialgebraicSpline d (fun x : σ → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦ MvPolynomial.eval x (f j))
  | 0, f, hf => by
    have h : (fun x : σ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun j : Fin 1 ↦
        MvPolynomial.eval x (f j)) = fun x ↦ MvPolynomial.eval x (f 0) := by
      funext x; simp
    rw [h]
    exact IsSemialgebraicSpline.of_totalDegree_le (f 0) (hf 0)
  | p + 1, f, hf => by
    have h : (fun x : σ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1 + 1) ↦
        MvPolynomial.eval x (f j)) =
        fun x ↦ min
          (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦
            MvPolynomial.eval x (f j.castSucc))
          (MvPolynomial.eval x (f (Fin.last (p + 1)))) := by
      funext x
      refine le_antisymm ?_ ?_
      · rw [le_min_iff]
        refine ⟨Finset.le_inf' _ _ fun (j₀ : Fin (p + 1)) _ ↦ ?_, ?_⟩
        · exact Finset.inf'_le (fun r : Fin (p + 1 + 1) ↦ MvPolynomial.eval x (f r))
            (Finset.mem_univ j₀.castSucc)
        · exact Finset.inf'_le (fun r : Fin (p + 1 + 1) ↦ MvPolynomial.eval x (f r))
            (Finset.mem_univ (Fin.last (p + 1)))
      · refine Finset.le_inf' _ _ fun j _ ↦ ?_
        refine Fin.lastCases (min_le_right _ _) (fun j₀ ↦ ?_) j
        exact le_trans (min_le_left _ _)
          (Finset.inf'_le (fun r : Fin (p + 1) ↦ MvPolynomial.eval x (f r.castSucc))
            (Finset.mem_univ j₀))
    rw [h]
    exact (isSpline_inf'_eval p (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)).min
      (IsSemialgebraicSpline.of_totalDegree_le _ (hf (Fin.last (p + 1))))

private lemma isSpline_sup' {σ : Type*} {d : ℕ} :
    ∀ (m : ℕ) (g : Fin (m + 1) → (σ → ℝ) → ℝ),
      (∀ i, IsSemialgebraicSpline d (g i)) →
      IsSemialgebraicSpline d (fun x : σ → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ g i x)
  | 0, g, hg => by
    have h : (fun x : σ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin 1 ↦ g i x) =
        g 0 := by
      funext x; simp
    rw [h]
    exact hg 0
  | m + 1, g, hg => by
    have h : (fun x : σ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1 + 1) ↦
        g i x) =
        fun x ↦ max
          (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ g i.castSucc x)
          (g (Fin.last (m + 1)) x) := by
      funext x
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        refine Fin.lastCases (le_max_right _ _) (fun i₀ ↦ ?_) i
        exact le_trans
          (Finset.le_sup' (fun r : Fin (m + 1) ↦ g r.castSucc x) (Finset.mem_univ i₀))
          (le_max_left _ _)
      · rw [max_le_iff]
        refine ⟨Finset.sup'_le _ _ fun (i₀ : Fin (m + 1)) _ ↦ ?_, ?_⟩
        · exact Finset.le_sup' (fun r : Fin (m + 1 + 1) ↦ g r x) (Finset.mem_univ i₀.castSucc)
        · exact Finset.le_sup' (fun r : Fin (m + 1 + 1) ↦ g r x)
            (Finset.mem_univ (Fin.last (m + 1)))
    rw [h]
    exact IsSemialgebraicSpline.max
      (isSpline_sup' m (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc))
      (hg (Fin.last (m + 1)))

private lemma exists_veronese_linearSpline_of_isMaxDefinablePoly {N : ℕ}
    {f : (Fin N → ℝ) → ℝ} (hf : IsMaxDefinablePoly f) :
    ∃ (k : ℕ) (ℓ : (MonomialExp (Fin N) k → ℝ) → ℝ),
      IsSemialgebraicSpline 1 ℓ ∧ f = ℓ ∘ veronese N k := by
  rcases (isMaxDefinablePoly_iff_isMaxMinPoly f).mp hf with ⟨m, p, ξ, hξ⟩
  let k : ℕ := Finset.univ.sup fun ij : Fin (m + 1) × Fin (p + 1) ↦ (ξ ij.1 ij.2).totalDegree
  let ζ : Fin (m + 1) → Fin (p + 1) → MvPolynomial (MonomialExp (Fin N) k) ℝ :=
    fun i j ↦ linPolyVeronese N k (ξ i j)
  let ℓ : (MonomialExp (Fin N) k → ℝ) → ℝ := fun y ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (p + 1) ↦ MvPolynomial.eval y (ζ i j)
  refine ⟨k, ℓ, isSpline_sup' m _ fun i ↦
    isSpline_inf'_eval p (ζ i) (fun j ↦ totalDegree_linPolyVeronese N k (ξ i j)), ?_⟩
  funext v
  dsimp only [Function.comp_apply, ℓ, ζ]
  rw [hξ v]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  have hdeg : (ξ i j).totalDegree ≤ k :=
    Finset.le_sup (f := fun ij : Fin (m + 1) × Fin (p + 1) ↦ (ξ ij.1 ij.2).totalDegree)
      (Finset.mem_univ (i, j))
  exact (eval_linPolyVeronese hdeg v).symm

private lemma isSemialgebraicSpline_of_equiv {σ τ : Type*} (e : σ ≃ τ) {k : ℕ} {f : (σ → ℝ) → ℝ}
    (hf : IsSemialgebraicSpline k f) :
    IsSemialgebraicSpline k (fun u : τ → ℝ ↦ f (fun s ↦ u (e s))) := by
  rcases hf with ⟨hfcont, b, π, hπ, hfpiece⟩
  have hcont' : Continuous (fun u : τ → ℝ ↦ f (fun s ↦ u (e s))) := by
    change Continuous (f ∘ fun u : τ → ℝ ↦ fun s ↦ u (e s))
    exact hfcont.comp (continuous_pi fun s : σ ↦ continuous_apply (e s))
  refine ⟨hcont', b, fun r ↦ MvPolynomial.rename e (π r), ?_, fun θ ↦ ?_⟩
  · intro r; exact (MvPolynomial.totalDegree_rename_le _ _).trans (hπ r)
  · rcases hfpiece θ with ⟨ζ, hζ, hζeq⟩
    refine ⟨MvPolynomial.rename e ζ, (MvPolynomial.totalDegree_rename_le _ _).trans hζ,
      fun u hu ↦ ?_⟩
    have h1 := hζeq (fun s ↦ u (e s)) fun r ↦ by
      have hur := hu r
      rw [MvPolynomial.eval_rename] at hur
      exact hur
    rw [MvPolynomial.eval_rename]
    exact h1

private lemma exists_iterQuadVeronese_linearSpline_factor {n p r : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ)
    (hfac : ∀ (i : Fin r) (j : Fin p),
      ∃ (k : ℕ) (ℓ : (MonomialExp (Fin (n * p)) k → ℝ) → ℝ),
        IsSemialgebraicSpline 1 ℓ ∧ ∀ X, f X i j = ℓ (veroneseMat n p k X)) :
    ∃ (t : ℕ) (_ : 1 ≤ t)
      (g : Fin r → Fin p → (Fin (iterQuadVeroneseDim (n * p) t) → ℝ) → ℝ),
      (∀ i j, IsSemialgebraicSpline 1 (g i j)) ∧
      ∀ (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin r) (j : Fin p),
        f X i j = g i j (iterQuadVeronese (n * p) t
          (fun idx ↦ let rc := finProdFinEquiv.symm idx; X rc.1 rc.2)) := by
  choose k ℓ hℓ hf_eq using hfac
  let s : ℕ := max 1 (Finset.univ.sup fun ij : Fin r × Fin p ↦ k ij.1 ij.2)
  let t : ℕ := max 1 (Nat.clog 2 s)
  have ht : 1 ≤ t := le_max_left 1 _
  have hk_le : ∀ (i : Fin r) (j : Fin p), k i j ≤ 2 ^ t := by
    intro i j
    have h1 : k i j ≤ Finset.univ.sup fun ij : Fin r × Fin p ↦ k ij.1 ij.2 :=
      Finset.le_sup (f := fun ij : Fin r × Fin p ↦ k ij.1 ij.2) (Finset.mem_univ (i, j))
    have h2 : k i j ≤ s := h1.trans (le_max_right 1 _)
    have h3 : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by omega) s
    have h4 : 2 ^ Nat.clog 2 s ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (le_max_right 1 _)
    omega
  have hcoord : ∀ (i : Fin r) (j : Fin p) (α : MonomialExp (Fin (n * p)) (k i j)),
      ∃ idx : Fin (iterQuadVeroneseDim (n * p) t),
        ∀ v : Fin (n * p) → ℝ,
          iterQuadVeronese (n * p) t v idx = veronese (n * p) (k i j) v α :=
    fun i j α ↦ veronese_iterate_two_coord (n * p) t (k i j) ht (hk_le i j) α
  choose idx hidx using hcoord
  let g : Fin r → Fin p → (Fin (iterQuadVeroneseDim (n * p) t) → ℝ) → ℝ :=
    fun i j y ↦ ℓ i j (fun α ↦ y (idx i j α))
  refine ⟨t, ht, g, fun i j ↦ ?_, fun X i j ↦ ?_⟩
  · let e := Fintype.equivFin (MonomialExp (Fin (n * p)) (k i j))
    have hℓ_fin := isSemialgebraicSpline_of_equiv e (hℓ i j)
    have hcomp := IsSemialgebraicSpline.comp
      (g := fun (mIdx : Fin (Fintype.card (MonomialExp (Fin (n * p)) (k i j))))
          (y : Fin (iterQuadVeroneseDim (n * p) t) → ℝ) ↦ y (idx i j (e.symm mIdx)))
      (fun mIdx ↦ by
        simpa using IsSemialgebraicSpline.of_totalDegree_le
          (MvPolynomial.X (idx i j (e.symm mIdx)))
          (MvPolynomial.totalDegree_X _).le) hℓ_fin
    have heq : g i j = fun y ↦
        (fun u : Fin (Fintype.card (MonomialExp (Fin (n * p)) (k i j))) → ℝ ↦
          ℓ i j (fun α ↦ u (e α)))
        (fun mIdx ↦ y (idx i j (e.symm mIdx))) := by
      funext y
      dsimp only [g]
      congr 1
      funext α
      simp [e]
    rw [heq]
    simpa using hcomp
  · rw [hf_eq i j X]
    dsimp only [g]
    rw [veroneseMat_def]
    congr 1
    funext α
    exact (hidx i j α _).symm

end VeroneseReduction

/-! ### Neural-Network Block Summation and Constant-Shift Attention Blocks -/

section EncoderDecoderAssembly

private def projBlockANN (d p : ℕ) (c : Fin p) : NeuralNetwork.ANN :=
  affineANN (Matrix.of fun (u : Fin d) (idx : Fin (d * p)) ↦
    if idx = finProdFinEquiv (u, c) then 1 else 0) 0

private lemma inDim_projBlockANN (d p : ℕ) (c : Fin p) :
    (projBlockANN d p c).inDim = d * p := by
  unfold projBlockANN
  rw [inDim_affineANN]

private lemma outDim_projBlockANN (d p : ℕ) (c : Fin p) :
    (projBlockANN d p c).outDim = d := by
  unfold projBlockANN
  rw [outDim_affineANN]

private lemma realize_projBlockANN (d p : ℕ) (c : Fin p) (z : Fin (d * p) → ℝ) (u : Fin d) :
    (projBlockANN d p c).realize relu z u = z (finProdFinEquiv (u, c)) := by
  simp only [projBlockANN, realize_affineANN, add_zero, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv (u, c))]
  · simp
  · intro idx _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private def dupVecANN (r d_in : ℕ) : NeuralNetwork.ANN :=
  affineANN (Matrix.of fun (idx : Fin (r * d_in)) (u : Fin d_in) ↦
    if (finProdFinEquiv.symm idx).2 = u then 1 else 0) 0

private lemma inDim_dupVecANN (r d_in : ℕ) :
    (dupVecANN r d_in).inDim = d_in := by
  unfold dupVecANN
  rw [inDim_affineANN]

private lemma outDim_dupVecANN (r d_in : ℕ) :
    (dupVecANN r d_in).outDim = r * d_in := by
  unfold dupVecANN
  rw [outDim_affineANN]

private lemma realize_dupVecANN (r d_in : ℕ) (z : Fin d_in → ℝ) (i : Fin r) (u : Fin d_in) :
    (dupVecANN r d_in).realize relu z (finProdFinEquiv (i, u)) = z u := by
  simp only [dupVecANN, realize_affineANN, add_zero, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private def unpadRowANN (r : ℕ) : NeuralNetwork.ANN :=
  affineANN (Matrix.of fun (i : Fin r) (idx : Fin (r * 1)) ↦
    if idx = finProdFinEquiv (i, (0 : Fin 1)) then 1 else 0) 0

private lemma inDim_unpadRowANN (r : ℕ) :
    (unpadRowANN r).inDim = r * 1 := by
  unfold unpadRowANN
  rw [inDim_affineANN]

private noncomputable def sumBlocksEntryANN (d p : ℕ) (Φ_c : Fin p → NeuralNetwork.ANN)
    (hin : ∀ c, (Φ_c c).inDim = d) (c : Fin p) : NeuralNetwork.ANN :=
  (Φ_c c).comp (projBlockANN d p c) ((hin c).trans (outDim_projBlockANN d p c).symm)

private lemma inDim_sumBlocksEntryANN (d p : ℕ) (Φ_c : Fin p → NeuralNetwork.ANN)
    (hin : ∀ c, (Φ_c c).inDim = d) (c : Fin p) :
    (sumBlocksEntryANN d p Φ_c hin c).inDim = d * p := by
  unfold sumBlocksEntryANN
  rw [inDim_comp, inDim_projBlockANN]

private lemma outDim_sumBlocksEntryANN (d p : ℕ) (Φ_c : Fin p → NeuralNetwork.ANN)
    (hin : ∀ c, (Φ_c c).inDim = d) (hout : ∀ c, (Φ_c c).outDim = 1) (c : Fin p) :
    (sumBlocksEntryANN d p Φ_c hin c).outDim = 1 := by
  unfold sumBlocksEntryANN
  rw [outDim_comp, hout c]

private noncomputable def sumBlocksRowANN (d p : ℕ) (Φ_c : Fin p → NeuralNetwork.ANN)
    (hin : ∀ c, (Φ_c c).inDim = d) (hout : ∀ c, (Φ_c c).outDim = 1) : NeuralNetwork.ANN :=
  linearCombRelu 1 (d * p) (fun _ : Fin p ↦ (1 : ℝ)) (sumBlocksEntryANN d p Φ_c hin)
    (inDim_sumBlocksEntryANN d p Φ_c hin) (outDim_sumBlocksEntryANN d p Φ_c hin hout)

private lemma inDim_sumBlocksRowANN (d p : ℕ) (Φ_c : Fin p → NeuralNetwork.ANN)
    (hin : ∀ c, (Φ_c c).inDim = d) (hout : ∀ c, (Φ_c c).outDim = 1) :
    (sumBlocksRowANN d p Φ_c hin hout).inDim = d * p := by
  unfold sumBlocksRowANN
  rw [inDim_linearCombRelu]

private lemma outDim_sumBlocksRowANN (d p : ℕ) (Φ_c : Fin p → NeuralNetwork.ANN)
    (hin : ∀ c, (Φ_c c).inDim = d) (hout : ∀ c, (Φ_c c).outDim = 1) :
    (sumBlocksRowANN d p Φ_c hin hout).outDim = 1 := by
  unfold sumBlocksRowANN
  rw [outDim_linearCombRelu]

private noncomputable def sumBlocksMaxLen (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) : ℕ :=
  max 1 (Finset.univ.sup fun i : Fin r ↦ (sumBlocksRowANN d p (Φ i) (hin i) (hout i)).length)

private noncomputable def sumBlocksStackANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) :
    NeuralNetwork.ANN :=
  parallelizeConstInOut (sumBlocksMaxLen d p r Φ hin hout) (d * p) 1
    (fun i ↦ extendDepth (sumBlocksRowANN d p (Φ i) (hin i) (hout i))
      (sumBlocksMaxLen d p r Φ hin hout))
    (fun i ↦ length_extendDepth (sumBlocksRowANN d p (Φ i) (hin i) (hout i))
      (le_trans (Finset.le_sup
        (f := fun j : Fin r ↦ (sumBlocksRowANN d p (Φ j) (hin j) (hout j)).length)
        (Finset.mem_univ i)) (le_max_right _ _)))
    (fun i ↦ (inDim_extendDepth _ _).trans (inDim_sumBlocksRowANN d p (Φ i) (hin i) (hout i)))
    (fun i ↦ (outDim_extendDepth _ _).trans (outDim_sumBlocksRowANN d p (Φ i) (hin i) (hout i)))

private lemma inDim_sumBlocksStackANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) :
    (sumBlocksStackANN d p r Φ hin hout).inDim = r * (d * p) := by
  unfold sumBlocksStackANN
  rw [inDim_parallelizeConstInOut]

private lemma outDim_sumBlocksStackANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) :
    (sumBlocksStackANN d p r Φ hin hout).outDim = r * 1 := by
  unfold sumBlocksStackANN
  rw [outDim_parallelizeConstInOut]

private noncomputable def sumBlocksUnpadANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) :
    NeuralNetwork.ANN :=
  (unpadRowANN r).comp (sumBlocksStackANN d p r Φ hin hout)
    ((inDim_unpadRowANN r).trans (outDim_sumBlocksStackANN d p r Φ hin hout).symm)

private lemma inDim_sumBlocksUnpadANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) :
    (sumBlocksUnpadANN d p r Φ hin hout).inDim = r * (d * p) := by
  unfold sumBlocksUnpadANN
  rw [inDim_comp, inDim_sumBlocksStackANN]

private noncomputable def sumBlocksANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) :
    NeuralNetwork.ANN :=
  (sumBlocksUnpadANN d p r Φ hin hout).comp (dupVecANN r (d * p))
    ((inDim_sumBlocksUnpadANN d p r Φ hin hout).trans (outDim_dupVecANN r (d * p)).symm)

private lemma inDim_sumBlocksANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) :
    (sumBlocksANN d p r Φ hin hout).inDim = d * p := by
  unfold sumBlocksANN
  rw [inDim_comp, inDim_dupVecANN]

private lemma outDim_sumBlocksUnpadANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) :
    (sumBlocksUnpadANN d p r Φ hin hout).outDim = r := by
  unfold sumBlocksUnpadANN
  rw [outDim_comp]
  unfold unpadRowANN
  rw [outDim_affineANN]

private lemma outDim_sumBlocksANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1) :
    (sumBlocksANN d p r Φ hin hout).outDim = r := by
  unfold sumBlocksANN
  rw [outDim_comp, outDim_sumBlocksUnpadANN]

private lemma realize_unpadRowANN (r : ℕ) (v : Fin (r * 1) → ℝ) (i : Fin r) :
    (unpadRowANN r).realize relu v i = v (finProdFinEquiv (i, (0 : Fin 1))) := by
  unfold unpadRowANN
  rw [realize_affineANN]
  simp only [add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv (i, (0 : Fin 1)))]
  · simp
  · intro idx _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma realize_sumBlocksStackANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1)
    (v : Fin r → Fin (d * p) → ℝ) (i : Fin r) :
    (sumBlocksStackANN d p r Φ hin hout).realize relu (concatVec v)
        (Fin.cast (outDim_sumBlocksStackANN d p r Φ hin hout).symm
          (finProdFinEquiv (i, (0 : Fin 1)))) =
      ∑ c : Fin p, (Φ i c).realizeAt relu (hin i c) (hout i c)
        (fun u : Fin d ↦ v i (finProdFinEquiv (u, c)))
        (0 : Fin 1) := by
  have h0 := congrFun (realize_parallelizeConstInOut _ _ _ _ _ _ _ relu v)
    (Fin.cast (outDim_sumBlocksStackANN d p r Φ hin hout).symm (finProdFinEquiv (i, (0 : Fin 1))))
  have hfin : Fin.cast (outDim_sumBlocksStackANN d p r Φ hin hout).symm
      (finProdFinEquiv (i, (0 : Fin 1))) = finProdFinEquiv (i, (0 : Fin 1)) :=
    Fin.ext rfl
  refine h0.trans ((congrArg _ hfin).trans ?_)
  rw [concatVec_apply, realizeAt_def, castVec_apply]
  refine (congrFun (realize_extendDepth _ _ _) _).trans ?_
  unfold sumBlocksRowANN
  refine (congrFun (realize_linearCombRelu (n := p) 1 (d * p) _ _ _ _ _)
    (Fin.cast _ (0 : Fin 1))).trans ?_
  refine (Finset.sum_apply _ Finset.univ _).trans ?_
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [one_smul]
  dsimp only [sumBlocksEntryANN]
  rw [realizeAt_def, castVec_apply]
  refine (congrFun (realize_comp _ _ _ relu _) _).trans ?_
  refine congrArg₂ ((Φ i c).realize relu) ?_ (Fin.ext rfl)
  funext u
  exact (realize_projBlockANN d p c _ (Fin.cast _ u)).trans (congrArg (v i) (Fin.ext rfl))

private lemma realize_sumBlocksUnpadANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1)
    (v : Fin r → Fin (d * p) → ℝ) (i : Fin r) :
    (sumBlocksUnpadANN d p r Φ hin hout).realize relu
        (castVec (inDim_sumBlocksUnpadANN d p r Φ hin hout).symm (concatVec v))
        (Fin.cast (outDim_sumBlocksUnpadANN d p r Φ hin hout).symm i) =
      ∑ c : Fin p, (Φ i c).realizeAt relu (hin i c) (hout i c)
        (fun u : Fin d ↦ v i (finProdFinEquiv (u, c)))
        (0 : Fin 1) := by
  have h1 : (sumBlocksUnpadANN d p r Φ hin hout).realize relu
      (castVec (inDim_sumBlocksUnpadANN d p r Φ hin hout).symm (concatVec v))
      (Fin.cast (outDim_sumBlocksUnpadANN d p r Φ hin hout).symm i) =
      (unpadRowANN r).realize relu
        (castVec ((inDim_unpadRowANN r).trans (outDim_sumBlocksStackANN d p r Φ hin hout).symm)
          ((sumBlocksStackANN d p r Φ hin hout).realize relu
            (castVec (inDim_sumBlocksStackANN d p r Φ hin hout).symm
              (castVec (inDim_sumBlocksUnpadANN d p r Φ hin hout).symm (concatVec v))))) i :=
    congrFun (realize_comp (unpadRowANN r) (sumBlocksStackANN d p r Φ hin hout)
      ((inDim_unpadRowANN r).trans (outDim_sumBlocksStackANN d p r Φ hin hout).symm) relu _) i
  exact h1.trans ((realize_unpadRowANN r _ i).trans
    (realize_sumBlocksStackANN d p r Φ hin hout v i))

private lemma realize_sumBlocksANN (d p r : ℕ) (Φ : Fin r → Fin p → NeuralNetwork.ANN)
    (hin : ∀ i c, (Φ i c).inDim = d) (hout : ∀ i c, (Φ i c).outDim = 1)
    (z : Fin (dupVecANN r (d * p)).inDim → ℝ) (i : Fin r) :
    (sumBlocksANN d p r Φ hin hout).realize relu z i =
      ∑ c : Fin p, (Φ i c).realizeAt relu (hin i c) (hout i c)
        (fun u : Fin d ↦
          z (Fin.cast (inDim_dupVecANN r (d * p)).symm (finProdFinEquiv (u, c))))
        (0 : Fin 1) := by
  let v : Fin r → Fin (d * p) → ℝ :=
    fun k idx ↦ (dupVecANN r (d * p)).realize relu z (finProdFinEquiv (k, idx))
  have h1 : (sumBlocksANN d p r Φ hin hout).realize relu z i =
      (sumBlocksUnpadANN d p r Φ hin hout).realize relu
        (castVec
          ((inDim_sumBlocksUnpadANN d p r Φ hin hout).trans (outDim_dupVecANN r (d * p)).symm)
          ((dupVecANN r (d * p)).realize relu z))
        (Fin.cast (outDim_sumBlocksUnpadANN d p r Φ hin hout).symm i) :=
    congrFun (realize_comp (sumBlocksUnpadANN d p r Φ hin hout) (dupVecANN r (d * p))
      ((inDim_sumBlocksUnpadANN d p r Φ hin hout).trans (outDim_dupVecANN r (d * p)).symm) relu z) i
  have hcast_v :
      (sumBlocksUnpadANN d p r Φ hin hout).realize relu
        (castVec
          ((inDim_sumBlocksUnpadANN d p r Φ hin hout).trans (outDim_dupVecANN r (d * p)).symm)
          ((dupVecANN r (d * p)).realize relu z))
        (Fin.cast (outDim_sumBlocksUnpadANN d p r Φ hin hout).symm i) =
      (sumBlocksUnpadANN d p r Φ hin hout).realize relu
        (castVec (inDim_sumBlocksUnpadANN d p r Φ hin hout).symm (concatVec v))
        (Fin.cast (outDim_sumBlocksUnpadANN d p r Φ hin hout).symm i) := by
    congr 2
    funext idx
    have hidx : Fin.cast ((inDim_sumBlocksUnpadANN d p r Φ hin hout).trans
        (outDim_dupVecANN r (d * p)).symm) idx =
        finProdFinEquiv (finProdFinEquiv.symm
          (Fin.cast (inDim_sumBlocksUnpadANN d p r Φ hin hout) idx)) :=
      (finProdFinEquiv.apply_symm_apply _).symm
    exact congrArg ((dupVecANN r (d * p)).realize relu z) hidx
  refine (h1.trans hcast_v).trans ((realize_sumBlocksUnpadANN d p r Φ hin hout v i).trans
    (Finset.sum_congr rfl fun c _ ↦ ?_))
  congr 1
  funext u
  exact realize_dupVecANN r (d * p) _ i (finProdFinEquiv (u, c))

private noncomputable def shiftMatrixHeads (p r : ℕ) :
    MultiHeadAttention (r * p + p) r p p 1 :=
  ⟨fun idx ↦
    match finSumFinEquiv.symm idx with
    | .inl a =>
      let ij := finProdFinEquiv.symm a
      entrySelectorHead r p ij.1 ij.2 ij.2
    | .inr j₁ =>
      constOneSelectorHead r p j₁⟩

private noncomputable def shiftMatrixFFN (p r : ℕ) (C : Matrix (Fin r) (Fin p) ℝ) :
    NeuralNetwork.ANN :=
  oneLayerLinearNN
    (Matrix.of fun (i : Fin r) (col : Fin ((r * p + p) * 1)) ↦
      match finSumFinEquiv.symm (finProdFinEquiv.symm col).1 with
      | .inl a => if (finProdFinEquiv.symm a).1 = i then 1 else 0
      | .inr j₁ => C i j₁)
    0

private lemma eval_shiftMatrixHeads_left (p r : ℕ) (isMasked : Bool)
    (Z : Matrix (Fin r) (Fin p) ℝ) (a : Fin (r * p)) (j : Fin p) :
    (if isMasked then (shiftMatrixHeads p r).evalMaskedRelu Z
     else (shiftMatrixHeads p r).evalRelu Z)
      (finProdFinEquiv (finSumFinEquiv (Sum.inl a), (0 : Fin 1))) j =
    if j = (finProdFinEquiv.symm a).2 then Z (finProdFinEquiv.symm a).1 j else 0 := by
  cases isMasked
  · simp only [Bool.false_eq_true, ↓reduceIte, shiftMatrixHeads, MultiHeadAttention.evalRelu_def,
      Matrix.of_apply, Equiv.symm_apply_apply, evalRelu_entrySelectorHead]
    split_ifs with h <;> simp [h]
  · simp only [↓reduceIte, shiftMatrixHeads, MultiHeadAttention.evalMaskedRelu_def,
      Matrix.of_apply, Equiv.symm_apply_apply, evalMaskedRelu_entrySelectorHead, le_refl, true_and]
    split_ifs with h <;> simp [h]

private lemma eval_shiftMatrixHeads_right (p r : ℕ) (isMasked : Bool)
    (Z : Matrix (Fin r) (Fin p) ℝ) (j₁ j : Fin p) :
    (if isMasked then (shiftMatrixHeads p r).evalMaskedRelu Z
     else (shiftMatrixHeads p r).evalRelu Z)
      (finProdFinEquiv (finSumFinEquiv (Sum.inr j₁), (0 : Fin 1))) j =
    if j = j₁ then 1 else 0 := by
  cases isMasked
  · simp only [Bool.false_eq_true, ↓reduceIte, shiftMatrixHeads, MultiHeadAttention.evalRelu_def,
      Matrix.of_apply, Equiv.symm_apply_apply, evalRelu_constOneSelectorHead]
  · simp only [↓reduceIte, shiftMatrixHeads, MultiHeadAttention.evalMaskedRelu_def,
      Matrix.of_apply, Equiv.symm_apply_apply, evalMaskedRelu_constOneSelectorHead]

private lemma eval_shiftMatrix_common (p r : ℕ) (C : Matrix (Fin r) (Fin p) ℝ)
    (isMasked : Bool) (Z : Matrix (Fin r) (Fin p) ℝ) :
    let A : Fin ((r * p + p) * 1) → Fin p → ℝ :=
      if isMasked then (shiftMatrixHeads p r).evalMaskedRelu Z
      else (shiftMatrixHeads p r).evalRelu Z
    Matrix.of (fun (i : Fin r) (j : Fin p) ↦ matRealizeANN (shiftMatrixFFN p r C) A i j) =
      Z + C := by
  intro A
  ext i j
  have h1 : (Matrix.of fun (i : Fin r) (j : Fin p) ↦
      matRealizeANN (shiftMatrixFFN p r C) A i j) i j =
      (shiftMatrixFFN p r C).realize relu (fun r ↦ A r j) i := rfl
  have h2 : ∀ x : Fin ((r * p + p) * 1) → ℝ,
      (shiftMatrixFFN p r C).realize relu x i =
        ((Matrix.of fun (i : Fin r) (col : Fin ((r * p + p) * 1)) ↦
          match finSumFinEquiv.symm (finProdFinEquiv.symm col).1 with
          | .inl a => if (finProdFinEquiv.symm a).1 = i then 1 else 0
          | .inr j₁ => C i j₁).mulVec x + 0) i := by
    intro x
    unfold shiftMatrixFFN
    exact realize_oneLayerLinearNN _ 0 x i
  refine (h1.trans (h2 (fun r ↦ A r j))).trans ?_
  simp only [Matrix.of_apply, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
  refine (Fintype.sum_equiv finProdFinEquiv.symm
    (fun col : Fin ((r * p + p) * 1) ↦
      (match finSumFinEquiv.symm (finProdFinEquiv.symm col).1 with
        | .inl a => if (finProdFinEquiv.symm a).1 = i then (1 : ℝ) else 0
        | .inr j₁ => C i j₁) * A col j)
    (fun s : Fin (r * p + p) × Fin 1 ↦
      (match finSumFinEquiv.symm s.1 with
        | .inl a => if (finProdFinEquiv.symm a).1 = i then (1 : ℝ) else 0
        | .inr j₁ => C i j₁) * A (finProdFinEquiv s) j)
    (fun col ↦ by rw [finProdFinEquiv.apply_symm_apply])).trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_one]
  refine (Fintype.sum_equiv finSumFinEquiv.symm
    (fun x : Fin (r * p + p) ↦
      (match finSumFinEquiv.symm x with
        | .inl a => if (finProdFinEquiv.symm a).1 = i then (1 : ℝ) else 0
        | .inr j₁ => C i j₁) * A (finProdFinEquiv (x, (0 : Fin 1))) j)
    (fun u : Fin (r * p) ⊕ Fin p ↦
      (match u with
        | .inl a => if (finProdFinEquiv.symm a).1 = i then (1 : ℝ) else 0
        | .inr j₁ => C i j₁) * A (finProdFinEquiv (finSumFinEquiv u, (0 : Fin 1))) j)
    (fun x ↦ by rw [finSumFinEquiv.apply_symm_apply])).trans ?_
  rw [Fintype.sum_sum_type]
  have hA_left : ∀ a : Fin (r * p),
      A (finProdFinEquiv (finSumFinEquiv (Sum.inl a), (0 : Fin 1))) j =
      if j = (finProdFinEquiv.symm a).2 then Z (finProdFinEquiv.symm a).1 j else 0 :=
    fun a ↦ eval_shiftMatrixHeads_left p r isMasked Z a j
  have hA_right : ∀ j₁ : Fin p,
      A (finProdFinEquiv (finSumFinEquiv (Sum.inr j₁), (0 : Fin 1))) j =
      if j = j₁ then 1 else 0 :=
    fun j₁ ↦ eval_shiftMatrixHeads_right p r isMasked Z j₁ j
  have hleft : (∑ a : Fin (r * p),
      (if (finProdFinEquiv.symm a).1 = i then (1 : ℝ) else 0) *
        A (finProdFinEquiv (finSumFinEquiv (Sum.inl a), (0 : Fin 1))) j) = Z i j := by
    simp only [hA_left]
    rw [Finset.sum_eq_single (finProdFinEquiv (i, j))]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte, one_mul]
    · intro a _ hne
      have hne' : finProdFinEquiv.symm a ≠ (i, j) := fun h ↦
        hne (finProdFinEquiv.symm.injective (by simpa using h))
      by_cases h1 : (finProdFinEquiv.symm a).1 = i
      · have h2 : j ≠ (finProdFinEquiv.symm a).2 := fun h ↦ hne' (Prod.ext h1 h.symm)
        simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hright : (∑ j₁ : Fin p,
      C i j₁ * A (finProdFinEquiv (finSumFinEquiv (Sum.inr j₁), (0 : Fin 1))) j) = C i j := by
    simp only [hA_right]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
    · intro j₁ _ hne
      have hne' : j ≠ j₁ := Ne.symm hne
      simp only [hne', ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hleft, hright]
  rfl

private lemma concatEncoder {t₁ t₂ p n₁ n₂ n₃ : ℕ}
    (E₂ : ReluEncoder t₂ p n₂ n₃) (E₁ : ReluEncoder t₁ p n₁ n₂) :
    ∃ E : ReluEncoder (t₂ + t₁) p n₁ n₃,
      (E₂.HasOneLayerFFNs → E₁.HasOneLayerFFNs → E.HasOneLayerFFNs) ∧
      ∀ X, E.eval X = E₂.eval (E₁.eval X) := by
  induction E₂ with
  | nil =>
    rw [Nat.zero_add]
    exact ⟨E₁, fun _ hE₁ ↦ hE₁, fun _ ↦ rfl⟩
  | @cons t' _ _ m_mid m_out blk rest ih =>
    rcases ih E₁ with ⟨E_mid, hmid1, hmideval⟩
    rw [Nat.succ_add]
    exact ⟨ReluEncoder.cons blk E_mid,
      fun hrest hE₁ ↦ ⟨hrest.1, hmid1 hrest.2 hE₁⟩,
      fun X ↦ by simp [hmideval X]⟩

private lemma concatDecoder {t₁ t₂ p n₁ n₂ n₃ : ℕ}
    (D₂ : ReluDecoder t₂ p n₂ n₃) (D₁ : ReluDecoder t₁ p n₁ n₂) :
    ∃ D : ReluDecoder (t₂ + t₁) p n₁ n₃,
      (D₂.HasOneLayerFFNs → D₁.HasOneLayerFFNs → D.HasOneLayerFFNs) ∧
      ∀ X, D.eval X = D₂.eval (D₁.eval X) := by
  induction D₂ with
  | nil =>
    rw [Nat.zero_add]
    exact ⟨D₁, fun _ hD₁ ↦ hD₁, fun _ ↦ rfl⟩
  | @cons t' _ _ m_mid m_out blk rest ih =>
    rcases ih D₁ with ⟨D_mid, hmid1, hmideval⟩
    rw [Nat.succ_add]
    exact ⟨ReluDecoder.cons blk D_mid,
      fun hrest hD₁ ↦ ⟨hrest.1, hmid1 hrest.2 hD₁⟩,
      fun X ↦ by simp [hmideval X]⟩

private def castRelEncoder {t p n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (E : ReluEncoder t p n m₁) : ReluEncoder t p n m₂ :=
  h ▸ E

private def castRelDecoder {t p n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (D : ReluDecoder t p n m₁) : ReluDecoder t p n m₂ :=
  h ▸ D

private lemma castRelEncoder_eval {t p n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (E : ReluEncoder t p n m₁) (X : Matrix (Fin n) (Fin p) ℝ) :
    (castRelEncoder h E).eval X = Matrix.of fun i j ↦ E.eval X (Fin.cast h.symm i) j := by
  subst h; rfl

private lemma castRelDecoder_eval {t p n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (D : ReluDecoder t p n m₁) (X : Matrix (Fin n) (Fin p) ℝ) :
    (castRelDecoder h D).eval X = Matrix.of fun i j ↦ D.eval X (Fin.cast h.symm i) j := by
  subst h; rfl

private lemma castRelEncoder_hasOneLayerFFNs {t p n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (E : ReluEncoder t p n m₁) (hE : E.HasOneLayerFFNs) :
    (castRelEncoder h E).HasOneLayerFFNs := by
  subst h; exact hE

private lemma castRelDecoder_hasOneLayerFFNs {t p n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (D : ReluDecoder t p n m₁) (hD : D.HasOneLayerFFNs) :
    (castRelDecoder h D).HasOneLayerFFNs := by
  subst h; exact hD

private lemma exists_encoder_and_decoder_of_iterQuadVeronese_linearSpline
    {n p r t : ℕ} (ht : 1 ≤ t)
    (g : Fin r → Fin p → (Fin (iterQuadVeroneseDim (n * p) t) → ℝ) → ℝ)
    (hg : ∀ i j, IsSemialgebraicSpline 1 (g i j)) :
    let F_enc : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ :=
      fun X ↦ Matrix.of fun i j ↦ g i j (iterQuadVeronese (n * p) t
        (fun idx ↦ let rc := finProdFinEquiv.symm idx; X rc.1 rc.2))
    let F_dec : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ :=
      fun X ↦ Matrix.of fun i j ↦ g i j (iterQuadVeronese (n * p) t
        (fun idx ↦ let rc := finProdFinEquiv.symm idx; if rc.2 ≤ j then X rc.1 rc.2 else 0))
    ∃ (L : ℕ),
      (∃ E : ReluEncoder L p n r, E.HasOneLayerFFNs ∧ ∀ X, E.eval X = F_enc X) ∧
      (∃ D : ReluDecoder L p n r, D.HasOneLayerFFNs ∧ ∀ X, D.eval X = F_dec X) := by
  intro F_enc F_dec
  let d := iterQuadVeroneseDim (n * p) t
  have hann : ∀ (i : Fin r) (c : Fin p),
      ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
        Φ.length ≤ Nat.clog 2 (d + 1) + 1 ∧
        ∀ y : Fin d → ℝ, Φ.realizeAt relu hin hout y (0 : Fin 1) = g i c y :=
    fun i c ↦ isSemialgebraicSpline_one_exists_reluANN d (hg i c)
  choose Φ hinΦ houtΦ _ hΦ_real using hann
  let Ψ := sumBlocksANN d p r Φ hinΦ houtΦ
  let C : Matrix (Fin r) (Fin p) ℝ :=
    Matrix.of fun i j ↦ -∑ c ∈ Finset.univ.erase j, g i c 0
  have hΨ_eval : ∀ (Y : Matrix (Fin Ψ.inDim) (Fin p) ℝ) (i : Fin r) (j : Fin p),
      matRealizeANN Ψ Y i j =
        ∑ c : Fin p, g i c (fun u : Fin d ↦
          Y (Fin.cast (inDim_sumBlocksANN d p r Φ hinΦ houtΦ).symm
            (finProdFinEquiv (u, c))) j) := by
    intro Y i j
    have h1 : matRealizeANN Ψ Y i j =
        (sumBlocksANN d p r Φ hinΦ houtΦ).realize relu
          (fun idx : Fin (dupVecANN r (d * p)).inDim ↦
            Y (Fin.cast (inDim_sumBlocksANN d p r Φ hinΦ houtΦ).symm
              (Fin.cast (inDim_dupVecANN r (d * p)) idx)) j) i := rfl
    refine (h1.trans (realize_sumBlocksANN d p r Φ hinΦ houtΦ _ i)).trans
      (Finset.sum_congr rfl fun c _ ↦ ?_)
    convert hΦ_real i c (fun u : Fin d ↦
      Y (Fin.cast (inDim_sumBlocksANN d p r Φ hinΦ houtΦ).symm (finProdFinEquiv (u, c))) j)
      using 2
    funext u
    simp
  rcases iterQuadVeronese_is_encoder n p t ht with ⟨E₀, hE₀1, hE₀eval⟩
  rcases iterQuadVeronese_is_decoder n p t ht with ⟨D₀, hD₀1, hD₀eval⟩
  rcases ann_is_encoder p Ψ with ⟨E_Ψ, hE_Ψ1, hE_Ψeval⟩
  rcases ann_is_decoder p Ψ with ⟨D_Ψ, hD_Ψ1, hD_Ψeval⟩
  let B_enc : ReluEncoderBlock p r r :=
    ⟨r * p + p, p, 1, shiftMatrixHeads p r, shiftMatrixFFN p r C, rfl, rfl⟩
  let B_dec : ReluDecoderBlock p r r :=
    ⟨r * p + p, p, 1, shiftMatrixHeads p r, shiftMatrixFFN p r C, rfl, rfl⟩
  have hdim_Ψ : d * p = Ψ.inDim := (inDim_sumBlocksANN d p r Φ hinΦ houtΦ).symm
  have hout_Ψ : Ψ.outDim = r := outDim_sumBlocksANN d p r Φ hinΦ houtΦ
  rcases concatEncoder E_Ψ (castRelEncoder hdim_Ψ E₀) with ⟨E_mid, hE_mid1, hE_mideval⟩
  rcases concatDecoder D_Ψ (castRelDecoder hdim_Ψ D₀) with ⟨D_mid, hD_mid1, hD_mideval⟩
  refine ⟨(Ψ.length + 2 * t) + 1,
    ⟨ReluEncoder.cons B_enc (castRelEncoder hout_Ψ E_mid), ?_, fun X ↦ ?_⟩,
    ⟨ReluDecoder.cons B_dec (castRelDecoder hout_Ψ D_mid), ?_, fun X ↦ ?_⟩⟩
  · refine ⟨rfl, castRelEncoder_hasOneLayerFFNs hout_Ψ E_mid
      (hE_mid1 hE_Ψ1 (castRelEncoder_hasOneLayerFFNs hdim_Ψ E₀ hE₀1))⟩
  · let Z_enc : Matrix (Fin r) (Fin p) ℝ :=
      Matrix.of fun (i : Fin r) (j : Fin p) ↦
        matRealizeANN Ψ ((castRelEncoder hdim_Ψ E₀).eval X) i j
    have hB : B_enc.eval ((castRelEncoder hout_Ψ E_mid).eval X) =
        Matrix.of fun (i : Fin r) (j : Fin p) ↦
          matRealizeANN (shiftMatrixFFN p r C) ((shiftMatrixHeads p r).evalRelu Z_enc) i j := by
      rw [castRelEncoder_eval, hE_mideval X, hE_Ψeval]
      ext i j
      rw [ReluEncoderBlock.eval_def, matRealizeANN_def]
      rfl
    have hshift := eval_shiftMatrix_common p r C false Z_enc
    dsimp only at hshift
    have hstep : B_enc.eval ((castRelEncoder hout_Ψ E_mid).eval X) = Z_enc + C := hB.trans hshift
    change B_enc.eval ((castRelEncoder hout_Ψ E_mid).eval X) = F_enc X
    rw [hstep]
    ext i j
    have hval := hΨ_eval ((castRelEncoder hdim_Ψ E₀).eval X) i j
    simp only [Matrix.add_apply, Z_enc, Matrix.of_apply]
    rw [hval]
    simp_rw [castRelEncoder_eval, hE₀eval X, Matrix.of_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    simp only [iterQuadVeroneseMat_def, Matrix.of_apply, Equiv.symm_apply_apply, C, F_enc]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : (∑ c ∈ Finset.univ.erase j,
        g i c (fun u : Fin d ↦ if c = j then
          iterQuadVeronese (n * p) t
            (fun idx ↦ let rc := finProdFinEquiv.symm idx; X rc.1 rc.2) u
        else 0)) = ∑ c ∈ Finset.univ.erase j, g i c 0 := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hne : c ≠ j := (Finset.mem_erase.mp hc).1
      congr 1; funext u; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hrest]
    simp only [↓reduceIte]
    ring
  · refine ⟨rfl, castRelDecoder_hasOneLayerFFNs hout_Ψ D_mid
      (hD_mid1 hD_Ψ1 (castRelDecoder_hasOneLayerFFNs hdim_Ψ D₀ hD₀1))⟩
  · let Z_dec : Matrix (Fin r) (Fin p) ℝ :=
      Matrix.of fun (i : Fin r) (j : Fin p) ↦
        matRealizeANN Ψ ((castRelDecoder hdim_Ψ D₀).eval X) i j
    have hB : B_dec.eval ((castRelDecoder hout_Ψ D_mid).eval X) =
        Matrix.of fun (i : Fin r) (j : Fin p) ↦
          matRealizeANN (shiftMatrixFFN p r C)
            ((shiftMatrixHeads p r).evalMaskedRelu Z_dec) i j := by
      rw [castRelDecoder_eval, hD_mideval X, hD_Ψeval]
      ext i j
      rw [ReluDecoderBlock.eval_def, matRealizeANN_def]
      rfl
    have hshift := eval_shiftMatrix_common p r C true Z_dec
    dsimp only at hshift
    have hstep : B_dec.eval ((castRelDecoder hout_Ψ D_mid).eval X) = Z_dec + C := hB.trans hshift
    change B_dec.eval ((castRelDecoder hout_Ψ D_mid).eval X) = F_dec X
    rw [hstep]
    ext i j
    have hval := hΨ_eval ((castRelDecoder hdim_Ψ D₀).eval X) i j
    simp only [Matrix.add_apply, Z_dec, Matrix.of_apply]
    rw [hval]
    simp_rw [castRelDecoder_eval, hD₀eval X, Matrix.of_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    simp only [causalIterQuadVeroneseMat_def, Matrix.of_apply, Equiv.symm_apply_apply, C, F_dec]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : (∑ c ∈ Finset.univ.erase j,
        g i c (fun u : Fin d ↦ if c = j then
          iterQuadVeronese (n * p) t
            (fun idx ↦ let rc := finProdFinEquiv.symm idx;
              if rc.2 ≤ j then X rc.1 rc.2 else 0) u
        else 0)) = ∑ c ∈ Finset.univ.erase j, g i c 0 := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hne : c ≠ j := (Finset.mem_erase.mp hc).1
      congr 1; funext u; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hrest]
    simp only [↓reduceIte]
    ring

end EncoderDecoderAssembly

/-! ### Theorem `thm:main2`, Equivalence Corollary, and Corollary `cor:auto` -/

section MainResults

private lemma exists_veronese_linearSpline_of_matrixMaxDefinable {n p r : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ}
    (hf : IsMatrixMaxDefinable f) (i : Fin r) (j : Fin p) :
    ∃ (k : ℕ) (ℓ : (MonomialExp (Fin (n * p)) k → ℝ) → ℝ),
      IsSemialgebraicSpline 1 ℓ ∧ ∀ X, f X i j = ℓ (veroneseMat n p k X) := by
  rcases exists_veronese_linearSpline_of_isMaxDefinablePoly (hf i j) with ⟨k, ℓ, hℓ, hfeq⟩
  refine ⟨k, ℓ, hℓ, fun X ↦ ?_⟩
  have hval := congrFun hfeq
    (fun idx : Fin (n * p) ↦ let rc := finProdFinEquiv.symm idx; X rc.1 rc.2)
  have hX : (Matrix.of fun a b ↦
      (fun idx : Fin (n * p) ↦ let rc := finProdFinEquiv.symm idx; X rc.1 rc.2)
        (finProdFinEquiv (a, b))) = X := by
    ext a b; simp
  rw [hX] at hval
  simpa [veroneseMat_def] using hval

/-- Theorem `\label{thm:main2}` (first statement): every max-definable matrix function
`f : ℝ^{n × p} → ℝ^{r × p}` is realized by a finite-depth ReLU encoder whose feed-forward
networks each have one hidden layer. -/
theorem thm2_maxDefinable_is_encoder {n p r : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ}
    (hf : IsMatrixMaxDefinable f) :
    ∃ (t : ℕ) (E : ReluEncoder t p n r),
      E.HasOneLayerFFNs ∧ ∀ X : Matrix (Fin n) (Fin p) ℝ, E.eval X = f X := by
  rcases exists_iterQuadVeronese_linearSpline_factor f
    (exists_veronese_linearSpline_of_matrixMaxDefinable hf) with ⟨t, ht, g, hg, hfg⟩
  rcases exists_encoder_and_decoder_of_iterQuadVeronese_linearSpline ht g hg with
    ⟨L, ⟨E, hE1, hEeval⟩, _⟩
  refine ⟨L, E, hE1, fun X ↦ ?_⟩
  rw [hEeval X]
  ext i j
  exact (hfg X i j).symm

/-- Theorem `\label{thm:main2}` (second statement): if the Pierce–Birkhoff conjecture holds, then
every degree-`k` matrix spline `f : ℝ^{n × p} → ℝ^{r × p}` is realized by a finite-depth ReLU
encoder whose feed-forward networks each have one hidden layer. -/
theorem thm2_spline_is_encoder_of_pierceBirkhoff (hPB : PierceBirkhoffConjecture)
    {n p r k : ℕ} {f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ}
    (hf : IsMatrixSpline k f) :
    ∃ (t : ℕ) (E : ReluEncoder t p n r),
      E.HasOneLayerFFNs ∧ ∀ X : Matrix (Fin n) (Fin p) ℝ, E.eval X = f X := by
  have hmax : IsMatrixMaxDefinable f := by
    intro i j
    rw [isMaxDefinablePoly_iff_isMaxMinPoly]
    exact hPB (n * p) k _ (isSemialgebraicSpline_of_equiv finProdFinEquiv (hf i j))
  exact thm2_maxDefinable_is_encoder hmax

/-- Corollary (after `\label{thm:main2}`, `(i)`–`(iv)`): assuming `PierceBirkhoffConjecture`,
for any matrix map `f : ℝ^{n × p} → ℝ^{r × p}`, the following four classes coincide:
`(i)` splines (`∃ k, IsMatrixSpline k f`),
`(ii)` ReLU encoders with one-hidden-layer feed-forward networks,
`(iii)` max-definable functions (`IsMatrixMaxDefinable f`), and
`(iv)` entrywise degree-`1` splines composed with the Veronese map. -/
theorem cor_equivalence_of_pierceBirkhoff (hPB : PierceBirkhoffConjecture)
    {n p r : ℕ} (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ) :
    List.TFAE
      [ ∃ k : ℕ, IsMatrixSpline k f,
        ∃ (t : ℕ) (E : ReluEncoder t p n r), E.HasOneLayerFFNs ∧ ∀ X, E.eval X = f X,
        IsMatrixMaxDefinable f,
        ∀ (i : Fin r) (j : Fin p),
          ∃ (k : ℕ) (ℓ : (MonomialExp (Fin (n * p)) k → ℝ) → ℝ),
            IsSemialgebraicSpline 1 ℓ ∧ ∀ X, f X i j = ℓ (veroneseMat n p k X) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨k, hf⟩
    exact thm2_spline_is_encoder_of_pierceBirkhoff hPB hf
  tfae_have 2 → 1 := by
    rintro ⟨t, E, _, hEeval⟩
    refine ⟨3 ^ t, ?_⟩
    have hrew : f = E.eval := funext fun X ↦ (hEeval X).symm
    rw [hrew]
    exact thm1_encoder E
  tfae_have 3 → 4 := fun hmax ↦ exists_veronese_linearSpline_of_matrixMaxDefinable hmax
  tfae_have 4 → 3 := by
    intro hver i j
    rcases hver i j with ⟨k, ℓ, hℓ, hfeq⟩
    rw [isMaxDefinablePoly_iff_isMaxMinPoly]
    have hvec : (fun v : Fin (n * p) → ℝ ↦
        f (Matrix.of fun a b ↦ v (finProdFinEquiv (a, b))) i j) = ℓ ∘ veronese (n * p) k := by
      funext v
      rw [hfeq, veroneseMat_def]
      dsimp only [Function.comp_apply, Matrix.of_apply]
      have hidx_eq : (fun idx : Fin (n * p) ↦
          v (finProdFinEquiv (finProdFinEquiv.symm idx))) = v :=
        funext fun idx ↦ congrArg v (finProdFinEquiv.apply_symm_apply idx)
      rw [hidx_eq]
    let e := Fintype.equivFin (MonomialExp (Fin (n * p)) k)
    have hℓ_fin := isSemialgebraicSpline_of_equiv e hℓ
    have hsp := IsSemialgebraicSpline.comp
      (g := fun (mIdx : Fin (Fintype.card (MonomialExp (Fin (n * p)) k)))
          (v : Fin (n * p) → ℝ) ↦ veronese (n * p) k v (e.symm mIdx))
      (fun mIdx ↦ isSemialgebraicSpline_veroneseOn (Fin (n * p)) k (e.symm mIdx)) hℓ_fin
    have hrew : (fun v : Fin (n * p) → ℝ ↦
        f (Matrix.of fun a b ↦ v (finProdFinEquiv (a, b))) i j) =
        fun v ↦ (fun u : Fin (Fintype.card (MonomialExp (Fin (n * p)) k)) → ℝ ↦
          ℓ (fun α ↦ u (e α)))
          (fun mIdx ↦ veronese (n * p) k v (e.symm mIdx)) := by
      rw [hvec]
      funext v
      dsimp only [Function.comp_apply]
      congr 1
      funext α
      simp [e]
    rw [hrew]
    exact hPB (n * p) (k * 1) _ hsp
  tfae_have 3 → 2 := thm2_maxDefinable_is_encoder
  tfae_have 1 → 3 := by
    rintro ⟨k, hf⟩ i j
    rw [isMaxDefinablePoly_iff_isMaxMinPoly]
    exact hPB (n * p) k _ (isSemialgebraicSpline_of_equiv finProdFinEquiv (hf i j))
  tfae_finish

/-- Corollary `\label{cor:auto}` (first statement): every autoregressive max-definable matrix
function `f : ℝ^{n × p} → ℝ^{m × p}` is realized by a finite-depth ReLU decoder whose
feed-forward networks each have one hidden layer. -/
theorem cor_auto_maxDefinable_is_decoder {n p m : ℕ}
    {f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ}
    (hauto : IsAutoregressive f) (hf : IsMatrixMaxDefinable f) :
    ∃ (t : ℕ) (D : ReluDecoder t p n m),
      D.HasOneLayerFFNs ∧ ∀ X : Matrix (Fin n) (Fin p) ℝ, D.eval X = f X := by
  rcases exists_iterQuadVeronese_linearSpline_factor f
    (exists_veronese_linearSpline_of_matrixMaxDefinable hf) with ⟨t, ht, g, hg, hfg⟩
  rcases exists_encoder_and_decoder_of_iterQuadVeronese_linearSpline ht g hg with
    ⟨L, _, ⟨D, hD1, hDeval⟩⟩
  refine ⟨L, D, hD1, fun X ↦ ?_⟩
  rw [hDeval X]
  ext i j
  let X_le : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun a b ↦ if b ≤ j then X a b else 0
  have hcol : ∀ c ≤ j, ∀ a : Fin n, X_le a c = X a c := fun c hc a ↦ by
    simp [X_le, hc]
  have hauto_ij : f X_le i j = f X i j := hauto X_le X j hcol i
  rw [← hauto_ij, hfg X_le i j]
  dsimp only [Matrix.of_apply]
  congr 2

/-- Corollary `\label{cor:auto}` (second statement): if the Pierce–Birkhoff conjecture holds,
then every degree-`k` autoregressive matrix spline `f : ℝ^{n × p} → ℝ^{m × p}` is realized by a
finite-depth ReLU decoder whose feed-forward networks each have one hidden layer. -/
theorem cor_auto_spline_is_decoder_of_pierceBirkhoff (hPB : PierceBirkhoffConjecture)
    {n p m k : ℕ} {f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ}
    (hauto : IsAutoregressive f) (hf : IsMatrixSpline k f) :
    ∃ (t : ℕ) (D : ReluDecoder t p n m),
      D.HasOneLayerFFNs ∧ ∀ X : Matrix (Fin n) (Fin p) ℝ, D.eval X = f X := by
  have hmax : IsMatrixMaxDefinable f := by
    intro i j
    rw [isMaxDefinablePoly_iff_isMaxMinPoly]
    exact hPB (n * p) k _ (isSemialgebraicSpline_of_equiv finProdFinEquiv (hf i j))
  exact cor_auto_maxDefinable_is_decoder hauto hmax

end MainResults

end Papers.arxiv_2408_09624
