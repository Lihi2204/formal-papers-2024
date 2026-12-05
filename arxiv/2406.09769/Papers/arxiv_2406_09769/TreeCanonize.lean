module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v1), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
public import Papers.arxiv_2406_09769.CanonicalForm

/-!
# Post-Order Tree Tensor Network Canonicalization (`alg:canonize`)

Formalization (using only the standard Lean axioms, without `sorry`) of single-edge thin-QR and
rank-`χ` truncated SVD canonicalization steps, post-order tree traversals `canonize` and
`canonizeTrunc`, and concrete 3-vertex path witnesses (`alg:canonize`, `2d.tex:101-119`):

- **Single-step QR & truncated SVD** (`canonizeStep`, `canonizeTruncStep`): thin-QR factorization
  and rank-`χ` SVD truncation (`2d.tex:112`), producing isometric cores, updated bond dimensions
  `min (thinQRRank G u p hup) χ ≤ r e` bounded by `χ`, and exact `eval` preservation above rank.
- **Post-order canonicalization** (`canonize`, `canonizeTrunc`): decreasing-distance traversal
  establishing `IsCanonicalForm` and orthonormal `subtreeMat` across every parent edge, bond bounds
  `≤ χ`, non-inflation `≤ r e`, and lossless exactness whenever `∀ e, r e ≤ χ`.
- **Witnesses** (`path3TreeTensor_canonize_witness`, `path3TreeTensor_canonizeTrunc_witness`):
  non-degenerate `pathGraph 3` checks for lossless `canonize` and `χ = 2, 1` `canonizeTrunc`.

## Source correspondence and formalization notes

* `2d.tex:101-119`: `canonizeStepBondDim`, `thinQRRank`, `thinQRRank_le_bondDim`, `canonizeStep`,
  `canonizeStep_isOrthogonalToward`, `canonizeStep_isOrthogonalToward_of_ne`,
  `canonizeStep_preserves_eval`, `canonizeTruncRank`, `canonizeTruncU`, `canonizeTruncRhat`,
  `canonizeTruncStep`, `canonizeTruncStep_isOrthogonalToward`,
  `canonizeTruncStep_isOrthogonalToward_of_ne`, `canonizeTruncStep_preserves_eval_of_le`,
  `canonizeBondDim`, `canonize`, `canonize_preserves_eval`, `canonize_isCanonicalForm`,
  `canonize_subtreeMat_isUnitaryCols`, `canonizeTruncBondDim`, `canonizeTrunc`,
  `canonizeTrunc_isCanonicalForm`, `canonizeTrunc_subtreeMat_isUnitaryCols`,
  `canonizeTrunc_bondDim_le`, `canonizeTrunc_bondDim_le_forall`, `canonizeTrunc_bondDim_le_init`,
  `canonizeTrunc_preserves_eval_of_le`, `path3TreeTensor_canonize_witness`,
  `path3TreeTensor_canonizeTrunc_witness`.
* **Source note**: In `alg:canonize` (`2d.tex:110`), the text writes `canonical_form_T(u, v)` at
  step `v` with parent `u = parent(T_r, v)`, whereas the post-order traversal orthogonalizes the
  subtree on `v`'s side towards `(v, u)`; the formalization matches this post-order invariant.
-/

public section

namespace Papers.arxiv_2406_09769

section PostOrderTreeCanonize

open TreeTensorNetwork SimpleGraph
open scoped Matrix

private lemma isUnitaryCols_tr {ι κ : Type*} [Fintype ι] [DecidableEq κ] {Q : Matrix ι κ ℝ}
    (hQ : Q.IsUnitaryCols) : Matrix.transpose Q * Q = 1 := by
  simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ

section CanonizeStep

private lemma adj_edge_ne_of_ne {V : Type*} {T : SimpleGraph V} {u p : V} (hup : T.Adj u p)
    {b : T.neighborSet u} (hb : b.1 ≠ p) : (⟨s(u, b.1), b.2⟩ : T.edgeSet) ≠ ⟨s(u, p), hup⟩ :=
  fun h ↦ hb (Sym2.congr_right.mp (congrArg Subtype.val h))

private lemma edge_ne_of_adj_ne {V : Type*} {T : SimpleGraph V} {u p w q : V} (hwu : w ≠ u)
    (hwp : w ≠ p) (hwq : T.Adj w q) (hup : T.Adj u p) :
    (⟨s(w, q), hwq⟩ : T.edgeSet) ≠ ⟨s(u, p), hup⟩ := fun h ↦ by
  have h' : s(w, q) = s(u, p) := congrArg Subtype.val h
  rcases Sym2.mem_iff.mp (h' ▸ Sym2.mem_mk_left w q) with rfl | rfl <;> contradiction

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩

private lemma exists_thin_qr_matrix {ι : Type*} [Fintype ι] {c : ℕ} (M : Matrix ι (Fin c) ℝ) :
    ∃ (k : ℕ) (Q : Matrix ι (Fin k) ℝ) (Rmat : Matrix (Fin k) (Fin c) ℝ),
      Q.IsUnitaryCols ∧ Q * Rmat = M ∧ k ≤ c := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨Q₁, R₁, π, hQ₁, -, -, -, -, hA, -⟩ :=
    Matrix.exists_thin_cpqr_factorization (M.submatrix e.symm id)
  refine ⟨_, Q₁.submatrix e id, R₁ * (π.permMatrix ℝ)ᴴ,
    isUnitaryCols_submatrix_equiv hQ₁ e (Equiv.refl _), ?_, (M.submatrix e.symm id).rank_le_width⟩
  ext row col; have hrow := congr_fun (congr_fun hA (e row)) col
  simp only [Matrix.mul_assoc] at hrow
  simpa [Matrix.mul_apply, Matrix.submatrix_apply] using hrow.symm

section BondDim

variable {V : Type*} [DecidableEq V] {T : SimpleGraph V}

/-- Updated bond dimension map after a thin-QR canonicalization step at `u` towards `p`:
the edge `s(u, p)` gets column rank `k`, while all other edges retain their bond dimension. -/
def canonizeStepBondDim (r : T.edgeSet → ℕ) (u p : V) (hup : T.Adj u p) (k : ℕ) :
    T.edgeSet → ℕ :=
  fun e ↦ if e = ⟨s(u, p), T.mem_edgeSet.mpr hup⟩ then k else r e

theorem canonizeStepBondDim_def (r : T.edgeSet → ℕ) (u p : V) (hup : T.Adj u p) (k : ℕ) :
    canonizeStepBondDim r u p hup k =
      fun e ↦ if e = ⟨s(u, p), T.mem_edgeSet.mpr hup⟩ then k else r e := by
  ext e; simp only [canonizeStepBondDim]

@[simp] theorem canonizeStepBondDim_self (r : T.edgeSet → ℕ) (u p : V) (hup : T.Adj u p)
    (k : ℕ) : canonizeStepBondDim r u p hup k ⟨s(u, p), hup⟩ = k := by simp [canonizeStepBondDim]

@[simp] theorem canonizeStepBondDim_of_ne (r : T.edgeSet → ℕ) (u p : V) (hup : T.Adj u p)
    (k : ℕ) {e : T.edgeSet} (he : e ≠ ⟨s(u, p), hup⟩) :
    canonizeStepBondDim r u p hup k e = r e := by simp [canonizeStepBondDim, he]

end BondDim

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} [DecidableRel T.Adj]

/-- Thin-QR rank of the core matricization `coreUnfold G u p hup`. -/
noncomputable def thinQRRank (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) : ℕ :=
  (exists_thin_qr_matrix (coreUnfold G u p hup)).choose

private noncomputable def thinQRQ (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) :
    Matrix (CoreRowIdx T Vext n r u p) (Fin (thinQRRank G u p hup)) ℝ :=
  (exists_thin_qr_matrix (coreUnfold G u p hup)).choose_spec.choose

private noncomputable def thinQRR (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) :
    Matrix (Fin (thinQRRank G u p hup)) (Fin (r ⟨s(u, p), hup⟩)) ℝ :=
  (exists_thin_qr_matrix (coreUnfold G u p hup)).choose_spec.choose_spec.choose

private lemma thinQRQ_isUnitaryCols (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) :
    (thinQRQ G u p hup).IsUnitaryCols :=
  (exists_thin_qr_matrix (coreUnfold G u p hup)).choose_spec.choose_spec.choose_spec.1

private lemma thinQRQ_mul_thinQRR (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) :
    thinQRQ G u p hup * thinQRR G u p hup = coreUnfold G u p hup :=
  (exists_thin_qr_matrix (coreUnfold G u p hup)).choose_spec.choose_spec.choose_spec.2.1

/-- The thin-QR rank of `coreUnfold G u p hup` never exceeds the original bond dimension
`r ⟨s(u, p), hup⟩`. -/
theorem thinQRRank_le_bondDim (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) :
    thinQRRank G u p hup ≤ r ⟨s(u, p), hup⟩ :=
  (exists_thin_qr_matrix (coreUnfold G u p hup)).choose_spec.choose_spec.choose_spec.2.2

omit [Fintype V] [DecidableRel T.Adj] in
private noncomputable def factorStepVertexCore (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) (k : ℕ) (Qmat : Matrix (CoreRowIdx T Vext n r u p) (Fin k) ℝ)
    (Rmat : Matrix (Fin k) (Fin (r ⟨s(u, p), hup⟩)) ℝ) (w : V)
    (iw : Fin (if hw : w ∈ Vext then n ⟨w, hw⟩ else 1))
    (α : (b : T.neighborSet w) →
      Fin (canonizeStepBondDim r u p hup k ⟨s(w, b.1), b.2⟩)) : ℝ :=
  if hwu : w = u then
    let αu : (b : T.neighborSet u) →
        Fin (canonizeStepBondDim r u p hup k ⟨s(u, b.1), b.2⟩) := hwu ▸ α
    let iwu : Fin (if hw : u ∈ Vext then n ⟨u, hw⟩ else 1) := hwu ▸ iw
    Qmat (iwu, fun b ↦
        Fin.cast (canonizeStepBondDim_of_ne r u p hup _ (adj_edge_ne_of_ne hup b.2)) (αu b.1))
      (Fin.cast (canonizeStepBondDim_self r u p hup _) (αu ⟨p, hup⟩))
  else if hwp : w = p then
    let αp : (b : T.neighborSet p) →
        Fin (canonizeStepBondDim r u p hup k ⟨s(p, b.1), b.2⟩) := hwp ▸ α
    let iwp : Fin (if hw : p ∈ Vext then n ⟨p, hw⟩ else 1) := hwp ▸ iw
    let γ : Fin k := Fin.cast (by
      rw [show (⟨s(p, u), hup.symm⟩ : T.edgeSet) = ⟨s(u, p), hup⟩ from Subtype.ext Sym2.eq_swap]
      exact canonizeStepBondDim_self r u p hup _) (αp ⟨u, hup.symm⟩)
    ∑ β : Fin (r ⟨s(u, p), hup⟩),
      Rmat γ β * vertexCore G p iwp fun b ↦
        if hb : b.1 = u then Fin.cast (congrArg r (Subtype.ext (hb ▸ Sym2.eq_swap))) β
        else Fin.cast (canonizeStepBondDim_of_ne r u p hup _ (fun heq ↦
          adj_edge_ne_of_ne hup.symm hb (heq.trans (Subtype.ext Sym2.eq_swap)))) (αp b)
  else vertexCore G w iw fun b ↦
    Fin.cast (canonizeStepBondDim_of_ne r u p hup _ (edge_ne_of_adj_ne hwu hwp b.2 hup)) (α b)

omit [Fintype V] [DecidableRel T.Adj] in
private noncomputable def factorStep (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (k : ℕ) (Qmat : Matrix (CoreRowIdx T Vext n r u p) (Fin k) ℝ)
    (Rmat : Matrix (Fin k) (Fin (r ⟨s(u, p), hup⟩)) ℝ) :
    TreeTensor T Vext n (canonizeStepBondDim r u p hup k) ℝ where
  extCore x ix α :=
    factorStepVertexCore G u p hup k Qmat Rmat x.1 (Fin.cast (dite_eq_left x.2).symm ix) α
  intCore x α :=
    factorStepVertexCore G u p hup k Qmat Rmat x.1 (Fin.cast (dite_eq_right x.2).symm 0) α

omit [Fintype V] [DecidableRel T.Adj] in
private lemma vertexCore_factorStep (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (k : ℕ) (Qmat : Matrix (CoreRowIdx T Vext n r u p) (Fin k) ℝ)
    (Rmat : Matrix (Fin k) (Fin (r ⟨s(u, p), hup⟩)) ℝ)
    (w : V) (iw : Fin (if hw : w ∈ Vext then n ⟨w, hw⟩ else 1))
    (α : (b : T.neighborSet w) →
      Fin (canonizeStepBondDim r u p hup k ⟨s(w, b.1), b.2⟩)) :
    vertexCore (factorStep G u p hup k Qmat Rmat) w iw α =
      factorStepVertexCore G u p hup k Qmat Rmat w iw α := by
  by_cases hw : w ∈ Vext
  · rw [vertexCore_of_mem _ hw]; simp [factorStep]
  · rw [vertexCore_of_notMem _ hw]; simp only [factorStep]
    exact congrArg (factorStepVertexCore G u p hup k Qmat Rmat w · α)
      (Fin.ext (by have := iw.isLt; simp [hw] at this; simp; omega))

private lemma factorStep_isOrthogonalToward (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) (k : ℕ) (Qmat : Matrix (CoreRowIdx T Vext n r u p) (Fin k) ℝ)
    (Rmat : Matrix (Fin k) (Fin (r ⟨s(u, p), hup⟩)) ℝ) (hQ : Qmat.IsUnitaryCols) :
    IsOrthogonalToward (factorStep G u p hup k Qmat Rmat) u p hup := by
  let r' := canonizeStepBondDim r u p hup k
  let e_row : CoreRowIdx T Vext n r' u p ≃ CoreRowIdx T Vext n r u p := Equiv.prodCongr (.refl _)
    (Equiv.piCongrRight fun b ↦
      finCastEquiv (canonizeStepBondDim_of_ne r u p hup _ (adj_edge_ne_of_ne hup b.2)))
  let e_col : Fin (r' ⟨s(u, p), hup⟩) ≃ Fin k :=
    finCastEquiv (canonizeStepBondDim_self r u p hup _)
  rw [isOrthogonalToward_iff, show coreUnfold (factorStep G u p hup k Qmat Rmat) u p hup =
      Qmat.submatrix e_row e_col from by
    ext row col
    rw [coreUnfold_apply, vertexCore_factorStep, factorStepVertexCore, dite_eq_left rfl]
    exact congr (congrArg Qmat (Prod.ext rfl (funext fun b ↦ Fin.ext (by
      simp [e_row, finCastEquiv, combineCoreBond_of_ne _ _ _ _ _ _ b.2]))))
      (Fin.ext (by simp [e_col, finCastEquiv]))]
  exact isUnitaryCols_submatrix_equiv hQ e_row e_col

private lemma factorStep_isOrthogonalToward_of_ne (G : TreeTensor T Vext n r ℝ) {u p w q : V}
    (hup : T.Adj u p) (k : ℕ) (Qmat : Matrix (CoreRowIdx T Vext n r u p) (Fin k) ℝ)
    (Rmat : Matrix (Fin k) (Fin (r ⟨s(u, p), hup⟩)) ℝ)
    (hwu : w ≠ u) (hwp : w ≠ p) (hwq : T.Adj w q) (hw : IsOrthogonalToward G w q hwq) :
    IsOrthogonalToward (factorStep G u p hup k Qmat Rmat) w q hwq := by
  let r' := canonizeStepBondDim r u p hup k
  let e_row : CoreRowIdx T Vext n r' w q ≃ CoreRowIdx T Vext n r w q := Equiv.prodCongr (.refl _)
    (Equiv.piCongrRight fun b ↦
      finCastEquiv (canonizeStepBondDim_of_ne r u p hup _ (edge_ne_of_adj_ne hwu hwp b.1.2 hup)))
  let e_col : Fin (r' ⟨s(w, q), hwq⟩) ≃ Fin (r ⟨s(w, q), hwq⟩) :=
    finCastEquiv (canonizeStepBondDim_of_ne r u p hup _ (edge_ne_of_adj_ne hwu hwp hwq hup))
  rw [isOrthogonalToward_iff, show coreUnfold (factorStep G u p hup k Qmat Rmat) w q hwq =
      (coreUnfold G w q hwq).submatrix e_row e_col from by
    ext row col
    rw [coreUnfold_apply, vertexCore_factorStep, factorStepVertexCore, dite_eq_right hwu,
      dite_eq_right hwp, Matrix.submatrix_apply, coreUnfold_apply]
    refine congrArg (vertexCore G w row.1) (funext fun b ↦ Fin.ext ?_)
    by_cases hbq : b.1 = q
    · obtain rfl : b = ⟨q, hwq⟩ := Subtype.ext hbq; simp [e_col, finCastEquiv]
    · simp [hbq, e_row, finCastEquiv]]
  exact isUnitaryCols_submatrix_equiv ((isOrthogonalToward_iff G w q hwq).mp hw) e_row e_col

private def vertExtSplitEquiv (V : Type*) (Vext : Finset V) [DecidablePred (· ∈ Vext)] :
    V ≃ ↥Vext ⊕ {w : V // w ∉ Vext} where
  toFun w := if hw : w ∈ Vext then .inl ⟨w, hw⟩ else .inr ⟨w, hw⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv w := by by_cases hw : w ∈ Vext <;> simp [hw]
  right_inv | .inl ⟨_, hw⟩ => by simp [hw] | .inr ⟨_, hw⟩ => by simp [hw]

private lemma eval_eq_sum_prod_vertexCore (G : TreeTensor T Vext n r ℝ)
    (i : (k : Vext) → Fin (n k)) :
    G.eval i = ∑ α : (e : T.edgeSet) → Fin (r e), ∏ w : V,
      vertexCore G w (if hw : w ∈ Vext then Fin.cast (dite_eq_left hw).symm (i ⟨w, hw⟩)
        else Fin.cast (dite_eq_right hw).symm 0) (restrictBond α w) := by
  rw [TreeTensor.eval_def]; refine Finset.sum_congr rfl fun α _ ↦ ?_; symm
  let e := vertExtSplitEquiv V Vext
  rw [Fintype.prod_equiv e _ (Sum.elim (fun k : Vext ↦ G.extCore k (i k) (restrictBond α k.1))
      (fun k : {w : V // w ∉ Vext} ↦ G.intCore k (restrictBond α k.1))) fun w ↦ by
    by_cases hw : w ∈ Vext
    · simp [e, vertExtSplitEquiv, hw, vertexCore_of_mem]
    · simp [e, vertExtSplitEquiv, hw, vertexCore_of_notMem], Fintype.prod_sum_type]
  simp

private def edgeSplitCastEquiv {E : Type*} [DecidableEq E] (e₀ : E) (r r' : E → ℕ)
    {k : ℕ} (hk : r' e₀ = k) (hr : ∀ e ≠ e₀, r' e = r e) :
    ((e : E) → Fin (r' e)) ≃ Fin k × ((e : {e : E // e ≠ e₀}) → Fin (r e.1)) where
  toFun α := (Fin.cast hk (α e₀), fun e ↦ Fin.cast (hr e.1 e.2) (α e.1))
  invFun p e := if he : e = e₀ then Fin.cast ((congrArg r' he).trans hk).symm p.1
    else Fin.cast (hr e he).symm (p.2 ⟨e, he⟩)
  left_inv α := funext fun e ↦ by by_cases he : e = e₀ <;> [subst he; skip] <;> simp [*]
  right_inv p := Prod.ext (Fin.ext (by simp)) (funext fun e ↦ Fin.ext (by simp [e.2]))

private lemma factorStep_preserves_eval_of_eq (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) (k : ℕ) (Qmat : Matrix (CoreRowIdx T Vext n r u p) (Fin k) ℝ)
    (Rmat : Matrix (Fin k) (Fin (r ⟨s(u, p), hup⟩)) ℝ)
    (hfac : Qmat * Rmat = coreUnfold G u p hup) :
    (factorStep G u p hup k Qmat Rmat).eval = G.eval := by
  funext i
  let e₀ : T.edgeSet := ⟨s(u, p), hup⟩
  let G' := factorStep G u p hup k Qmat Rmat
  let e_α' := edgeSplitCastEquiv e₀ r (canonizeStepBondDim r u p hup k)
    (canonizeStepBondDim_self r u p hup k) (fun _ he ↦ canonizeStepBondDim_of_ne r u p hup k he)
  let e_α := edgeSplitCastEquiv e₀ r r rfl (fun _ _ ↦ rfl)
  let iv (w : V) : Fin (if hw : w ∈ Vext then n ⟨w, hw⟩ else 1) :=
    if hw : w ∈ Vext then Fin.cast (dite_eq_left hw).symm (i ⟨w, hw⟩)
    else Fin.cast (dite_eq_right hw).symm 0
  let S := (Finset.univ.erase u).erase p
  have hS_ne {w : V} (hw : w ∈ S) : w ≠ u ∧ w ≠ p :=
    ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩
  have hprod_split {r₁ : T.edgeSet → ℕ} (H : TreeTensor T Vext n r₁ ℝ)
      (α : (e : T.edgeSet) → Fin (r₁ e)) :
      (∏ w : V, vertexCore H w (iv w) (restrictBond α w)) =
        (vertexCore H u (iv u) (restrictBond α u) * vertexCore H p (iv p) (restrictBond α p)) *
          ∏ w ∈ S.attach, vertexCore H w.1 (iv w.1) (restrictBond α w.1) := by
    rw [Finset.prod_attach S (fun w ↦ vertexCore H w (iv w) (restrictBond α w)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hup.ne.symm, Finset.mem_univ p⟩),
      mul_assoc]
  rw [eval_eq_sum_prod_vertexCore G' i, eval_eq_sum_prod_vertexCore G i]
  change (∑ α, ∏ w : V, vertexCore G' w (iv w) (restrictBond α w)) =
    ∑ α, ∏ w : V, vertexCore G w (iv w) (restrictBond α w)
  conv_lhs => rw [← e_α'.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [← e_α.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α_rest _ ↦ ?_
  let restProd : ℝ := ∏ w ∈ S.attach, vertexCore G w.1 (iv w.1) fun b ↦
    α_rest ⟨⟨s(w.1, b.1), b.2⟩, edge_ne_of_adj_ne (hS_ne w.2).1 (hS_ne w.2).2 b.2 hup⟩
  have hLHS_rest (γ : Fin k) : (∏ w ∈ S.attach, vertexCore G' w.1 (iv w.1)
      (restrictBond (e_α'.symm (γ, α_rest)) w.1)) = restProd := Finset.prod_congr rfl fun w _ ↦ by
    have ⟨hwu, hwp⟩ := hS_ne w.2
    rw [vertexCore_factorStep, factorStepVertexCore, dite_eq_right hwu, dite_eq_right hwp]
    exact congrArg (vertexCore G w.1 (iv w.1)) (funext fun b ↦ Fin.ext (by
      simp [restrictBond_apply, e_α', edgeSplitCastEquiv, e₀, edge_ne_of_adj_ne hwu hwp b.2 hup]))
  have hRHS_rest (β : Fin (r e₀)) : (∏ w ∈ S.attach, vertexCore G w.1 (iv w.1)
      (restrictBond (e_α.symm (β, α_rest)) w.1)) = restProd := Finset.prod_congr rfl fun w _ ↦
    congrArg (vertexCore G w.1 (iv w.1)) (funext fun b ↦ Fin.ext (by
      simp [restrictBond_apply, e_α, edgeSplitCastEquiv, e₀,
        edge_ne_of_adj_ne (hS_ne w.2).1 (hS_ne w.2).2 b.2 hup]))
  simp_rw [hprod_split G', hprod_split G, hLHS_rest, hRHS_rest, ← Finset.sum_mul]; congr 1
  let row_u : (b : {b : T.neighborSet u // b.1 ≠ p}) → Fin (r ⟨s(u, b.1.1), b.1.2⟩) :=
    fun b ↦ α_rest ⟨⟨s(u, b.1.1), b.1.2⟩, adj_edge_ne_of_ne hup b.2⟩
  have hU' (γ : Fin k) : vertexCore G' u (iv u) (restrictBond (e_α'.symm (γ, α_rest)) u) =
      Qmat (iv u, row_u) γ := by
    rw [vertexCore_factorStep, factorStepVertexCore, dite_eq_left rfl]
    refine congr (congrArg Qmat (Prod.ext (Fin.ext rfl) (funext fun b ↦ Fin.ext ?_)))
      (Fin.ext (by simp [restrictBond_apply, e_α', edgeSplitCastEquiv, e₀]))
    simp [row_u, restrictBond_apply, e_α', edgeSplitCastEquiv, e₀, adj_edge_ne_of_ne hup b.2]
  have hP' (γ : Fin k) : vertexCore G' p (iv p) (restrictBond (e_α'.symm (γ, α_rest)) p) =
      ∑ β : Fin (r e₀), Rmat γ β *
        vertexCore G p (iv p) (restrictBond (e_α.symm (β, α_rest)) p) := by
    rw [vertexCore_factorStep, factorStepVertexCore, dite_eq_right hup.ne.symm, dite_eq_left rfl]
    refine Finset.sum_congr rfl fun β _ ↦ congrArg₂ (· * ·)
      (congrArg (fun x ↦ Rmat x β)
        (Fin.ext (by simp [restrictBond_apply, e_α', edgeSplitCastEquiv, e₀, Sym2.eq_swap])))
      (congrArg₂ (vertexCore G p) (Fin.ext rfl) (funext fun b ↦ Fin.ext ?_))
    by_cases hbu : b.1 = u
    · subst hbu; simp [restrictBond_apply, e_α, edgeSplitCastEquiv, e₀, Sym2.eq_swap]
    · have hne : (⟨s(p, b.1), b.2⟩ : T.edgeSet) ≠ e₀ :=
        fun heq ↦ adj_edge_ne_of_ne hup.symm hbu (heq.trans (Subtype.ext Sym2.eq_swap))
      simp [hbu, restrictBond_apply, e_α', e_α, edgeSplitCastEquiv, e₀, hne]
  have hU (β : Fin (r e₀)) : vertexCore G u (iv u) (restrictBond (e_α.symm (β, α_rest)) u) =
      coreUnfold G u p hup (iv u, row_u) β := by
    rw [coreUnfold_apply]; refine congrArg (vertexCore G u (iv u)) (funext fun b ↦ Fin.ext ?_)
    by_cases hbp : b.1 = p
    · obtain rfl : b = ⟨p, hup⟩ := Subtype.ext hbp
      simp [restrictBond_apply, e_α, edgeSplitCastEquiv, e₀]
    · simp [combineCoreBond_of_ne _ _ _ _ _ _ hbp, row_u, restrictBond_apply, e_α,
        edgeSplitCastEquiv, e₀, adj_edge_ne_of_ne hup hbp]
  simp_rw [hU', hP', hU, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; simp_rw [← mul_assoc, ← Finset.sum_mul]; congr 1
  exact congr_fun (congr_fun hfac (iv u, row_u)) β

/-- Single thin-QR canonicalization step at vertex `u` towards neighbor `p` (`hup : T.Adj u p`):
factors `coreUnfold G u p hup = Q * R`, replaces `u`'s core with `Q`, and contracts `R` into
`p`. -/
noncomputable def canonizeStep (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) :
    TreeTensor T Vext n (canonizeStepBondDim r u p hup (thinQRRank G u p hup)) ℝ :=
  factorStep G u p hup (thinQRRank G u p hup) (thinQRQ G u p hup) (thinQRR G u p hup)

/-- After `canonizeStep G u p hup`, vertex `u` is orthogonalized towards `p`. -/
theorem canonizeStep_isOrthogonalToward (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) : IsOrthogonalToward (canonizeStep G u p hup) u p hup :=
  factorStep_isOrthogonalToward G u p hup _ _ _ (thinQRQ_isUnitaryCols G u p hup)

/-- `canonizeStep G u p hup` preserves `IsOrthogonalToward` at every vertex `w ∉ {u, p}`. -/
theorem canonizeStep_isOrthogonalToward_of_ne (G : TreeTensor T Vext n r ℝ) {u p w q : V}
    (hup : T.Adj u p) (hwu : w ≠ u) (hwp : w ≠ p) (hwq : T.Adj w q)
    (hw : IsOrthogonalToward G w q hwq) :
    IsOrthogonalToward (canonizeStep G u p hup) w q hwq :=
  factorStep_isOrthogonalToward_of_ne G hup _ _ _ hwu hwp hwq hw

/-- Single-step thin-QR canonicalization `canonizeStep` preserves `TreeTensor.eval` exactly. -/
theorem canonizeStep_preserves_eval (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) :
    (canonizeStep G u p hup).eval = G.eval :=
  factorStep_preserves_eval_of_eq G u p hup _ _ _ (thinQRQ_mul_thinQRR G u p hup)

end CanonizeStep

section CanonizeTruncStep

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} [DecidableRel T.Adj]

/-- Truncated bond dimension `min (thinQRRank G u p hup) χ` at vertex `u` towards `p`. -/
noncomputable def canonizeTruncRank (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (χ : ℕ) : ℕ := min (thinQRRank G u p hup) χ

theorem canonizeTruncRank_def (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (χ : ℕ) : canonizeTruncRank G u p hup χ = min (thinQRRank G u p hup) χ := by
  simp only [canonizeTruncRank]

theorem canonizeTruncRank_le_thinQRRank (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) (χ : ℕ) : canonizeTruncRank G u p hup χ ≤ thinQRRank G u p hup :=
  Nat.min_le_left _ _

theorem canonizeTruncRank_le_bondDim (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (χ : ℕ) : canonizeTruncRank G u p hup χ ≤ r ⟨s(u, p), hup⟩ :=
  (canonizeTruncRank_le_thinQRRank G u p hup χ).trans (thinQRRank_le_bondDim G u p hup)

theorem canonizeTruncRank_le (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (χ : ℕ) : canonizeTruncRank G u p hup χ ≤ χ := Nat.min_le_right _ _

theorem canonizeTruncRank_eq_of_le (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    {χ : ℕ} (hχ : thinQRRank G u p hup ≤ χ) :
    canonizeTruncRank G u p hup χ = thinQRRank G u p hup := Nat.min_eq_left hχ

private noncomputable def thinQRSvdU (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) :
    Matrix.unitaryGroup (Fin (thinQRRank G u p hup)) ℝ :=
  (Matrix.exists_unitary_full_svd (thinQRR G u p hup)).choose

private noncomputable def canonizeTruncUhat (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) (χ : ℕ) :
    Matrix (Fin (thinQRRank G u p hup)) (Fin (canonizeTruncRank G u p hup χ)) ℝ :=
  (thinQRSvdU G u p hup : Matrix _ _ ℝ).submatrix id
    (Fin.castLE (canonizeTruncRank_le_thinQRRank G u p hup χ))

/-- Rank-`χ` truncated orthonormal core factor `U_v` (`alg:canonize`). -/
noncomputable def canonizeTruncU (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (χ : ℕ) : Matrix (CoreRowIdx T Vext n r u p) (Fin (canonizeTruncRank G u p hup χ)) ℝ :=
  thinQRQ G u p hup * canonizeTruncUhat G u p hup χ

/-- Truncated non-orthogonal factor `\hat{R}_u = U_vᵀ (M_v R_u)` absorbed into parent `p`. -/
noncomputable def canonizeTruncRhat (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (χ : ℕ) : Matrix (Fin (canonizeTruncRank G u p hup χ)) (Fin (r ⟨s(u, p), hup⟩)) ℝ :=
  (canonizeTruncUhat G u p hup χ)ᵀ * thinQRR G u p hup

/-- Unconditional column orthonormality of `canonizeTruncU` for every truncation rank `χ`. -/
theorem canonizeTruncU_isUnitaryCols (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (χ : ℕ) : (canonizeTruncU G u p hup χ).IsUnitaryCols :=
  (thinQRQ_isUnitaryCols G u p hup).mul
    (Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup (thinQRSvdU G u p hup).2 _)

/-- Identity `canonizeTruncRhat = (canonizeTruncU)ᵀ * coreUnfold`. -/
theorem canonizeTruncRhat_eq (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p) (χ : ℕ) :
    canonizeTruncRhat G u p hup χ = (canonizeTruncU G u p hup χ)ᵀ * coreUnfold G u p hup := by
  rw [canonizeTruncU, Matrix.transpose_mul, Matrix.mul_assoc, ← thinQRQ_mul_thinQRR G u p hup,
    ← Matrix.mul_assoc (thinQRQ G u p hup)ᵀ, isUnitaryCols_tr (thinQRQ_isUnitaryCols G u p hup),
    Matrix.one_mul, canonizeTruncRhat]

/-- The rank-`χ` truncated factorization `U_v * \hat{R}_u` has matrix rank at most `χ`. -/
theorem canonizeTruncU_mul_Rhat_rank_le (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) (χ : ℕ) :
    (canonizeTruncU G u p hup χ * canonizeTruncRhat G u p hup χ).rank ≤ χ :=
  ((Matrix.rank_mul_le_left _ _).trans (by
    simpa using (canonizeTruncU G u p hup χ).rank_le_card_width)).trans
    (canonizeTruncRank_le G u p hup χ)

/-- When `thinQRRank G u p hup ≤ χ`, `canonizeTruncU * canonizeTruncRhat` reproduces
`coreUnfold G u p hup` identically. -/
theorem canonizeTruncU_mul_Rhat_eq_of_le (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    {χ : ℕ} (hχ : thinQRRank G u p hup ≤ χ) :
    canonizeTruncU G u p hup χ * canonizeTruncRhat G u p hup χ = coreUnfold G u p hup := by
  let k := thinQRRank G u p hup; let Uf : Matrix (Fin k) (Fin k) ℝ := thinQRSvdU G u p hup
  have hU_mul : Uf * Ufᵀ = 1 := by
    simpa [Uf, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp (thinQRSvdU G u p hup).2
  have hUU : canonizeTruncUhat G u p hup χ * (canonizeTruncUhat G u p hup χ)ᵀ = 1 := by
    ext i j; have hfull := congr_fun (congr_fun hU_mul i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, canonizeTruncUhat, Matrix.submatrix_apply,
      id_eq] at hfull ⊢
    rwa [← (finCastEquiv (canonizeTruncRank_eq_of_le G u p hup hχ)).sum_comp
      (fun x ↦ Uf i x * Uf j x)] at hfull
  rw [canonizeTruncU, canonizeTruncRhat, Matrix.mul_assoc (thinQRQ G u p hup),
    ← Matrix.mul_assoc (canonizeTruncUhat G u p hup χ), hUU, Matrix.one_mul,
    thinQRQ_mul_thinQRR G u p hup]

/-- Single rank-`χ` truncated canonicalization step at vertex `u` towards neighbor `p`
(`alg:canonize`): replaces `u`'s core with the rank-`min (thinQRRank G u p hup) χ` truncated
orthonormal factor `canonizeTruncU` and absorbs `canonizeTruncRhat` into `p`. -/
noncomputable def canonizeTruncStep (G : TreeTensor T Vext n r ℝ) (u p : V) (hup : T.Adj u p)
    (χ : ℕ) :
    TreeTensor T Vext n (canonizeStepBondDim r u p hup (canonizeTruncRank G u p hup χ)) ℝ :=
  factorStep G u p hup (canonizeTruncRank G u p hup χ) (canonizeTruncU G u p hup χ)
    (canonizeTruncRhat G u p hup χ)

/-- After `canonizeTruncStep G u p hup χ`, vertex `u` is orthogonalized towards `p` for every
`χ`. -/
theorem canonizeTruncStep_isOrthogonalToward (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) (χ : ℕ) : IsOrthogonalToward (canonizeTruncStep G u p hup χ) u p hup :=
  factorStep_isOrthogonalToward G u p hup _ _ _ (canonizeTruncU_isUnitaryCols G u p hup χ)

/-- `canonizeTruncStep G u p hup χ` preserves `IsOrthogonalToward` at every `w ∉ {u, p}`. -/
theorem canonizeTruncStep_isOrthogonalToward_of_ne (G : TreeTensor T Vext n r ℝ) {u p w q : V}
    (hup : T.Adj u p) (χ : ℕ) (hwu : w ≠ u) (hwp : w ≠ p) (hwq : T.Adj w q)
    (hw : IsOrthogonalToward G w q hwq) :
    IsOrthogonalToward (canonizeTruncStep G u p hup χ) w q hwq :=
  factorStep_isOrthogonalToward_of_ne G hup _ _ _ hwu hwp hwq hw

/-- When `thinQRRank G u p hup ≤ χ`, `canonizeTruncStep` preserves `TreeTensor.eval` exactly. -/
theorem canonizeTruncStep_preserves_eval_of_le (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) {χ : ℕ} (hχ : thinQRRank G u p hup ≤ χ) :
    (canonizeTruncStep G u p hup χ).eval = G.eval :=
  factorStep_preserves_eval_of_eq G u p hup _ _ _ (canonizeTruncU_mul_Rhat_eq_of_le G u p hup hχ)

end CanonizeTruncStep

section PostOrderCanonize

section PostOrderList

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}

private noncomputable def postOrderVerts (T : SimpleGraph V) (o : V) : List V :=
  (Finset.univ.erase o).toList.mergeSort
    (fun x y ↦ decide (T.vertexLength o y ≤ T.vertexLength o x))

private lemma mem_postOrderVerts (o v : V) : v ∈ postOrderVerts T o ↔ v ≠ o := by
  rw [postOrderVerts, (List.mergeSort_perm (Finset.univ.erase o).toList _).mem_iff]; simp

private lemma nodup_postOrderVerts (o : V) : (postOrderVerts T o).Nodup :=
  (List.mergeSort_perm (Finset.univ.erase o).toList _).nodup_iff.mpr (Finset.nodup_toList _)

private lemma pairwise_postOrderVerts (o : V) :
    (postOrderVerts T o).Pairwise (fun x y ↦ T.vertexLength o y ≤ T.vertexLength o x) :=
  @List.pairwise_mergeSort' _ (fun x y ↦ T.vertexLength o y ≤ T.vertexLength o x) _
    ⟨fun _ _ ↦ Nat.le_total _ _⟩ ⟨fun _ _ _ h1 h2 ↦ Nat.le_trans h2 h1⟩ _

end PostOrderList

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} [DecidableRel T.Adj]

private lemma foldl_postOrder_isCanonicalForm (hT : T.IsTree) (o : V)
    (one : (Σ r : T.edgeSet → ℕ, TreeTensor T Vext n r ℝ) → V →
      Σ r : T.edgeSet → ℕ, TreeTensor T Vext n r ℝ)
    (h_step : ∀ st v (hv : v ≠ o),
      IsOrthogonalToward (one st v).2 v (hT.treeParent o v) (hT.adj_treeParent hv).symm)
    (h_pres : ∀ st v, v ≠ o → ∀ w (hw : w ≠ o), w ≠ v → w ≠ hT.treeParent o v →
      IsOrthogonalToward st.2 w (hT.treeParent o w) (hT.adj_treeParent hw).symm →
      IsOrthogonalToward (one st v).2 w (hT.treeParent o w) (hT.adj_treeParent hw).symm)
    (G : TreeTensor T Vext n r ℝ) {v : V} (hv : v ≠ o) :
    IsCanonicalForm ((postOrderVerts T o).foldl one ⟨r, G⟩).2 hT v (hT.treeParent o v)
      (hT.adj_treeParent hv).symm := by
  have hinv (L : List V) : (∀ w ∈ L, w ≠ o) → L.Nodup →
      L.Pairwise (fun x y ↦ T.vertexLength o y ≤ T.vertexLength o x) →
      ∀ (r : T.edgeSet → ℕ) (G : TreeTensor T Vext n r ℝ) (x : V) (hx : x ≠ o),
        (x ∈ L ∨ (IsOrthogonalToward G x (hT.treeParent o x) (hT.adj_treeParent hx).symm ∧
          ∀ w ∈ L, T.vertexLength o w ≤ T.vertexLength o x)) →
        IsOrthogonalToward (L.foldl one ⟨r, G⟩).2 x (hT.treeParent o x)
          (hT.adj_treeParent hx).symm := by
    induction L with
    | nil => exact fun _ _ _ _ _ _ _ h ↦ h.elim (by simp) (·.1)
    | cons u L ih =>
      intro hne hnd hpw r G x hx h
      rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hpw; rw [List.foldl_cons]
      refine ih (fun w hw ↦ hne w (.tail u hw)) hnd.2 hpw.2 _ _ x hx ?_
      by_cases hxu : x = u
      · subst hxu; exact Or.inr ⟨h_step ⟨r, G⟩ x hx, fun w hw ↦ hpw.1 w hw⟩
      · rcases h with hm | ⟨hxG, hle⟩
        · exact Or.inl ((List.mem_cons.mp hm).resolve_left hxu)
        · have hu := hne u List.mem_cons_self
          have hlen := hle u List.mem_cons_self
          have hlp := hT.vertexLength_treeParent_add_one hu
          exact Or.inr ⟨h_pres ⟨r, G⟩ u hu x hx hxu (fun h ↦ by rw [h] at hlen; omega) hxG,
            fun w hw ↦ hle w (.tail u hw)⟩
  rw [isCanonicalForm_def]; intro w hw; have hno := notMem_edgeSide_root_treeParent hT hv
  exact isOrthogonalToward_of_eq (adj_treeParent_of_mem_edgeSide hT (hT.adj_treeParent hv).symm hw)
    (treeParent_eq_of_notMem_edgeSide hT (hT.adj_treeParent hv) hno hw)
    (hinv (postOrderVerts T o) (fun _ h ↦ (mem_postOrderVerts o _).mp h) (nodup_postOrderVerts o)
      (pairwise_postOrderVerts o) r G w (fun h ↦ hno (h ▸ hw))
      (Or.inl ((mem_postOrderVerts o w).mpr fun h ↦ hno (h ▸ hw))))

private noncomputable def canonizeOne (hT : T.IsTree) (o : V)
    (st : Σ r : T.edgeSet → ℕ, TreeTensor T Vext n r ℝ) (v : V) :
    Σ r : T.edgeSet → ℕ, TreeTensor T Vext n r ℝ :=
  if hv : v = o then st
  else ⟨_, canonizeStep st.2 v (hT.treeParent o v) (hT.adj_treeParent hv).symm⟩

private noncomputable def canonizeState (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V) :
    Σ r' : T.edgeSet → ℕ, TreeTensor T Vext n r' ℝ :=
  (postOrderVerts T o).foldl (canonizeOne hT o) ⟨r, G⟩

/-- Output bond dimensions produced by lossless post-order QR canonicalization `canonize`. -/
noncomputable def canonizeBondDim (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V) :
    T.edgeSet → ℕ := (canonizeState G hT o).1

/-- **Lossless post-order tree canonicalization (`alg:canonize`)** rooted at `o : V`:
applies thin QR towards `hT.treeParent o v` in decreasing distance order from `o`. -/
noncomputable def canonize (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V) :
    TreeTensor T Vext n (canonizeBondDim G hT o) ℝ := (canonizeState G hT o).2

private lemma foldl_canonizeOne_eval (hT : T.IsTree) (o : V) (L : List V) :
    ∀ st : Σ r : T.edgeSet → ℕ, TreeTensor T Vext n r ℝ,
      (L.foldl (canonizeOne hT o) st).2.eval = st.2.eval := by
  induction L with
  | nil => exact fun _ ↦ rfl
  | cons v L ih =>
    intro st; rw [List.foldl_cons, ih]; by_cases hv : v = o
    · rw [canonizeOne, dite_eq_left hv]
    · rw [canonizeOne, dite_eq_right hv]
      exact canonizeStep_preserves_eval st.2 v (hT.treeParent o v) (hT.adj_treeParent hv).symm

/-- **Lossless equivalence (`alg:canonize`).** Post-order QR canonicalization without truncation
preserves the contracted tensor network `TreeTensor.eval` identically. -/
theorem canonize_preserves_eval (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V) :
    (canonize G hT o).eval = G.eval :=
  foldl_canonizeOne_eval hT o (postOrderVerts T o) ⟨r, G⟩

/-- **Canonical form correctness (`alg:canonize`).** Every `v ≠ o` defines a canonical subtree
towards `hT.treeParent o v` after `canonize G hT o`. -/
theorem canonize_isCanonicalForm (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V)
    {v : V} (hv : v ≠ o) :
    IsCanonicalForm (canonize G hT o) hT v (hT.treeParent o v) (hT.adj_treeParent hv).symm :=
  foldl_postOrder_isCanonicalForm hT o (canonizeOne hT o)
    (fun st v hv ↦ by
      rw [canonizeOne, dite_eq_right hv]; exact canonizeStep_isOrthogonalToward st.2 _ _ _)
    (fun st v hv w hw hwu hwp hwo ↦ by
      rw [canonizeOne, dite_eq_right hv]
      exact canonizeStep_isOrthogonalToward_of_ne st.2 _ hwu hwp _ hwo) G hv

/-- Canonical form along any edge incident to the root (`def:canonical_form`, `alg:canonize` line
110): rooting `canonize` at `v` makes every adjacent branch `(u, v)` canonical towards `v`. -/
theorem canonize_isCanonicalForm_neighbor (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) :
    IsCanonicalForm (canonize G hT v) hT u v huv := by
  have hpar : hT.treeParent v u = v :=
    hT.isAncestor_treeParent_of_isChild ⟨huv.symm, hT.isAncestor_root v u⟩
  have hcan := canonize_isCanonicalForm G hT v huv.ne
  rw [isCanonicalForm_def] at hcan ⊢
  intro w hw
  have hw' : w ∈ T.edgeSide u (hT.treeParent v u) := by rwa [hpar]
  exact isOrthogonalToward_of_eq (adj_treeParent_of_mem_edgeSide hT huv hw)
    (by rw [hpar]) (hcan w hw')

/-- Orthonormal subtree contractions for `canonize G hT o`. -/
theorem canonize_subtreeMat_isUnitaryCols (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V)
    {v : V} (hv : v ≠ o) :
    (subtreeMat (canonize G hT o) v (hT.treeParent o v)
      (hT.adj_treeParent hv).symm).IsUnitaryCols :=
  (canonize_isCanonicalForm G hT o hv).subtreeMat_isUnitaryCols

private noncomputable def canonizeTruncOne (hT : T.IsTree) (o : V) (χ : ℕ)
    (st : Σ r : T.edgeSet → ℕ, TreeTensor T Vext n r ℝ) (v : V) :
    Σ r : T.edgeSet → ℕ, TreeTensor T Vext n r ℝ :=
  if hv : v = o then st
  else ⟨_, canonizeTruncStep st.2 v (hT.treeParent o v) (hT.adj_treeParent hv).symm χ⟩

private noncomputable def canonizeTruncState (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree)
    (o : V) (χ : ℕ) : Σ r' : T.edgeSet → ℕ, TreeTensor T Vext n r' ℝ :=
  (postOrderVerts T o).foldl (canonizeTruncOne hT o χ) ⟨r, G⟩

/-- Output bond dimensions produced by rank-`χ` truncated post-order canonicalization
`canonizeTrunc`. -/
noncomputable def canonizeTruncBondDim (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V)
    (χ : ℕ) : T.edgeSet → ℕ := (canonizeTruncState G hT o χ).1

/-- **Rank-`χ` truncated post-order tree canonicalization (`alg:canonize`)** rooted at `o : V`:
applies `canonizeTruncStep` towards `hT.treeParent o v` in decreasing distance order from `o`. -/
noncomputable def canonizeTrunc (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V) (χ : ℕ) :
    TreeTensor T Vext n (canonizeTruncBondDim G hT o χ) ℝ := (canonizeTruncState G hT o χ).2

/-- **Canonical form correctness for `canonizeTrunc` (`alg:canonize`).** Every `v ≠ o` defines a
canonical subtree towards `hT.treeParent o v` for every `χ : ℕ`. -/
theorem canonizeTrunc_isCanonicalForm (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V)
    (χ : ℕ) {v : V} (hv : v ≠ o) :
    IsCanonicalForm (canonizeTrunc G hT o χ) hT v (hT.treeParent o v)
      (hT.adj_treeParent hv).symm :=
  foldl_postOrder_isCanonicalForm hT o (canonizeTruncOne hT o χ)
    (fun st v hv ↦ by
      rw [canonizeTruncOne, dite_eq_right hv]
      exact canonizeTruncStep_isOrthogonalToward st.2 _ _ _ χ)
    (fun st v hv w hw hwu hwp hwo ↦ by
      rw [canonizeTruncOne, dite_eq_right hv]
      exact canonizeTruncStep_isOrthogonalToward_of_ne st.2 _ χ hwu hwp _ hwo) G hv

/-- Orthonormal subtree contractions for `canonizeTrunc G hT o χ`. -/
theorem canonizeTrunc_subtreeMat_isUnitaryCols (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree)
    (o : V) (χ : ℕ) {v : V} (hv : v ≠ o) :
    (subtreeMat (canonizeTrunc G hT o χ) v (hT.treeParent o v)
      (hT.adj_treeParent hv).symm).IsUnitaryCols :=
  (canonizeTrunc_isCanonicalForm G hT o χ hv).subtreeMat_isUnitaryCols

private lemma foldl_canonizeTruncOne_bondDim_le (hT : T.IsTree) (o : V) (χ : ℕ) (L : List V) :
    ∀ (r : T.edgeSet → ℕ) (G : TreeTensor T Vext n r ℝ) (x : V) (hx : x ≠ o),
      x ∈ L ∨ r ⟨s(x, hT.treeParent o x), (hT.adj_treeParent hx).symm⟩ ≤ χ →
      (L.foldl (canonizeTruncOne hT o χ) ⟨r, G⟩).1
        ⟨s(x, hT.treeParent o x), (hT.adj_treeParent hx).symm⟩ ≤ χ := by
  induction L with
  | nil => exact fun _ _ _ _ h ↦ h.elim (by simp) id
  | cons v L ih =>
    intro r G x hx h; rw [List.foldl_cons, canonizeTruncOne]; split_ifs with hv
    · exact ih r G x hx
        (h.imp (fun hm ↦ (List.mem_cons.mp hm).resolve_left fun h ↦ hx (h.trans hv)) id)
    · refine ih _ _ x hx ?_
      rcases h with hm | hr
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inr (by rw [canonizeStepBondDim_self]; exact canonizeTruncRank_le _ _ _ _ _)
        · exact Or.inl hm'
      · refine Or.inr ?_
        by_cases he : (⟨s(x, hT.treeParent o x), (hT.adj_treeParent hx).symm⟩ : T.edgeSet) =
            ⟨s(v, hT.treeParent o v), (hT.adj_treeParent hv).symm⟩
        · rw [he, canonizeStepBondDim_self]; exact canonizeTruncRank_le _ _ _ _ _
        · rw [canonizeStepBondDim_of_ne _ _ _ _ _ he]; exact hr

/-- Every parent edge `(v, treeParent o v)` (`v ≠ o`) in `canonizeTrunc G hT o χ` has bond
dimension at most `χ`. -/
theorem canonizeTrunc_bondDim_le (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V) (χ : ℕ)
    {v : V} (hv : v ≠ o) :
    canonizeTruncBondDim G hT o χ ⟨s(v, hT.treeParent o v), (hT.adj_treeParent hv).symm⟩ ≤ χ :=
  foldl_canonizeTruncOne_bondDim_le hT o χ (postOrderVerts T o) r G v hv
    (Or.inl ((mem_postOrderVerts o v).mpr hv))

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private lemma exists_treeParent_edge [Finite V] (hT : T.IsTree) (o : V) (e : T.edgeSet) :
    ∃ (v : V) (hv : v ≠ o), e = ⟨s(v, hT.treeParent o v), (hT.adj_treeParent hv).symm⟩ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
  have step {x y : V} (hxy : T.Adj x y) (hno : o ∉ T.edgeSide x y) :
      ∃ (v : V) (hv : v ≠ o), ⟨s(x, y), hxy⟩ =
        (⟨s(v, hT.treeParent o v), (hT.adj_treeParent hv).symm⟩ : T.edgeSet) := by
    have hxo : x ≠ o := fun h ↦ hno (h ▸ T.self_mem_edgeSide x y)
    have hpar := (@treeParent_eq_of_notMem_edgeSide V (Fintype.ofFinite V) T hT o y x x hxy.symm
      hno (T.self_mem_edgeSide x y)).trans
      (hT.isAncestor_treeParent_of_isChild ⟨hxy.symm, hT.isAncestor_root y x⟩)
    exact ⟨x, hxo, Subtype.ext (by simp [hpar])⟩
  have hab : T.Adj a b := he
  by_cases ho : o ∈ T.edgeSide b a
  · exact step hab ((@mem_edgeSide_swap_iff_notMem V (Fintype.ofFinite V) T hT a b hab o).mp ho)
  · obtain ⟨v, hv, h⟩ := step hab.symm ho
    exact ⟨v, hv, Subtype.ext (Sym2.eq_swap.trans (congrArg Subtype.val h))⟩

/-- Every edge of `T` in `canonizeTrunc G hT o χ` has bond dimension at most `χ`. -/
theorem canonizeTrunc_bondDim_le_forall (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V)
    (χ : ℕ) (e : T.edgeSet) : canonizeTruncBondDim G hT o χ e ≤ χ := by
  obtain ⟨v, hv, rfl⟩ := exists_treeParent_edge hT o e
  exact canonizeTrunc_bondDim_le G hT o χ hv

private lemma canonizeTruncStep_bondDim_le (G : TreeTensor T Vext n r ℝ) (u p : V)
    (hup : T.Adj u p) (χ : ℕ) (e : T.edgeSet) :
    canonizeStepBondDim r u p hup (canonizeTruncRank G u p hup χ) e ≤ r e := by
  by_cases he : e = ⟨s(u, p), hup⟩
  · subst he; rw [canonizeStepBondDim_self]; exact canonizeTruncRank_le_bondDim G u p hup χ
  · rw [canonizeStepBondDim_of_ne _ _ _ _ _ he]

private lemma foldl_canonizeTruncOne_bondDim_le_init (hT : T.IsTree) (o : V) (χ : ℕ)
    (L : List V) : ∀ (r : T.edgeSet → ℕ) (G : TreeTensor T Vext n r ℝ) (e : T.edgeSet),
      (L.foldl (canonizeTruncOne hT o χ) ⟨r, G⟩).1 e ≤ r e := by
  induction L with
  | nil => exact fun _ _ _ ↦ le_rfl
  | cons v L ih =>
    intro r G e; rw [List.foldl_cons, canonizeTruncOne]; split_ifs with hv
    · exact ih r G e
    · exact (ih _ _ e).trans (canonizeTruncStep_bondDim_le G v _ _ χ e)

/-- `canonizeTrunc` never increases any edge bond dimension beyond `r e`. -/
theorem canonizeTrunc_bondDim_le_init (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V)
    (χ : ℕ) (e : T.edgeSet) : canonizeTruncBondDim G hT o χ e ≤ r e :=
  foldl_canonizeTruncOne_bondDim_le_init hT o χ (postOrderVerts T o) r G e

private lemma foldl_canonizeTruncOne_eval_of_le (hT : T.IsTree) (o : V) (χ : ℕ) (L : List V) :
    ∀ (r : T.edgeSet → ℕ) (G : TreeTensor T Vext n r ℝ), (∀ e : T.edgeSet, r e ≤ χ) →
      (L.foldl (canonizeTruncOne hT o χ) ⟨r, G⟩).2.eval = G.eval := by
  induction L with
  | nil => exact fun _ _ _ ↦ rfl
  | cons v L ih =>
    intro r G hr; rw [List.foldl_cons]; by_cases hv : v = o
    · rw [canonizeTruncOne, dite_eq_left hv]; exact ih r G hr
    · rw [canonizeTruncOne, dite_eq_right hv]
      refine (ih _ _ fun e ↦ (canonizeTruncStep_bondDim_le G v _ _ χ e).trans (hr e)).trans ?_
      exact canonizeTruncStep_preserves_eval_of_le G v (hT.treeParent o v)
        (hT.adj_treeParent hv).symm ((thinQRRank_le_bondDim G v _ _).trans (hr _))

/-- **Lossless threshold for truncated canonicalization (`alg:canonize`).** Whenever every initial
bond dimension satisfies `r e ≤ χ`, `canonizeTrunc G hT o χ` preserves `TreeTensor.eval`
identically. -/
theorem canonizeTrunc_preserves_eval_of_le (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (o : V)
    {χ : ℕ} (hχ : ∀ e : T.edgeSet, r e ≤ χ) :
    (canonizeTrunc G hT o χ).eval = G.eval :=
  foldl_canonizeTruncOne_eval_of_le hT o χ (postOrderVerts T o) r G hχ

end PostOrderCanonize

section Path3Witness

/-- Non-trivial 3-vertex path tree tensor network (`pathGraph 3`, physical nodes `{0, 2}`,
internal node `1`, bond and physical dimensions `2`) failing orthogonality at `(0, 1)` before
canonicalization. -/
noncomputable def path3TreeTensor :
    TreeTensor (SimpleGraph.pathGraph 3) ({0, 2} : Finset (Fin 3)) (fun _ ↦ 2) (fun _ ↦ 2) ℝ where
  extCore x i α := if hx : (SimpleGraph.pathGraph 3).Adj x.1 1 then
      if i = α ⟨1, hx⟩ then (if x.1 = 0 then 2 else 1) else 0 else 0
  intCore x α :=
    if hx : (SimpleGraph.pathGraph 3).Adj x.1 0 ∧ (SimpleGraph.pathGraph 3).Adj x.1 2 then
      if α ⟨0, hx.1⟩ = α ⟨2, hx.2⟩ then 1 else 0 else 0

private lemma path3_treeParent_one (hT : (SimpleGraph.pathGraph 3).IsTree) :
    hT.treeParent 2 1 = 2 :=
  hT.isAncestor_treeParent_of_isChild
    ⟨by simp [SimpleGraph.pathGraph_adj], hT.isAncestor_root 2 1⟩

private lemma path3_treeParent_zero (hT : (SimpleGraph.pathGraph 3).IsTree) :
    hT.treeParent 2 0 = 1 := by
  have h21 : (SimpleGraph.pathGraph 3).Adj 2 1 := by simp [SimpleGraph.pathGraph_adj]
  have h10 : (SimpleGraph.pathGraph 3).Adj 1 0 := by simp [SimpleGraph.pathGraph_adj]
  refine hT.isAncestor_treeParent_of_isChild ⟨h10, ?_⟩
  rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath
    (p := (.cons h21 (.cons h10 .nil) : (SimpleGraph.pathGraph 3).Walk 2 0)) (by
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_nil]; decide)]
  simp

private lemma path3_eval_apply (a b : Fin 2) :
    path3TreeTensor.eval (fun k : ({0, 2} : Finset (Fin 3)) ↦ if k.1 = 0 then a else b) =
      if a = b then 2 else 0 := by
  let T := SimpleGraph.pathGraph 3
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  have h21 : (SimpleGraph.pathGraph 3).Adj 2 1 := h12.symm
  have h10 : (SimpleGraph.pathGraph 3).Adj 1 0 := h01.symm
  have hedge (e : T.edgeSet) : e = ⟨s(0, 1), h01⟩ ∨ e = ⟨s(1, 2), h12⟩ := by
    rcases e with ⟨e, hab⟩; induction e using Sym2.ind with | _ x y =>
    have hab' : (SimpleGraph.pathGraph 3).Adj x y := hab
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj] at hab'
    exacts [Or.inl (Subtype.ext rfl), Or.inl (Subtype.ext Sym2.eq_swap),
      Or.inr (Subtype.ext rfl), Or.inr (Subtype.ext Sym2.eq_swap)]
  rw [eval_eq_sum_prod_vertexCore]
  have hcore (α : (e : T.edgeSet) → Fin 2) : (∏ w : Fin 3, vertexCore path3TreeTensor w
      (if hw : w ∈ ({0, 2} : Finset (Fin 3)) then
          Fin.cast (dite_eq_left hw).symm (if w = 0 then a else b)
        else Fin.cast (dite_eq_right hw).symm 0) (restrictBond α w)) =
      (if a = α ⟨s(0, 1), h01⟩ then (2 : ℝ) else 0) *
        (if α ⟨s(0, 1), h01⟩ = α ⟨s(1, 2), h12⟩ then 1 else 0) *
        (if b = α ⟨s(1, 2), h12⟩ then 1 else 0) := by
    rw [Fin.prod_univ_three,
      vertexCore_of_mem _ (by simp : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))),
      vertexCore_of_notMem _ (by simp : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3))),
      vertexCore_of_mem _ (by simp : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))]
    simp [path3TreeTensor, h01, h10, h12, h21, restrictBond_apply, Sym2.eq_swap]
  simp_rw [hcore]; let αa : (e : T.edgeSet) → Fin 2 := fun _ ↦ a
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    rw [Finset.sum_eq_single αa (fun α _ hne ↦ ?_) (by simp)]
    · simp [αa]
    · obtain ⟨e, he⟩ := Function.ne_iff.mp hne
      rcases hedge e with rfl | rfl <;> split_ifs with h0 h1
      all_goals first | simp only [mul_zero, zero_mul] |
        exact absurd (h0.trans h1) (by simpa [αa] using he.symm) |
        exact absurd h0 (by simpa [αa] using he.symm)
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun α _ ↦ ?_; split_ifs with h0 h1 h2
    · exact absurd (h0.trans (h1.trans h2.symm)) hab
    all_goals norm_num

private lemma path3_canon_eq {r' : (SimpleGraph.pathGraph 3).edgeSet → ℕ}
    (H : TreeTensor (SimpleGraph.pathGraph 3) ({0, 2} : Finset (Fin 3)) (fun _ ↦ 2) r' ℝ)
    (hT : (SimpleGraph.pathGraph 3).IsTree) {u v₁ v₂ : Fin 3}
    (h₁ : (SimpleGraph.pathGraph 3).Adj u v₁) (h₂ : (SimpleGraph.pathGraph 3).Adj u v₂)
    (hveq : v₁ = v₂) (hc : IsCanonicalForm H hT u v₁ h₁) : IsCanonicalForm H hT u v₂ h₂ := by
  subst hveq; exact hc

/-- Witness verifying non-degeneracy (`eval ≠ 0`), non-orthogonality of `path3TreeTensor`, exact
`eval` preservation, `IsCanonicalForm` across both parent edges towards root `2`, and orthonormal
subtree contractions after `canonize`. -/
theorem path3TreeTensor_canonize_witness :
    let T := SimpleGraph.pathGraph 3
    let hT : T.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    let h01 : T.Adj 0 1 := by simp [T, SimpleGraph.pathGraph_adj]
    let h12 : T.Adj 1 2 := by simp [T, SimpleGraph.pathGraph_adj]
    path3TreeTensor.eval (fun _ ↦ 0) = 2 ∧
    ¬ IsOrthogonalToward path3TreeTensor 0 1 h01 ∧
    (canonize path3TreeTensor hT 2).eval = path3TreeTensor.eval ∧
    IsCanonicalForm (canonize path3TreeTensor hT 2) hT 0 1 h01 ∧
    IsCanonicalForm (canonize path3TreeTensor hT 2) hT 1 2 h12 ∧
    (subtreeMat (canonize path3TreeTensor hT 2) 0 1 h01).IsUnitaryCols ∧
    (subtreeMat (canonize path3TreeTensor hT 2) 1 2 h12).IsUnitaryCols := by
  intro T hT h01 h12
  have h01' : (SimpleGraph.pathGraph 3).Adj 0 1 := h01
  have heval0 : path3TreeTensor.eval (fun _ ↦ 0) = 2 := by simpa using path3_eval_apply 0 0
  have hnot_orth : ¬ IsOrthogonalToward path3TreeTensor 0 1 h01 := fun horth ↦ by
    have h00 := congr_fun (congr_fun
      (isUnitaryCols_tr ((isOrthogonalToward_iff path3TreeTensor 0 1 h01).mp horth)) 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at h00
    let row₀ : CoreRowIdx T ({0, 2} : Finset (Fin 3)) (fun _ ↦ 2) (fun _ ↦ 2) 0 1 :=
      (Fin.cast (dite_eq_left (by simp : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))).symm 0,
       fun _ ↦ 0)
    have hge : (coreUnfold path3TreeTensor 0 1 h01 row₀ 0) ^ 2 ≤ 1 := h00 ▸ by
      simpa only [sq] using Finset.single_le_sum (f := fun x ↦
          coreUnfold path3TreeTensor 0 1 h01 x 0 * coreUnfold path3TreeTensor 0 1 h01 x 0)
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ row₀)
    have hval : coreUnfold path3TreeTensor 0 1 h01 row₀ 0 = 2 := by
      rw [coreUnfold_apply, vertexCore_of_mem _ (by simp)]; simp [path3TreeTensor, h01', row₀]
    rw [hval] at hge; norm_num at hge
  have hcan0 := path3_canon_eq _ hT _ h01 (path3_treeParent_zero hT)
    (canonize_isCanonicalForm path3TreeTensor hT 2 (by decide))
  have hcan1 := path3_canon_eq _ hT _ h12 (path3_treeParent_one hT)
    (canonize_isCanonicalForm path3TreeTensor hT 2 (by decide))
  exact ⟨heval0, hnot_orth, canonize_preserves_eval path3TreeTensor hT 2,
    hcan0, hcan1, hcan0.subtreeMat_isUnitaryCols, hcan1.subtreeMat_isUnitaryCols⟩

/-- Witness for rank-`χ` truncated canonicalization `canonizeTrunc` on `path3TreeTensor`:
at `χ = 2` it preserves `eval`, `IsCanonicalForm`, and bond dimensions `≤ 2`; at `χ = 1` it
achieves `IsCanonicalForm` with bond dimensions `≤ 1` and strictly alters `eval`. -/
theorem path3TreeTensor_canonizeTrunc_witness :
    let T := SimpleGraph.pathGraph 3
    let hT : T.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    let h01 : T.Adj 0 1 := by simp [T, SimpleGraph.pathGraph_adj]
    let h12 : T.Adj 1 2 := by simp [T, SimpleGraph.pathGraph_adj]
    ((canonizeTrunc path3TreeTensor hT 2 2).eval = path3TreeTensor.eval ∧
      IsCanonicalForm (canonizeTrunc path3TreeTensor hT 2 2) hT 0 1 h01 ∧
      IsCanonicalForm (canonizeTrunc path3TreeTensor hT 2 2) hT 1 2 h12 ∧
      canonizeTruncBondDim path3TreeTensor hT 2 2 ⟨s(0, 1), h01⟩ ≤ 2 ∧
      canonizeTruncBondDim path3TreeTensor hT 2 2 ⟨s(1, 2), h12⟩ ≤ 2) ∧
    (IsCanonicalForm (canonizeTrunc path3TreeTensor hT 2 1) hT 0 1 h01 ∧
      IsCanonicalForm (canonizeTrunc path3TreeTensor hT 2 1) hT 1 2 h12 ∧
      canonizeTruncBondDim path3TreeTensor hT 2 1 ⟨s(0, 1), h01⟩ ≤ 1 ∧
      canonizeTruncBondDim path3TreeTensor hT 2 1 ⟨s(1, 2), h12⟩ ≤ 1 ∧
      (canonizeTrunc path3TreeTensor hT 2 1).eval ≠ path3TreeTensor.eval) := by
  intro T hT h01 h12
  have h12' : (SimpleGraph.pathGraph 3).Adj 1 2 := h12
  have hb01 : canonizeTruncBondDim path3TreeTensor hT 2 1 ⟨s(0, 1), h01⟩ ≤ 1 :=
    canonizeTrunc_bondDim_le_forall path3TreeTensor hT 2 1 ⟨s(0, 1), h01⟩
  have hne_eval : (canonizeTrunc path3TreeTensor hT 2 1).eval ≠ path3TreeTensor.eval := fun heq ↦ by
    let G₁ := canonizeTrunc path3TreeTensor hT 2 1
    let idx (a b : Fin 2) : (k : ({0, 2} : Finset (Fin 3))) → Fin 2 :=
      fun k ↦ if k.1 = 0 then a else b
    have hG (a b : Fin 2) : G₁.eval (idx a b) = if a = b then 2 else 0 := by
      rw [heq]; exact path3_eval_apply a b
    have hL (a b₁ b₂ : Fin 2) :
        restrictSide (T := T) (Vext := ({0, 2} : Finset (Fin 3))) 0 1 (idx a b₁) =
          restrictSide (T := T) (Vext := ({0, 2} : Finset (Fin 3))) 0 1 (idx a b₂) :=
      funext fun w ↦ by
        have hw0 : w.1.1 = 0 := (Finset.mem_insert.mp w.1.2).resolve_right fun h ↦
          Finset.disjoint_left.mp
            (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h01).disjoint_edgeSide
            (Finset.mem_singleton.mp h ▸ w.2)
            ((h12'.mem_edgeSide_iff (by decide)).mp (T.self_mem_edgeSide 1 0))
        simp [restrictSide_apply, idx, hw0]
    have hR (a₁ a₂ b : Fin 2) :
        restrictSide (T := T) (Vext := ({0, 2} : Finset (Fin 3))) 1 0 (idx a₁ b) =
          restrictSide (T := T) (Vext := ({0, 2} : Finset (Fin 3))) 1 0 (idx a₂ b) :=
      funext fun w ↦ by simp [restrictSide_apply, idx, mem_edgeSide_ne_other hT h01.symm w.2]
    have hfac (a b : Fin 2) : G₁.eval (idx a b) = ∑ x,
        G₁.subtreeEval 0 1 h01 x
          (restrictSide (T := T) (Vext := ({0, 2} : Finset (Fin 3))) 0 1 (idx a 0)) *
        G₁.subtreeEval 1 0 h01.symm (adjEdgeCast _ h01 x)
          (restrictSide (T := T) (Vext := ({0, 2} : Finset (Fin 3))) 1 0 (idx 0 b)) := by
      rw [TreeTensor.eval_eq_sum_subtreeEval G₁ hT h01 (idx a b), hL a b 0, hR a 0 b]
    have hprod : G₁.eval (idx 0 0) * G₁.eval (idx 1 1) =
        G₁.eval (idx 0 1) * G₁.eval (idx 1 0) := by
      simp only [hfac, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      obtain rfl : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
      ring
    rw [hG 0 0, hG 1 1, hG 0 1, hG 1 0] at hprod; norm_num at hprod
  refine ⟨⟨canonizeTrunc_preserves_eval_of_le path3TreeTensor hT 2 (fun _ ↦ le_rfl),
      path3_canon_eq _ hT _ h01 (path3_treeParent_zero hT)
        (canonizeTrunc_isCanonicalForm path3TreeTensor hT 2 2 (by decide)),
      path3_canon_eq _ hT _ h12 (path3_treeParent_one hT)
        (canonizeTrunc_isCanonicalForm path3TreeTensor hT 2 2 (by decide)),
      canonizeTrunc_bondDim_le_forall path3TreeTensor hT 2 2 ⟨s(0, 1), h01⟩,
      canonizeTrunc_bondDim_le_forall path3TreeTensor hT 2 2 ⟨s(1, 2), h12⟩⟩,
    ⟨path3_canon_eq _ hT _ h01 (path3_treeParent_zero hT)
        (canonizeTrunc_isCanonicalForm path3TreeTensor hT 2 1 (by decide)),
      path3_canon_eq _ hT _ h12 (path3_treeParent_one hT)
        (canonizeTrunc_isCanonicalForm path3TreeTensor hT 2 1 (by decide)),
      hb01, canonizeTrunc_bondDim_le_forall path3TreeTensor hT 2 1 ⟨s(1, 2), h12⟩, hne_eval⟩⟩

end Path3Witness

end PostOrderTreeCanonize

end Papers.arxiv_2406_09769
