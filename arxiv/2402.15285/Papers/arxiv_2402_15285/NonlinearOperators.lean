module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Sommer, Robert Gruhlke, Max Kirstein,
   Martin Eigel, Claudia Schillings, "Generative Modelling with Tensor Train approximations of
   Hamilton--Jacobi--Bellman equations", arXiv:2402.15285 (v1),
   https://arxiv.org/abs/2402.15285v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2402_15285.Defs
public import Papers.arxiv_2402_15285.LinearOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Continuous and Discrete Tensor-Train Nonlinear HJB Operators

Formalization of Section 3.2 (`03_TTs.tex`, Lemmas 3.3–3.5 and lines 337–496) and Appendix E.2
(`08_Appendix.tex`) of `arXiv:2402.15285v1` under standard Lean
axioms:

1. **Continuous FTT product and nonlinear gradient-norm rank bounds** (`03_TTs.tex`): corewise
   Kronecker product `FTTRep.mul` ($F_{1,i}(s) \otimes_k F_{2,i}(s)$), FTT rank bounds
   `admitsFTTRep_mul` and `admitsFTTRep_sq`, partial-derivative rank preservation
   `admitsFTTRep_partialDeriv_univ` and `admitsFTTRep_partialDeriv_hypercube`, and Laplace-like sum
   bond-rank bounds `scaleBondRank 2 (sqBondRank r)` ($2\bm{r}^2$) for both $\|\nabla f\|_2^2$ and
   $\mathrm{NonLin}(f) = -\|\nabla f\|_2^2$.
2. **Discrete polynomial multiplication $\bm{M}_{\bm{B}}$, square $\bm{S}$, and TT Hadamard
   construction** (`03_TTs.tex`, lines 364–440, `\eqref{eq:fg_hadamard_legendrepoly_tt_tensor}`):
   `monomialShiftMat`, `univarLegendreMul`, `discreteMulOp`,
   `discreteSqOp`, `ttLegendreMulDecomp`, `ttLegendreMulDecomp_eval`, and TT rank bounds
   `admitsTTWithRanks_discreteMulOp`, `admitsTTWithRanks_discreteMulOp_same`,
   `admitsTTWithRanks_discreteMulOp_sqBondRank`, and `admitsTTWithRanks_discreteSqOp`.
3. **First-derivative matrices and discrete nonlinear / linearized HJB operators**
   (`08_Appendix.tex`; `03_TTs.tex`, lines 441–496):
   `monomialFirstDerivMat`, `legendreFirstDerivMat`, `discretePartialOp`, `discreteNonLinOp`,
   `discreteLinNonLinOp`, exact polynomial evaluation identities, quadratic expansion
   `discreteNonLinOp_add`, and TT rank bounds `admitsTTWithRanks_discreteLinNonLinOp` and
   `admitsTTWithRanks_discreteNonLinOp`.

## Formalization Notes

In `02_diffusion_processes.tex` `\eqref{eq:hjb_nonlin}` and `03_TTs.tex`
`\eqref{eq:nonlinear_operator}`, $\mathrm{NonLin}(v) = -\|\nabla v\|_2^2$, whereas the Section
3.2 prose and Lemma 3.4 (`03_TTs.tex`, lines 339 and 357) write $\|\nabla f\|_2^2$ without the
minus sign. Both `fun x ↦ ‖gradVec f x‖ ^ 2` and `hjbNonLin f` satisfy the FTT bond-rank bound
`scaleBondRank 2 (sqBondRank r)` and are proved side by side below.
-/

@[expose] public section

namespace Papers.arxiv_2402_15285

open Finset Matrix TensorTrain
open scoped InnerProductSpace Kronecker

/-! ### 1. Continuous FTT Product and Nonlinear Gradient-Norm Rank Bounds (Lemmas 3.3 and 3.4) -/

section ContinuousNonlinearFTT

private lemma reindex_kronecker_one (m n : ℕ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  rw [Matrix.one_kronecker_one]; ext α β
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    finProdFinEquiv.symm.injective.eq_iff]

private lemma reindex_kronecker_mul {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin m₂) ℝ) (B₁ : Matrix (Fin m₂) (Fin m₃) ℝ)
    (A₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (B₂ : Matrix (Fin n₂) (Fin n₃) ℝ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (A₁ ⊗ₖ A₂) *
      Matrix.reindex finProdFinEquiv finProdFinEquiv (B₁ ⊗ₖ B₂) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((A₁ * B₁) ⊗ₖ (A₂ * B₂)) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

private lemma finProdFinEquiv_symm_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 0 < m * n) :
    finProdFinEquiv.symm (⟨0, hmn⟩ : Fin (m * n)) = (⟨0, hm⟩, ⟨0, hn⟩) :=
  finProdFinEquiv.injective <| by rw [Equiv.apply_symm_apply]; ext; simp [finProdFinEquiv]

private lemma reindex_kronecker_zero_zero {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hm : 0 < m₁ * m₂) (hn : 0 < n₁ * n₂) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) ⟨0, hm⟩ ⟨0, hn⟩ =
      A ⟨0, hm₁⟩ ⟨0, hn₁⟩ * B ⟨0, hm₂⟩ ⟨0, hn₂⟩ := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv_symm_zero hm₁ hm₂ hm,
    finProdFinEquiv_symm_zero hn₁ hn₂ hn, Matrix.kroneckerMap_apply]

namespace FTTRep

/-- Pointwise product of two Functional Tensor Train representations via corewise Kronecker
products $F_{1,i}(s) \otimes_k F_{2,i}(s)$ reindexed by `finProdFinEquiv`. -/
def mul {d : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} (F₁ : FTTRep d r₁) (F₂ : FTTRep d r₂) :
    FTTRep d (mulBondRank r₁ r₂) where
  cores i s := Matrix.reindex finProdFinEquiv finProdFinEquiv (F₁.cores i s ⊗ₖ F₂.cores i s)

/-- Definitional formula for cores of `FTTRep.mul`. -/
theorem cores_mul {d : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} (F₁ : FTTRep d r₁) (F₂ : FTTRep d r₂)
    (i : Fin d) (s : ℝ) :
    (F₁.mul F₂).cores i s =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (F₁.cores i s ⊗ₖ F₂.cores i s) := rfl

/-- Left-prefix matrix chain of `F₁.mul F₂` is the reindexed Kronecker product of the individual
prefix matrix chains. -/
theorem prefixMat_mul {d : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} (F₁ : FTTRep d r₁) (F₂ : FTTRep d r₂)
    (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ) :
    (F₁.mul F₂).prefixMat k hk x =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (F₁.prefixMat k hk x ⊗ₖ F₂.prefixMat k hk x) := by
  induction k with
  | zero =>
    rw [prefixMat_zero, prefixMat_zero, prefixMat_zero]; exact (reindex_kronecker_one _ _).symm
  | succ k ih =>
    rw [prefixMat_succ, prefixMat_succ, prefixMat_succ]
    exact (congr_arg (· * _) (ih (Nat.le_of_succ_le hk))).trans (reindex_kronecker_mul _ _ _ _)

private lemma prefixMat_congr_cores {d : ℕ} {r : Fin (d + 1) → ℕ} (F₁ F₂ : FTTRep d r)
    (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ)
    (h : ∀ q : Fin d, q.1 < k → F₁.cores q (x q) = F₂.cores q (x q)) :
    F₁.prefixMat k hk x = F₂.prefixMat k hk x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixMat_succ, prefixMat_succ, ih (Nat.le_of_succ_le hk)
      (fun q hq ↦ h q (Nat.lt_succ_of_lt hq)), h ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma suffixMat_congr_cores {d : ℕ} {r : Fin (d + 1) → ℕ} (F₁ F₂ : FTTRep d r)
    (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ)
    (h : ∀ q : Fin d, k ≤ q.1 → F₁.cores q (x q) = F₂.cores q (x q)) :
    F₁.suffixMat k hk x = F₂.suffixMat k hk x := by
  generalize hm : d - k = m; induction m generalizing k with
  | zero => obtain rfl : k = d := (by omega); simp
  | succ _ ih =>
    have hlt : k < d := by omega
    rw [F₁.suffixMat_of_lt k hlt x, F₂.suffixMat_of_lt k hlt x, h ⟨k, hlt⟩ le_rfl,
      ih (k + 1) hlt (fun q hq ↦ h q (Nat.le_of_succ_le hq)) (by omega)]

/-- Single-core differentiated Functional Tensor Train replacing core `i` by its entrywise
derivative while keeping all other cores unchanged. -/
noncomputable def derivCore {d : ℕ} {r : Fin (d + 1) → ℕ} (F : FTTRep d r) (i : Fin d) :
    FTTRep d r where
  cores j s :=
    if j = i then Matrix.of fun α β ↦ deriv (fun u ↦ F.cores j u α β) s else F.cores j s

/-- Evaluating `(F.derivCore i).prefixMat d` differentiates `F.prefixMat d` along coordinate `i`.
-/
theorem derivCore_prefixMat_last {d : ℕ} {r : Fin (d + 1) → ℕ} (F : FTTRep d r)
    (hF : ∀ (j : Fin d) α β, ContDiff ℝ 1 fun s ↦ F.cores j s α β) (i : Fin d) (x : Fin d → ℝ)
    (α₀ : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β₀ : Fin (r ⟨d, Nat.lt_succ_self d⟩)) :
    (F.derivCore i).prefixMat d le_rfl x α₀ β₀ =
      partialDeriv i (fun y ↦ F.prefixMat d le_rfl y α₀ β₀) x := by
  have hp : (F.derivCore i).prefixMat i.1 i.2.le x = F.prefixMat i.1 i.2.le x :=
    prefixMat_congr_cores _ _ _ _ _ fun q hq ↦ by simp [derivCore, Fin.ne_of_lt hq]
  have hs : (F.derivCore i).suffixMat (i.1 + 1) i.2 x = F.suffixMat (i.1 + 1) i.2 x :=
    suffixMat_congr_cores _ _ _ _ _ fun q hq ↦ by simp [derivCore, Fin.ne_of_gt hq]
  have hc : (F.derivCore i).cores i (x i) =
      Matrix.of fun α β ↦ deriv (fun u ↦ F.cores i u α β) (x i) := by simp [derivCore]
  rw [partialDeriv_def, F.deriv_prefixMat_update hF i x (x i) α₀ β₀,
    ← (F.derivCore i).prefixMat_mul_core_mul_suffixMat i x, hp, hs, hc]

end FTTRep

/-- Nonvanishing of `mulBondRank r₁ r₂ k` when `r₁ k` and `r₂ k` are nonzero. -/
instance instNeZeroMulBondRank {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1))
    [NeZero (r₁ k)] [NeZero (r₂ k)] : NeZero (mulBondRank r₁ r₂ k) :=
  ⟨(Nat.mul_pos (NeZero.pos (r₁ k)) (NeZero.pos (r₂ k))).ne'⟩

/-- Nonvanishing of `sqBondRank r k` when `r k` is nonzero. -/
instance instNeZeroSqBondRank {d : ℕ} (r : Fin (d + 1) → ℕ) (k : Fin (d + 1)) [NeZero (r k)] :
    NeZero (sqBondRank r k) :=
  ⟨(Nat.mul_pos (NeZero.pos (r k)) (NeZero.pos (r k))).ne'⟩

private lemma mulBondRank_eq_one {d : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {k : Fin (d + 1)}
    (h₁ : r₁ k = 1) (h₂ : r₂ k = 1) : mulBondRank r₁ r₂ k = 1 := by
  rw [mulBondRank_apply, h₁, h₂, mul_one]

private lemma sqBondRank_eq_mulBondRank {d : ℕ} (r : Fin (d + 1) → ℕ) :
    sqBondRank r = mulBondRank r r :=
  funext fun k ↦ (sqBondRank_apply r k).trans (mulBondRank_apply r r k).symm

private lemma prefixMat_mul_zero_zero {d : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    (hr₁0 : r₁ 0 = 1) (hr₁d : r₁ (Fin.last d) = 1)
    (hr₂0 : r₂ 0 = 1) (hr₂d : r₂ (Fin.last d) = 1)
    (F₁ : FTTRep d r₁) (F₂ : FTTRep d r₂) (x : Fin d → ℝ) :
    (F₁.mul F₂).prefixMat d le_rfl x
        ⟨0, (mulBondRank_eq_one hr₁0 hr₂0).symm ▸ Nat.zero_lt_one⟩
        ⟨0, (mulBondRank_eq_one hr₁d hr₂d).symm ▸ Nat.zero_lt_one⟩ =
      F₁.prefixMat d le_rfl x ⟨0, hr₁0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hr₁d.symm ▸ Nat.zero_lt_one⟩ *
        F₂.prefixMat d le_rfl x ⟨0, hr₂0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hr₂d.symm ▸ Nat.zero_lt_one⟩ :=
  (congr_fun (congr_fun (F₁.prefixMat_mul F₂ d le_rfl x) _) _).trans
    (reindex_kronecker_zero_zero _ _ _ _ _ _ _ _)

/-- Pointwise product of functions with FTT ranks `rg` and `rf` on `K` has FTT rank bounded by the
componentwise product `mulBondRank rg rf`. -/
theorem admitsFTTRep_mul {d : ℕ} {K : Set (Fin d → ℝ)} {rg rf : Fin (d + 1) → ℕ}
    {g f : (Fin d → ℝ) → ℝ} (hg : AdmitsFTTRep K rg g) (hf : AdmitsFTTRep K rf f) :
    AdmitsFTTRep K (mulBondRank rg rf) (fun x ↦ g x * f x) := by
  obtain ⟨hg0, hgd, G, hG⟩ := hg; obtain ⟨hf0, hfd, F, hF⟩ := hf
  exact ⟨mulBondRank_eq_one hg0 hf0, mulBondRank_eq_one hgd hfd, G.mul F, fun x hx ↦ by
    rw [prefixMat_mul_zero_zero hg0 hgd hf0 hfd G F x, hG x hx, hF x hx]⟩

/-- Pointwise square of a function with FTT rank `r` on `K` has FTT rank bounded by `sqBondRank r`.
-/
theorem admitsFTTRep_sq {d : ℕ} {K : Set (Fin d → ℝ)} {r : Fin (d + 1) → ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : AdmitsFTTRep K r f) :
    AdmitsFTTRep K (sqBondRank r) (fun x ↦ f x ^ 2) := by
  rw [sqBondRank_eq_mulBondRank]; simpa only [sq] using admitsFTTRep_mul hf hf

private lemma partialDeriv_eq_on_hypercube_of_ftt {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) {v f : (Fin d → ℝ) → ℝ} (hv : ContDiff ℝ 1 v) (hf : ContDiff ℝ 1 f)
    (heq : ∀ y ∈ hypercube a b, v y = f y) (i : Fin d) {x : Fin d → ℝ} (hx : x ∈ hypercube a b) :
    partialDeriv i v x = partialDeriv i f x :=
  deriv_eqOn_Icc_of_contDiff_one (hab i) (hv.comp (contDiff_update_coord x i))
    (hf.comp (contDiff_update_coord x i))
    (fun s hs ↦ heq _ <| mem_hypercube_iff.mpr fun j ↦ by
      obtain rfl | hji := eq_or_ne j i
      exacts [by simpa using hs, by simpa [hji] using mem_hypercube_iff.mp hx j])
    (mem_hypercube_iff.mp hx i)

/-- Differentiating a $C^1$ function on $\mathbb{R}^d$ along coordinate `i` preserves its FTT rank
profile `r`. -/
theorem admitsFTTRep_partialDeriv_univ {d : ℕ} {r : Fin (d + 1) → ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) (hadm : AdmitsFTTRep Set.univ r f) :
    AdmitsFTTRep Set.univ r (partialDeriv i f) := by
  obtain ⟨hr0, hrd, F, hFs, hFeq⟩ := exists_contDiff_fttRep_of_admitsFTTRep_univ hf hadm
  exact ⟨hr0, hrd, F.derivCore i, fun x _ ↦ by
    rw [F.derivCore_prefixMat_last hFs i x, funext hFeq]⟩

/-- Differentiating a $C^1$ function on `hypercube a b` (`∀ j, a j < b j`) along coordinate `i`
preserves its FTT rank profile `r`. -/
theorem admitsFTTRep_partialDeriv_hypercube {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j)
    {r : Fin (d + 1) → ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d)
    (hadm : AdmitsFTTRep (hypercube a b) r f) :
    AdmitsFTTRep (hypercube a b) r (partialDeriv i f) := by
  obtain ⟨hr0, hrd, F, hFs, hFeq⟩ :=
    exists_contDiff_fttRep_of_admitsFTTRep_hypercube (fun j ↦ (hab j).le) hf hadm
  refine ⟨hr0, hrd, F.derivCore i, fun x hx ↦ (F.derivCore_prefixMat_last hFs i x _ _).trans ?_⟩
  exact partialDeriv_eq_on_hypercube_of_ftt hab (F.contDiff_prefixMat hFs d le_rfl _ _) hf hFeq i hx

private lemma sum_sq_partialDeriv_fttRep {d : ℕ} (hd : 0 < d) {r : Fin (d + 1) → ℕ}
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (F : FTTRep d r)
    (hF : ∀ (j : Fin d) α β, ContDiff ℝ 1 fun s ↦ F.cores j s α β) (x : Fin d → ℝ) :
    (laplaceSumFTTRep (mulBondRank_eq_one hr0 hr0) (mulBondRank_eq_one hrd hrd) (F.mul F)
        (fun i s ↦ ((F.derivCore i).mul (F.derivCore i)).cores i s)).prefixMat d le_rfl x
        ⟨0, (scaleBondRank_zero 2 (mulBondRank r r)).symm ▸ Nat.zero_lt_one⟩
        ⟨0, (scaleBondRank_last 2 (mulBondRank r r)).symm ▸ Nat.zero_lt_one⟩ =
      ‖gradVec (fun y ↦ F.prefixMat d le_rfl y
        ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩) x‖ ^ 2 := by
  rw [laplaceSumFTTRep_prefixMat_last hd (mulBondRank_eq_one hr0 hr0)
    (mulBondRank_eq_one hrd hrd), norm_gradVec_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : (F.mul F).prefixMat i.1 i.2.le x =
      ((F.derivCore i).mul (F.derivCore i)).prefixMat i.1 i.2.le x :=
    FTTRep.prefixMat_congr_cores _ _ _ _ _ fun q hq ↦ by
      simp [FTTRep.cores_mul, FTTRep.derivCore, Fin.ne_of_lt hq]
  have hs : (F.mul F).suffixMat (i.1 + 1) i.2 x =
      ((F.derivCore i).mul (F.derivCore i)).suffixMat (i.1 + 1) i.2 x :=
    FTTRep.suffixMat_congr_cores _ _ _ _ _ fun q hq ↦ by
      simp [FTTRep.cores_mul, FTTRep.derivCore, Fin.ne_of_gt hq]
  rw [hp, hs, ((F.derivCore i).mul (F.derivCore i)).prefixMat_mul_core_mul_suffixMat i x,
    prefixMat_mul_zero_zero hr0 hrd hr0 hrd (F.derivCore i) (F.derivCore i) x,
    F.derivCore_prefixMat_last hF i x, sq]

private lemma neg_sum_sq_partialDeriv_fttRep {d : ℕ} (hd : 0 < d) {r : Fin (d + 1) → ℕ}
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (F : FTTRep d r)
    (hF : ∀ (j : Fin d) α β, ContDiff ℝ 1 fun s ↦ F.cores j s α β) (x : Fin d → ℝ) :
    (laplaceSumFTTRep (mulBondRank_eq_one hr0 hr0) (mulBondRank_eq_one hrd hrd) (F.mul F)
        (fun i s ↦ -((F.derivCore i).mul (F.derivCore i)).cores i s)).prefixMat d le_rfl x
        ⟨0, (scaleBondRank_zero 2 (mulBondRank r r)).symm ▸ Nat.zero_lt_one⟩
        ⟨0, (scaleBondRank_last 2 (mulBondRank r r)).symm ▸ Nat.zero_lt_one⟩ =
      hjbNonLin (fun y ↦ F.prefixMat d le_rfl y
        ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩) x := by
  have hpos := sum_sq_partialDeriv_fttRep hd hr0 hrd F hF x
  rw [laplaceSumFTTRep_prefixMat_last hd (mulBondRank_eq_one hr0 hr0)
    (mulBondRank_eq_one hrd hrd)] at hpos ⊢
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, Finset.sum_neg_distrib]
  rw [hpos, hjbNonLin_def]

/-- For `0 < d` and $C^1$ `f` of FTT rank `r` on $\mathbb{R}^d$, the squared gradient norm
`fun x ↦ ‖gradVec f x‖ ^ 2` admits an FTT representation of bond rank
`scaleBondRank 2 (sqBondRank r)`. -/
theorem admitsFTTRep_norm_gradVec_sq_univ {d : ℕ} (hd : 0 < d) {r : Fin (d + 1) → ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hadm : AdmitsFTTRep Set.univ r f) :
    AdmitsFTTRep Set.univ (scaleBondRank 2 (sqBondRank r)) (fun x ↦ ‖gradVec f x‖ ^ 2) := by
  rw [sqBondRank_eq_mulBondRank]
  obtain ⟨hr0, hrd, F, hFs, hFeq⟩ := exists_contDiff_fttRep_of_admitsFTTRep_univ hf hadm
  exact ⟨scaleBondRank_zero 2 (mulBondRank r r), scaleBondRank_last 2 (mulBondRank r r),
    laplaceSumFTTRep (mulBondRank_eq_one hr0 hr0) (mulBondRank_eq_one hrd hrd) (F.mul F)
      (fun i s ↦ ((F.derivCore i).mul (F.derivCore i)).cores i s),
    fun x _ ↦ by rw [sum_sq_partialDeriv_fttRep hd hr0 hrd F hFs x, funext hFeq]⟩

/-- For `0 < d` and $C^1$ `f` of FTT rank `r` on `hypercube a b` (`∀ i, a i < b i`), the squared
gradient norm `fun x ↦ ‖gradVec f x‖ ^ 2` admits an FTT representation of bond rank
`scaleBondRank 2 (sqBondRank r)`. -/
theorem admitsFTTRep_norm_gradVec_sq_hypercube {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {r : Fin (d + 1) → ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hadm : AdmitsFTTRep (hypercube a b) r f) :
    AdmitsFTTRep (hypercube a b) (scaleBondRank 2 (sqBondRank r)) (fun x ↦ ‖gradVec f x‖ ^ 2) := by
  rw [sqBondRank_eq_mulBondRank]
  obtain ⟨hr0, hrd, F, hFs, hFeq⟩ :=
    exists_contDiff_fttRep_of_admitsFTTRep_hypercube (fun i ↦ (hab i).le) hf hadm
  let v := fun y ↦ F.prefixMat d le_rfl y
    ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩
  have hv : ContDiff ℝ 1 v := F.contDiff_prefixMat hFs d le_rfl _ _
  refine ⟨scaleBondRank_zero 2 (mulBondRank r r), scaleBondRank_last 2 (mulBondRank r r),
    laplaceSumFTTRep (mulBondRank_eq_one hr0 hr0) (mulBondRank_eq_one hrd hrd) (F.mul F)
      (fun i s ↦ ((F.derivCore i).mul (F.derivCore i)).cores i s), fun x hx ↦ ?_⟩
  refine (sum_sq_partialDeriv_fttRep hd hr0 hrd F hFs x).trans ?_
  change ‖gradVec v x‖ ^ 2 = ‖gradVec f x‖ ^ 2
  rw [norm_gradVec_sq, norm_gradVec_sq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [partialDeriv_eq_on_hypercube_of_ftt hab hv hf hFeq i hx]

/-- For `0 < d` and $C^1$ `f` of FTT rank `r` on $\mathbb{R}^d$, the nonlinear HJB operator
`hjbNonLin f` admits an FTT representation of bond rank `scaleBondRank 2 (sqBondRank r)`. -/
theorem admitsFTTRep_hjbNonLin_univ {d : ℕ} (hd : 0 < d) {r : Fin (d + 1) → ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hadm : AdmitsFTTRep Set.univ r f) :
    AdmitsFTTRep Set.univ (scaleBondRank 2 (sqBondRank r)) (hjbNonLin f) := by
  rw [sqBondRank_eq_mulBondRank]
  obtain ⟨hr0, hrd, F, hFs, hFeq⟩ := exists_contDiff_fttRep_of_admitsFTTRep_univ hf hadm
  exact ⟨scaleBondRank_zero 2 (mulBondRank r r), scaleBondRank_last 2 (mulBondRank r r),
    laplaceSumFTTRep (mulBondRank_eq_one hr0 hr0) (mulBondRank_eq_one hrd hrd) (F.mul F)
      (fun i s ↦ -((F.derivCore i).mul (F.derivCore i)).cores i s),
    fun x _ ↦ by rw [neg_sum_sq_partialDeriv_fttRep hd hr0 hrd F hFs x, funext hFeq]⟩

/-- For `0 < d` and $C^1$ `f` of FTT rank `r` on `hypercube a b` (`∀ i, a i < b i`), the nonlinear
HJB operator `hjbNonLin f` admits an FTT representation of bond rank
`scaleBondRank 2 (sqBondRank r)`. -/
theorem admitsFTTRep_hjbNonLin_hypercube {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {r : Fin (d + 1) → ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hadm : AdmitsFTTRep (hypercube a b) r f) :
    AdmitsFTTRep (hypercube a b) (scaleBondRank 2 (sqBondRank r)) (hjbNonLin f) := by
  rw [sqBondRank_eq_mulBondRank]
  obtain ⟨hr0, hrd, F, hFs, hFeq⟩ :=
    exists_contDiff_fttRep_of_admitsFTTRep_hypercube (fun i ↦ (hab i).le) hf hadm
  let v := fun y ↦ F.prefixMat d le_rfl y
    ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩
  have hv : ContDiff ℝ 1 v := F.contDiff_prefixMat hFs d le_rfl _ _
  refine ⟨scaleBondRank_zero 2 (mulBondRank r r), scaleBondRank_last 2 (mulBondRank r r),
    laplaceSumFTTRep (mulBondRank_eq_one hr0 hr0) (mulBondRank_eq_one hrd hrd) (F.mul F)
      (fun i s ↦ -((F.derivCore i).mul (F.derivCore i)).cores i s), fun x hx ↦ ?_⟩
  refine (neg_sum_sq_partialDeriv_fttRep hd hr0 hrd F hFs x).trans ?_
  change hjbNonLin v x = hjbNonLin f x
  rw [hjbNonLin_eq_neg_sum_sq, hjbNonLin_eq_neg_sum_sq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [partialDeriv_eq_on_hypercube_of_ftt hab hv hf hFeq i hx]

end ContinuousNonlinearFTT

/-! ### 2. Discrete Polynomial Multiplication $\bm{M}_{\bm{B}}$, Square $\bm{S}$, and Lemma 3.5 -/

section DiscreteMulAndSquare

/-- Monomial index-shift matrix $D_{i,\alpha} \in \mathbb{R}^{(2n+1) \times (n+1)}$ placing an
$(n+1) \times (n+1)$ identity block starting at row $\alpha$. -/
def monomialShiftMat (n : ℕ) (α : Fin (n + 1)) : Matrix (Fin (2 * n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun γ β ↦ if γ.1 = α.1 + β.1 then 1 else 0

/-- Definitional formula for `monomialShiftMat`. -/
theorem monomialShiftMat_def (n : ℕ) (α : Fin (n + 1)) :
    monomialShiftMat n α = Matrix.of fun γ β ↦ if γ.1 = α.1 + β.1 then 1 else 0 := rfl

/-- Entrywise formula for `monomialShiftMat`. -/
@[simp] theorem monomialShiftMat_apply (n : ℕ) (α : Fin (n + 1)) (γ : Fin (2 * n + 1))
    (β : Fin (n + 1)) : monomialShiftMat n α γ β = if γ.1 = α.1 + β.1 then 1 else 0 := rfl

private lemma monomial_conv_comm (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    (∑ α : Fin (n + 1), u α • (monomialShiftMat n α *ᵥ v)) =
      ∑ β : Fin (n + 1), v β • (monomialShiftMat n β *ᵥ u) := by
  ext γ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    monomialShiftMat_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by
    rw [Nat.add_comm α.1 β.1]; ring

private lemma sum_monomial_conv_eq_mul (n : ℕ) (u v : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ γ : Fin (2 * n + 1),
      (∑ α : Fin (n + 1), u α • (monomialShiftMat n α *ᵥ v)) γ * x ^ γ.1) =
      (∑ β : Fin (n + 1), v β * x ^ β.1) * (∑ α : Fin (n + 1), u α * x ^ α.1) := by
  have hγ (α β : Fin (n + 1)) :
      (∑ γ : Fin (2 * n + 1),
        u α * ((if γ.1 = α.1 + β.1 then (1 : ℝ) else 0) * v β) * x ^ γ.1) =
        v β * x ^ β.1 * (u α * x ^ α.1) := by
    rw [Finset.sum_eq_single ⟨α.1 + β.1, by omega⟩
      (fun γ _ hne ↦ by split_ifs with h; exacts [absurd (Fin.ext h) hne, by ring])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [↓reduceIte, one_mul, pow_add]; ring
  calc
    (∑ γ : Fin (2 * n + 1),
        (∑ α : Fin (n + 1), u α • (monomialShiftMat n α *ᵥ v)) γ * x ^ γ.1) =
        ∑ α : Fin (n + 1), ∑ β : Fin (n + 1), ∑ γ : Fin (2 * n + 1),
          u α * ((if γ.1 = α.1 + β.1 then (1 : ℝ) else 0) * v β) * x ^ γ.1 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        monomialShiftMat_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ α : Fin (n + 1), ∑ β : Fin (n + 1), v β * x ^ β.1 * (u α * x ^ α.1) :=
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hγ α β
    _ = (∑ β : Fin (n + 1), v β * x ^ β.1) * (∑ α : Fin (n + 1), u α * x ^ α.1) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Univariate orthonormal Legendre polynomial coefficient multiplication mapping degree-`n`
coefficient vectors `cB, cA` to degree-`2 * n` orthonormal Legendre coefficients via the monomial
basis transformation `legendreToMonomialMat`. -/
noncomputable def univarLegendreMul (a b : ℝ) (n : ℕ) (cB cA : Fin (n + 1) → ℝ) :
    Fin (2 * n + 1) → ℝ :=
  (legendreToMonomialMat a b (2 * n))⁻¹ *ᵥ
    ∑ α : Fin (n + 1),
      ((legendreToMonomialMat a b n *ᵥ cA) α) •
        (monomialShiftMat n α *ᵥ (legendreToMonomialMat a b n *ᵥ cB))

/-- Definitional formula for `univarLegendreMul`. -/
theorem univarLegendreMul_def (a b : ℝ) (n : ℕ) (cB cA : Fin (n + 1) → ℝ) :
    univarLegendreMul a b n cB cA =
      (legendreToMonomialMat a b (2 * n))⁻¹ *ᵥ
        ∑ α : Fin (n + 1),
          ((legendreToMonomialMat a b n *ᵥ cA) α) •
            (monomialShiftMat n α *ᵥ (legendreToMonomialMat a b n *ᵥ cB)) := rfl

/-- Commutativity of `univarLegendreMul` in its two coefficient-vector arguments. -/
theorem univarLegendreMul_comm (a b : ℝ) (n : ℕ) (cB cA : Fin (n + 1) → ℝ) :
    univarLegendreMul a b n cB cA = univarLegendreMul a b n cA cB := by
  rw [univarLegendreMul_def, univarLegendreMul_def, monomial_conv_comm]

/-- Bilinear map packaging `univarLegendreMul a b n`. -/
noncomputable def univarLegendreMulLinearMap (a b : ℝ) (n : ℕ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ) where
  toFun cB :=
    { toFun cA := univarLegendreMul a b n cB cA
      map_add' _ _ := by
        simp only [univarLegendreMul_def, Matrix.mulVec_add, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
      map_smul' _ _ := by
        simp only [univarLegendreMul_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, ← smul_smul, ← Finset.smul_sum] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, univarLegendreMul_def,
      Matrix.mulVec_add, smul_add, Finset.sum_add_distrib]
  map_smul' r _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      univarLegendreMul_def, Matrix.mulVec_smul, smul_comm _ r, ← Finset.smul_sum]

/-- Evaluation of `univarLegendreMulLinearMap`. -/
@[simp] theorem univarLegendreMulLinearMap_apply (a b : ℝ) (n : ℕ) (cB cA : Fin (n + 1) → ℝ) :
    univarLegendreMulLinearMap a b n cB cA = univarLegendreMul a b n cB cA := rfl

/-- Univariate polynomial product identity for `univarLegendreMul` when `a < b`. -/
theorem sum_univarLegendreMul {a b : ℝ} (hab : a < b) (n : ℕ) (cB cA : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ γ : Fin (2 * n + 1), univarLegendreMul a b n cB cA γ * orthonormalLegendre a b γ.1 x) =
      (∑ β : Fin (n + 1), cB β * orthonormalLegendre a b β.1 x) *
        (∑ α : Fin (n + 1), cA α * orthonormalLegendre a b α.1 x) := by
  rw [univarLegendreMul_def, ← sum_monomial_eq_sum_orthonormalLegendre hab (2 * n),
    sum_monomial_conv_eq_mul, ← sum_orthonormalLegendre_eq_sum_monomial hab n cB,
    ← sum_orthonormalLegendre_eq_sum_monomial hab n cA]

private lemma univarLegendreMul_eq_sum_single (a b : ℝ) (n : ℕ) (cB cA : Fin (n + 1) → ℝ)
    (γ : Fin (2 * n + 1)) :
    univarLegendreMul a b n cB cA γ = ∑ β : Fin (n + 1), ∑ α : Fin (n + 1),
      cB β * cA α * univarLegendreMul a b n (Pi.single β 1) (Pi.single α 1) γ := by
  have hb : cB = ∑ β : Fin (n + 1), cB β • Pi.single β (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have ha : cA = ∑ α : Fin (n + 1), cA α • Pi.single α (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [← univarLegendreMulLinearMap_apply, hb, ha]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, univarLegendreMulLinearMap_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Full-tensor bilinear polynomial multiplication operator $\bm{M}_{\bm{B}}(\bm{A})$ mapping pairs
of coefficient tensors on $[\bm{n}]$ to product coefficient tensors on $[2\bm{n}]$ in the
orthonormal Legendre basis. -/
noncomputable def discreteMulOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) :
    (((i : Fin d) → Fin (n i + 1)) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin (n i + 1)) → ℝ) →ₗ[ℝ]
      (((i : Fin d) → Fin (2 * n i + 1)) → ℝ) where
  toFun B :=
    { toFun A γ := ∑ β : (i : Fin d) → Fin (n i + 1), ∑ α : (i : Fin d) → Fin (n i + 1),
        B β * A α * ∏ i : Fin d,
          univarLegendreMul (a i) (b i) (n i) (Pi.single (β i) 1) (Pi.single (α i) 1) (γ i)
      map_add' _ _ := funext fun _ ↦ by
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Entrywise expansion of `discreteMulOp`. -/
theorem discreteMulOp_apply {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (γ : (i : Fin d) → Fin (2 * n i + 1)) :
    discreteMulOp a b n B A γ =
      ∑ β : (i : Fin d) → Fin (n i + 1), ∑ α : (i : Fin d) → Fin (n i + 1), B β * A α *
        ∏ i : Fin d,
          univarLegendreMul (a i) (b i) (n i) (Pi.single (β i) 1) (Pi.single (α i) 1) (γ i) := rfl

/-- Symmetry $\bm{M}_{\bm{B}}(\bm{A}) = \bm{M}_{\bm{A}}(\bm{B})$ of `discreteMulOp`. -/
theorem discreteMulOp_comm {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteMulOp a b n B A = discreteMulOp a b n A B := by
  ext γ; rw [discreteMulOp_apply, discreteMulOp_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_comm (B β) (A α)]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [univarLegendreMul_comm]

/-- Evaluating `discreteMulOp a b n B A` in the degree-$2\bm{n}$ orthonormal Legendre basis
recovers the pointwise product $v_{\bm{B}}(x) v_{\bm{A}}(x)$ whenever `∀ i, a i < b i`. -/
theorem polyEval_discreteMulOp {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin d → ℕ)
    (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b (fun i ↦ 2 * n i) (discreteMulOp a b n B A) x =
      polyEval a b n B x * polyEval a b n A x := by
  simp only [polyEval_def, discreteMulOp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : (∑ γ : (i : Fin d) → Fin (2 * n i + 1), B β * A α *
      (∏ i : Fin d,
        univarLegendreMul (a i) (b i) (n i) (Pi.single (β i) 1) (Pi.single (α i) 1) (γ i)) *
      tensorLegendre a b (fun i ↦ (γ i).1) x) =
      B β * A α * ∏ i : Fin d, ∑ γ_i : Fin (2 * n i + 1),
        univarLegendreMul (a i) (b i) (n i) (Pi.single (β i) 1) (Pi.single (α i) 1) γ_i *
          orthonormalLegendre (a i) (b i) γ_i.1 (x i) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [tensorLegendre_def, mul_assoc, Finset.prod_mul_distrib]
  have huniv (i : Fin d) :
      (∑ γ_i : Fin (2 * n i + 1),
        univarLegendreMul (a i) (b i) (n i) (Pi.single (β i) 1) (Pi.single (α i) 1) γ_i *
          orthonormalLegendre (a i) (b i) γ_i.1 (x i)) =
        orthonormalLegendre (a i) (b i) (β i).1 (x i) *
          orthonormalLegendre (a i) (b i) (α i).1 (x i) := by
    rw [sum_univarLegendreMul (hab i)]; congr 1 <;> simp [Pi.single_apply]
  rw [hprod]; simp_rw [huniv, Finset.prod_mul_distrib, ← tensorLegendre_def]; ring

/-- Explicit Tensor-Train polynomial multiplication decomposition implementing the monomial shift
and inverse Legendre core formula of bond rank `mulBondRank rB rA`. -/
noncomputable def ttLegendreMulDecomp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    {rB rA : Fin (d + 1) → ℕ} (TB : TTDecomposition d (fun i ↦ n i + 1) rB ℝ)
    (TA : TTDecomposition d (fun i ↦ n i + 1) rA ℝ) :
    TTDecomposition d (fun i ↦ 2 * n i + 1) (mulBondRank rB rA) ℝ where
  cores i p γ_i q :=
    let hatB := legendreToMonomialMat (a i) (b i) (n i) *ᵥ
      fun β' ↦ TB.cores i (finProdFinEquiv.symm p).1 β' (finProdFinEquiv.symm q).1
    let hatA := legendreToMonomialMat (a i) (b i) (n i) *ᵥ
      fun α' ↦ TA.cores i (finProdFinEquiv.symm p).2 α' (finProdFinEquiv.symm q).2
    let hatC := ∑ α_i : Fin (n i + 1), hatA α_i • (monomialShiftMat (n i) α_i *ᵥ hatB)
    ((legendreToMonomialMat (a i) (b i) (2 * n i))⁻¹ *ᵥ hatC) γ_i

private def ttProdDecomp {d : ℕ} {m₁ m₂ : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    (T₁ : TTDecomposition d m₁ r₁ ℝ) (T₂ : TTDecomposition d m₂ r₂ ℝ) :
    TTDecomposition d (fun i ↦ m₁ i * m₂ i) (mulBondRank r₁ r₂) ℝ where
  cores i p s q :=
    T₁.cores i (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm q).1 *
      T₂.cores i (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm s).2 (finProdFinEquiv.symm q).2

private lemma ttProdDecomp_prefixMat {d : ℕ} {m₁ m₂ : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    (T₁ : TTDecomposition d m₁ r₁ ℝ) (T₂ : TTDecomposition d m₂ r₂ ℝ)
    (k : ℕ) (hk : k ≤ d) (idx₁ : (i : Fin d) → Fin (m₁ i)) (idx₂ : (i : Fin d) → Fin (m₂ i)) :
    (ttProdDecomp T₁ T₂).prefixMat k hk (fun i ↦ finProdFinEquiv (idx₁ i, idx₂ i)) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (T₁.prefixMat k hk idx₁ ⊗ₖ T₂.prefixMat k hk idx₂) := by
  induction k with
  | zero =>
    rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero,
      TTDecomposition.prefixMat_zero]
    exact (reindex_kronecker_one _ _).symm
  | succ k ih =>
    have hsl : (ttProdDecomp T₁ T₂).slice ⟨k, hk⟩
        (finProdFinEquiv (idx₁ ⟨k, hk⟩, idx₂ ⟨k, hk⟩)) =
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (T₁.slice ⟨k, hk⟩ (idx₁ ⟨k, hk⟩) ⊗ₖ T₂.slice ⟨k, hk⟩ (idx₂ ⟨k, hk⟩)) := by
      have hs := finProdFinEquiv.symm_apply_apply (idx₁ ⟨k, hk⟩, idx₂ ⟨k, hk⟩)
      refine Matrix.ext fun p q ↦ ((ttProdDecomp T₁ T₂).slice_apply _ _ p q).trans ?_
      refine (congr_arg₂ (· * ·)
        (congr_arg (fun z ↦ T₁.cores ⟨k, hk⟩ (finProdFinEquiv.symm p).1 z.1
          (finProdFinEquiv.symm q).1) hs)
        (congr_arg (fun z ↦ T₂.cores ⟨k, hk⟩ (finProdFinEquiv.symm p).2 z.2
          (finProdFinEquiv.symm q).2) hs)).trans ?_
      exact (congr_arg₂ (· * ·) (T₁.slice_apply _ _ _ _) (T₂.slice_apply _ _ _ _)).symm
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      TTDecomposition.prefixMat_succ]
    exact (congr_arg₂ (· * ·) (ih (Nat.le_of_succ_le hk)) hsl).trans
      (reindex_kronecker_mul _ _ _ _)

private def piFinProdEquiv {d : ℕ} (m₁ m₂ : Fin d → ℕ) :
    (((i : Fin d) → Fin (m₁ i)) × ((i : Fin d) → Fin (m₂ i))) ≃
      ((i : Fin d) → Fin (m₁ i * m₂ i)) where
  toFun p i := finProdFinEquiv (p.1 i, p.2 i)
  invFun s := (fun i ↦ (finProdFinEquiv.symm (s i)).1, fun i ↦ (finProdFinEquiv.symm (s i)).2)
  left_inv _ := Prod.ext (funext fun _ ↦ congr_arg Prod.fst (finProdFinEquiv.symm_apply_apply _))
    (funext fun _ ↦ congr_arg Prod.snd (finProdFinEquiv.symm_apply_apply _))
  right_inv s := funext fun i ↦ finProdFinEquiv.apply_symm_apply (s i)

/-- `ttLegendreMulDecomp a b n TB TA` evaluates identically to
`discreteMulOp a b n TB.eval TA.eval`. -/
theorem ttLegendreMulDecomp_eval {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    {rB rA : Fin (d + 1) → ℕ} [NeZero (rB 0)] [NeZero (rB (Fin.last d))]
    [NeZero (rA 0)] [NeZero (rA (Fin.last d))]
    (TB : TTDecomposition d (fun i ↦ n i + 1) rB ℝ)
    (TA : TTDecomposition d (fun i ↦ n i + 1) rA ℝ) :
    (ttLegendreMulDecomp a b n TB TA).eval = discreteMulOp a b n TB.eval TA.eval := by
  let Φ : (i : Fin d) → Fin ((n i + 1) * (n i + 1)) → Fin (2 * n i + 1) → ℝ :=
    fun i s γ_i ↦ univarLegendreMul (a i) (b i) (n i)
      (Pi.single (finProdFinEquiv.symm s).1 1) (Pi.single (finProdFinEquiv.symm s).2 1) γ_i
  have hsl (i : Fin d) (γ_i : Fin (2 * n i + 1)) :
      (ttLegendreMulDecomp a b n TB TA).slice i γ_i =
        fttCoreSlice Φ (ttProdDecomp TB TA) i γ_i := by
    ext p q; rw [TTDecomposition.slice_apply, fttCoreSlice_apply]
    change univarLegendreMul (a i) (b i) (n i) _ _ γ_i = _
    rw [univarLegendreMul_eq_sum_single, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Φ, ttProdDecomp, Equiv.symm_apply_apply]; ring
  have hpref (k : ℕ) (hk : k ≤ d) (γ : (i : Fin d) → Fin (2 * n i + 1)) :
      (ttLegendreMulDecomp a b n TB TA).prefixMat k hk γ =
        fttPrefixMat Φ (ttProdDecomp TB TA) k hk γ := by
    induction k with
    | zero => rw [TTDecomposition.prefixMat_zero, fttPrefixMat_zero]
    | succ k ih =>
      rw [TTDecomposition.prefixMat_succ, fttPrefixMat_succ, ih (Nat.le_of_succ_le hk), hsl]
  ext γ
  rw [TTDecomposition.eval_def, hpref d le_rfl γ, ← fttEval_def, fttEval_eq_sum_eval_mul_prod,
    ← (piFinProdEquiv (fun i ↦ n i + 1) (fun i ↦ n i + 1)).sum_comp, Fintype.sum_prod_type,
    discreteMulOp_apply]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hev : (ttProdDecomp TB TA).eval
      (piFinProdEquiv (fun i ↦ n i + 1) (fun i ↦ n i + 1) (β, α)) = TB.eval β * TA.eval α := by
    rw [TTDecomposition.eval_def, TB.eval_def, TA.eval_def]
    exact (congr_fun (congr_fun (ttProdDecomp_prefixMat TB TA d le_rfl β α) _) _).trans
      (reindex_kronecker_zero_zero _ _ _ _ _ _ _ _)
  change (ttProdDecomp TB TA).eval (piFinProdEquiv _ _ (β, α)) * _ = _
  rw [hev]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change Φ i (finProdFinEquiv (β i, α i)) (γ i) = _
  dsimp only [Φ]; rw [Equiv.symm_apply_apply]

/-- Polynomial reconstruction of `ttLegendreMulDecomp a b n TB TA` equals the pointwise product of
the polynomial reconstructions of `TB` and `TA` whenever `∀ i, a i < b i`. -/
theorem polyEval_ttLegendreMulDecomp {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) {rB rA : Fin (d + 1) → ℕ} [NeZero (rB 0)] [NeZero (rB (Fin.last d))]
    [NeZero (rA 0)] [NeZero (rA (Fin.last d))]
    (TB : TTDecomposition d (fun i ↦ n i + 1) rB ℝ)
    (TA : TTDecomposition d (fun i ↦ n i + 1) rA ℝ) (x : Fin d → ℝ) :
    polyEval a b (fun i ↦ 2 * n i) (ttLegendreMulDecomp a b n TB TA).eval x =
      polyEval a b n TB.eval x * polyEval a b n TA.eval x := by
  rw [ttLegendreMulDecomp_eval, polyEval_discreteMulOp hab]

/-- If `B` and `A` admit TT representations of ranks `rB` and `rA`, then `discreteMulOp a b n B A`
admits a TT representation of bond rank `mulBondRank rB rA`. -/
theorem admitsTTWithRanks_discreteMulOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    {rB rA : Fin (d + 1) → ℕ} {B A : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    (hB : AdmitsTTWithRanks rB B) (hA : AdmitsTTWithRanks rA A) :
    AdmitsTTWithRanks (mulBondRank rB rA) (discreteMulOp a b n B A) := by
  obtain ⟨hrB0, hrBd, TB, hTB⟩ := (admitsTTWithRanks_def rB B).mp hB
  obtain ⟨hrA0, hrAd, TA, hTA⟩ := (admitsTTWithRanks_def rA A).mp hA
  have : NeZero (rB 0) := ⟨by omega⟩; have : NeZero (rB (Fin.last d)) := ⟨by omega⟩
  have : NeZero (rA 0) := ⟨by omega⟩; have : NeZero (rA (Fin.last d)) := ⟨by omega⟩
  refine (admitsTTWithRanks_iff_eval (mulBondRank rB rA) _).mpr
    ⟨mulBondRank_eq_one hrB0 hrA0, mulBondRank_eq_one hrBd hrAd,
      ttLegendreMulDecomp a b n TB TA, ?_⟩
  rw [ttLegendreMulDecomp_eval, funext fun i ↦ (TB.eval_def i).trans (hTB i),
    funext fun i ↦ (TA.eval_def i).trans (hTA i)]

/-- Equal-rank TT multiplication bound: if `B` and `A` admit TT rank `r`, then
`discreteMulOp a b n B A` admits TT rank `sqBondRank r`. -/
theorem admitsTTWithRanks_discreteMulOp_same {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    {r : Fin (d + 1) → ℕ} {B A : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    (hB : AdmitsTTWithRanks r B) (hA : AdmitsTTWithRanks r A) :
    AdmitsTTWithRanks (sqBondRank r) (discreteMulOp a b n B A) := by
  rw [sqBondRank_eq_mulBondRank]; exact admitsTTWithRanks_discreteMulOp a b n hB hA

/-- Equal-rank TT multiplication and FTT product theorem: if `B` and `A` admit TT rank `r`, then
`discreteMulOp a b n B A` admits TT rank `sqBondRank r` and its degree-$2\bm{n}$ Legendre
expansion equals $v_{\bm{B}} v_{\bm{A}}$ with FTT rank at most `sqBondRank r`. -/
theorem admitsTTWithRanks_discreteMulOp_sqBondRank {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (n : Fin d → ℕ) (K : Set (Fin d → ℝ)) {r : Fin (d + 1) → ℕ}
    {B A : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    (hB : AdmitsTTWithRanks r B) (hA : AdmitsTTWithRanks r A) :
    AdmitsTTWithRanks (sqBondRank r) (discreteMulOp a b n B A) ∧
      (∀ x : Fin d → ℝ,
        polyEval a b (fun i ↦ 2 * n i) (discreteMulOp a b n B A) x =
          polyEval a b n B x * polyEval a b n A x) ∧
      AdmitsFTTRep K (sqBondRank r) (fun x ↦ polyEval a b n B x * polyEval a b n A x) := by
  have htt := admitsTTWithRanks_discreteMulOp_same a b n hB hA
  refine ⟨htt, polyEval_discreteMulOp hab n B A, ?_⟩
  have hftt := admitsFTTRep_polyEval_of_admitsTTWithRanks a b (fun i ↦ 2 * n i) K htt
  rwa [funext (polyEval_discreteMulOp hab n B A)] at hftt

/-- Discrete polynomial square operator $\bm{S}(\bm{A}) = \bm{M}_{\bm{A}}(\bm{A})$. -/
noncomputable def discreteSqOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ((i : Fin d) → Fin (2 * n i + 1)) → ℝ :=
  discreteMulOp a b n A A

/-- Definitional formula for `discreteSqOp`. -/
theorem discreteSqOp_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteSqOp a b n A = discreteMulOp a b n A A := rfl

/-- Evaluating `discreteSqOp a b n A` in the degree-$2\bm{n}$ Legendre basis gives $v_{\bm{A}}(x)^2$
whenever `∀ i, a i < b i`. -/
theorem polyEval_discreteSqOp {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b (fun i ↦ 2 * n i) (discreteSqOp a b n A) x = polyEval a b n A x ^ 2 := by
  rw [discreteSqOp_def, polyEval_discreteMulOp hab, sq]

/-- Binomial expansion of `discreteSqOp` via `discreteMulOp`. -/
theorem discreteSqOp_add {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B H : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteSqOp a b n (B + H) =
      discreteSqOp a b n B + (2 : ℝ) • discreteMulOp a b n B H + discreteSqOp a b n H := by
  simp only [discreteSqOp_def, map_add, LinearMap.add_apply]
  rw [discreteMulOp_comm a b n H B, two_smul]; abel

/-- If `A` admits TT rank `r`, then `discreteSqOp a b n A` admits TT rank `sqBondRank r`. -/
theorem admitsTTWithRanks_discreteSqOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    {r : Fin (d + 1) → ℕ} {A : ((i : Fin d) → Fin (n i + 1)) → ℝ} (hA : AdmitsTTWithRanks r A) :
    AdmitsTTWithRanks (sqBondRank r) (discreteSqOp a b n A) :=
  admitsTTWithRanks_discreteMulOp_same a b n hA hA

end DiscreteMulAndSquare

/-! ### 3. First-Derivative Matrices and Discrete Nonlinear / Linearized TT Operators -/

section DiscreteNonlinearHJB

/-- Univariate monomial first-derivative matrix $M_d^i \in \mathbb{R}^{(n+1) \times (n+1)}$ with
superdiagonal entries $1, 2, \dots, n$. -/
def monomialFirstDerivMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun β α ↦ if β.1 + 1 = α.1 then (α.1 : ℝ) else 0

/-- Definitional formula for `monomialFirstDerivMat`. -/
theorem monomialFirstDerivMat_def (n : ℕ) :
    monomialFirstDerivMat n = Matrix.of fun β α ↦ if β.1 + 1 = α.1 then (α.1 : ℝ) else 0 := rfl

/-- Entrywise formula for `monomialFirstDerivMat`. -/
@[simp] theorem monomialFirstDerivMat_apply (n : ℕ) (β α : Fin (n + 1)) :
    monomialFirstDerivMat n β α = if β.1 + 1 = α.1 then (α.1 : ℝ) else 0 := rfl

/-- Differentiating a degree-`n` monomial expansion corresponds to multiplying its coefficient
vector by `monomialFirstDerivMat n`. -/
theorem deriv_sum_monomial (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) :
    deriv (fun s : ℝ ↦ ∑ α : Fin (n + 1), c α * s ^ α.1) x =
      ∑ β : Fin (n + 1), (monomialFirstDerivMat n *ᵥ c) β * x ^ β.1 := by
  rw [(HasDerivAt.fun_sum fun α _ ↦ (hasDerivAt_pow α.1 x).const_mul (c α)).deriv]
  simp only [Matrix.mulVec, dotProduct, monomialFirstDerivMat_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rcases α with ⟨_ | k, hk⟩
  · simp only [Nat.cast_zero, zero_mul, mul_zero]; exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
  · rw [Finset.sum_eq_single ⟨k, by omega⟩
      (fun β _ hne ↦ by
        split_ifs with h; exacts [absurd (Fin.ext (Nat.add_right_cancel h)) hne, by ring])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [↓reduceIte, Nat.add_sub_cancel]; ring

/-- Univariate orthonormal Legendre first-derivative matrix
$D_{x_i} = T_{i,n}^{-1} M_d^i T_{i,n} \in \mathbb{R}^{(n+1) \times (n+1)}$. -/
noncomputable def legendreFirstDerivMat (a b : ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (legendreToMonomialMat a b n)⁻¹ * monomialFirstDerivMat n * legendreToMonomialMat a b n

/-- Definitional formula for `legendreFirstDerivMat`. -/
theorem legendreFirstDerivMat_def (a b : ℝ) (n : ℕ) :
    legendreFirstDerivMat a b n =
      (legendreToMonomialMat a b n)⁻¹ * monomialFirstDerivMat n * legendreToMonomialMat a b n :=
  rfl

/-- Differentiating an orthonormal Legendre expansion on $[a, b]$ (`a < b`) transforms its
coefficients by `legendreFirstDerivMat a b n`. -/
theorem deriv_sum_orthonormalLegendre {a b : ℝ} (hab : a < b) (n : ℕ) (c : Fin (n + 1) → ℝ)
    (x : ℝ) :
    deriv (fun s : ℝ ↦ ∑ α : Fin (n + 1), c α * orthonormalLegendre a b α.1 s) x =
      ∑ β : Fin (n + 1),
        (legendreFirstDerivMat a b n *ᵥ c) β * orthonormalLegendre a b β.1 x := by
  rw [funext (sum_orthonormalLegendre_eq_sum_monomial hab n c), deriv_sum_monomial,
    sum_monomial_eq_sum_orthonormalLegendre hab n]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [legendreFirstDerivMat_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Single-mode discrete partial derivative operator $\bm{L}_{x_i}$ acting via
`legendreFirstDerivMat (a i) (b i) (n i)` along mode `i`. -/
noncomputable def discretePartialOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (i : Fin d) :
    (((j : Fin d) → Fin (n j + 1)) → ℝ) →ₗ[ℝ] (((j : Fin d) → Fin (n j + 1)) → ℝ) :=
  Matrix.modeEndoLinearMap i (legendreFirstDerivMat (a i) (b i) (n i))

/-- Definitional formula for `discretePartialOp`. -/
theorem discretePartialOp_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (i : Fin d) :
    discretePartialOp a b n i =
      Matrix.modeEndoLinearMap i (legendreFirstDerivMat (a i) (b i) (n i)) := rfl

/-- Evaluation of `discretePartialOp` as `Matrix.modeEndo`. -/
@[simp] theorem discretePartialOp_apply {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (i : Fin d)
    (A : ((j : Fin d) → Fin (n j + 1)) → ℝ) :
    discretePartialOp a b n i A = Matrix.modeEndo i (legendreFirstDerivMat (a i) (b i) (n i)) A :=
  Matrix.modeEndoLinearMap_apply i _ A

/-- `discretePartialOp` preserves TT rank bounds. -/
theorem admitsTTWithRanks_discretePartialOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (i : Fin d)
    {r : Fin (d + 1) → ℕ} {A : ((j : Fin d) → Fin (n j + 1)) → ℝ} (hA : AdmitsTTWithRanks r A) :
    AdmitsTTWithRanks r (discretePartialOp a b n i A) := by
  rw [discretePartialOp_apply]; exact admitsTTWithRanks_modeEndo hA i _

/-- Coordinate partial derivative identity $\partial_{x_i} v_{\bm{A}} = v_{\bm{L}_{x_i}\bm{A}}$
whenever `∀ j, a j < b j`. -/
theorem partialDeriv_polyEval_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) (n : Fin d → ℕ)
    (i : Fin d) (A : ((j : Fin d) → Fin (n j + 1)) → ℝ) :
    partialDeriv i (polyEval a b n A) = polyEval a b n (discretePartialOp a b n i A) := by
  ext x
  let e := Equiv.piSplitAt i (fun j : Fin d ↦ Fin (n j + 1))
  let Pr := fun rest : (j : {j : Fin d // j ≠ i}) → Fin (n j.1 + 1) ↦
    ∏ j ∈ Finset.univ.erase i, orthonormalLegendre (a j) (b j) (e.symm (0, rest) j).1 (x j)
  have hrest (α_i : Fin (n i + 1)) (rest) (s : ℝ) :
      tensorLegendre a b (fun j ↦ (e.symm (α_i, rest) j).1) (Function.update x i s) =
        Pr rest * orthonormalLegendre (a i) (b i) α_i.1 s := by
    rw [tensorLegendre_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      show e.symm (α_i, rest) i = α_i by simp [e], Function.update_self, mul_comm]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by simp [e, Equiv.piSplitAt, Finset.ne_of_mem_erase hj]
  let c : Fin (n i + 1) → ℝ := fun α_i ↦ ∑ rest, A (e.symm (α_i, rest)) * Pr rest
  rw [partialDeriv_def, show (fun s : ℝ ↦ polyEval a b n A (Function.update x i s)) =
      fun s ↦ ∑ α_i : Fin (n i + 1), c α_i * orthonormalLegendre (a i) (b i) α_i.1 s by
    ext s; rw [polyEval_def, ← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α_i _ ↦ ?_
    simp only [c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun rest _ ↦ by rw [hrest α_i rest s, mul_assoc],
    deriv_sum_orthonormalLegendre (hab i) (n i) c (x i), polyEval_def, ← e.symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β_i _ ↦ ?_
  rw [show (legendreFirstDerivMat (a i) (b i) (n i) *ᵥ c) β_i *
        orthonormalLegendre (a i) (b i) β_i.1 (x i) =
      ∑ rest, (∑ α_i, legendreFirstDerivMat (a i) (b i) (n i) β_i α_i * A (e.symm (α_i, rest))) *
        (Pr rest * orthonormalLegendre (a i) (b i) β_i.1 (x i)) by
    simp only [Matrix.mulVec, dotProduct, c, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  have hxi := hrest β_i rest (x i); rw [Function.update_eq_self] at hxi
  rw [← hxi, discretePartialOp_apply, Matrix.modeEndo_apply,
    show e.symm (β_i, rest) i = β_i by simp [e]]; congr 1
  exact Finset.sum_congr rfl fun α_i _ ↦ congr_arg₂ _ rfl <| congr_arg A <| funext fun j ↦ by
    obtain rfl | hj := eq_or_ne j i; exacts [by simp [e], by simp [e, Equiv.piSplitAt, hj]]

/-- Discrete nonlinear HJB operator $\bm{N}\!\!\bm{L}(\bm{A}) = -\sum_{i=1}^d
\bm{S}(\bm{L}_{x_i}\bm{A})$. -/
noncomputable def discreteNonLinOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) : ((i : Fin d) → Fin (2 * n i + 1)) → ℝ :=
  -∑ i : Fin d, discreteSqOp a b n (discretePartialOp a b n i A)

/-- Definitional formula for `discreteNonLinOp`. -/
theorem discreteNonLinOp_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteNonLinOp a b n A = -∑ i : Fin d, discreteSqOp a b n (discretePartialOp a b n i A) :=
  rfl

/-- Linearized discrete nonlinear HJB operator
$\bm{N}\!\!\bm{L}_{\bm{B}}(\bm{A}) = -\sum_{i=1}^d \bm{M}_{\bm{L}_{x_i}\bm{B}}(\bm{L}_{x_i}\bm{A})$
at reference coefficient tensor `B`. -/
noncomputable def discreteLinNonLinOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    (((i : Fin d) → Fin (n i + 1)) → ℝ) →ₗ[ℝ] (((i : Fin d) → Fin (2 * n i + 1)) → ℝ) :=
  -∑ i : Fin d,
    (discreteMulOp a b n (discretePartialOp a b n i B)).comp (discretePartialOp a b n i)

/-- Definitional formula for `discreteLinNonLinOp`. -/
theorem discreteLinNonLinOp_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteLinNonLinOp a b n B =
      -∑ i : Fin d,
        (discreteMulOp a b n (discretePartialOp a b n i B)).comp (discretePartialOp a b n i) := rfl

/-- Evaluation of `discreteLinNonLinOp`. -/
@[simp] theorem discreteLinNonLinOp_apply {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteLinNonLinOp a b n B A =
      -∑ i : Fin d,
        discreteMulOp a b n (discretePartialOp a b n i B) (discretePartialOp a b n i A) := by
  simp [discreteLinNonLinOp]

/-- Diagonal specialization $\bm{N}\!\!\bm{L}_{\bm{A}}(\bm{A}) = \bm{N}\!\!\bm{L}(\bm{A})$. -/
theorem discreteLinNonLinOp_self {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteLinNonLinOp a b n A A = discreteNonLinOp a b n A := by
  simp [discreteLinNonLinOp_apply, discreteNonLinOp_def, discreteSqOp_def]

/-- Symmetry $\bm{N}\!\!\bm{L}_{\bm{B}}(\bm{A}) = \bm{N}\!\!\bm{L}_{\bm{A}}(\bm{B})$. -/
theorem discreteLinNonLinOp_symm {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteLinNonLinOp a b n B A = discreteLinNonLinOp a b n A B := by
  simp only [discreteLinNonLinOp_apply, discreteMulOp_comm]

/-- Exact quadratic expansion
$\bm{N}\!\!\bm{L}(\bm{B} + \bm{H}) = \bm{N}\!\!\bm{L}(\bm{B}) + 2\bm{N}\!\!\bm{L}_{\bm{B}}(\bm{H})
+ \bm{N}\!\!\bm{L}(\bm{H})$. -/
theorem discreteNonLinOp_add {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (B H : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    discreteNonLinOp a b n (B + H) =
      discreteNonLinOp a b n B + (2 : ℝ) • discreteLinNonLinOp a b n B H +
        discreteNonLinOp a b n H := by
  simp only [discreteNonLinOp_def, discreteLinNonLinOp_apply, map_add, discreteSqOp_add,
    Finset.sum_add_distrib, Finset.smul_sum, smul_neg]; abel

/-- Algebraic gradient inner-product formula
$\langle \nabla v_{\bm{B}}, \nabla v_{\bm{A}} \rangle = v_{\sum_i \bm{M}_{\bm{L}_{x_i}\bm{B}}
(\bm{L}_{x_i}\bm{A})}$ when `∀ i, a i < b i`. -/
theorem inner_gradVec_polyEval_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    ⟪gradVec (polyEval a b n B) x, gradVec (polyEval a b n A) x⟫_ℝ =
      polyEval a b (fun i ↦ 2 * n i)
        (∑ i : Fin d,
          discreteMulOp a b n (discretePartialOp a b n i B) (discretePartialOp a b n i A)) x := by
  rw [inner_gradVec]; change _ = polyEvalLinearMap a b (fun i ↦ 2 * n i) _ x
  rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_polyEval_eq hab, partialDeriv_polyEval_eq hab]
  exact (polyEval_discreteMulOp hab n _ _ x).symm

/-- Exact discrete representation $\mathrm{NonLin}(v_{\bm{A}}) = v_{\bm{N}\!\!\bm{L}(\bm{A})}$
when `∀ i, a i < b i`. -/
theorem hjbNonLin_polyEval_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    hjbNonLin (polyEval a b n A) = polyEval a b (fun i ↦ 2 * n i) (discreteNonLinOp a b n A) := by
  ext x; rw [hjbNonLin_def, norm_gradVec_sq, discreteNonLinOp_def, polyEval_neg]; congr 1
  change _ = polyEvalLinearMap a b (fun i ↦ 2 * n i) _ x
  rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_polyEval_eq hab]; exact (polyEval_discreteSqOp hab n _ x).symm

/-- Exact discrete representation $-\langle \nabla v_{\bm{B}}, \nabla v_{\bm{A}} \rangle =
v_{\bm{N}\!\!\bm{L}_{\bm{B}}(\bm{A})}$ when `∀ i, a i < b i`. -/
theorem neg_inner_gradVec_polyEval_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (B A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    -⟪gradVec (polyEval a b n B) x, gradVec (polyEval a b n A) x⟫_ℝ =
      polyEval a b (fun i ↦ 2 * n i) (discreteLinNonLinOp a b n B A) x := by
  rw [inner_gradVec_polyEval_eq hab, discreteLinNonLinOp_apply, polyEval_neg]

/-- For `0 < d`, if `B` and `A` admit TT representations of ranks `rB` and `rA`, then
`discreteLinNonLinOp a b n B A` admits a TT representation of bond rank
`scaleBondRank 2 (mulBondRank rB rA)` via a Laplace-like sum of mode-modified TT cores. -/
theorem admitsTTWithRanks_discreteLinNonLinOp {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ)
    (n : Fin d → ℕ) {rB rA : Fin (d + 1) → ℕ} {B A : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    (hB : AdmitsTTWithRanks rB B) (hA : AdmitsTTWithRanks rA A) :
    AdmitsTTWithRanks (scaleBondRank 2 (mulBondRank rB rA))
      (discreteLinNonLinOp a b n B A) := by
  obtain ⟨hrB0, hrBd, TB, hTB⟩ := (admitsTTWithRanks_def rB B).mp hB
  obtain ⟨hrA0, hrAd, TA, hTA⟩ := (admitsTTWithRanks_def rA A).mp hA
  have : NeZero (rB 0) := ⟨by omega⟩; have : NeZero (rB (Fin.last d)) := ⟨by omega⟩
  have : NeZero (rA 0) := ⟨by omega⟩; have : NeZero (rA (Fin.last d)) := ⟨by omega⟩
  have hBe : TB.eval = B := funext fun idx ↦ (TB.eval_def idx).trans (hTB idx)
  have hAe : TA.eval = A := funext fun idx ↦ (TA.eval_def idx).trans (hTA idx)
  let T_base := ttLegendreMulDecomp a b n TB TA
  let T_mod : (i : Fin d) → TTDecomposition d (fun j ↦ 2 * n j + 1) (mulBondRank rB rA) ℝ :=
    fun i ↦ ttLegendreMulDecomp a b n
      (TB.mapCore i (legendreFirstDerivMat (a i) (b i) (n i)))
      (TA.mapCore i (legendreFirstDerivMat (a i) (b i) (n i)))
  have hmod (i j : Fin d) (hj : j ≠ i) (s : Fin (2 * n j + 1)) :
      (T_mod i).slice j s = T_base.slice j s := by
    ext p q
    have hBj (β') : (TB.mapCore i (legendreFirstDerivMat (a i) (b i) (n i))).cores j
        (finProdFinEquiv.symm p).1 β' (finProdFinEquiv.symm q).1 =
        TB.cores j (finProdFinEquiv.symm p).1 β' (finProdFinEquiv.symm q).1 := by
      simpa only [TTDecomposition.slice_apply] using
        congr_fun (congr_fun (TB.slice_mapCore_ne hj _ β') _) _
    have hAj (α') : (TA.mapCore i (legendreFirstDerivMat (a i) (b i) (n i))).cores j
        (finProdFinEquiv.symm p).2 α' (finProdFinEquiv.symm q).2 =
        TA.cores j (finProdFinEquiv.symm p).2 α' (finProdFinEquiv.symm q).2 := by
      simpa only [TTDecomposition.slice_apply] using
        congr_fun (congr_fun (TA.slice_mapCore_ne hj _ α') _) _
    simp only [T_mod, T_base, TTDecomposition.slice_apply, ttLegendreMulDecomp, hBj, hAj]
  have hsum_adm := admitsTTWithRanks_sum_modeModified hd (mulBondRank_eq_one hrB0 hrA0)
    (mulBondRank_eq_one hrBd hrAd) T_base T_mod hmod
  rw [← show (∑ i : Fin d,
        discreteMulOp a b n (discretePartialOp a b n i B) (discretePartialOp a b n i A)) =
      ∑ i : Fin d, (T_mod i).eval from Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [T_mod]
        rw [ttLegendreMulDecomp_eval, TB.eval_mapCore, TA.eval_mapCore, hBe, hAe,
          ← discretePartialOp_apply, ← discretePartialOp_apply]] at hsum_adm
  rw [discreteLinNonLinOp_apply, show ∀ X : ((i : Fin d) → Fin (2 * n i + 1)) → ℝ,
      -X = (-1 : ℝ) • X from fun X ↦ by ext; simp]
  exact admitsTTWithRanks_smul hd (-1 : ℝ) hsum_adm

/-- For `0 < d`, if `A` admits TT rank `r`, then `discreteNonLinOp a b n A` admits TT rank
`scaleBondRank 2 (sqBondRank r)`. -/
theorem admitsTTWithRanks_discreteNonLinOp {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ)
    (n : Fin d → ℕ) {r : Fin (d + 1) → ℕ} {A : ((i : Fin d) → Fin (n i + 1)) → ℝ}
    (hA : AdmitsTTWithRanks r A) :
    AdmitsTTWithRanks (scaleBondRank 2 (sqBondRank r)) (discreteNonLinOp a b n A) := by
  rw [sqBondRank_eq_mulBondRank, ← discreteLinNonLinOp_self]
  exact admitsTTWithRanks_discreteLinNonLinOp hd a b n hA hA

end DiscreteNonlinearHJB

end Papers.arxiv_2402_15285
