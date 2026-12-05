module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anis Allagui, Ahmed Elwakil, "Generalized
   Distribution Function of Relaxation Times with the Davidson-Cole Model as a Kernel",
   arXiv:2401.06490 (v1), https://arxiv.org/abs/2401.06490v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FoxWright.FoxH
public import PaperLib.Analysis.MellinTransform.Inversion
public import PaperLib.Analysis.SpecialFunctions.FoxH.PrincipalBranch
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
public import Papers.arxiv_2401_06490.Basic

/-!
# General Fox $H$-Function Mellin–Barnes Kernel & Stirling Strip Bounds

Formalizes the general Fox $H$-function $H^{m,n}_{p,q}$ contour definition from Section 3.3
(Eqs. (36)–(37) / `eq:H`, `man-v0.tex:382-394`) of Allagui and Elwakil (`arXiv:2401.06490v1`),
delegating the kernel, contour integral, conjugation, analyticity, and vertical Stirling bounds
to `FoxH.foxHKernel`, `FoxH.foxH`, `FoxH.foxHSectorParam`, and
`Hypergeometric.foxHConvergenceCoeff`, while bridging to `MeasureTheory.holomorphicMellinInv`,
`_root_.mellinInv`, and `Real.foxH1110`:
1. **General Fox $H$-function kernel & contour integral**: `foxHKernelGeneral`, `foxHComplex`,
   `foxHReal`, `foxHDeltaStar`, `FoxHStripValid`, non-vacuity witnesses
   `foxHStripValid_one_one_one_one` and `foxHStripValid_one_zero_zero_one`, and specialization to
   `Real.foxH1110`.
2. **Conjugate symmetry, strip holomorphy & uniform vertical Stirling bounds**:
   `foxHKernelGeneral_conj`, reality on $(0, \infty)$ (`ofReal_foxHReal_eq_mellinInv`,
   `ofReal_foxHReal_eq_foxHComplex`), `differentiableOn_foxHKernelGeneral`, and
   `exists_norm_foxHKernelGeneral_le_exp`.

## Main declarations

- `Papers.arxiv_2401_06490.foxHKernelGeneral`, `foxHComplex`, `foxHReal`, `foxHDeltaStar`,
  `FoxHStripValid`, `foxHStripValid_one_one_one_one`, `foxHStripValid_one_zero_zero_one`
- `Papers.arxiv_2401_06490.foxHKernelGeneral_one_zero_one_one`, `foxHReal_one_zero_one_one`
- `Papers.arxiv_2401_06490.foxHKernelGeneral_conj`, `ofReal_foxHReal_eq_mellinInv`,
  `ofReal_foxHReal_eq_foxHComplex`
- `Papers.arxiv_2401_06490.differentiableOn_foxHKernelGeneral`,
  `exists_norm_foxHKernelGeneral_le_exp`

## Source correspondence

- `man-v0.tex`: Section 3.3, `eq:H` (`man-v0.tex:382-394`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2401_06490

/-! ### 1. List-to-Fin Index Bridges -/

private lemma list_take_map_prod {α β : Type*} [CommMonoid β]
    (L : List α) (k : ℕ) (f : α → β) :
    ((L.take k).map f).prod =
      ∏ i ∈ Finset.univ.filter (fun i : Fin L.length ↦ i.1 < k), f L[i] := by
  induction L generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.map_cons, List.prod_cons, Finset.prod_filter,
        Fin.prod_univ_succ, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.getElem_fin,
        Fin.val_succ, Nat.succ_lt_succ_iff, List.length_cons, List.getElem_cons_zero,
        List.getElem_cons_succ]
      congr 1
      simpa only [Finset.prod_filter, Fin.getElem_fin] using ih k

private lemma list_drop_map_prod {α β : Type*} [CommMonoid β]
    (L : List α) (k : ℕ) (f : α → β) :
    ((L.drop k).map f).prod =
      ∏ i ∈ Finset.univ.filter (fun i : Fin L.length ↦ k ≤ i.1), f L[i] := by
  induction L generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.drop_zero, List.map_cons, List.prod_cons, Finset.prod_filter,
        Fin.prod_univ_succ, Fin.val_zero, zero_le, ↓reduceIte, Fin.getElem_fin,
        Fin.val_succ, List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      congr 1
      simpa only [List.drop_zero, Finset.prod_filter, Fin.getElem_fin, Nat.zero_le, ↓reduceIte]
        using ih 0
    | succ k =>
      have h0 : ¬ k + 1 ≤ 0 := by omega
      simp only [List.drop_succ_cons, Finset.prod_filter, Fin.prod_univ_succ, Fin.val_zero,
        h0, ↓reduceIte, one_mul, Fin.getElem_fin, Fin.val_succ, Nat.add_le_add_iff_right,
        List.length_cons, List.getElem_cons_succ]
      simpa only [Finset.prod_filter, Fin.getElem_fin] using ih k

private lemma list_take_map_sum {α β : Type*} [AddCommMonoid β]
    (L : List α) (k : ℕ) (f : α → β) :
    ((L.take k).map f).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin L.length ↦ i.1 < k), f L[i] := by
  induction L generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Finset.sum_filter,
        Fin.sum_univ_succ, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.getElem_fin,
        Fin.val_succ, Nat.succ_lt_succ_iff, List.length_cons, List.getElem_cons_zero,
        List.getElem_cons_succ]
      congr 1
      simpa only [Finset.sum_filter, Fin.getElem_fin] using ih k

private lemma list_drop_map_sum {α β : Type*} [AddCommMonoid β]
    (L : List α) (k : ℕ) (f : α → β) :
    ((L.drop k).map f).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin L.length ↦ k ≤ i.1), f L[i] := by
  induction L generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.drop_zero, List.map_cons, List.sum_cons, Finset.sum_filter,
        Fin.sum_univ_succ, Fin.val_zero, zero_le, ↓reduceIte, Fin.getElem_fin,
        Fin.val_succ, List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      congr 1
      simpa only [List.drop_zero, Finset.sum_filter, Fin.getElem_fin, Nat.zero_le, ↓reduceIte]
        using ih 0
    | succ k =>
      have h0 : ¬ k + 1 ≤ 0 := by omega
      simp only [List.drop_succ_cons, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero,
        h0, ↓reduceIte, zero_add, Fin.getElem_fin, Fin.val_succ, Nat.add_le_add_iff_right,
        List.length_cons, List.getElem_cons_succ]
      simpa only [Finset.sum_filter, Fin.getElem_fin] using ih k

private lemma getElem_mem_take {α : Type*} (L : List α) {k : ℕ} (i : Fin L.length)
    (hi : i.1 < k) : L[i] ∈ L.take k := by
  have hk : i.1 < (L.take k).length := by
    rw [List.length_take]
    exact lt_min hi i.isLt
  have heq : (L.take k)[i.1]'hk = L[i] := List.getElem_take
  rw [← heq]
  exact List.getElem_mem hk

/-! ### 2. General Fox $H$-Function Kernel & Contour Integral -/

/-- Mellin–Barnes Gamma-product integrand $h(s)$ of $H^{m,n}_{p,q}$ (`man-v0.tex:386-389`):
$$\frac{\prod_{j=1}^m \Gamma(b_j + B_j s) \prod_{j=1}^n \Gamma(1 - a_j - A_j s)}
{\prod_{j=m+1}^q \Gamma(1 - b_j - B_j s) \prod_{j=n+1}^p \Gamma(a_j + A_j s)}.$$
Empty products evaluate to $1$ automatically via `List.prod`. -/
def foxHKernelGeneral (m n : ℕ) (aParams bParams : List (ℂ × ℝ)) (s : ℂ) : ℂ :=
  _root_.FoxH.foxHKernel m n
    (fun i : Fin aParams.length ↦ aParams[i].1) (fun i ↦ aParams[i].2)
    (fun j : Fin bParams.length ↦ bParams[j].1) (fun j ↦ bParams[j].2) s

lemma foxHKernelGeneral_apply (m n : ℕ) (aParams bParams : List (ℂ × ℝ)) (s : ℂ) :
    foxHKernelGeneral m n aParams bParams s =
      (((bParams.take m).map fun p ↦ Complex.Gamma (p.1 + (p.2 : ℂ) * s)).prod *
        ((aParams.take n).map fun p ↦ Complex.Gamma (1 - p.1 - (p.2 : ℂ) * s)).prod) /
      (((bParams.drop m).map fun p ↦ Complex.Gamma (1 - p.1 - (p.2 : ℂ) * s)).prod *
        ((aParams.drop n).map fun p ↦ Complex.Gamma (p.1 + (p.2 : ℂ) * s)).prod) := by
  dsimp only [foxHKernelGeneral]
  rw [_root_.FoxH.foxHKernel_apply]
  rw [list_take_map_prod bParams m (fun p ↦ Complex.Gamma (p.1 + (p.2 : ℂ) * s)),
    list_take_map_prod aParams n (fun p ↦ Complex.Gamma (1 - p.1 - (p.2 : ℂ) * s)),
    list_drop_map_prod bParams m (fun p ↦ Complex.Gamma (1 - p.1 - (p.2 : ℂ) * s)),
    list_drop_map_prod aParams n (fun p ↦ Complex.Gamma (p.1 + (p.2 : ℂ) * s))]

lemma foxHKernelGeneral_def (m n : ℕ) (aParams bParams : List (ℂ × ℝ)) :
    foxHKernelGeneral m n aParams bParams = fun s ↦
      let numB := ((bParams.take m).map fun p ↦ Complex.Gamma (p.1 + (p.2 : ℂ) * s)).prod
      let numA := ((aParams.take n).map fun p ↦ Complex.Gamma (1 - p.1 - (p.2 : ℂ) * s)).prod
      let denB := ((bParams.drop m).map fun p ↦ Complex.Gamma (1 - p.1 - (p.2 : ℂ) * s)).prod
      let denA := ((aParams.drop n).map fun p ↦ Complex.Gamma (p.1 + (p.2 : ℂ) * s)).prod
      (numB * numA) / (denB * denA) := by
  funext s
  exact foxHKernelGeneral_apply m n aParams bParams s

/-- Complex Fox $H$-function contour integral along the vertical contour $\mathrm{Re}(s) = c$
with principal branch $\log z$ (`eq:H`, `man-v0.tex:382`). -/
def foxHComplex (m n : ℕ) (c : ℝ) (aParams bParams : List (ℂ × ℝ)) (z : ℂ) : ℂ :=
  _root_.FoxH.foxH m n
    (fun i : Fin aParams.length ↦ aParams[i].1) (fun i ↦ aParams[i].2)
    (fun j : Fin bParams.length ↦ bParams[j].1) (fun j ↦ bParams[j].2) c z

lemma foxHComplex_def (m n : ℕ) (c : ℝ) (aParams bParams : List (ℂ × ℝ)) :
    foxHComplex m n c aParams bParams =
      MeasureTheory.holomorphicMellinInv c (foxHKernelGeneral m n aParams bParams) :=
  _root_.FoxH.foxH_def m n _ _ _ _ c

lemma foxHComplex_apply (m n : ℕ) (c : ℝ) (aParams bParams : List (ℂ × ℝ)) (z : ℂ) :
    foxHComplex m n c aParams bParams z =
      MeasureTheory.holomorphicMellinInv c (foxHKernelGeneral m n aParams bParams) z :=
  _root_.FoxH.foxH_apply m n _ _ _ _ c z

/-- Real-valued Fox $H$-function on $(0, \infty)$ (zero on $(-\infty, 0]$), defined as the real
part of the inverse Mellin integral along $\mathrm{Re}(s) = c$ (`eq:H`, `man-v0.tex:382`). -/
def foxHReal (m n : ℕ) (c : ℝ) (aParams bParams : List (ℂ × ℝ)) (x : ℝ) : ℝ :=
  if 0 < x then (foxHComplex m n c aParams bParams x).re else 0

lemma foxHReal_apply (m n : ℕ) (c : ℝ) (aParams bParams : List (ℂ × ℝ)) (x : ℝ) :
    foxHReal m n c aParams bParams x =
      if 0 < x then
        (mellinInv c (foxHKernelGeneral m n aParams bParams) x).re
      else 0 := by
  dsimp only [foxHReal, foxHComplex]
  split_ifs with hx
  · rw [_root_.FoxH.foxH_ofReal_eq_mellinInv m n _ _ _ _ c hx]
    rfl
  · rfl

lemma foxHReal_def (m n : ℕ) (c : ℝ) (aParams bParams : List (ℂ × ℝ)) :
    foxHReal m n c aParams bParams = fun x ↦
      if 0 < x then
        (mellinInv c (foxHKernelGeneral m n aParams bParams) x).re
      else 0 := by
  funext x
  exact foxHReal_apply m n c aParams bParams x

theorem foxHReal_of_pos {m n : ℕ} {c : ℝ} {aParams bParams : List (ℂ × ℝ)} {x : ℝ}
    (hx : 0 < x) :
    foxHReal m n c aParams bParams x =
      (mellinInv c (foxHKernelGeneral m n aParams bParams) x).re := by
  rw [foxHReal_apply, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

theorem foxHReal_of_nonpos (m n : ℕ) (c : ℝ) (aParams bParams : List (ℂ × ℝ)) {x : ℝ}
    (hx : x ≤ 0) : foxHReal m n c aParams bParams x = 0 := by
  rw [foxHReal_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim]

/-- Exponential convergence slope $\Delta^* = \sum_{j=1}^m B_j + \sum_{j=1}^n A_j
- \sum_{j=m+1}^q B_j - \sum_{j=n+1}^p A_j$. When $\Delta^* > 0$, the Fox $H$ kernel decays
exponentially as $\exp(-\frac{\pi}{2}\Delta^* |t|)$ on vertical strips. -/
def foxHDeltaStar (m n : ℕ) (aParams bParams : List (ℂ × ℝ)) : ℝ :=
  Hypergeometric.foxHConvergenceCoeff m n
    (fun i : Fin aParams.length ↦ aParams[i].2)
    (fun j : Fin bParams.length ↦ bParams[j].2)

lemma foxHDeltaStar_def (m n : ℕ) (aParams bParams : List (ℂ × ℝ)) :
    foxHDeltaStar m n aParams bParams =
      ((bParams.take m).map Prod.snd).sum + ((aParams.take n).map Prod.snd).sum -
        ((bParams.drop m).map Prod.snd).sum - ((aParams.drop n).map Prod.snd).sum := by
  rw [foxHDeltaStar, Hypergeometric.foxHConvergenceCoeff_def,
    list_take_map_sum bParams m Prod.snd, list_take_map_sum aParams n Prod.snd,
    list_drop_map_sum bParams m Prod.snd, list_drop_map_sum aParams n Prod.snd]
  ring

/-- Open-strip pole-separation validity predicate for `foxHKernelGeneral` on
$a < \mathrm{Re}(s) < b$: every scaling coefficient $A_j, B_j$ is strictly positive, and every
numerator Gamma argument has strictly positive real part throughout $(a, b)$. -/
def FoxHStripValid (m n : ℕ) (aParams bParams : List (ℂ × ℝ)) (a b : ℝ) : Prop :=
  a < b ∧
  (∀ p ∈ aParams, 0 < p.2) ∧
  (∀ p ∈ bParams, 0 < p.2) ∧
  (∀ p ∈ bParams.take m, ∀ σ : ℝ, a < σ → 0 < p.1.re + p.2 * σ) ∧
  (∀ p ∈ aParams.take n, ∀ σ : ℝ, σ < b → 0 < 1 - p.1.re - p.2 * σ)

lemma foxHStripValid_iff (m n : ℕ) (aParams bParams : List (ℂ × ℝ)) (a b : ℝ) :
    FoxHStripValid m n aParams bParams a b ↔
      a < b ∧ (∀ p ∈ aParams, 0 < p.2) ∧ (∀ p ∈ bParams, 0 < p.2) ∧
      (∀ p ∈ bParams.take m, ∀ σ : ℝ, a < σ → 0 < p.1.re + p.2 * σ) ∧
      (∀ p ∈ aParams.take n, ∀ σ : ℝ, σ < b → 0 < 1 - p.1.re - p.2 * σ) := by rfl

/-- Non-vacuity witness for `FoxHStripValid` in the $H^{1,1}_{1,1}$ strip $(0, \beta)$ with
$\beta > 0$. -/
theorem foxHStripValid_one_one_one_one {β : ℝ} (hβ : 0 < β) :
    FoxHStripValid 1 1 [(1 - (β : ℂ), 1)] [(0, 1)] 0 β := by
  rw [foxHStripValid_iff]
  refine ⟨hβ, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq σ hσ ↦ ?_, fun q hq σ hσ ↦ ?_⟩
  · simp only [List.mem_singleton] at hq; subst hq; exact one_pos
  · simp only [List.mem_singleton] at hq; subst hq; exact one_pos
  · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simpa using hσ
  · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, one_mul]; linarith

/-- Non-vacuity witness for `FoxHStripValid` in the $H^{1,0}_{0,1}$ strip $(0, b)$ with $b > 0$. -/
theorem foxHStripValid_one_zero_zero_one {b : ℝ} (hb : 0 < b) :
    FoxHStripValid 1 0 [] [(0, 1)] 0 b := by
  rw [foxHStripValid_iff]
  refine ⟨hb, fun _ hp ↦ (List.not_mem_nil hp).elim, ?_, ?_,
    fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq; exact one_pos
  · intro q hq σ hσ
    simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simpa using hσ

/-- On $H^{1,0}_{1,1}$, `foxHKernelGeneral` coincides with `Complex.foxHKernel`. -/
theorem foxHKernelGeneral_one_zero_one_one (a₁ A₁ b₁ B₁ : ℝ) (s : ℂ) :
    foxHKernelGeneral 1 0 [((a₁ : ℂ), A₁)] [((b₁ : ℂ), B₁)] s =
      Complex.foxHKernel a₁ A₁ b₁ B₁ s := by
  simp [foxHKernelGeneral_apply, Complex.foxHKernel_apply]

/-- On $H^{1,0}_{1,1}$ with $0 < A_1 < B_1$ and $c > -b_1 / B_1$, `foxHReal` agrees with
`Real.foxH1110` on $(0, \infty)$. -/
theorem foxHReal_one_zero_one_one {a₁ A₁ b₁ B₁ c x : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁)
    (hc : -b₁ / B₁ < c) (hx : 0 < x) :
    foxHReal 1 0 c [((a₁ : ℂ), A₁)] [((b₁ : ℂ), B₁)] x = Real.foxH1110 a₁ A₁ b₁ B₁ x := by
  rw [foxHReal_of_pos hx]
  have hker : foxHKernelGeneral 1 0 [((a₁ : ℂ), A₁)] [((b₁ : ℂ), B₁)] =
      Complex.foxHKernel a₁ A₁ b₁ B₁ := by
    ext s; exact foxHKernelGeneral_one_zero_one_one a₁ A₁ b₁ B₁ s
  have hm := Real.foxH1110_eq_mellinInv (a₁ := a₁) hA₁ hAB hc hx
  rw [hker, ← hm, Complex.ofReal_re]

/-! ### 3. Conjugate Symmetry, Kernel Analyticity & Vertical Stirling Bounds -/

/-- Schwarz conjugate symmetry of `foxHKernelGeneral` when all parameters $a_j, b_j$ are real. -/
theorem foxHKernelGeneral_conj {m n : ℕ} {aParams bParams : List (ℂ × ℝ)}
    (ha_re : ∀ p ∈ aParams, p.1.im = 0) (hb_re : ∀ p ∈ bParams, p.1.im = 0) (s : ℂ) :
    foxHKernelGeneral m n aParams bParams (starRingEnd ℂ s) =
      starRingEnd ℂ (foxHKernelGeneral m n aParams bParams s) :=
  _root_.FoxH.foxHKernel_conj_of_im_eq_zero m n
    (fun i : Fin aParams.length ↦ aParams[i].2)
    (fun j : Fin bParams.length ↦ bParams[j].2)
    (fun i ↦ ha_re _ (List.getElem_mem i.isLt))
    (fun j ↦ hb_re _ (List.getElem_mem j.isLt)) s

theorem ofReal_foxHReal_eq_foxHComplex {m n : ℕ} {c : ℝ} {aParams bParams : List (ℂ × ℝ)}
    (ha_re : ∀ p ∈ aParams, p.1.im = 0) (hb_re : ∀ p ∈ bParams, p.1.im = 0)
    {x : ℝ} (hx : 0 < x) :
    (foxHReal m n c aParams bParams x : ℂ) = foxHComplex m n c aParams bParams x := by
  dsimp only [foxHReal, foxHComplex]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
  exact _root_.FoxH.ofReal_re_foxH_ofReal_of_nonneg m n
    (fun i : Fin aParams.length ↦ aParams[i].2)
    (fun j : Fin bParams.length ↦ bParams[j].2)
    (fun i ↦ ha_re _ (List.getElem_mem i.isLt))
    (fun j ↦ hb_re _ (List.getElem_mem j.isLt)) c hx.le

/-- Reality on $(0, \infty)$: when all $a_j, b_j$ have zero imaginary part, `mellinInv c h x` is
purely real for $x > 0$ and coincides with `(foxHReal m n c aParams bParams x : ℂ)`. -/
theorem ofReal_foxHReal_eq_mellinInv {m n : ℕ} {c : ℝ} {aParams bParams : List (ℂ × ℝ)}
    (ha_re : ∀ p ∈ aParams, p.1.im = 0) (hb_re : ∀ p ∈ bParams, p.1.im = 0)
    {x : ℝ} (hx : 0 < x) :
    (foxHReal m n c aParams bParams x : ℂ) =
      mellinInv c (foxHKernelGeneral m n aParams bParams) x := by
  rw [ofReal_foxHReal_eq_foxHComplex ha_re hb_re hx]
  exact _root_.FoxH.foxH_ofReal_eq_mellinInv m n _ _ _ _ c hx

/-- Holomorphy of `foxHKernelGeneral` on `{s : ℂ | a < s.re ∧ s.re < b}` when `FoxHStripValid`
holds. -/
theorem differentiableOn_foxHKernelGeneral {m n : ℕ} {aParams bParams : List (ℂ × ℝ)} {a b : ℝ}
    (hv : FoxHStripValid m n aParams bParams a b) :
    DifferentiableOn ℂ (foxHKernelGeneral m n aParams bParams) {s : ℂ | a < s.re ∧ s.re < b} := by
  intro s hs
  refine (_root_.FoxH.differentiableAt_foxHKernel m n
    (fun i : Fin aParams.length ↦ aParams[i].1) (fun i ↦ aParams[i].2)
    (fun j : Fin bParams.length ↦ bParams[j].1) (fun j ↦ bParams[j].2)
    (fun j hj k hk ↦ ?_) (fun i hi k hk ↦ ?_)).differentiableWithinAt
  · have hpos := hv.2.2.2.1 _ (getElem_mem_take bParams j hj) s.re hs.1
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hpos := hv.2.2.2.2 _ (getElem_mem_take aParams i hi) s.re hs.2
    have hre := congrArg Complex.re hk
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Master vertical exponential decay bound for `foxHKernelGeneral`: whenever `FoxHStripValid`
holds on `(a, b)` and `θ₀ < Real.pi * foxHDeltaStar m n aParams bParams / 2`, on every compact
sub-strip `[σ₁, σ₂] ⊂ (a, b)` there exists `M > 0` such that
`‖foxHKernelGeneral m n aParams bParams (σ + t * I)‖ ≤ M * Real.exp (-θ₀ * |t|)` for all
`σ ∈ [σ₁, σ₂]` and all `t : ℝ`. -/
theorem exists_norm_foxHKernelGeneral_le_exp {m n : ℕ} {aParams bParams : List (ℂ × ℝ)}
    {a b σ₁ σ₂ θ₀ : ℝ} (hv : FoxHStripValid m n aParams bParams a b)
    (hσ₁ : a < σ₁) (_hσ : σ₁ ≤ σ₂) (hσ₂ : σ₂ < b)
    (hθ : θ₀ < Real.pi * foxHDeltaStar m n aParams bParams / 2) :
    ∃ M > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖foxHKernelGeneral m n aParams bParams ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
  let A : Fin aParams.length → ℝ := fun i ↦ aParams[i].2
  let B : Fin bParams.length → ℝ := fun j ↦ bParams[j].2
  have hA : ∀ i, 0 ≤ A i := fun i ↦ (hv.2.1 _ (List.getElem_mem i.isLt)).le
  have hB : ∀ j, 0 ≤ B j := fun j ↦ (hv.2.2.1 _ (List.getElem_mem j.isLt)).le
  have hsec : _root_.FoxH.foxHSectorParam m n A B = foxHDeltaStar m n aParams bParams := by
    rw [_root_.FoxH.foxHSectorParam_of_nonneg m n hA hB, foxHDeltaStar_def,
      list_take_map_sum bParams m Prod.snd, list_take_map_sum aParams n Prod.snd,
      list_drop_map_sum bParams m Prod.snd, list_drop_map_sum aParams n Prod.snd]
  have hθ' : θ₀ < Real.pi / 2 * _root_.FoxH.foxHSectorParam m n A B := by
    rw [hsec]
    linarith
  refine _root_.FoxH.exists_norm_foxHKernel_strip_le_exp m n
    (fun i : Fin aParams.length ↦ aParams[i].1) A
    (fun j : Fin bParams.length ↦ bParams[j].1) B hθ'
    (fun σ hσ t j hj k hk ↦ ?_) (fun σ hσ t i hi k hk ↦ ?_)
  · have hpos := hv.2.2.2.1 _ (getElem_mem_take bParams j hj) σ (lt_of_lt_of_le hσ₁ hσ.1)
    have hre := congrArg Complex.re hk
    simp only [B, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, Complex.neg_re,
      Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hpos := hv.2.2.2.2 _ (getElem_mem_take aParams i hi) σ (lt_of_le_of_lt hσ.2 hσ₂)
    have hre := congrArg Complex.re hk
    simp only [A, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      add_zero, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]

end Papers.arxiv_2401_06490

end
