module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Miralaei, Ali Mohammadian, Behruz
   Tayfeh-Rezaie, "Bootstrap percolation on the Hamming graphs", arXiv:2403.05927,
   https://arxiv.org/abs/2403.05927, DOI: https://doi.org/10.1016/j.disc.2025.114713. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_05927/README.md.
-/

public import Papers.arxiv_2403_05927.AlgebraicMethod
public import Papers.arxiv_2403_05927.UpperRecurrence
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.EdgeBootstrap
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proper Edge-Coloring Extension and Inductive Equality for Hamming Graphs

This module formalizes Lemma `\ref{car}` (`\eqref{sigma-dim}`) and Theorem `\ref{return-me}` of
Miralaei--Mohammadian--Tayfeh-Rezaie (`arXiv:2403.05927`), proving that the inductive recurrence
for the edge bootstrap percolation number $m_e(K_n^d, r)$ holds with equality by extending a
proper real edge coloring from $K_n^{d-1}$ to $K_n^{d-1} \square K_n \simeq_g K_n^d$:

- `Papers.arxiv_2403_05927.finrank_hhSubmodule_extend_ge`: Lemma `\ref{car}`
  (`\eqref{sigma-dim}`), extending any proper real edge coloring $c$ of $K_n^{d-1}$ to
  $\widehat{c}$ on $K_n^d$ so that $\dim W_{\widehat{c}}(K_n^d, r) \ge
  \sum_{i=0}^{n-1} \dim W_c(K_n^{d-1}, r - i) + \binom{g}{2} n^{d-1}$.
- `Papers.arxiv_2403_05927.exists_properEdgeColoring_uniformHammingGraph_eq`: inductive
  construction of a proper real edge coloring $c_{n,d}$ achieving
  $m_e(K_n^d, r) = \dim W_{c_{n,d}}(K_n^d, r)$ simultaneously for all $r \ge 0$.
- `Papers.arxiv_2403_05927.edgeBootstrapNumber_uniformHammingGraph_eq`: Theorem `\ref{return-me}`
  (`\eqref{return-me}`), proving the exact recurrence
  $m_e(K_n^d, r) = \sum_{i=0}^{n-1} m_e(K_n^{d-1}, r - i) + \binom{g}{2} n^{d-1}$ for
  $n, d \ge 1$.

## Source correspondence

Corresponds to `main.tex` lines 389--509:
- Lemma `\ref{car}` (`\eqref{sigma-dim}`): `finrank_hhSubmodule_extend_ge`.
- Theorem `\ref{return-me}` (`\eqref{return-me}`):
  `exists_properEdgeColoring_uniformHammingGraph_eq`,
  `edgeBootstrapNumber_uniformHammingGraph_eq`.

## Formalization Notes

None.
-/

public section

open Finset Function Polynomial SimpleGraph

namespace Papers.arxiv_2403_05927

section ColoringParameters

private noncomputable def gammaAmp {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) : ℝ :=
  (2 : ℝ) + ∑ e : (uniformHammingGraph d' n).edgeSet, |c e|

private noncomputable def gammaVal {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (i : Fin n) : ℝ :=
  gammaAmp c + (i : ℝ)

private lemma two_le_gammaAmp {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) : 2 ≤ gammaAmp c := by
  have h : 0 ≤ ∑ e : (uniformHammingGraph d' n).edgeSet, |c e| :=
    Finset.sum_nonneg fun e _ ↦ abs_nonneg _
  linarith [show gammaAmp c = 2 + ∑ e : (uniformHammingGraph d' n).edgeSet, |c e| from rfl]

private lemma gammaAmp_le_gammaVal {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (i : Fin n) : gammaAmp c ≤ gammaVal c i := by
  linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1),
    show gammaVal c i = gammaAmp c + (i : ℝ) from rfl]

private lemma gammaVal_ne_zero {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (i : Fin n) : gammaVal c i ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num) ((two_le_gammaAmp c).trans (gammaAmp_le_gammaVal c i)))

private lemma gammaVal_injective {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) : Injective (gammaVal c) := fun i j h ↦
  Fin.ext (Nat.cast_injective (add_left_cancel
    (show gammaAmp c + (i.1 : ℝ) = gammaAmp c + j.1 from h)))

private lemma edge_ne_gammaVal_mul {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ)
    {a b : Fin d' → Fin n} (hab : (uniformHammingGraph d' n).Adj a b) (i j : Fin n) :
    c.get a b hab ≠ gammaVal c i * gammaVal c j := by
  have hle : |c.get a b hab| ≤ ∑ e' : (uniformHammingGraph d' n).edgeSet, |c e'| :=
    Finset.single_le_sum (fun e' _ ↦ abs_nonneg (c e'))
      (Finset.mem_univ (⟨s(a, b), hab⟩ : (uniformHammingGraph d' n).edgeSet))
  have h1 : c.get a b hab < gammaAmp c :=
    (le_abs_self _).trans_lt (by
      linarith [show gammaAmp c = 2 + ∑ e' : (uniformHammingGraph d' n).edgeSet, |c e'| from rfl])
  have hM := two_le_gammaAmp c
  have hi := hM.trans (gammaAmp_le_gammaVal c i)
  have hj := gammaAmp_le_gammaVal c j
  exact ne_of_lt (h1.trans (by nlinarith))

end ColoringParameters

section BoxColoring

private noncomputable def boxColor {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) :
    (uniformHammingGraph d' n □ (⊤ : SimpleGraph (Fin n))).EdgeLabeling ℝ :=
  EdgeLabeling.mk
    (fun x y h ↦
      if h2 : x.2 = y.2 then
        c.get x.1 y.1 (by rw [boxProd_adj] at h; exact h.elim And.left fun h' ↦ (h'.1 h2).elim)
      else gammaVal c x.2 * gammaVal c y.2)
    (fun x y h ↦ by
      split_ifs with h1 h2 h2
      · exact EdgeLabeling.get_comm x.1 y.1 _
      · exact (h2 h1.symm).elim
      · exact (h1 h2.symm).elim
      · exact mul_comm _ _)

private lemma boxColor_get_left {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ)
    {a b : Fin d' → Fin n} (i : Fin n) (hab : (uniformHammingGraph d' n).Adj a b) :
    (boxColor c).get (a, i) (b, i) (boxProd_adj_left.mpr hab) = c.get a b hab := by
  rw [boxColor, EdgeLabeling.get_mk]; split_ifs with h
  · rfl
  · exact (h rfl).elim

private lemma boxColor_get_right {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ)
    (a : Fin d' → Fin n) {i j : Fin n} (hij : i ≠ j) :
    (boxColor c).get (a, i) (a, j) (boxProd_adj_right.mpr hij) =
      gammaVal c i * gammaVal c j := by
  rw [boxColor, EdgeLabeling.get_mk]; split_ifs with h
  · exact (hij h).elim
  · rfl

private lemma isProperEdgeColoring_boxColor {d' n : ℕ}
    {c : (uniformHammingGraph d' n).EdgeLabeling ℝ}
    (hc : (uniformHammingGraph d' n).IsProperEdgeColoring c) :
    (uniformHammingGraph d' n □ (⊤ : SimpleGraph (Fin n))).IsProperEdgeColoring
      (boxColor c) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  rintro ⟨a, i⟩ ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ hw₁ hw₂ heq
  change (boxColor c).get (a, i) (b₁, j₁) hw₁ = (boxColor c).get (a, i) (b₂, j₂) hw₂ at heq
  rw [boxProd_adj] at hw₁ hw₂
  rcases eq_or_ne i j₁ with rfl | h1 <;> rcases eq_or_ne i j₂ with rfl | h2
  · have hb₁ := hw₁.elim And.left fun h ↦ (h.1 rfl).elim
    have hb₂ := hw₂.elim And.left fun h ↦ (h.1 rfl).elim
    rw [boxColor_get_left c i hb₁, boxColor_get_left c i hb₂] at heq
    have hcol : c ⟨s(a, b₁), hb₁⟩ = c ⟨s(a, b₂), hb₂⟩ := heq
    have hbeq := (isProperEdgeColoring_iff_forall_adj.mp hc) a b₁ b₂ hb₁ hb₂ hcol
    exact Prod.ext hbeq rfl
  · have hb₁ := hw₁.elim And.left fun h ↦ (h.1 rfl).elim
    obtain rfl : a = b₂ := hw₂.elim (fun h ↦ (h2 h.2).elim) And.right
    rw [boxColor_get_left c i hb₁, boxColor_get_right c a h2] at heq
    exact (edge_ne_gammaVal_mul c hb₁ i j₂ heq).elim
  · have hb₂ := hw₂.elim And.left fun h ↦ (h.1 rfl).elim
    obtain rfl : a = b₁ := hw₁.elim (fun h ↦ (h1 h.2).elim) And.right
    rw [boxColor_get_right c a h1, boxColor_get_left c i hb₂] at heq
    exact (edge_ne_gammaVal_mul c hb₂ i j₁ heq.symm).elim
  · obtain rfl : a = b₁ := hw₁.elim (fun h ↦ (h1 h.2).elim) And.right
    obtain rfl : a = b₂ := hw₂.elim (fun h ↦ (h2 h.2).elim) And.right
    rw [boxColor_get_right c a h1, boxColor_get_right c a h2] at heq
    obtain rfl : j₁ = j₂ := gammaVal_injective c (mul_left_cancel₀ (gammaVal_ne_zero c i) heq)
    rfl

end BoxColoring

section RecognizingPolynomials

private lemma degree_C_mul_linear_le (a b d : ℝ) :
    (C a * (C b * X - C d)).degree ≤ (1 : WithBot ℕ) := by
  refine (degree_mul_le _ _).trans ?_
  have h1 : (C a).degree ≤ (0 : WithBot ℕ) := degree_C_le
  have h2 : (C b * X - C d).degree ≤ (1 : WithBot ℕ) :=
    (degree_sub_le _ _).trans (max_le (degree_C_mul_X_le b) (degree_C_le.trans (by simp)))
  exact (add_le_add h1 h2).trans_eq (zero_add 1)

private lemma degree_prod_linear_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ ℓ ∈ s, (f ℓ).degree ≤ (1 : WithBot ℕ)) :
    (∏ ℓ ∈ s, f ℓ).degree ≤ (#s : WithBot ℕ) := by
  refine (degree_prod_le s f).trans ((Finset.sum_le_sum hf).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_withBot]

private lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    #((Finset.univ : Finset (Fin n)).filter (fun ℓ ↦ ℓ.1 < m)) = m := by
  conv_rhs => rw [← Finset.card_range m]
  refine Finset.card_bij (fun ℓ _ ↦ ℓ.1)
    (fun ℓ hℓ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans_le hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)

private noncomputable def polyT {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (k i : Fin n) : Polynomial ℝ :=
  ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < k.1),
    C (gammaVal c i - gammaVal c ℓ) * (C (gammaVal c i)⁻¹ * X - C (gammaVal c ℓ))

private lemma degree_polyT_le {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (k i : Fin n) :
    (polyT c k i).degree ≤ (k.1 : WithBot ℕ) := by
  rw [polyT]
  refine (degree_prod_linear_le _ _ fun ℓ _ ↦ degree_C_mul_linear_le _ _ _).trans_eq ?_
  rw [card_fin_filter_lt (n := n) k.2.le]

private lemma eval_polyT_mul_symm {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (k i j : Fin n) :
    (polyT c k i).eval (gammaVal c i * gammaVal c j) =
      (polyT c k j).eval (gammaVal c i * gammaVal c j) := by
  simp only [polyT, eval_prod]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  simp only [eval_mul, eval_sub, eval_C, eval_X]
  field_simp [gammaVal_ne_zero c i, gammaVal_ne_zero c j]

private lemma polyT_eq_zero_of_lt {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) {k i : Fin n} (hik : i.1 < k.1) :
    polyT c k i = 0 := by
  rw [polyT]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩) (by simp)

private lemma eval_polyT_self_ne_zero {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (k : Fin n) {x : ℝ}
    (hx : ∀ ℓ : Fin n, x ≠ gammaVal c k * gammaVal c ℓ) :
    (polyT c k k).eval x ≠ 0 := by
  rw [polyT, eval_prod, Finset.prod_ne_zero_iff]
  intro ℓ hℓ
  have h1 : gammaVal c k - gammaVal c ℓ ≠ 0 :=
    sub_ne_zero.mpr ((gammaVal_injective c).ne (Fin.ne_of_gt (Finset.mem_filter.mp hℓ).2))
  have h2 : (gammaVal c k)⁻¹ * x - gammaVal c ℓ ≠ 0 := fun hz ↦ by
    apply hx ℓ
    have hmul : (gammaVal c k)⁻¹ * x = gammaVal c ℓ := sub_eq_zero.mp hz
    calc x = gammaVal c k * ((gammaVal c k)⁻¹ * x) := by
          rw [← mul_assoc, mul_inv_cancel₀ (gammaVal_ne_zero c k), one_mul]
      _ = gammaVal c k * gammaVal c ℓ := by rw [hmul]
  simp only [eval_mul, eval_sub, eval_C, eval_X]; exact mul_ne_zero h1 h2

private noncomputable def polyS {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (y a : Fin d' → Fin n) : Polynomial ℝ :=
  if y = a then
    ∏ z : (uniformHammingGraph d' n).neighborSet y, (X - C (c.get y z.1 z.2))
  else 0

private lemma degree_polyS_le {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (y a : Fin d' → Fin n) :
    (polyS c y a).degree ≤ (((n - 1) * d' : ℕ) : WithBot ℕ) := by
  rw [polyS]; split_ifs with h
  · have hcard : Fintype.card ((uniformHammingGraph d' n).neighborSet y) = (n - 1) * d' := by
      rw [card_neighborSet_eq_degree, degree_uniformHammingGraph]
    rw [← hcard, ← Finset.card_univ]
    exact degree_prod_linear_le Finset.univ _ fun z _ ↦
      (degree_sub_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by simp)))
  · simp

private lemma eval_polyS_edge_eq_zero {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ)
    {y a b : Fin d' → Fin n} (hab : (uniformHammingGraph d' n).Adj a b) :
    (polyS c y a).eval (c.get a b hab) = 0 := by
  rw [polyS]; split_ifs with h
  · subst h; rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ (⟨b, hab⟩ : _)) (by simp)
  · simp

private lemma eval_polyS_self_gamma_ne_zero {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ)
    (y : Fin d' → Fin n) (i j : Fin n) :
    (polyS c y y).eval (gammaVal c i * gammaVal c j) ≠ 0 := by
  simp only [polyS, ↓reduceIte, eval_prod, Finset.prod_ne_zero_iff, eval_sub, eval_X, eval_C]
  exact fun z _ ↦ sub_ne_zero.mpr (edge_ne_gammaVal_mul c z.2 i j).symm

private noncomputable def polyL {d' n : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) (g : ℕ) (s t i : Fin n) : Polynomial ℝ :=
  let I := (Finset.univ : Finset (Fin n)).filter (fun ℓ ↦ ℓ.1 < g ∧ ℓ ≠ s ∧ ℓ ≠ t)
  if i.1 < g then
    if i = s ∨ i = t then
      ∏ ℓ ∈ I, C ((gammaVal c s * gammaVal c t - gammaVal c i * gammaVal c ℓ)⁻¹) *
        (X - C (gammaVal c i * gammaVal c ℓ))
    else 0
  else
    ∏ ℓ ∈ I,
      C (((gammaVal c s - gammaVal c ℓ) * (gammaVal c t - gammaVal c ℓ))⁻¹ *
        (gammaVal c i - gammaVal c ℓ)) * (C (gammaVal c i)⁻¹ * X - C (gammaVal c ℓ))

private lemma card_polyL_filter {n g : ℕ} {s t : Fin n}
    (hg : g ≤ n) (hs : s.1 < t.1) (ht : t.1 < g) :
    #((Finset.univ : Finset (Fin n)).filter (fun ℓ ↦ ℓ.1 < g ∧ ℓ ≠ s ∧ ℓ ≠ t)) = g - 2 := by
  let A := (Finset.univ : Finset (Fin n)).filter (fun ℓ ↦ ℓ.1 < g)
  have hA_card : #A = g := card_fin_filter_lt hg
  have hI_eq : (Finset.univ : Finset (Fin n)).filter (fun ℓ ↦ ℓ.1 < g ∧ ℓ ≠ s ∧ ℓ ≠ t) =
      (A.erase s).erase t := by
    ext ℓ; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    tauto
  have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.trans ht⟩
  have htA : t ∈ A.erase s :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_gt hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  rw [hI_eq, Finset.card_erase_of_mem htA, Finset.card_erase_of_mem hsA, hA_card]; omega

private lemma degree_polyL_le {d' n g : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) {s t : Fin n}
    (hg : g ≤ n) (hs : s.1 < t.1) (ht : t.1 < g) (i : Fin n) :
    (polyL c g s t i).degree ≤ ((g - 2 : ℕ) : WithBot ℕ) := by
  let I := (Finset.univ : Finset (Fin n)).filter (fun ℓ ↦ ℓ.1 < g ∧ ℓ ≠ s ∧ ℓ ≠ t)
  have hI_card : #I = g - 2 := card_polyL_filter hg hs ht
  rw [polyL]
  split_ifs
  · rw [← hI_card]
    exact degree_prod_linear_le I _ fun ℓ _ ↦ by
      simpa using degree_C_mul_linear_le
        ((gammaVal c s * gammaVal c t - gammaVal c i * gammaVal c ℓ)⁻¹) 1
        (gammaVal c i * gammaVal c ℓ)
  · simp
  · rw [← hI_card]
    exact degree_prod_linear_le I _ fun ℓ _ ↦ degree_C_mul_linear_le _ _ _

private lemma eval_polyL_of_mem_filter {d' n g : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) {s t : Fin n} (i k : Fin n)
    (hk : k.1 < g ∧ k ≠ s ∧ k ≠ t) :
    (polyL c g s t i).eval (gammaVal c i * gammaVal c k) = 0 := by
  let I := (Finset.univ : Finset (Fin n)).filter (fun ℓ ↦ ℓ.1 < g ∧ ℓ ≠ s ∧ ℓ ≠ t)
  have hkI : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  rw [polyL]
  split_ifs
  · rw [eval_prod]; refine Finset.prod_eq_zero hkI ?_; simp
  · simp
  · rw [eval_prod]; refine Finset.prod_eq_zero hkI ?_
    simp only [eval_mul, eval_sub, eval_C, eval_X]
    rw [← mul_assoc, inv_mul_cancel₀ (gammaVal_ne_zero c i), one_mul, sub_self, mul_zero]

private lemma eval_polyL_pair_eq_one {d' n g : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) {s t i : Fin n}
    (hs : s.1 < t.1) (ht : t.1 < g) (hi : i = s ∨ i = t) :
    (polyL c g s t i).eval (gammaVal c s * gammaVal c t) = 1 := by
  have hig : i.1 < g := hi.elim (fun h ↦ h ▸ hs.trans ht) (fun h ↦ h ▸ ht)
  rw [polyL]
  split_ifs
  rw [eval_prod]
  refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
  have hℓ_spec := (Finset.mem_filter.mp hℓ).2
  simp only [eval_mul, eval_sub, eval_C, eval_X]
  have hne : gammaVal c s * gammaVal c t - gammaVal c i * gammaVal c ℓ ≠ 0 := by
    rcases hi with rfl | rfl
    · rw [← mul_sub]
      exact mul_ne_zero (gammaVal_ne_zero c i)
        (sub_ne_zero.mpr ((gammaVal_injective c).ne hℓ_spec.2.2.symm))
    · rw [mul_comm (gammaVal c s) (gammaVal c i), ← mul_sub]
      exact mul_ne_zero (gammaVal_ne_zero c i)
        (sub_ne_zero.mpr ((gammaVal_injective c).ne hℓ_spec.2.1.symm))
  exact inv_mul_cancel₀ hne

private lemma eval_polyL_symm_aux {d' n g : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) {s t i j : Fin n}
    (hs : s.1 < t.1) (ht : t.1 < g) (hi : i = s ∨ i = t) (hj : ¬ j.1 < g) :
    (polyL c g s t i).eval (gammaVal c i * gammaVal c j) =
      (polyL c g s t j).eval (gammaVal c i * gammaVal c j) := by
  have hig : i.1 < g := hi.elim (fun h ↦ h ▸ hs.trans ht) (fun h ↦ h ▸ ht)
  rw [polyL, polyL]
  split_ifs
  rw [eval_prod, eval_prod]
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_spec := (Finset.mem_filter.mp hℓ).2
  simp only [eval_mul, eval_sub, eval_C, eval_X]
  have hgi := gammaVal_ne_zero c i
  have hsℓ : gammaVal c s - gammaVal c ℓ ≠ 0 :=
    sub_ne_zero.mpr ((gammaVal_injective c).ne hℓ_spec.2.1.symm)
  have htℓ : gammaVal c t - gammaVal c ℓ ≠ 0 :=
    sub_ne_zero.mpr ((gammaVal_injective c).ne hℓ_spec.2.2.symm)
  have hmul : (gammaVal c j)⁻¹ * (gammaVal c i * gammaVal c j) = gammaVal c i := by
    rw [mul_comm (gammaVal c i) (gammaVal c j), ← mul_assoc,
      inv_mul_cancel₀ (gammaVal_ne_zero c j), one_mul]
  rw [hmul]
  rcases hi with rfl | rfl <;> field_simp [hgi, hsℓ, htℓ]

private lemma eval_polyL_symm {d' n g : ℕ}
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ) {s t i j : Fin n}
    (hs : s.1 < t.1) (ht : t.1 < g) (hij : i ≠ j) :
    (polyL c g s t i).eval (gammaVal c i * gammaVal c j) =
      (polyL c g s t j).eval (gammaVal c i * gammaVal c j) := by
  by_cases hiI : i.1 < g ∧ i ≠ s ∧ i ≠ t
  · rw [mul_comm (gammaVal c i) (gammaVal c j), eval_polyL_of_mem_filter c j i hiI, polyL]
    split_ifs with h1 h2
    · exact (h2.elim hiI.2.1 hiI.2.2).elim
    · simp
    · exact (h1 hiI.1).elim
  by_cases hjI : j.1 < g ∧ j ≠ s ∧ j ≠ t
  · rw [eval_polyL_of_mem_filter c i j hjI, polyL]
    split_ifs with h1 h2
    · exact (h2.elim hjI.2.1 hjI.2.2).elim
    · simp
    · exact (h1 hjI.1).elim
  by_cases hig : i.1 < g <;> by_cases hjg : j.1 < g
  · have hi_st : i = s ∨ i = t := by tauto
    have hj_st : j = s ∨ j = t := by tauto
    have hmul_eq : gammaVal c i * gammaVal c j = gammaVal c s * gammaVal c t := by
      rcases hi_st with rfl | rfl <;> rcases hj_st with rfl | rfl
      · exact (hij rfl).elim
      · rfl
      · exact mul_comm _ _
      · exact (hij rfl).elim
    rw [hmul_eq, eval_polyL_pair_eq_one c hs ht hi_st, eval_polyL_pair_eq_one c hs ht hj_st]
  · exact eval_polyL_symm_aux c hs ht (by tauto) hjg
  · rw [mul_comm]; exact (eval_polyL_symm_aux c hs ht (by tauto) hig).symm
  · rw [polyL, polyL]
    split_ifs
    rw [eval_prod, eval_prod]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    simp only [eval_mul, eval_sub, eval_C, eval_X]
    field_simp [gammaVal_ne_zero c i, gammaVal_ne_zero c j]

end RecognizingPolynomials

section DegreeArithmetic

private lemma mul_mem_degreeLT_of_degree_le {P T : Polynomial ℝ} {r k : ℕ}
    (hP : P ∈ Polynomial.degreeLT ℝ (r - k)) (hT : T.degree ≤ (k : WithBot ℕ)) :
    P * T ∈ Polynomial.degreeLT ℝ r := by
  rw [Polynomial.mem_degreeLT] at hP ⊢
  by_cases hP0 : P = 0
  · simp [hP0]
  · have hP_nat : P.natDegree < r - k := by
      rwa [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt] at hP
    calc (P * T).degree
        ≤ P.degree + T.degree := degree_mul_le P T
      _ ≤ (P.natDegree : WithBot ℕ) + (k : WithBot ℕ) :=
          add_le_add (degree_eq_natDegree hP0).le hT
      _ = ((P.natDegree + k : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_withBot, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_add]
      _ < (r : WithBot ℕ) := Nat.cast_lt.mpr (by omega)

private lemma mul_mem_degreeLT_of_add_lt {S L : Polynomial ℝ} {a b r : ℕ}
    (hS : S.degree ≤ (a : WithBot ℕ)) (hL : L.degree ≤ (b : WithBot ℕ)) (hab : a + b < r) :
    S * L ∈ Polynomial.degreeLT ℝ r := by
  rw [Polynomial.mem_degreeLT]
  calc (S * L).degree
      ≤ S.degree + L.degree := degree_mul_le S L
    _ ≤ (a : WithBot ℕ) + (b : WithBot ℕ) := add_le_add hS hL
    _ = ((a + b : ℕ) : WithBot ℕ) := by
        rw [Nat.cast_withBot, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_add]
    _ < (r : WithBot ℕ) := Nat.cast_lt.mpr hab

private lemma add_gapG_sub_two_lt_of_two_le {n d r : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hg : 2 ≤ gapG n d r) : (n - 1) * (d - 1) + (gapG n d r - 2) < r := by
  rw [gapG_def] at hg ⊢
  have hzn : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hzd : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hmul : (((n - 1) * (d - 1) : ℕ) : ℤ) = ((n : ℤ) - 1) * ((d : ℤ) - 1) := by
    rw [Nat.cast_mul, hzn, hzd]
  split_ifs at hg ⊢ with h1 h2
  · omega
  · have hz : (((n - 1) * (d - 1) + ((gapF n d r + 2).toNat - 2) : ℕ) : ℤ) < (r : ℤ) := by
      have hsub : (((gapF n d r + 2).toNat - 2 : ℕ) : ℤ) = gapF n d r := by omega
      rw [Nat.cast_add, hmul, hsub, gapF_apply]; omega
    exact_mod_cast hz
  · have hz : (((n - 1) * (d - 1) + (n - 2) : ℕ) : ℤ) < (r : ℤ) := by
      rw [Nat.cast_add, hmul]; rw [gapF_apply] at h2; omega
    exact_mod_cast hz

private lemma card_ordered_pairs_lt {n g : ℕ} (hg : g ≤ n) :
    Fintype.card {p : Fin n × Fin n // p.1.1 < p.2.1 ∧ p.2.1 < g} = g.choose 2 := by
  rw [Fintype.card_subtype]
  have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p ↦ p.1.1 < p.2.1 ∧ p.2.1 < g)).card = (Finset.range g |>.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1.1, p.2.1} : Finset ℕ)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      have hp' := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, Finset.card_pair (Nat.ne_of_lt hp'.1)⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr (hp'.1.trans hp'.2)
      · rw [Finset.mem_singleton] at hx; exact Finset.mem_range.mpr (hx ▸ hp'.2)
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      have h1 : a₁.1 < b₁.1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 : a₂.1 < b₂.1 := (Finset.mem_filter.mp hp₂).2.1
      dsimp only at heq
      have hmem := fun x ↦ Finset.ext_iff.mp heq x
      have ha1 := (hmem a₁.1).mp (Finset.mem_insert_self _ _)
      have hb1 := (hmem b₁.1).mp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have ha2 := (hmem a₂.1).mpr (Finset.mem_insert_self _ _)
      have hb2 := (hmem b₂.1).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1 ha2 hb2
      have ha : a₁.1 = a₂.1 := by omega
      have hb : b₁.1 = b₂.1 := by omega
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      have ha : a < g := Finset.mem_range.mp (hs.1 (Finset.mem_insert_self _ _))
      have hb : b < g :=
        Finset.mem_range.mp (hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(⟨a, ha.trans_le hg⟩, ⟨b, hb.trans_le hg⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hb⟩, rfl⟩
      · refine ⟨(⟨b, hb.trans_le hg⟩, ⟨a, ha.trans_le hg⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, ha⟩, Finset.pair_comm _ _⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_range]

end DegreeArithmetic

section MainTheorems

private lemma finrank_hhSubmodule_extend_ge_forall {n d' : ℕ} (hn : 1 ≤ n)
    (c : (uniformHammingGraph d' n).EdgeLabeling ℝ)
    (hc : (uniformHammingGraph d' n).IsProperEdgeColoring c) :
    ∃ cHat : (uniformHammingGraph (d' + 1) n).EdgeLabeling ℝ,
      (uniformHammingGraph (d' + 1) n).IsProperEdgeColoring cHat ∧
      ∀ r : ℕ,
        (∑ i ∈ Finset.range n,
            Module.finrank ℝ (hhSubmodule (uniformHammingGraph d' n) c (r - i))) +
          (gapG n (d' + 1) r).choose 2 * n ^ d' ≤
          Module.finrank ℝ (hhSubmodule (uniformHammingGraph (d' + 1) n) cHat r) := by
  classical
  let H := uniformHammingGraph d' n
  let G := H □ (⊤ : SimpleGraph (Fin n))
  let ψ := hammingBoxIso d' n
  let cBox := boxColor c
  refine ⟨cBox.pullback ψ.toHom,
    (isProperEdgeColoring_boxColor hc).pullback_of_injective ψ.toHom ψ.injective, fun r ↦ ?_⟩
  rw [finrank_hhSubmodule_pullback ψ cBox r]
  let g := gapG n (d' + 1) r
  have hg_le : g ≤ n := gapG_le_n hn
  let B : ∀ k : Fin n, Module.Basis (Fin (Module.finrank ℝ (hhSubmodule H c (r - k.1)))) ℝ
      (hhSubmodule H c (r - k.1)) :=
    fun k ↦ Module.finBasis ℝ (hhSubmodule H c (r - k.1))
  let Idx₁ := (k : Fin n) × Fin (Module.finrank ℝ (hhSubmodule H c (r - k.1)))
  let Idx₂ := {p : Fin n × Fin n // p.1.1 < p.2.1 ∧ p.2.1 < g} × (Fin d' → Fin n)
  have hP_exists : ∀ x : Idx₁, ∃ P : (Fin d' → Fin n) → Polynomial ℝ,
      (∀ a, P a ∈ Polynomial.degreeLT ℝ (r - x.1.1)) ∧
      ∀ a b, ∀ hab : H.Adj a b,
        (P a).eval (c.get a b hab) = (B x.1 x.2).1 ⟨s(a, b), hab⟩ ∧
        (P b).eval (c.get a b hab) = (B x.1 x.2).1 ⟨s(a, b), hab⟩ :=
    fun x ↦ mem_hhSubmodule_iff_edge.mp (B x.1 x.2).2
  choose P hP_deg hP_eval using hP_exists
  let Q : Idx₁ → (Fin d' → Fin n) × Fin n → Polynomial ℝ :=
    fun x u ↦ P x u.1 * polyT c x.1 u.2
  have hQ_agree : ∀ (x : Idx₁) (u v : (Fin d' → Fin n) × Fin n) (h : G.Adj u v),
      (Q x u).eval (cBox.get u v h) = (Q x v).eval (cBox.get u v h) := by
    rintro x ⟨a, i⟩ ⟨b, j⟩ h
    rcases boxProd_adj.mp h with ⟨hab, hij⟩ | ⟨hij, hab⟩
    · subst hij; rw [boxColor_get_left c i hab]
      simp only [Q, eval_mul, (hP_eval x a b hab).1, (hP_eval x a b hab).2]
    · subst hab; rw [boxColor_get_right c a hij]
      simp only [Q, eval_mul]; rw [eval_polyT_mul_symm]
  let PhiEdge : Idx₁ → G.EdgeLabeling ℝ := fun x ↦
    EdgeLabeling.mk (fun u v h ↦ (Q x u).eval (cBox.get u v h))
      (fun u v h ↦ by rw [EdgeLabeling.get_comm u v h.symm]; exact (hQ_agree x u v h).symm)
  let Phi : Idx₁ → hhSubmodule G cBox r := fun x ↦
    ⟨PhiEdge x, mem_hhSubmodule_iff.mpr ⟨Q x,
      fun u ↦ mul_mem_degreeLT_of_degree_le (hP_deg x u.1) (degree_polyT_le c x.1 u.2),
      fun u v h ↦ rfl⟩⟩
  let R : Idx₂ → (Fin d' → Fin n) × Fin n → Polynomial ℝ :=
    fun y u ↦ polyS c y.2 u.1 * polyL c g y.1.1.1 y.1.1.2 u.2
  have hR_agree : ∀ (y : Idx₂) (u v : (Fin d' → Fin n) × Fin n) (h : G.Adj u v),
      (R y u).eval (cBox.get u v h) = (R y v).eval (cBox.get u v h) := by
    rintro ⟨⟨⟨s, t⟩, hst⟩, a₀⟩ ⟨a, i⟩ ⟨b, j⟩ h
    rcases boxProd_adj.mp h with ⟨hab, hij⟩ | ⟨hij, hab⟩
    · subst hij; rw [boxColor_get_left c i hab]
      simp only [R, eval_mul, eval_polyS_edge_eq_zero c hab, zero_mul]
      rw [← EdgeLabeling.get_comm a b hab.symm, eval_polyS_edge_eq_zero c hab.symm, zero_mul]
    · subst hab; rw [boxColor_get_right c a hij]
      simp only [R, eval_mul, eval_polyL_symm c hst.1 hst.2 hij]
  let PsiEdge : Idx₂ → G.EdgeLabeling ℝ := fun y ↦
    EdgeLabeling.mk (fun u v h ↦ (R y u).eval (cBox.get u v h))
      (fun u v h ↦ by rw [EdgeLabeling.get_comm u v h.symm]; exact (hR_agree y u v h).symm)
  let Psi : Idx₂ → hhSubmodule G cBox r := fun y ↦
    ⟨PsiEdge y, mem_hhSubmodule_iff.mpr ⟨R y,
      fun u ↦ by
        have hst := y.1.2
        have hg2 : 2 ≤ gapG n (d' + 1) r := by change 2 ≤ g; omega
        exact mul_mem_degreeLT_of_add_lt (degree_polyS_le c y.2 u.1)
          (degree_polyL_le c hg_le hst.1 hst.2 u.2)
          (add_gapG_sub_two_lt_of_two_le hn (by omega : 1 ≤ d' + 1) hg2),
      fun u v h ↦ rfl⟩⟩
  let vec : Idx₁ ⊕ Idx₂ → hhSubmodule G cBox r := Sum.elim Phi Psi
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcoeff
    let lam : Idx₁ → ℝ := fun x ↦ coeff (Sum.inl x)
    let mu : Idx₂ → ℝ := fun y ↦ coeff (Sum.inr y)
    have hedge : ∀ e : G.edgeSet,
        (∑ x : Idx₁, lam x * (Phi x).1 e) + (∑ y : Idx₂, mu y * (Psi y).1 e) = 0 := fun e ↦ by
      have h0 := congrArg (fun z : hhSubmodule G cBox r ↦ z.1 e) hcoeff
      rw [Fintype.sum_sum_type] at h0
      simpa [lam, mu, vec, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
        Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h0
    have hlam : ∀ x : Idx₁, lam x = 0 := by
      by_contra hnot
      push Not at hnot
      let S := (Finset.univ : Finset (Fin n)).filter (fun k ↦ ∃ j, lam ⟨k, j⟩ ≠ 0)
      have hS_ne : S.Nonempty := by
        obtain ⟨⟨k, j⟩, hkj⟩ := hnot
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hkj⟩⟩
      let k₀ := S.min' hS_ne
      obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
      have hlt_zero : ∀ k : Fin n, k.1 < k₀.1 → ∀ j, lam ⟨k, j⟩ = 0 := fun k hkk j ↦ by
        by_contra hnz
        exact Nat.not_lt_of_le (Finset.min'_le S k
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hnz⟩)) hkk
      have hB_zero : ∑ j, lam ⟨k₀, j⟩ • B k₀ j = 0 := by
        ext eH
        obtain ⟨er, hr⟩ := eH
        induction er using Sym2.inductionOn with | _ a b =>
        let e : G.edgeSet := ⟨s((a, k₀), (b, k₀)), boxProd_adj_left.mpr hr⟩
        have hΨ_zero : ∀ y : Idx₂, (Psi y).1 e = 0 := fun y ↦ by
          change (PsiEdge y).get (a, k₀) (b, k₀) (boxProd_adj_left.mpr hr) = 0
          rw [EdgeLabeling.get_mk, boxColor_get_left c k₀ hr]
          simp [R, eval_polyS_edge_eq_zero c hr]
        have hΦ_sum : ∑ x : Idx₁, lam x * (Phi x).1 e = 0 := by
          have he := hedge e
          simp only [hΨ_zero, mul_zero, Finset.sum_const_zero, add_zero] at he; exact he
        rw [Fintype.sum_sigma] at hΦ_sum
        have hsingle : (∑ k : Fin n, ∑ j, lam ⟨k, j⟩ * (Phi ⟨k, j⟩).1 e) =
            ∑ j, lam ⟨k₀, j⟩ * (Phi ⟨k₀, j⟩).1 e := by
          refine Finset.sum_eq_single k₀ (fun k _ hne ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
            (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · simp [hlt_zero k hlt j]
          · have hPhi0 : (Phi ⟨k, j⟩).1 e = 0 := by
              change (PhiEdge ⟨k, j⟩).get (a, k₀) (b, k₀) (boxProd_adj_left.mpr hr) = 0
              rw [EdgeLabeling.get_mk, boxColor_get_left c k₀ hr]
              simp [Q, polyT_eq_zero_of_lt c hgt]
            simp [hPhi0]
        rw [hsingle] at hΦ_sum
        have hfac : ∀ j, (Phi ⟨k₀, j⟩).1 e =
            (B k₀ j).1 ⟨s(a, b), hr⟩ * (polyT c k₀ k₀).eval (c.get a b hr) := fun j ↦ by
          change (PhiEdge ⟨k₀, j⟩).get (a, k₀) (b, k₀) (boxProd_adj_left.mpr hr) = _
          rw [EdgeLabeling.get_mk, boxColor_get_left c k₀ hr]
          simp [Q, (hP_eval ⟨k₀, j⟩ a b hr).1]
        simp_rw [hfac, ← mul_assoc, ← Finset.sum_mul] at hΦ_sum
        have hT_ne : (polyT c k₀ k₀).eval (c.get a b hr) ≠ 0 :=
          eval_polyT_self_ne_zero c k₀ (fun ℓ ↦ edge_ne_gammaVal_mul c hr k₀ ℓ)
        simpa [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using (mul_eq_zero.mp hΦ_sum |>.resolve_right hT_ne)
      exact hj₀ ((Fintype.linearIndependent_iff.mp (B k₀).linearIndependent)
        (fun j ↦ lam ⟨k₀, j⟩) hB_zero j₀)
    have hmu : ∀ y : Idx₂, mu y = 0 := by
      rintro ⟨⟨⟨s₀, t₀⟩, hst₀⟩, a₀⟩
      have hst_ne : s₀ ≠ t₀ := Fin.ne_of_lt hst₀.1
      let e₀ : G.edgeSet := ⟨s((a₀, s₀), (a₀, t₀)), boxProd_adj_right.mpr hst_ne⟩
      have hsum_mu : ∑ y : Idx₂, mu y * (Psi y).1 e₀ = 0 := by
        have he := hedge e₀
        simp only [hlam, zero_mul, Finset.sum_const_zero, zero_add] at he; exact he
      have hsingle : (∑ y : Idx₂, mu y * (Psi y).1 e₀) =
          mu (⟨(s₀, t₀), hst₀⟩, a₀) * (Psi (⟨(s₀, t₀), hst₀⟩, a₀)).1 e₀ := by
        refine Finset.sum_eq_single ((⟨(s₀, t₀), hst₀⟩, a₀) : Idx₂) (fun y _ hne ↦ ?_)
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)
        rcases y with ⟨⟨⟨s, t⟩, hst⟩, a⟩
        have hPsi0 : (Psi (⟨(s, t), hst⟩, a)).1 e₀ = 0 := by
          change (PsiEdge (⟨(s, t), hst⟩, a)).get (a₀, s₀) (a₀, t₀)
            (boxProd_adj_right.mpr hst_ne) = 0
          rw [EdgeLabeling.get_mk, boxColor_get_right c a₀ hst_ne]
          simp only [R, eval_mul]
          by_cases ha : a = a₀
          · subst ha
            have hst_pair_ne : (s, t) ≠ (s₀, t₀) := fun heq ↦
              hne (Prod.ext (Subtype.ext heq) rfl)
            have hL0 : (polyL c g s t s₀).eval (gammaVal c s₀ * gammaVal c t₀) = 0 := by
              by_cases hs0 : s₀ = s ∨ s₀ = t
              · have ht0_ne_s : t₀ ≠ s := by
                  rcases hs0 with rfl | rfl
                  · exact (Fin.ne_of_lt hst₀.1).symm
                  · exact fun h ↦ by subst h; exact Nat.lt_asymm hst₀.1 hst.1
                have ht0_ne_t : t₀ ≠ t := by
                  rcases hs0 with rfl | rfl
                  · exact fun h ↦ hst_pair_ne (Prod.ext rfl h.symm)
                  · exact (Fin.ne_of_lt hst₀.1).symm
                exact eval_polyL_of_mem_filter c s₀ t₀ ⟨hst₀.2, ht0_ne_s, ht0_ne_t⟩
              · have hs₀g : s₀.1 < g := Nat.lt_trans hst₀.1 hst₀.2
                rw [polyL]
                split_ifs
                simp
            rw [hL0, mul_zero]
          · simp [polyS, ha]
        rw [hPsi0, mul_zero]
      rw [hsingle] at hsum_mu
      have hPsi_ne : (Psi (⟨(s₀, t₀), hst₀⟩, a₀)).1 e₀ ≠ 0 := by
        change (PsiEdge (⟨(s₀, t₀), hst₀⟩, a₀)).get (a₀, s₀) (a₀, t₀)
          (boxProd_adj_right.mpr hst_ne) ≠ 0
        rw [EdgeLabeling.get_mk, boxColor_get_right c a₀ hst_ne]
        simp only [R, eval_mul]
        rw [eval_polyL_pair_eq_one c hst₀.1 hst₀.2 (Or.inl rfl), mul_one]
        exact eval_polyS_self_gamma_ne_zero c a₀ s₀ t₀
      exact (mul_eq_zero.mp hsum_mu).resolve_right hPsi_ne
    rintro (x | y)
    · exact hlam x
    · exact hmu y
  have hcard_eq : Fintype.card (Idx₁ ⊕ Idx₂) =
      (∑ i ∈ Finset.range n,
          Module.finrank ℝ (hhSubmodule (uniformHammingGraph d' n) c (r - i))) +
        g.choose 2 * n ^ d' := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
      card_ordered_pairs_lt hg_le, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      Fin.sum_univ_eq_sum_range (fun i ↦ Module.finrank ℝ (hhSubmodule H c (r - i))) n]
    rfl
  exact hcard_eq ▸ hli.fintype_card_le_finrank

/-- **Inductive edge-coloring extension bound**: for `1 ≤ n`, `1 ≤ d`, any threshold `r : ℕ`, and
any proper real edge coloring `c` of $K_n^{d-1}$, there exists a proper real edge coloring
$\widehat{c}$ of $K_n^d$ such that
$$\dim W_{\widehat{c}}(K_n^d, r) \ge
  \sum_{i=0}^{n-1} \dim W_c(K_n^{d-1}, r - i) + \binom{g(n, d, r)}{2} n^{d-1}.$$ -/
theorem finrank_hhSubmodule_extend_ge (n r d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (c : (uniformHammingGraph (d - 1) n).EdgeLabeling ℝ)
    (hc : (uniformHammingGraph (d - 1) n).IsProperEdgeColoring c) :
    ∃ cHat : (uniformHammingGraph d n).EdgeLabeling ℝ,
      (uniformHammingGraph d n).IsProperEdgeColoring cHat ∧
      (∑ i ∈ Finset.range n,
          Module.finrank ℝ (hhSubmodule (uniformHammingGraph (d - 1) n) c (r - i))) +
        (gapG n d r).choose 2 * n ^ (d - 1) ≤
        Module.finrank ℝ (hhSubmodule (uniformHammingGraph d n) cHat r) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨cHat, hcHat, hdim⟩ := finrank_hhSubmodule_extend_ge_forall hn c hc
  exact ⟨cHat, hcHat, hdim r⟩

/-- **Simultaneous realization of edge bootstrap percolation by polynomial dimension**: for every
`n ≥ 1` and `d : ℕ`, there exists a proper real edge coloring `c` of $K_n^d$ realizing
$m_e(K_n^d, r) = \dim W_c(K_n^d, r)$ simultaneously for all thresholds `r : ℕ`. -/
theorem exists_properEdgeColoring_uniformHammingGraph_eq (n d : ℕ) (hn : 1 ≤ n) :
    ∃ c : (uniformHammingGraph d n).EdgeLabeling ℝ,
      (uniformHammingGraph d n).IsProperEdgeColoring c ∧
      ∀ r : ℕ,
        (uniformHammingGraph d n).edgeBootstrapNumber r =
          Module.finrank ℝ (hhSubmodule (uniformHammingGraph d n) c r) := by
  induction d with
  | zero =>
    have hempty : IsEmpty (uniformHammingGraph 0 n).edgeSet :=
      ⟨fun ⟨e, he⟩ ↦ Sym2.inductionOn e
        (fun x y h ↦ ((uniformHammingGraph 0 n).mem_edgeSet.mp h).ne (Subsingleton.elim x y)) he⟩
    let c0 : (uniformHammingGraph 0 n).EdgeLabeling ℝ :=
      EdgeLabeling.mk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    refine ⟨c0, ?_, fun r ↦ ?_⟩
    · rw [isProperEdgeColoring_iff]
      intro e₁ _ _
      exact (hempty.false e₁).elim
    · have hdeg : ∀ v : Fin 0 → Fin n, ((uniformHammingGraph 0 n).neighborSet v).ncard ≤ r :=
        fun v ↦ by
          have hne : (uniformHammingGraph 0 n).neighborSet v = ∅ := by
            ext w; simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
            exact fun hw ↦ hw.ne (Subsingleton.elim v w)
          rw [hne, Set.ncard_empty]; exact Nat.zero_le r
      have hsub : Subsingleton (hhSubmodule (uniformHammingGraph 0 n) c0 r) :=
        ⟨fun a b ↦ Subtype.ext (funext fun e ↦ (hempty.false e).elim)⟩
      rw [edgeBootstrapNumber_eq_card_edgeSet_of_forall_degree_le hdeg, Nat.card_of_isEmpty,
        Module.finrank_zero_of_subsingleton]
  | succ d ih =>
    obtain ⟨cPrev, hcPrev, heqPrev⟩ := ih
    obtain ⟨cHat, hcHat, hdim⟩ := finrank_hhSubmodule_extend_ge_forall hn cPrev hcPrev
    refine ⟨cHat, hcHat, fun r ↦ ?_⟩
    have h1 := finrank_hhSubmodule_le_edgeBootstrapNumber _ cHat hcHat r
    have h2 : (uniformHammingGraph (d + 1) n).edgeBootstrapNumber r ≤
        (∑ i ∈ Finset.range n, (uniformHammingGraph d n).edgeBootstrapNumber (r - i)) +
          (gapG n (d + 1) r).choose 2 * n ^ d := by
      simpa using edgeBootstrapNumber_uniformHammingGraph_le n (d + 1) r hn (Nat.succ_pos d)
    have h3 : ∑ i ∈ Finset.range n, (uniformHammingGraph d n).edgeBootstrapNumber (r - i) =
        ∑ i ∈ Finset.range n,
          Module.finrank ℝ (hhSubmodule (uniformHammingGraph d n) cPrev (r - i)) :=
      Finset.sum_congr rfl fun i _ ↦ heqPrev (r - i)
    have h4 := hdim r
    omega

/-- **Exact recurrence for edge bootstrap percolation on Hamming graphs**: for `1 ≤ n`, `1 ≤ d`,
and any threshold `r : ℕ`,
$$m_e(K_n^d, r) = \sum_{i=0}^{n-1} m_e(K_n^{d-1}, r - i) + \binom{g(n, d, r)}{2} n^{d-1}.$$ -/
theorem edgeBootstrapNumber_uniformHammingGraph_eq (n d r : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (uniformHammingGraph d n).edgeBootstrapNumber r =
      (∑ i ∈ Finset.range n, (uniformHammingGraph (d - 1) n).edgeBootstrapNumber (r - i)) +
        (gapG n d r).choose 2 * n ^ (d - 1) := by
  obtain ⟨cPrev, hcPrev, heqPrev⟩ :=
    exists_properEdgeColoring_uniformHammingGraph_eq n (d - 1) hn
  obtain ⟨cHat, hcHat, hdim⟩ := finrank_hhSubmodule_extend_ge n r d hn hd cPrev hcPrev
  have hle := edgeBootstrapNumber_uniformHammingGraph_le n d r hn hd
  have h1 := finrank_hhSubmodule_le_edgeBootstrapNumber _ cHat hcHat r
  have hsum : ∑ i ∈ Finset.range n,
      (uniformHammingGraph (d - 1) n).edgeBootstrapNumber (r - i) =
      ∑ i ∈ Finset.range n,
        Module.finrank ℝ (hhSubmodule (uniformHammingGraph (d - 1) n) cPrev (r - i)) :=
    Finset.sum_congr rfl fun i _ ↦ heqPrev (r - i)
  omega

end MainTheorems

end Papers.arxiv_2403_05927
