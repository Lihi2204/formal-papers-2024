module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.BellmanContinuity
public import Papers.arxiv_2405_01718.InterpSlice

/-!
# Interpolated NCVaR Bellman Operator Properties P3–P4, Concavity, and Regularity

Contraction (P3, both uniform and grid-nodal), perspective concavity preservation (P4), inner-$\xi$
concavity, continuity on $(0, 1]$, and preservation of `IsNCVaRInitValue 1` for the interpolated
$\mathrm{NCVaR}$ Bellman operator $\mathbf{T}_{\mathcal{I}}$ (`\eqref{eq:IEBO}`) from Section 4
of Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning
with Conditional Value-at-Risk* (`arXiv:2405.01718v1`):

* **P3 ($\gamma$-Contraction)**: `abs_interpNCVaRBellmanActionVal_sub_le_of_grid`,
  `abs_interpNCVaRBellmanActionVal_sub_le`, `abs_interpNCVaRBellmanOp_sub_le`,
  `abs_normInterpNCVaRBellmanActionVal_sub_le_of_grid`,
  `abs_normInterpNCVaRBellmanOp_sub_le_of_grid`,
  `abs_normInterpNCVaRBellmanActionVal_sub_le`, `abs_normInterpNCVaRBellmanOp_sub_le`.
* **P4 (Perspective & inner-$\xi$ concavity)**: `concaveOn_mul_interpNCVaRBellmanActionVal`,
  `concaveOn_mul_interpNCVaRBellmanOp`, `concaveOn_mul_normInterpNCVaRBellmanActionVal`,
  `concaveOn_mul_normInterpNCVaRBellmanOp`, `concaveOn_xi_interpNCVaRBellmanActionVal`,
  `concaveOn_xi_normInterpNCVaRBellmanActionVal`.
* **Continuity & Assumption 2 regularity preservation**: `continuousOn_piecewiseLinearInterp`,
  `continuousOn_ncvarInterpSlice`, `continuousOn_normInterpNCVaRBellmanActionVal`,
  `continuousOn_normInterpNCVaRBellmanOp`, `abs_normInterpNCVaRBellmanOp_le`,
  `isNCVaRInitValue_normInterpNCVaRBellmanOp`,
  `isNCVaRInitValue_iterate_normInterpNCVaRBellmanOp`.

## Source correspondence

* Section 4: Lemma `\label{lem:EBOprop}` (P3–P4) and Assumption 2 preservation for
  $\mathbf{T}_{\mathcal{I}}$ (`\eqref{eq:IEBO}`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

section InterpolatedBellmanContractionAndConcavity

/-- **Grid-nodal Contraction for `interpNCVaRBellmanActionVal`**: if $0 \le \gamma$,
$0 < y \le \kappa(x, a) \le B$, and
$|V_1(x', (G\,x').\mathrm{pt}(i+1)) - V_2(x', (G\,x').\mathrm{pt}(i+1))| \le D$ at all positive
grid nodes for every $x' \in S$, then
$|(\mathrm{interpNCVaRBellmanActionVal}\,V_1) - (\mathrm{interpNCVaRBellmanActionVal}\,V_2)| \le
\gamma D$. -/
theorem abs_interpNCVaRBellmanActionVal_sub_le_of_grid {S A : Type*} [Fintype S] {N : S → ℕ}
    {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} {D : ℝ}
    (hV : ∀ x' : S, ∀ i : Fin (N x' + 1),
      |V₁ x' ((G x').pt i.succ) - V₂ x' ((G x').pt i.succ)| ≤ D)
    (x : S) {y : ℝ} (hy : 0 < y) (a : A) (hyκ : y ≤ κ x a) (hκB : κ x a ≤ B) :
    |interpNCVaRBellmanActionVal G P C κ γ V₁ x y a -
      interpNCVaRBellmanActionVal G P C κ γ V₂ x y a| ≤ γ * D := by
  rw [interpNCVaRBellmanActionVal_apply, interpNCVaRBellmanActionVal_apply,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hγ]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  set s := ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)
  have hs : s.Nonempty := (nonempty_ncvarXiSet_iff hy (P x a).isProbDist_toProbDist).mpr hyκ
  refine abs_sSup_image_sub_le hs
    (bddAbove_interpNCVaRBellman_image G V₁ y (κ x a) _)
    (bddAbove_interpNCVaRBellman_image G V₂ y (κ x a) _) fun ξ hξ ↦ ?_
  have hξ' := mem_ncvarXiSet_iff.mp hξ
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ x' : S,
      |(ncvarInterpSlice (G x') V₁ x' (y * ξ x') / y) * (P x a x').toReal -
        (ncvarInterpSlice (G x') V₂ x' (y * ξ x') / y) * (P x a x').toReal| ≤
          D * (ξ x' * (P x a x').toReal) := fun x' ↦ by
    have hu : y * ξ x' ∈ Set.Icc 0 B :=
      ⟨mul_nonneg hy.le (hξ'.1 x').1,
        ((mul_le_mul_of_nonneg_left (hξ'.1 x').2 hy.le).trans_eq
          (mul_div_cancel₀ (κ x a) hy.ne')).trans hκB⟩
    rw [← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_pos hy,
      abs_of_nonneg ENNReal.toReal_nonneg]
    have hslice := abs_ncvarInterpSlice_sub_le_mul_of_grid (G x') (hV x') hu
    calc (|ncvarInterpSlice (G x') V₁ x' (y * ξ x') -
            ncvarInterpSlice (G x') V₂ x' (y * ξ x')| / y) * (P x a x').toReal
        ≤ ((D * (y * ξ x')) / y) * (P x a x').toReal :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hslice hy.le)
            ENNReal.toReal_nonneg
      _ = D * (ξ x' * (P x a x').toReal) := by
          rw [mul_left_comm D y (ξ x'), mul_div_cancel_left₀ _ hy.ne', mul_assoc]
  calc ∑ x' : S,
        |(ncvarInterpSlice (G x') V₁ x' (y * ξ x') / y) * (P x a x').toReal -
          (ncvarInterpSlice (G x') V₂ x' (y * ξ x') / y) * (P x a x').toReal|
      ≤ ∑ x' : S, D * (ξ x' * (P x a x').toReal) := Finset.sum_le_sum fun x' _ ↦ hterm x'
    _ = D * ∑ x' : S, ξ x' * (P x a x').toReal := by rw [← Finset.mul_sum]
    _ = D := by rw [hξ'.2, mul_one]

/-- **Property P3 (Contraction) for `interpNCVaRBellmanActionVal`**: if $0 \le \gamma$,
$0 < y \le \kappa(x, a) \le B$, and $|V_1(x', y') - V_2(x', y')| \le D$ on $S \times (0, B]$, then
`|interpNCVaRBellmanActionVal G P C κ γ V₁ x y a -
  interpNCVaRBellmanActionVal G P C κ γ V₂ x y a| ≤ γ * D`. -/
theorem abs_interpNCVaRBellmanActionVal_sub_le {S A : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} {D : ℝ}
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc 0 B, |V₁ x' y' - V₂ x' y'| ≤ D)
    (x : S) {y : ℝ} (hy : 0 < y) (a : A) (hyκ : y ≤ κ x a) (hκB : κ x a ≤ B) :
    |interpNCVaRBellmanActionVal G P C κ γ V₁ x y a -
      interpNCVaRBellmanActionVal G P C κ γ V₂ x y a| ≤ γ * D :=
  abs_interpNCVaRBellmanActionVal_sub_le_of_grid G P C κ hγ
    (fun x' i ↦ hV x' ((G x').pt i.succ)
      ⟨(G x').pos_of_ne_zero (Fin.succ_ne_zero i), (G x').pt_le i.succ⟩)
    x hy a hyκ hκB

/-- **Property P3 (Contraction) for `interpNCVaRBellmanOp`**: if $0 \le \gamma$, $0 < y$,
$\forall a, y \le \kappa(x, a) \le B$, and $|V_1(x', y') - V_2(x', y')| \le D$ on $S \times (0, B]$,
then `|interpNCVaRBellmanOp G P C κ γ V₁ x y - interpNCVaRBellmanOp G P C κ γ V₂ x y| ≤ γ * D`. -/
theorem abs_interpNCVaRBellmanOp_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} {D : ℝ}
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc 0 B, |V₁ x' y' - V₂ x' y'| ≤ D)
    (x : S) {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a) (hκB : ∀ a, κ x a ≤ B) :
    |interpNCVaRBellmanOp G P C κ γ V₁ x y - interpNCVaRBellmanOp G P C κ γ V₂ x y| ≤ γ * D := by
  rw [interpNCVaRBellmanOp_apply, interpNCVaRBellmanOp_apply]
  exact abs_finset_inf'_sub_le Finset.univ_nonempty fun a _ ↦
    abs_interpNCVaRBellmanActionVal_sub_le G P C κ hγ hV x hy a (hyκ a) (hκB a)

/-- **Grid-nodal Contraction for `normInterpNCVaRBellmanActionVal`** on a state-dependent unit
grid family `G : ∀ x', SortedGrid (N x') 1`. -/
theorem abs_normInterpNCVaRBellmanActionVal_sub_le_of_grid {S A : Type*} [Fintype S]
    {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} {D : ℝ}
    (hV : ∀ x' : S, ∀ i : Fin (N x' + 1),
      |V₁ x' ((G x').pt i.succ) - V₂ x' ((G x').pt i.succ)| ≤ D)
    (x : S) {y : ℝ} (hy : 0 < y) (a : A) (hyκ : y ≤ κ x a) :
    |normInterpNCVaRBellmanActionVal G P C κ γ V₁ x y a -
      normInterpNCVaRBellmanActionVal G P C κ γ V₂ x y a| ≤ γ * D := by
  have hκ : 0 < κ x a := hy.trans_le hyκ
  rw [normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal,
    normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal]
  exact abs_interpNCVaRBellmanActionVal_sub_le_of_grid G P C (fun _ _ ↦ 1) hγ hV x
    (div_pos hy hκ) a ((div_le_one hκ).mpr hyκ) le_rfl

/-- **Grid-nodal Contraction for `normInterpNCVaRBellmanOp`** on a state-dependent unit grid
family `G : ∀ x', SortedGrid (N x') 1`. -/
theorem abs_normInterpNCVaRBellmanOp_sub_le_of_grid {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} {D : ℝ}
    (hV : ∀ x' : S, ∀ i : Fin (N x' + 1),
      |V₁ x' ((G x').pt i.succ) - V₂ x' ((G x').pt i.succ)| ≤ D)
    (x : S) {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a) :
    |normInterpNCVaRBellmanOp G P C κ γ V₁ x y -
      normInterpNCVaRBellmanOp G P C κ γ V₂ x y| ≤ γ * D := by
  rw [normInterpNCVaRBellmanOp_apply, normInterpNCVaRBellmanOp_apply]
  exact abs_finset_inf'_sub_le Finset.univ_nonempty fun a _ ↦
    abs_normInterpNCVaRBellmanActionVal_sub_le_of_grid G P C κ hγ hV x hy a (hyκ a)

/-- **Property P3 (Contraction) for `normInterpNCVaRBellmanActionVal`**: for
`G : ∀ x', SortedGrid (N x') 1`, $0 \le \gamma$, $0 < y \le \kappa(x, a)$, and
$|V_1(x', y') - V_2(x', y')| \le D$ on $S \times (0, 1]$,
`|normInterpNCVaRBellmanActionVal G P C κ γ V₁ x y a -
  normInterpNCVaRBellmanActionVal G P C κ γ V₂ x y a| ≤ γ * D`. -/
theorem abs_normInterpNCVaRBellmanActionVal_sub_le {S A : Type*} [Fintype S] {N : S → ℕ}
    (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} {D : ℝ}
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, |V₁ x' y' - V₂ x' y'| ≤ D)
    (x : S) {y : ℝ} (hy : 0 < y) (a : A) (hyκ : y ≤ κ x a) :
    |normInterpNCVaRBellmanActionVal G P C κ γ V₁ x y a -
      normInterpNCVaRBellmanActionVal G P C κ γ V₂ x y a| ≤ γ * D :=
  abs_normInterpNCVaRBellmanActionVal_sub_le_of_grid G P C κ hγ
    (fun x' i ↦ hV x' ((G x').pt i.succ)
      ⟨(G x').pos_of_ne_zero (Fin.succ_ne_zero i), (G x').pt_le i.succ⟩)
    x hy a hyκ

/-- **Property P3 (Contraction) for `normInterpNCVaRBellmanOp`**: for
`G : ∀ x', SortedGrid (N x') 1`, $0 \le \gamma$, $0 < y$, $\forall a, y \le \kappa(x, a)$, and
$|V_1(x', y') - V_2(x', y')| \le D$ on $S \times (0, 1]$,
`|normInterpNCVaRBellmanOp G P C κ γ V₁ x y - normInterpNCVaRBellmanOp G P C κ γ V₂ x y| ≤ γ * D`.
-/
theorem abs_normInterpNCVaRBellmanOp_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ)
    (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {V₁ V₂ : S → ℝ → ℝ} {D : ℝ}
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, |V₁ x' y' - V₂ x' y'| ≤ D)
    (x : S) {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a) :
    |normInterpNCVaRBellmanOp G P C κ γ V₁ x y -
      normInterpNCVaRBellmanOp G P C κ γ V₂ x y| ≤ γ * D := by
  rw [normInterpNCVaRBellmanOp_apply, normInterpNCVaRBellmanOp_apply]
  exact abs_finset_inf'_sub_le Finset.univ_nonempty fun a _ ↦
    abs_normInterpNCVaRBellmanActionVal_sub_le G P C κ hγ hV x hy a (hyκ a)

private lemma concaveOn_finset_inf'_local {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {D : Set ℝ} {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, ConcaveOn ℝ D (g i)) :
    ConcaveOn ℝ D (fun y ↦ s.inf' hs (fun i ↦ g i y)) := by
  have hD : Convex ℝ D := by obtain ⟨i₀, hi₀⟩ := hs; exact (hg i₀ hi₀).1
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine Finset.le_inf' hs _ fun i hi ↦ ?_
  have hconc := (hg i hi).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconc
  exact (add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ g j x) hi) ha)
    (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ g j y) hi) hb)).trans hconc

private lemma mul_finset_inf'_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {y : ℝ} (hy : 0 ≤ y) (f : ι → ℝ) :
    y * s.inf' hs f = s.inf' hs (fun a ↦ y * f a) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hs _ fun a ha ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le f ha) hy_pos.le
    · rw [← div_le_iff₀' hy_pos]
      refine Finset.le_inf' hs _ fun a ha ↦ ?_
      rw [div_le_iff₀' hy_pos]
      exact Finset.inf'_le (fun a' ↦ y * f a') ha

/-- **Property P4 (Perspective Concavity Preservation) for `interpNCVaRBellmanActionVal`**: if
$0 \le \gamma$, $0 \le \kappa(x, a) \le B$, and $y \mapsto \mathbf{1}_{y \ne 0} y V(x', y)$ is
concave on $[0, B]$ for every $x' \in S$, then
$y \mapsto \mathbf{1}_{y \ne 0} y \cdot
\mathrm{interpNCVaRBellmanActionVal}\,G\,P\,C\,\kappa\,\gamma\,V\,x\,y\,a$
is concave on $[0, \kappa(x, a)]$. -/
theorem concaveOn_mul_interpNCVaRBellmanActionVal {S A : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : S → ℝ → ℝ}
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 B) (fun y ↦ if y = 0 then 0 else y * V x' y))
    (x : S) (a : A) (hκ₀ : 0 ≤ κ x a) (hκB : κ x a ≤ B) :
    ConcaveOn ℝ (Set.Icc 0 (κ x a))
      (fun y ↦ if y = 0 then 0 else y * interpNCVaRBellmanActionVal G P C κ γ V x y a) := by
  set p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hp : IsProbDist p := (P x a).isProbDist_toProbDist
  have hsum_κ : ∑ x' : S, p x' * κ x a = κ x a := by
    rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have hW : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 B) (ncvarInterpSlice (G x') V x') :=
    fun x' ↦ concaveOn_ncvarInterpSlice (G x') (hV x')
  have hbox : ConcaveOn ℝ (Set.Icc 0 (κ x a))
      (fun y ↦ sSup ((fun u : S → ℝ ↦
        ∑ x' : S, p x' * ncvarInterpSlice (G x') V x' (u x')) ''
          weightedBoxConstraint p (fun _ ↦ κ x a) y)) := by
    simpa [hsum_κ] using concaveOn_weightedBoxSup hp (fun _ ↦ hκ₀) (fun _ ↦ hκB) hW
  have hlin : ConcaveOn ℝ (Set.Icc 0 (κ x a)) (fun y : ℝ ↦ C x a * y) := by
    refine ⟨convex_Icc 0 (κ x a), fun y₁ _ y₂ _ α β _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]; linarith
  have hcomb : ConcaveOn ℝ (Set.Icc 0 (κ x a))
      (fun y ↦ C x a * y + γ * sSup ((fun u : S → ℝ ↦
        ∑ x' : S, p x' * ncvarInterpSlice (G x') V x' (u x')) ''
          weightedBoxConstraint p (fun _ ↦ κ x a) y)) :=
    hlin.add (hbox.smul hγ)
  refine hcomb.congr fun y hy ↦ ?_
  dsimp only
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · simp only [↓reduceIte, mul_zero, zero_add]
    have h0_mem : (fun _ : S ↦ (0 : ℝ)) ∈ weightedBoxConstraint p (fun _ ↦ κ x a) 0 :=
      ⟨fun _ ↦ ⟨le_rfl, hκ₀⟩, by simp⟩
    have h0_val : ∀ u ∈ weightedBoxConstraint p (fun _ ↦ κ x a) 0,
        ∑ x' : S, p x' * ncvarInterpSlice (G x') V x' (u x') = 0 := fun u hu ↦ by
      have hterm0 : ∀ x' ∈ Finset.univ, p x' * u x' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
          mul_nonneg (hp.nonneg x') (hu.1 x').1).mp hu.2
      refine Finset.sum_eq_zero fun x' _ ↦ ?_
      rcases mul_eq_zero.mp (hterm0 x' (Finset.mem_univ x')) with hp0 | hu0
      · simp [hp0]
      · rw [hu0, ncvarInterpSlice_zero, mul_zero]
    have himg : ((fun u : S → ℝ ↦
        ∑ x' : S, p x' * ncvarInterpSlice (G x') V x' (u x')) ''
          weightedBoxConstraint p (fun _ ↦ κ x a) 0) = {0} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hu, hzu⟩ ↦ hzu.symm.trans (h0_val u hu),
        fun hz ↦ ⟨fun _ ↦ 0, h0_mem, (h0_val _ h0_mem).trans hz.symm⟩⟩
    rw [himg, csSup_singleton, mul_zero]
  · simp only [hy_pos.ne', ↓reduceIte, interpNCVaRBellmanActionVal_apply]
    have hsup_eq : y * sSup ((fun ξ : S → ℝ ↦
        ∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * p x') ''
          ncvarXiSet y (κ x a) p) =
        sSup ((fun u : S → ℝ ↦ ∑ x' : S, p x' * ncvarInterpSlice (G x') V x' (u x')) ''
          weightedBoxConstraint p (fun _ ↦ κ x a) y) := by
      set s_xi := ncvarXiSet y (κ x a) p
      set s_box := weightedBoxConstraint p (fun _ ↦ κ x a) y
      have hne_xi : s_xi.Nonempty := (nonempty_ncvarXiSet_iff hy_pos hp).mpr hy.2
      have hbdd_xi := bddAbove_interpNCVaRBellman_image G V y (κ x a) p
      have hne_box : s_box.Nonempty :=
        (nonempty_weightedBoxConstraint_iff hp (fun _ ↦ hκ₀) y).mpr
          ⟨hy.1, by rw [hsum_κ]; exact hy.2⟩
      have hbdd_box : BddAbove ((fun u : S → ℝ ↦
          ∑ x' : S, p x' * ncvarInterpSlice (G x') V x' (u x')) '' s_box) := by
        let M : S → ℝ := fun x' ↦
          Finset.univ.sup' Finset.univ_nonempty
            (fun k : Fin (N x' + 2) ↦
              |(if (G x').pt k = 0 then 0 else (G x').pt k * V x' ((G x').pt k))|)
        refine ⟨∑ x' : S, p x' * M x', ?_⟩
        rintro _ ⟨u, _, rfl⟩
        refine Finset.sum_le_sum fun x' _ ↦
          mul_le_mul_of_nonneg_left ?_ (hp.nonneg x')
        rw [ncvarInterpSlice_apply]
        exact (le_abs_self _).trans (abs_piecewiseLinearInterp_le_sup (G x') _ _)
      let e := ncvarXiSetEquivWeightedBox hy_pos (κ x a) p
      have hval : ∀ ξ : s_xi,
          y * (∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ.1 x') / y) * p x') =
            ∑ x' : S, p x' * ncvarInterpSlice (G x') V x' ((e ξ).1 x') := fun ξ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        dsimp only [e]; rw [ncvarXiSetEquivWeightedBox_apply]
        rw [← mul_assoc, mul_div_cancel₀ _ hy_pos.ne', mul_comm]
      refine le_antisymm ?_ ?_
      · rw [← le_div_iff₀' hy_pos]
        refine csSup_le (hne_xi.image _) ?_
        rintro _ ⟨ξ, hξ, rfl⟩
        rw [le_div_iff₀' hy_pos, hval ⟨ξ, hξ⟩]
        exact le_csSup hbdd_box ⟨(e ⟨ξ, hξ⟩).1, (e ⟨ξ, hξ⟩).2, rfl⟩
      · refine csSup_le (hne_box.image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        let ξ := e.symm ⟨u, hu⟩
        have heu : e ξ = ⟨u, hu⟩ := e.apply_symm_apply ⟨u, hu⟩
        have h1 := hval ξ
        rw [heu] at h1
        dsimp only at h1 ⊢
        rw [← h1]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd_xi ⟨ξ.1, ξ.2, rfl⟩) hy_pos.le
    change C x a * y + γ * sSup ((fun u : S → ℝ ↦
        ∑ x' : S, p x' * ncvarInterpSlice (G x') V x' (u x')) ''
          weightedBoxConstraint p (fun _ ↦ κ x a) y) =
      y * (C x a + γ * sSup ((fun ξ : S → ℝ ↦
        ∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * p x') ''
          ncvarXiSet y (κ x a) p))
    rw [← hsup_eq]; ring

/-- **Property P4 (Perspective Concavity Preservation) for `interpNCVaRBellmanOp` on $[0, 1]$**:
if $0 \le \gamma$, $\forall a, 1 \le \kappa(x, a) \le B$, and
$y \mapsto \mathbf{1}_{y \ne 0} y V(x', y)$ is concave on $[0, B]$ for every $x' \in S$, then
$y \mapsto \mathbf{1}_{y \ne 0} y \cdot
\mathrm{interpNCVaRBellmanOp}\,G\,P\,C\,\kappa\,\gamma\,V\,x\,y$
is concave on $[0, 1]$. -/
theorem concaveOn_mul_interpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} {B : ℝ} (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S)
    (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {V : S → ℝ → ℝ}
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 B) (fun y ↦ if y = 0 then 0 else y * V x' y))
    (x : S) (hκ₁ : ∀ a, 1 ≤ κ x a) (hκB : ∀ a, κ x a ≤ B) :
    ConcaveOn ℝ (Set.Icc 0 1)
      (fun y ↦ if y = 0 then 0 else y * interpNCVaRBellmanOp G P C κ γ V x y) := by
  have hinf : ConcaveOn ℝ (Set.Icc 0 1)
      (fun y ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun a : A ↦ if y = 0 then 0 else y * interpNCVaRBellmanActionVal G P C κ γ V x y a)) :=
    concaveOn_finset_inf'_local Finset.univ_nonempty fun a _ ↦
      (concaveOn_mul_interpNCVaRBellmanActionVal G P C κ hγ hV x a
        (zero_le_one.trans (hκ₁ a)) (hκB a)).subset
        (Set.Icc_subset_Icc_right (hκ₁ a)) (convex_Icc 0 1)
  refine hinf.congr fun y hy ↦ ?_
  by_cases hy0 : y = 0
  · simp [hy0]
  · simp [hy0, interpNCVaRBellmanOp_apply, mul_finset_inf'_of_nonneg Finset.univ_nonempty hy.1]

/-- **Property P4 (Perspective Concavity Preservation) for `normInterpNCVaRBellmanActionVal`**:
for `G : ∀ x', SortedGrid (N x') 1`, $0 \le \gamma$, $0 < \kappa(x, a)$, and
$y \mapsto \mathbf{1}_{y \ne 0} y V(x', y)$ concave on $[0, 1]$ for every $x' \in S$,
$y \mapsto \mathbf{1}_{y \ne 0} y \cdot
\mathrm{normInterpNCVaRBellmanActionVal}\,G\,P\,C\,\kappa\,\gamma\,V\,x\,y\,a$
is concave on $[0, \kappa(x, a)]$. -/
theorem concaveOn_mul_normInterpNCVaRBellmanActionVal {S A : Type*} [Fintype S] {N : S → ℕ}
    (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : S → ℝ → ℝ}
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 1) (fun y ↦ if y = 0 then 0 else y * V x' y))
    (x : S) (a : A) (hκ : 0 < κ x a) :
    ConcaveOn ℝ (Set.Icc 0 (κ x a))
      (fun y ↦ if y = 0 then 0 else y * normInterpNCVaRBellmanActionVal G P C κ γ V x y a) := by
  have hunit := concaveOn_mul_interpNCVaRBellmanActionVal G P C (fun _ _ ↦ 1) hγ hV x a
    zero_le_one le_rfl
  refine ⟨convex_Icc 0 (κ x a), fun y₁ hy₁ y₂ hy₂ α β hα hβ hαβ ↦ ?_⟩
  have hz₁ : y₁ / κ x a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy₁.1 hκ.le, (div_le_one hκ).mpr hy₁.2⟩
  have hz₂ : y₂ / κ x a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy₂.1 hκ.le, (div_le_one hκ).mpr hy₂.2⟩
  have hconc := mul_le_mul_of_nonneg_left (hunit.2 hz₁ hz₂ hα hβ hαβ) hκ.le
  have hscale : ∀ y : ℝ,
      κ x a * (if y / κ x a = 0 then 0 else
        (y / κ x a) * interpNCVaRBellmanActionVal G P C (fun _ _ ↦ 1) γ V x (y / κ x a) a) =
        (if y = 0 then 0 else y * normInterpNCVaRBellmanActionVal G P C κ γ V x y a) := fun y ↦ by
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hdiv0 : y / κ x a ≠ 0 := div_ne_zero hy0 hκ.ne'
      simp only [hy0, hdiv0, ↓reduceIte,
        normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal]
      rw [← mul_assoc, mul_div_cancel₀ y hκ.ne']
  simp only [smul_eq_mul] at hconc ⊢
  have hcomb_div : α * (y₁ / κ x a) + β * (y₂ / κ x a) = (α * y₁ + β * y₂) / κ x a := by ring
  rw [hcomb_div, mul_add, mul_left_comm (κ x a) α, mul_left_comm (κ x a) β,
    hscale y₁, hscale y₂, hscale (α * y₁ + β * y₂)] at hconc
  exact hconc

/-- **Property P4 (Perspective Concavity Preservation) for `normInterpNCVaRBellmanOp` on
$[0, 1]$**: for `G : ∀ x', SortedGrid (N x') 1`, $0 \le \gamma$,
`IsDecisionDependentBudget κ Kmax`, and $y \mapsto \mathbf{1}_{y \ne 0} y V(x', y)$ concave on
$[0, 1]$ for all $x' \in S$,
$y \mapsto \mathbf{1}_{y \ne 0} y \cdot
\mathrm{normInterpNCVaRBellmanOp}\,G\,P\,C\,\kappa\,\gamma\,V\,x\,y$
is concave on $[0, 1]$ for all $x \in S$. -/
theorem concaveOn_mul_normInterpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ)
    {κ : S → A → ℝ} {Kmax : ℝ} (hκ : IsDecisionDependentBudget κ Kmax)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : S → ℝ → ℝ}
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 1) (fun y ↦ if y = 0 then 0 else y * V x' y))
    (x : S) :
    ConcaveOn ℝ (Set.Icc 0 1)
      (fun y ↦ if y = 0 then 0 else y * normInterpNCVaRBellmanOp G P C κ γ V x y) := by
  have hinf : ConcaveOn ℝ (Set.Icc 0 1)
      (fun y ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun a : A ↦
          if y = 0 then 0 else y * normInterpNCVaRBellmanActionVal G P C κ γ V x y a)) :=
    concaveOn_finset_inf'_local Finset.univ_nonempty fun a _ ↦
      (concaveOn_mul_normInterpNCVaRBellmanActionVal G P C κ hγ hV x a (hκ.pos x a)).subset
        (Set.Icc_subset_Icc_right (hκ.one_le x a)) (convex_Icc 0 1)
  refine hinf.congr fun y hy ↦ ?_
  by_cases hy0 : y = 0
  · simp [hy0]
  · simp [hy0, normInterpNCVaRBellmanOp_apply, mul_finset_inf'_of_nonneg Finset.univ_nonempty hy.1]

/-- **Inner-$\xi$ concavity for `interpNCVaRBellmanActionVal`**: when $0 \le \gamma$, $0 < y$,
$\kappa(x, a) \le B$, and the perspective slice $u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ is
concave on $[0, B]$ for every $x' \in S$, the inner objective of
`interpNCVaRBellmanActionVal` is concave on
$\mathrm{ncvarXiSet}\,y\,\kappa(x, a)\,P(\cdot \mid x, a)$. -/
theorem concaveOn_xi_interpNCVaRBellmanActionVal {S A : Type*} [Fintype S] {N : S → ℕ} {B : ℝ}
    (G : ∀ x' : S, SortedGrid (N x') B) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : S → ℝ → ℝ} {x : S} {y : ℝ} {a : A} (hy : 0 < y)
    (hκB : κ x a ≤ B)
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 B) (fun u ↦ if u = 0 then 0 else u * V x' u)) :
    ConcaveOn ℝ (ncvarXiSet y (κ x a) fun x' ↦ (P x a x').toReal)
      (fun ξ : S → ℝ ↦
        C x a + γ * ∑ x' : S,
          (ncvarInterpSlice (G x') V x' (y * ξ x') / y) * (P x a x').toReal) := by
  let p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hslice : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 B) (ncvarInterpSlice (G x') V x') :=
    fun x' ↦ concaveOn_ncvarInterpSlice (G x') (hV x')
  refine ⟨convex_ncvarXiSet y (κ x a) p, fun ξ₁ hξ₁ ξ₂ hξ₂ α β hα hβ hαβ ↦ ?_⟩
  have hmem : ∀ {ξ : S → ℝ}, ξ ∈ ncvarXiSet y (κ x a) p →
      ∀ x' : S, y * ξ x' ∈ Set.Icc 0 B := fun hξ x' ↦ by
    have hξ' := mem_ncvarXiSet_iff.mp hξ
    exact ⟨mul_nonneg hy.le (hξ'.1 x').1,
      ((mul_le_mul_of_nonneg_left (hξ'.1 x').2 hy.le).trans_eq (mul_div_cancel₀ _ hy.ne')).trans
        hκB⟩
  have hsum : α * (∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ₁ x') / y) * p x') +
      β * (∑ x' : S, (ncvarInterpSlice (G x') V x' (y * ξ₂ x') / y) * p x') ≤
      ∑ x' : S, (ncvarInterpSlice (G x') V x' (y * (α • ξ₁ + β • ξ₂) x') / y) * p x' := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x' _ ↦ ?_
    have hconc := (hslice x').2 (hmem hξ₁ x') (hmem hξ₂ x') hα hβ hαβ
    simp only [smul_eq_mul] at hconc
    have hcomb : α * (y * ξ₁ x') + β * (y * ξ₂ x') =
        y * ((α • ξ₁ + β • ξ₂) x') := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomb] at hconc
    have hp0 : 0 ≤ p x' / y := div_nonneg ENNReal.toReal_nonneg hy.le
    have hmul := mul_le_mul_of_nonneg_left hconc hp0
    have hid1 : (p x' / y) * (α * ncvarInterpSlice (G x') V x' (y * ξ₁ x') +
          β * ncvarInterpSlice (G x') V x' (y * ξ₂ x')) =
        α * (ncvarInterpSlice (G x') V x' (y * ξ₁ x') / y * p x') +
          β * (ncvarInterpSlice (G x') V x' (y * ξ₂ x') / y * p x') := by ring
    have hid2 : (p x' / y) * ncvarInterpSlice (G x') V x' (y * (α • ξ₁ + β • ξ₂) x') =
        ncvarInterpSlice (G x') V x' (y * (α • ξ₁ + β • ξ₂) x') / y * p x' := by ring
    dsimp only [p] at hmul hid1 hid2
    linarith
  simp only [smul_eq_mul]
  have hmul_γ := mul_le_mul_of_nonneg_left hsum hγ
  linarith [show α * C x a + β * C x a = C x a by rw [← add_mul, hαβ, one_mul]]

/-- **Inner-$\xi$ concavity for `normInterpNCVaRBellmanActionVal`**: for
`G : ∀ x', SortedGrid (N x') 1`, $0 \le \gamma$, $0 < y$, $0 < \kappa(x, a)$, and
$u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ concave on $[0, 1]$ for every $x' \in S$, the inner
objective of `normInterpNCVaRBellmanActionVal` is concave on
$\mathrm{ncvarXiSet}\,y\,\kappa(x, a)\,P(\cdot \mid x, a)$. -/
theorem concaveOn_xi_normInterpNCVaRBellmanActionVal {S A : Type*} [Fintype S] {N : S → ℕ}
    (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) {V : S → ℝ → ℝ} {x : S} {y : ℝ} {a : A} (hy : 0 < y)
    (hκ : 0 < κ x a)
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun u ↦ if u = 0 then 0 else u * V x' u)) :
    ConcaveOn ℝ (ncvarXiSet y (κ x a) fun x' ↦ (P x a x').toReal)
      (fun ξ : S → ℝ ↦
        C x a + γ * ∑ x' : S,
          ((κ x a / y) * ncvarInterpSlice (G x') V x' (y * ξ x' / κ x a)) *
            (P x a x').toReal) := by
  let p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hunit := concaveOn_xi_interpNCVaRBellmanActionVal G P C (fun _ _ ↦ 1) hγ
    (x := x) (a := a) (div_pos hy hκ) le_rfl hV
  have hset : ncvarXiSet y (κ x a) p = ncvarXiSet (y / κ x a) 1 p := by
    ext ξ; simp [ncvarXiSet_def]
  rw [hset]
  refine hunit.congr fun ξ _ ↦ ?_
  dsimp only
  congr 1; congr 1
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [div_mul_eq_mul_div y (κ x a) (ξ x'), div_div_eq_mul_div]; ring

end InterpolatedBellmanContractionAndConcavity

section InterpolatedBellmanContinuityAndRegularity

/-- **Continuity of `piecewiseLinearInterp G f` on $[0, B]$** for every sorted grid
`G : SortedGrid N B` and every function `f : ℝ → ℝ`. -/
theorem continuousOn_piecewiseLinearInterp {N : ℕ} {B : ℝ} (G : SortedGrid N B) (f : ℝ → ℝ) :
    ContinuousOn (piecewiseLinearInterp G f) (Set.Icc 0 B) := by
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  let L : Fin (N + 1) → ℝ → ℝ := fun i u ↦
    f (G.pt i.castSucc) +
      ((f (G.pt i.succ) - f (G.pt i.castSucc)) / (G.pt i.succ - G.pt i.castSucc)) *
        (u - G.pt i.castSucc)
  have hcell : ∀ i : Fin (N + 1), ∃ δ > 0,
      ∀ u ∈ Set.Icc (G.pt i.castSucc) (G.pt i.succ),
        |u - u₀| < δ → u₀ ∈ Set.Icc (G.pt i.castSucc) (G.pt i.succ) ∧ |L i u - L i u₀| < ε := by
    intro i
    by_cases hmem : u₀ ∈ Set.Icc (G.pt i.castSucc) (G.pt i.succ)
    · have hcont : Continuous (L i) :=
        continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hcont u₀ ε hε
      exact ⟨δ, hδ_pos, fun u _ hdist ↦ ⟨hmem, by simpa [Real.dist_eq] using hδ u hdist⟩⟩
    · simp only [Set.mem_Icc, not_and_or, not_le] at hmem
      rcases hmem with hlt | hgt
      · refine ⟨G.pt i.castSucc - u₀, sub_pos.mpr hlt, fun u hu hdist ↦ ?_⟩
        exfalso; linarith [(abs_lt.mp hdist).2, hu.1]
      · refine ⟨u₀ - G.pt i.succ, sub_pos.mpr hgt, fun u hu hdist ↦ ?_⟩
        exfalso; linarith [(abs_lt.mp hdist).1, hu.2]
  choose δ hδ_pos hδ using hcell
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  refine ⟨δ₀, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i,
    fun u hu hdist ↦ ?_⟩
  obtain ⟨i, hui⟩ := G.exists_cell hu
  have hdist_i : |u - u₀| < δ i :=
    (Real.dist_eq u u₀ ▸ hdist).trans_le (Finset.inf'_le δ (Finset.mem_univ i))
  obtain ⟨hu₀i, hL⟩ := hδ i u hui hdist_i
  rw [Real.dist_eq, piecewiseLinearInterp_eq_cell G f hui, piecewiseLinearInterp_eq_cell G f hu₀i]
  exact hL

/-- **Continuity of `ncvarInterpSlice G V x` on $[0, B]$**. -/
theorem continuousOn_ncvarInterpSlice {S : Type*} {N : ℕ} {B : ℝ} (G : SortedGrid N B)
    (V : S → ℝ → ℝ) (x : S) :
    ContinuousOn (ncvarInterpSlice G V x) (Set.Icc 0 B) := by
  have heq : ncvarInterpSlice G V x =
      piecewiseLinearInterp G (fun y ↦ if y = 0 then 0 else y * V x y) := by
    ext u; exact ncvarInterpSlice_apply G V x u
  rw [heq]
  exact continuousOn_piecewiseLinearInterp G _

/-- **Continuity of `normInterpNCVaRBellmanActionVal` on $(0, 1]$**: for
`G : ∀ x', SortedGrid (N x') 1`, if $1 \le \kappa(x, a)$, then
$y \mapsto \mathrm{normInterpNCVaRBellmanActionVal}\,G\,P\,C\,\kappa\,\gamma\,V\,x\,y\,a$ is
continuous on $(0, 1]$. -/
theorem continuousOn_normInterpNCVaRBellmanActionVal {S A : Type*} [Fintype S] {N : S → ℕ}
    (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ}
    (γ : ℝ) (V : S → ℝ → ℝ) (x : S) (a : A) (hκ : 1 ≤ κ x a) :
    ContinuousOn (fun y : ℝ ↦ normInterpNCVaRBellmanActionVal G P C κ γ V x y a)
      (Set.Ioc (0 : ℝ) 1) := by
  have hκ_pos : 0 < κ x a := zero_lt_one.trans_le hκ
  let p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hp : IsProbDist p := (P x a).isProbDist_toProbDist
  let W : S → ℝ → ℝ := fun x' ↦ ncvarInterpSlice (G x') V x'
  have hW_cont : ∀ x' : S, ContinuousOn (W x') (Set.Icc (0 : ℝ) 1) := fun x' ↦
    continuousOn_ncvarInterpSlice (G x') V x'
  let F : ℝ → ℝ := fun z ↦ sSup ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
    weightedBoxConstraint p (fun _ ↦ 1) z)
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := continuousOn_weightedBoxSup hp hW_cont
  let M : S → ℝ := fun x' ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (N x' + 2) ↦
        |(if (G x').pt k = 0 then 0 else (G x').pt k * V x' ((G x').pt k))|)
  have hF_eq : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normInterpNCVaRBellmanActionVal G P C κ γ V x y a =
        C x a + γ * (F (y / κ x a) / (y / κ x a)) :=
    fun y hy ↦ by
      let z : ℝ := y / κ x a
      have hz_pos : 0 < z := div_pos hy.1 hκ_pos
      have hz_le : z ≤ 1 := (div_le_one hκ_pos).mpr (hy.2.trans hκ)
      have hne_xi : (ncvarXiSet z 1 p).Nonempty := (nonempty_ncvarXiSet_iff hz_pos hp).mpr hz_le
      have hne_box : (weightedBoxConstraint p (fun _ ↦ 1) z).Nonempty :=
        (nonempty_weightedBoxConstraint_iff hp (fun _ ↦ zero_le_one) z).mpr
          ⟨hz_pos.le, by simpa [hp.sum_eq_one] using hz_le⟩
      have hbdd_xi := bddAbove_interpNCVaRBellman_image G V z 1 p
      have hbdd_box : BddAbove ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
          weightedBoxConstraint p (fun _ ↦ 1) z) := by
        refine ⟨∑ x' : S, p x' * M x', ?_⟩
        rintro _ ⟨u, _, rfl⟩
        refine Finset.sum_le_sum fun x' _ ↦
          mul_le_mul_of_nonneg_left ?_ (hp.nonneg x')
        dsimp only [W]; rw [ncvarInterpSlice_apply]
        exact (le_abs_self _).trans (abs_piecewiseLinearInterp_le_sup (G x') _ _)
      let e := ncvarXiSetEquivWeightedBox hz_pos 1 p
      have hval : ∀ ξ : ncvarXiSet z 1 p,
          z * (∑ x' : S, (W x' (z * ξ.1 x') / z) * p x') =
            ∑ x' : S, p x' * W x' ((e ξ).1 x') := fun ξ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
        dsimp only [e]; rw [ncvarXiSetEquivWeightedBox_apply]
        rw [← mul_assoc, mul_div_cancel₀ _ hz_pos.ne', mul_comm]
      have hsup_eq : z * sSup ((fun ξ : S → ℝ ↦
          ∑ x' : S, (W x' (z * ξ x') / z) * p x') '' ncvarXiSet z 1 p) = F z := by
        refine le_antisymm ?_ ?_
        · rw [← le_div_iff₀' hz_pos]
          refine csSup_le (hne_xi.image _) ?_; rintro _ ⟨ξ, hξ, rfl⟩
          rw [le_div_iff₀' hz_pos, hval ⟨ξ, hξ⟩]
          exact le_csSup hbdd_box ⟨(e ⟨ξ, hξ⟩).1, (e ⟨ξ, hξ⟩).2, rfl⟩
        · refine csSup_le (hne_box.image _) ?_; rintro _ ⟨u, hu, rfl⟩
          let ξ := e.symm ⟨u, hu⟩
          have h1 := hval ξ; rw [e.apply_symm_apply] at h1
          dsimp only at h1 ⊢; rw [← h1]
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd_xi ⟨ξ.1, ξ.2, rfl⟩) hz_pos.le
      have hs : sSup ((fun ξ : S → ℝ ↦
          ∑ x' : S, (W x' (z * ξ x') / z) * p x') '' ncvarXiSet z 1 p) = F z / z :=
        (eq_div_iff hz_pos.ne').mpr (by rw [mul_comm]; exact hsup_eq)
      rw [normInterpNCVaRBellmanActionVal_eq_interpNCVaRBellmanActionVal,
        interpNCVaRBellmanActionVal_apply]
      change C x a + γ * sSup ((fun ξ : S → ℝ ↦
          ∑ x' : S, (W x' (z * ξ x') / z) * p x') '' ncvarXiSet z 1 p) =
        C x a + γ * (F z / z)
      rw [hs]
  have hcomp_cont : ContinuousOn (fun y : ℝ ↦ C x a + γ * (F (y / κ x a) / (y / κ x a)))
      (Set.Ioc (0 : ℝ) 1) := by
    have hmap : Set.MapsTo (fun y : ℝ ↦ y / κ x a) (Set.Ioc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
      fun y hy ↦ ⟨(div_pos hy.1 hκ_pos).le, (div_le_one hκ_pos).mpr (hy.2.trans hκ)⟩
    have hdiv_cont : ContinuousOn (fun y : ℝ ↦ y / κ x a) (Set.Ioc (0 : ℝ) 1) :=
      (continuous_id.div_const (κ x a)).continuousOn
    exact continuousOn_const.add (continuousOn_const.mul
      ((hF_cont.comp hdiv_cont hmap).div hdiv_cont
        fun y hy ↦ (div_pos hy.1 hκ_pos).ne'))
  exact hcomp_cont.congr fun y hy ↦ hF_eq y hy

/-- **Continuity of `normInterpNCVaRBellmanOp` on $(0, 1]$**: for
`G : ∀ x', SortedGrid (N x') 1`, if `IsDecisionDependentBudget κ Kmax`, then
$y \mapsto \mathrm{normInterpNCVaRBellmanOp}\,G\,P\,C\,\kappa\,\gamma\,V\,x\,y$ is continuous
on $(0, 1]$. -/
theorem continuousOn_normInterpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ)
    {κ : S → A → ℝ} {Kmax : ℝ} (hκ : IsDecisionDependentBudget κ Kmax) (γ : ℝ)
    (V : S → ℝ → ℝ) (x : S) :
    ContinuousOn (fun y : ℝ ↦ normInterpNCVaRBellmanOp G P C κ γ V x y) (Set.Ioc (0 : ℝ) 1) := by
  have hcongr : (fun y : ℝ ↦ normInterpNCVaRBellmanOp G P C κ γ V x y) =
      fun y : ℝ ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ normInterpNCVaRBellmanActionVal G P C κ γ V x y a) := by
    ext y; exact normInterpNCVaRBellmanOp_apply G P C κ γ V x y
  rw [hcongr]
  exact continuousOn_finset_inf' Finset.univ_nonempty fun a _ ↦
    continuousOn_normInterpNCVaRBellmanActionVal G P C γ V x a (hκ.one_le x a)

/-- Uniform bound on `normInterpNCVaRBellmanOp G P C κ γ V` on $S \times (0, 1]$ given a
uniform bound $|V(x', y')| \le M$ on $S \times (0, 1]$. -/
theorem abs_normInterpNCVaRBellmanOp_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S) (C : S → A → ℝ)
    {κ : S → A → ℝ} {Kmax γ M : ℝ} (hγ : 0 ≤ γ) (hκ : IsDecisionDependentBudget κ Kmax)
    {V : S → ℝ → ℝ} (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, |V x' y'| ≤ M)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |normInterpNCVaRBellmanOp G P C κ γ V x y| ≤
      (∑ x' : S, ∑ a' : A, |C x' a'|) + γ * max M 0 := by
  let V₀ : S → ℝ → ℝ := fun _ _ ↦ 0
  let B : ℝ := ∑ x' : S, ∑ a' : A, |C x' a'|
  have hC_le_B : ∀ x' a', |C x' a'| ≤ B := fun x' a' ↦
    (Finset.single_le_sum (f := fun a'' : A ↦ |C x' a''|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a')).trans
      (Finset.single_le_sum (f := fun x'' : S ↦ ∑ a'' : A, |C x'' a''|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x'))
  have h0 : |normInterpNCVaRBellmanOp G P C κ γ V₀ x y| ≤ B := by
    have hact :
        (fun a : A ↦ normInterpNCVaRBellmanActionVal G P C κ γ V₀ x y a) = fun a ↦ C x a := by
      ext a
      rw [normInterpNCVaRBellmanActionVal_apply]
      have hne : (ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)).Nonempty :=
        (nonempty_ncvarXiSet_iff hy.1 (P x a).isProbDist_toProbDist).mpr
          (hy.2.trans (hκ.one_le x a))
      have hslice0 : ∀ (x' : S) (u : ℝ), ncvarInterpSlice (G x') V₀ x' u = 0 := fun x' u ↦ by
        rw [ncvarInterpSlice_apply]
        have hsup0 :
            |piecewiseLinearInterp (G x') (fun y' ↦ if y' = 0 then 0 else y' * V₀ x' y') u| ≤
              0 := by
          refine (abs_piecewiseLinearInterp_le_sup (G x') _ u).trans ?_
          refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
          simp [V₀]
        exact abs_nonpos_iff.mp hsup0
      have himg : ((fun ξ : S → ℝ ↦
          ∑ x' : S, ((κ x a / y) * ncvarInterpSlice (G x') V₀ x' (y * ξ x' / κ x a)) *
            (P x a x').toReal) ''
            ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) = {0} := by
        ext val
        simp only [hslice0, mul_zero, zero_mul, Finset.sum_const_zero, Set.mem_image,
          Set.mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; obtain ⟨ξ, hξ⟩ := hne; exact ⟨ξ, hξ, rfl⟩⟩
      rw [himg, csSup_singleton, mul_zero, add_zero]
    rw [normInterpNCVaRBellmanOp_apply, hact, abs_le]
    refine ⟨Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦
      by linarith [neg_le_abs (C x a), hC_le_B x a], ?_⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact (Finset.inf'_le (fun a ↦ C x a) (Finset.mem_univ a₀)).trans
      ((le_abs_self (C x a₀)).trans (hC_le_B x a₀))
  have hdiff := abs_normInterpNCVaRBellmanOp_sub_le G P C κ hγ (V₁ := V) (V₂ := V₀)
    (D := max M 0)
    (fun x' y' hy' ↦ by
      change |V x' y' - 0| ≤ max M 0
      rw [sub_zero]; exact (hV x' y' hy').trans (le_max_left M 0))
    x hy.1 (fun a ↦ hy.2.trans (hκ.one_le x a))
  have htri : |normInterpNCVaRBellmanOp G P C κ γ V x y| ≤
      |normInterpNCVaRBellmanOp G P C κ γ V x y -
        normInterpNCVaRBellmanOp G P C κ γ V₀ x y| +
        |normInterpNCVaRBellmanOp G P C κ γ V₀ x y| := by
    simpa [sub_add_cancel] using abs_add_le
      (normInterpNCVaRBellmanOp G P C κ γ V x y - normInterpNCVaRBellmanOp G P C κ γ V₀ x y)
      (normInterpNCVaRBellmanOp G P C κ γ V₀ x y)
  linarith

/-- **One-step preservation of Assumption 2 (`IsNCVaRInitValue 1`) by
`normInterpNCVaRBellmanOp`**: when $0 \le \gamma$ and `IsDecisionDependentBudget κ Kmax`, if $V$
satisfies `IsNCVaRInitValue 1 V`, then `normInterpNCVaRBellmanOp G P C κ γ V` also satisfies
`IsNCVaRInitValue 1`. -/
theorem isNCVaRInitValue_normInterpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S)
    (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ} (hγ : 0 ≤ γ)
    (hκ : IsDecisionDependentBudget κ Kmax) {V : S → ℝ → ℝ} (hV : IsNCVaRInitValue 1 V) :
    IsNCVaRInitValue 1 (normInterpNCVaRBellmanOp G P C κ γ V) := by
  obtain ⟨M, hM⟩ := hV.bdd
  refine isNCVaRInitValue_iff.mpr ⟨⟨(∑ x' : S, ∑ a' : A, |C x' a'|) + γ * max M 0,
      fun x y hy ↦ abs_normInterpNCVaRBellmanOp_le G P C hγ hκ hM x hy⟩,
    fun x ↦ continuousOn_normInterpNCVaRBellmanOp G P C hκ γ V x,
    fun x ↦ concaveOn_mul_normInterpNCVaRBellmanOp G P C hκ hγ hV.concaveOn x⟩

/-- **Multi-step preservation of `IsNCVaRInitValue 1` along Algorithm 2 value iteration**: for
every $t \in \mathbb{N}$, `(normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀` satisfies
`IsNCVaRInitValue 1`. -/
theorem isNCVaRInitValue_iterate_normInterpNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {N : S → ℕ} (G : ∀ x' : S, SortedGrid (N x') 1) (P : S → A → PMF S)
    (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ} (hγ : 0 ≤ γ)
    (hκ : IsDecisionDependentBudget κ Kmax) {V₀ : S → ℝ → ℝ} (hV₀ : IsNCVaRInitValue 1 V₀)
    (t : ℕ) :
    IsNCVaRInitValue 1 ((normInterpNCVaRBellmanOp G P C κ γ)^[t] V₀) := by
  induction t with
  | zero => exact hV₀
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact isNCVaRInitValue_normInterpNCVaRBellmanOp G P C hγ hκ ih

end InterpolatedBellmanContinuityAndRegularity

end Papers.arxiv_2405_01718
