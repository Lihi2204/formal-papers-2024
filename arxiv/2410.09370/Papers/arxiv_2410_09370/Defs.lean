module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: La Van Thinh, Hoang The Tuan, "A
   Generalized Fractional Halanay Inequality and Its Applications", arXiv:2410.09370,
   https://arxiv.org/abs/2410.09370, DOI: https://doi.org/10.1137/24m1680945. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09370.FractionalCalculus

import PaperLib.Analysis.SpecialFunctions.MittagLeffler

/-!
# Linear Fractional Delay IVP Solutions, Existence, Uniqueness, and Continuity

Formalizes the solution predicates and Picard–Lindelöf global existence, uniqueness, Volterra
representation, local $\alpha$-Hölder regularity, linearity, and perturbation convergence for
forced and homogeneous linear fractional delay initial value problems
${}^C D_{0^+}^\alpha x(t) = A(t) x(t) + B(t) x(t - q(t)) + f(t)$ ($t > 0$) with continuous
history $x(s) = \varphi(s)$ on $[-\tau, 0]$, from Section 3.1 of La Van Thinh and Hoang The Tuan,
*A Generalized Fractional Halanay Inequality and Its Applications* (`arXiv:2410.09370v1`).

## Main declarations

- `Papers.arxiv_2410_09370.IsForcedDelayFDESolution`,
  `Papers.arxiv_2410_09370.IsDelayFDESolution`,
  `Papers.arxiv_2410_09370.IsCanonicalForcedDelaySol`: solution predicates on $[-\tau, \infty)$
  and canonical extension on $\mathbb{R}$.
- `Papers.arxiv_2410_09370.isForcedDelayFDESolution_iff_volterra`,
  `Papers.arxiv_2410_09370.eqOn_of_isForcedDelayFDESolution`,
  `Papers.arxiv_2410_09370.existsUnique_isForcedDelayFDESolution`: Volterra integral
  equivalence and global existence and uniqueness of solutions.
- `Papers.arxiv_2410_09370.forcedDelaySystemSol`,
  `Papers.arxiv_2410_09370.delaySystemSol`: canonical global solution operators, linearity
  properties (`delaySystemSol_zero`, `delaySystemSol_smul`, `delaySystemSol_neg`,
  `forcedDelaySystemSol_add`, `delaySystemSol_add`, `delaySystemSol_sub`), local $\alpha$-Hölder
  regularity (`exists_holder_delaySystemSol`), and $\varepsilon$-perturbation convergence
  (`tendsto_forcedDelaySystemSol_delaySystemSol`).

## Source correspondence

- `Phuong-trinh-phan-thu-bao-toan-thu-tu-nghiem.tex`, Section 3.1,
  equations `\label{Eq-main}`–`\label{initial-con}` (lines 370–375): global existence and
  uniqueness of the solution operator $\Phi(\cdot, \varphi)$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2410_09370

/-! ### Linear Fractional Delay IVP Solutions, Picard Existence, and Uniqueness -/

/-- Solution predicate on $[-\tau, \infty)$ for the forced linear fractional delay system
${}^C D_{0^+}^\alpha x(t) = A(t) x(t) + B(t) x(t - q(t)) + f(t)$ ($t > 0$) with history
$x(s) = \varphi(s)$ on $[-\tau, 0]$. -/
def IsForcedDelayFDESolution {d : ℕ} (α τ : ℝ) (A B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ → ℝ) (f φ x : ℝ → Fin d → ℝ) : Prop :=
  ContinuousOn x (Ici (-τ)) ∧ (∀ s ∈ Icc (-τ) 0, x s = φ s) ∧
    ∀ t > 0, VecCaputoDifferentiableAt α x t ∧
      vecCaputoDeriv α x t = (A t) *ᵥ (x t) + (B t) *ᵥ (x (t - q t)) + f t

lemma isForcedDelayFDESolution_def {d : ℕ} (α τ : ℝ) (A B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ → ℝ) (f φ x : ℝ → Fin d → ℝ) :
    IsForcedDelayFDESolution α τ A B q f φ x ↔
      ContinuousOn x (Ici (-τ)) ∧ (∀ s ∈ Icc (-τ) 0, x s = φ s) ∧
        ∀ t > 0, VecCaputoDifferentiableAt α x t ∧
          vecCaputoDeriv α x t = (A t) *ᵥ (x t) + (B t) *ᵥ (x (t - q t)) + f t := Iff.rfl

@[simp, grind =] theorem isForcedDelayFDESolution_iff {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ x : ℝ → Fin d → ℝ} :
    IsForcedDelayFDESolution α τ A B q f φ x ↔
      ContinuousOn x (Ici (-τ)) ∧ (∀ s ∈ Icc (-τ) 0, x s = φ s) ∧
        ∀ t > 0, VecCaputoDifferentiableAt α x t ∧
          vecCaputoDeriv α x t = (A t) *ᵥ (x t) + (B t) *ᵥ (x (t - q t)) + f t := Iff.rfl

/-- Solution predicate on $[-\tau, \infty)$ for the homogeneous linear fractional delay system
${}^C D_{0^+}^\alpha x(t) = A(t) x(t) + B(t) x(t - q(t))$ ($t > 0$) with history
$x(s) = \varphi(s)$ on $[-\tau, 0]$. -/
def IsDelayFDESolution {d : ℕ} (α τ : ℝ) (A B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ → ℝ) (φ x : ℝ → Fin d → ℝ) : Prop :=
  IsForcedDelayFDESolution α τ A B q 0 φ x

lemma isDelayFDESolution_def {d : ℕ} (α τ : ℝ) (A B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ → ℝ) (φ x : ℝ → Fin d → ℝ) :
    IsDelayFDESolution α τ A B q φ x ↔ IsForcedDelayFDESolution α τ A B q 0 φ x := Iff.rfl

@[simp, grind =] theorem isDelayFDESolution_iff {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ x : ℝ → Fin d → ℝ} :
    IsDelayFDESolution α τ A B q φ x ↔ IsForcedDelayFDESolution α τ A B q 0 φ x := Iff.rfl

/-- Canonical global extension of `IsForcedDelayFDESolution` fixing $x(s) = \varphi(-\tau)$ for
$s < -\tau$. -/
def IsCanonicalForcedDelaySol {d : ℕ} (α τ : ℝ) (A B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ → ℝ) (f φ x : ℝ → Fin d → ℝ) : Prop :=
  IsForcedDelayFDESolution α τ A B q f φ x ∧ ∀ s < -τ, x s = φ (-τ)

lemma isCanonicalForcedDelaySol_def {d : ℕ} (α τ : ℝ) (A B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ → ℝ) (f φ x : ℝ → Fin d → ℝ) :
    IsCanonicalForcedDelaySol α τ A B q f φ x ↔
      IsForcedDelayFDESolution α τ A B q f φ x ∧ ∀ s < -τ, x s = φ (-τ) := Iff.rfl

@[simp, grind =] theorem isCanonicalForcedDelaySol_iff {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ x : ℝ → Fin d → ℝ} :
    IsCanonicalForcedDelaySol α τ A B q f φ x ↔
      IsForcedDelayFDESolution α τ A B q f φ x ∧ ∀ s < -τ, x s = φ (-τ) := Iff.rfl

private lemma continuous_mulVec_uncurry {d : ℕ} :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ p.1 *ᵥ p.2) := by
  refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop

private def delayRHS {d : ℕ} (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (q : ℝ → ℝ)
    (f x : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  (A t) *ᵥ (x t) + (B t) *ᵥ (x (t - q t)) + f t

private lemma continuousOn_delayRHS_Icc {d : ℕ} {τ T : ℝ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {q : ℝ → ℝ} {f x : ℝ → Fin d → ℝ} (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hq : ContinuousOn q (Icc 0 T)) (hq_mem : ∀ s ∈ Icc 0 T, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Icc 0 T)) (hx : ContinuousOn x (Icc (-τ) T)) :
    ContinuousOn (delayRHS A B q f x) (Icc 0 T) := by
  have hx0 : ContinuousOn x (Icc 0 T) := hx.mono (Icc_subset_Icc_left (by linarith))
  have hx_del : ContinuousOn (fun s ↦ x (s - q s)) (Icc 0 T) :=
    hx.comp (continuousOn_id.sub hq) fun s hs ↦
      ⟨by linarith [(hq_mem s hs).2, hs.1], by linarith [(hq_mem s hs).1, hs.2]⟩
  exact ((continuous_mulVec_uncurry.comp_continuousOn (hA.prodMk hx0)).add
    (continuous_mulVec_uncurry.comp_continuousOn (hB.prodMk hx_del))).add hf

private lemma continuousOn_delayRHS_Ici {d : ℕ} {τ : ℝ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {q : ℝ → ℝ} {f x : ℝ → Fin d → ℝ} (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Ici 0)) (hx : ContinuousOn x (Ici (-τ))) :
    ContinuousOn (delayRHS A B q f x) (Ici 0) := fun t ht ↦ by
  have hc := continuousOn_delayRHS_Icc (T := t + 1) hτ
    (hA.mono Icc_subset_Ici_self) (hB.mono Icc_subset_Ici_self)
    (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq_mem s hs.1)
    (hf.mono Icc_subset_Ici_self) (hx.mono Icc_subset_Ici_self) t ⟨ht, by linarith⟩
  rwa [show Icc (0 : ℝ) (t + 1) = Ici 0 ∩ Iic (t + 1) from rfl,
    continuousWithinAt_inter (Iic_mem_nhds (by linarith))] at hc

/-- Volterra integral characterization of `IsForcedDelayFDESolution` on $[-\tau, \infty)$. -/
theorem isForcedDelayFDESolution_iff_volterra {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ x : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Ici 0)) :
    IsForcedDelayFDESolution α τ A B q f φ x ↔
      ContinuousOn x (Ici (-τ)) ∧ (∀ s ∈ Icc (-τ) 0, x s = φ s) ∧
        ∀ t ≥ 0, x t = φ 0 + vecRlIntegral α
          (fun s ↦ (A s) *ᵥ (x s) + (B s) *ᵥ (x (s - q s)) + f s) t := by
  refine ⟨fun ⟨hx, hinit, hode⟩ ↦ ⟨hx, hinit, ?_⟩, fun ⟨hx, hinit, hvol⟩ ↦ ⟨hx, hinit, ?_⟩⟩
  · have hrhs := continuousOn_delayRHS_Ici hτ hA hB hq hq_mem hf hx
    have hx0 : ContinuousOn x (Ici 0) := hx.mono (Ici_subset_Ici.mpr (by linarith))
    have hvol := (hasVecCaputoDerivAt_Ioi_iff_volterra hα0 hα1 hx0 hrhs).mp
      fun t ht ↦ (hasVecCaputoDerivAt_iff_vecCaputoDifferentiableAt_and_eq ht.le).mpr (hode t ht)
    rwa [hinit 0 ⟨by linarith, le_rfl⟩] at hvol
  · have hrhs := continuousOn_delayRHS_Ici hτ hA hB hq hq_mem hf hx
    have hx0 : ContinuousOn x (Ici 0) := hx.mono (Ici_subset_Ici.mpr (by linarith))
    have h0 : x 0 = φ 0 := hinit 0 ⟨by linarith, le_rfl⟩
    exact fun t ht ↦ (hasVecCaputoDerivAt_iff_vecCaputoDifferentiableAt_and_eq ht.le).mp
      ((hasVecCaputoDerivAt_Ioi_iff_volterra hα0 hα1 hx0 hrhs).mpr (h0.symm ▸ hvol) t ht)

private lemma continuousOn_glue {E : Type*} [TopologicalSpace E] {a : ℝ} {s₁ s₂ : Set ℝ}
    {g : ℝ → E} (ha₁ : a ∈ s₁) (ha₂ : a ∈ s₂) (hs₁ : s₁ ⊆ Iic a) (hs₂ : s₂ ⊆ Ici a)
    (hg₁ : ContinuousOn g s₁) (hg₂ : ContinuousOn g s₂) :
    ContinuousOn g (s₁ ∪ s₂) := fun t ht ↦ by
  rw [continuousWithinAt_union]; refine ⟨?_, ?_⟩
  · by_cases ht₁ : t ∈ s₁
    · exact hg₁ t ht₁
    · have hat : a < t := lt_of_le_of_ne (hs₂ (ht.resolve_left ht₁)) fun h ↦ ht₁ (h ▸ ha₁)
      have hempty : Ioi a ∩ s₁ = ∅ := Set.eq_empty_of_forall_notMem
        fun _ ⟨hu₁, hu₂⟩ ↦ not_lt_of_ge (hs₁ hu₂) hu₁
      have hbot : 𝓝[s₁] t = ⊥ := by
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hat)), hempty,
          nhdsWithin_empty]
      simp [ContinuousWithinAt, hbot]
  · by_cases ht₂ : t ∈ s₂
    · exact hg₂ t ht₂
    · have hta : t < a := lt_of_le_of_ne (hs₁ (ht.resolve_right ht₂)) fun h ↦ ht₂ (h.symm ▸ ha₂)
      have hempty : Iio a ∩ s₂ = ∅ := Set.eq_empty_of_forall_notMem
        fun _ ⟨hu₁, hu₂⟩ ↦ not_lt_of_ge (hs₂ hu₂) hu₁
      have hbot : 𝓝[s₂] t = ⊥ := by
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hta)), hempty,
          nhdsWithin_empty]
      simp [ContinuousWithinAt, hbot]

private def matAbsSum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, |M i j|

private lemma l1Norm_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    l1Norm (M *ᵥ v) ≤ matAbsSum M * l1Norm v := by
  rw [l1Norm_def, matAbsSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_l1Norm v j) (abs_nonneg _)

private lemma rlIntegral_sum_fin {d : ℕ} {α t : ℝ} {f : Fin d → ℝ → ℝ} (hα : 0 < α)
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 t)) :
    rlIntegral α (fun u ↦ ∑ i : Fin d, f i u) t = ∑ i : Fin d, rlIntegral α (f i) t := by
  have hmain : ∀ s : Finset (Fin d), ContinuousOn (fun u ↦ ∑ i ∈ s, f i u) (Icc 0 t) ∧
      rlIntegral α (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, rlIntegral α (f i) t := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨continuousOn_const, by simp⟩
    | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact ⟨(hf i).add ih.1, by rw [rlIntegral_add_of_continuousOn hα (hf i) ih.1, ih.2]⟩
  exact (hmain Finset.univ).2

private lemma l1Norm_vecRlIntegral_le {d : ℕ} {α t : ℝ} {g : ℝ → Fin d → ℝ} (hα : 0 < α)
    (hg : ContinuousOn g (Icc 0 t)) :
    l1Norm (vecRlIntegral α g t) ≤ rlIntegral α (fun u ↦ l1Norm (g u)) t := by
  have hcoord : ∀ i : Fin d, |rlIntegral α (fun u ↦ g u i) t| ≤
      rlIntegral α (fun u ↦ |g u i|) t := fun i ↦ by
    have hgi := (continuous_apply i).comp_continuousOn hg
    rw [abs_le]
    refine ⟨?_, rlIntegral_mono_of_continuousOn hα hgi hgi.abs fun _ _ ↦ le_abs_self _⟩
    rw [← rlIntegral_neg]
    exact rlIntegral_mono_of_continuousOn hα hgi.abs.neg hgi fun _ _ ↦ neg_abs_le _
  rw [l1Norm_def]
  exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq
    (rlIntegral_sum_fin hα fun i ↦ ((continuous_apply i).comp_continuousOn hg).abs).symm

private noncomputable def picardOp {d : ℕ} (α τ : ℝ) (A B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : ℝ → ℝ) (f φ x : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  if t < -τ then φ (-τ)
  else if t ≤ 0 then φ t
  else φ 0 + vecRlIntegral α (delayRHS A B q f x) t

private lemma picardOp_of_lt_neg {d : ℕ} {α τ s : ℝ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {q : ℝ → ℝ} {f φ x : ℝ → Fin d → ℝ} (hs : s < -τ) :
    picardOp α τ A B q f φ x s = φ (-τ) := by simp [picardOp, hs]

private lemma picardOp_of_mem_Icc {d : ℕ} {α τ s : ℝ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {q : ℝ → ℝ} {f φ x : ℝ → Fin d → ℝ} (hs : s ∈ Icc (-τ) 0) :
    picardOp α τ A B q f φ x s = φ s := by simp [picardOp, not_lt.mpr hs.1, hs.2]

private lemma picardOp_of_nonneg {d : ℕ} {α τ t : ℝ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {q : ℝ → ℝ} {f φ x : ℝ → Fin d → ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    picardOp α τ A B q f φ x t = φ 0 + vecRlIntegral α (delayRHS A B q f x) t := by
  have hnl : ¬ t < -τ := not_lt.mpr (by linarith)
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [picardOp, hnl]
  · simp [picardOp, hnl, not_le.mpr hpos]

private lemma continuousOn_ext_Iic {d : ℕ} {τ T : ℝ} {φ y : ℝ → Fin d → ℝ} (hτ : 0 ≤ τ)
    (hT : 0 ≤ T) (hy0 : y (-τ) = φ (-τ)) (hy : ContinuousOn y (Icc (-τ) T)) :
    ContinuousOn (fun s ↦ if s < -τ then φ (-τ) else y s) (Iic T) := by
  let g : ℝ → Fin d → ℝ := fun s ↦ if s < -τ then φ (-τ) else y s
  have hc1 : ContinuousOn g (Iic (-τ)) := (continuousOn_const (c := φ (-τ))).congr fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hlt | rfl
    · simp [g, hlt]
    · simp [g, hy0]
  have hc2 : ContinuousOn g (Icc (-τ) T) := hy.congr fun s hs ↦ by simp [g, not_lt.mpr hs.1]
  have hunion : Iic (-τ) ∪ Icc (-τ) T = Iic T := by
    ext s; simp only [mem_union, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) And.right,
      fun h ↦ (le_total s (-τ)).imp id fun h' ↦ ⟨h', h⟩⟩
  exact hunion ▸ continuousOn_glue le_rfl ⟨le_rfl, by linarith⟩ Subset.rfl
    (fun _ hs ↦ hs.1) hc1 hc2

private lemma continuousOn_picardOp {d : ℕ} {α τ T : ℝ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {q : ℝ → ℝ} {f φ x : ℝ → Fin d → ℝ} (hα0 : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hq : ContinuousOn q (Icc 0 T)) (hq_mem : ∀ s ∈ Icc 0 T, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Icc 0 T)) (hφ : ContinuousOn φ (Icc (-τ) 0))
    (hx : ContinuousOn x (Iic T)) :
    ContinuousOn (picardOp α τ A B q f φ x) (Iic T) := by
  have hc12 : ContinuousOn (picardOp α τ A B q f φ x) (Iic 0) :=
    (continuousOn_ext_Iic hτ le_rfl rfl hφ).congr fun s hs ↦ by
      rcases lt_or_ge s (-τ) with hlt | hge
      · simp [picardOp_of_lt_neg hlt, hlt]
      · simp [picardOp_of_mem_Icc ⟨hge, hs⟩, not_lt.mpr hge]
  have hrhs := continuousOn_delayRHS_Icc hτ hA hB hq hq_mem hf (hx.mono fun _ hs ↦ hs.2)
  have hc3 : ContinuousOn (picardOp α τ A B q f φ x) (Icc 0 T) :=
    (continuousOn_const.add <| continuousOn_pi.mpr fun i ↦
      continuousOn_rlIntegral hα0 hT ((continuous_apply i).comp_continuousOn hrhs)).congr
      fun _ ht ↦ picardOp_of_nonneg hτ ht.1
  have hunion2 : Iic 0 ∪ Icc 0 T = Iic T := by
    ext s; simp only [mem_union, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) And.right,
      fun h ↦ (le_total s 0).imp id fun h' ↦ ⟨h', h⟩⟩
  exact hunion2 ▸ continuousOn_glue le_rfl ⟨le_rfl, hT⟩ Subset.rfl (fun _ hs ↦ hs.1) hc12 hc3

private lemma picardOp_iterate_bound {d : ℕ} {α τ T L C : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ y z : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hL0 : 0 ≤ L) (hC0 : 0 ≤ C)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hq : ContinuousOn q (Icc 0 T)) (hq_mem : ∀ s ∈ Icc 0 T, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Icc 0 T)) (hφ : ContinuousOn φ (Icc (-τ) 0))
    (hL : ∀ s ∈ Icc 0 T, matAbsSum (A s) + matAbsSum (B s) ≤ L)
    (hy : ContinuousOn y (Iic T)) (hz : ContinuousOn z (Iic T))
    (hyz0 : ∀ s ≤ 0, y s = z s) (hyzC : ∀ t ∈ Icc 0 T, l1Norm (y t - z t) ≤ C) (n : ℕ) :
    ContinuousOn ((picardOp α τ A B q f φ)^[n] y) (Iic T) ∧
      ContinuousOn ((picardOp α τ A B q f φ)^[n] z) (Iic T) ∧
      (∀ s ≤ 0, (picardOp α τ A B q f φ)^[n] y s = (picardOp α τ A B q f φ)^[n] z s) ∧
      ∀ t ∈ Icc 0 T,
        l1Norm ((picardOp α τ A B q f φ)^[n] y t - (picardOp α τ A B q f φ)^[n] z t) ≤
          C * ((L * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1)) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.cast_zero, mul_zero, zero_add,
      Real.Gamma_one, div_one, mul_one]
    exact ⟨hy, hz, hyz0, hyzC⟩
  | succ n ih =>
    obtain ⟨hyn, hzn, heq0, hbnd⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hPyn := continuousOn_picardOp hα0 hτ hT hA hB hq hq_mem hf hφ hyn
    have hPzn := continuousOn_picardOp hα0 hτ hT hA hB hq hq_mem hf hφ hzn
    have hPeq0 : ∀ s ≤ 0, picardOp α τ A B q f φ ((picardOp α τ A B q f φ)^[n] y) s =
        picardOp α τ A B q f φ ((picardOp α τ A B q f φ)^[n] z) s := fun s hs ↦ by
      rcases lt_or_ge s (-τ) with hlt | hge
      · rw [picardOp_of_lt_neg hlt, picardOp_of_lt_neg hlt]
      · rw [picardOp_of_mem_Icc ⟨hge, hs⟩, picardOp_of_mem_Icc ⟨hge, hs⟩]
    refine ⟨hPyn, hPzn, hPeq0, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hPeq0 0 le_rfl, sub_self, l1Norm_zero]
      exact mul_nonneg hC0 (div_nonneg (pow_nonneg (mul_nonneg hL0 (Real.rpow_nonneg le_rfl _)) _)
        (Real.Gamma_pos_of_pos (by positivity)).le)
    · have hrhs_y := continuousOn_delayRHS_Icc hτ hA hB hq hq_mem hf (hyn.mono fun _ hs ↦ hs.2)
      have hrhs_z := continuousOn_delayRHS_Icc hτ hA hB hq hq_mem hf (hzn.mono fun _ hs ↦ hs.2)
      let yn := (picardOp α τ A B q f φ)^[n] y
      let zn := (picardOp α τ A B q f φ)^[n] z
      let Δg := delayRHS A B q f yn - delayRHS A B q f zn
      have hΔg_cont : ContinuousOn Δg (Icc 0 t) :=
        (hrhs_y.sub hrhs_z).mono (Icc_subset_Icc_right ht.2)
      have hdiff_eq : picardOp α τ A B q f φ yn t - picardOp α τ A B q f φ zn t =
          vecRlIntegral α Δg t := by
        rw [picardOp_of_nonneg hτ ht.1, picardOp_of_nonneg hτ ht.1, add_sub_add_left_eq_sub]
        ext i; exact (rlIntegral_sub_of_continuousOn hα0
          ((continuous_apply i).comp_continuousOn (hrhs_y.mono (Icc_subset_Icc_right ht.2)))
          ((continuous_apply i).comp_continuousOn (hrhs_z.mono (Icc_subset_Icc_right ht.2)))).symm
      have hGn_pos : 0 < Real.Gamma (α * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      let K : ℝ := C * L ^ (n + 1) / Real.Gamma (α * (n : ℝ) + 1)
      have hΔg_le : ∀ s ∈ Ioo 0 t, l1Norm (Δg s) ≤ K * s ^ (α * (n : ℝ)) := fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have h_eq : Δg s = (A s) *ᵥ (yn s - zn s) + (B s) *ᵥ (yn (s - q s) - zn (s - q s)) := by
          ext i; simp only [Δg, Pi.sub_apply, Pi.add_apply, delayRHS, Matrix.mulVec_sub]; ring
        have hLs_nn : 0 ≤ L * s ^ α := mul_nonneg hL0 (Real.rpow_nonneg hs.1.le _)
        have hdel_le : l1Norm (yn (s - q s) - zn (s - q s)) ≤
            C * ((L * s ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1)) := by
          rcases le_or_gt (s - q s) 0 with hle | hgt
          · have heq_sq : yn (s - q s) = zn (s - q s) := heq0 _ hle
            rw [heq_sq, sub_self, l1Norm_zero]
            exact mul_nonneg hC0 (div_nonneg (pow_nonneg hLs_nn _) hGn_pos.le)
          · have hsq_le : s - q s ≤ s := sub_le_self s (hq_mem s hsT).1
            exact (hbnd (s - q s) ⟨hgt.le, hsq_le.trans hsT.2⟩).trans <| mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (pow_le_pow_left₀
                (mul_nonneg hL0 (Real.rpow_nonneg hgt.le _))
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hgt.le hsq_le hα0.le) hL0) n)
                hGn_pos.le) hC0
        have hcur_le : l1Norm (yn s - zn s) ≤
            C * ((L * s ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1)) := hbnd s hsT
        have hA0 : 0 ≤ matAbsSum (A s) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hB0 : 0 ≤ matAbsSum (B s) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        rw [h_eq]
        calc l1Norm ((A s) *ᵥ (yn s - zn s) + (B s) *ᵥ (yn (s - q s) - zn (s - q s)))
            ≤ matAbsSum (A s) * l1Norm (yn s - zn s) +
                matAbsSum (B s) * l1Norm (yn (s - q s) - zn (s - q s)) :=
              (l1Norm_add_le _ _).trans (add_le_add (l1Norm_mulVec_le _ _) (l1Norm_mulVec_le _ _))
          _ ≤ (matAbsSum (A s) + matAbsSum (B s)) *
                (C * ((L * s ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1))) := by nlinarith
          _ ≤ L * (C * ((L * s ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right (hL s hsT)
                (mul_nonneg hC0 (div_nonneg (pow_nonneg hLs_nn _) hGn_pos.le))
          _ = K * s ^ (α * (n : ℝ)) := by
              dsimp only [K]; rw [mul_pow, ← Real.rpow_natCast (s ^ α) n, ← Real.rpow_mul hs.1.le]
              ring
      have hmon_cont : ContinuousOn (fun s : ℝ ↦ K * s ^ (α * (n : ℝ))) (Icc 0 t) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
      change l1Norm (picardOp α τ A B q f φ yn t - picardOp α τ A B q f φ zn t) ≤ _
      rw [hdiff_eq]
      calc l1Norm (vecRlIntegral α Δg t)
          ≤ rlIntegral α (fun s ↦ l1Norm (Δg s)) t := l1Norm_vecRlIntegral_le hα0 hΔg_cont
        _ ≤ rlIntegral α (fun s ↦ K * s ^ (α * (n : ℝ))) t :=
            rlIntegral_mono_of_continuousOn hα0 (continuous_l1Norm.comp_continuousOn hΔg_cont)
              hmon_cont hΔg_le
        _ = K * rlIntegral α (fun s ↦ s ^ (α * (n : ℝ))) t := rlIntegral_const_mul α K _ t
        _ = C * ((L * t ^ α) ^ (n + 1) / Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1)) := by
            rw [rlIntegral_rpow hα0 (by linarith [mul_nonneg hα0.le (Nat.cast_nonneg n)]) ht0]
            dsimp only [K]
            have hGnext : 0 < Real.Gamma (α * ((n + 1 : ℕ) : ℝ) + 1) :=
              Real.Gamma_pos_of_pos (by positivity)
            have hexp1 : α + α * (n : ℝ) = α * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
            have hexp2 : (L * t ^ α) ^ (n + 1) = L ^ (n + 1) * t ^ (α * ((n + 1 : ℕ) : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast (t ^ α) (n + 1), ← Real.rpow_mul ht0.le]
            rw [hexp1, hexp2]; field_simp [hGn_pos.ne', hGnext.ne']

private lemma picardOp_iterate_fixed {d : ℕ} {τ T α : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ y : ℝ → Fin d → ℝ}
    (hτ : 0 ≤ τ) (hq_mem : ∀ s ∈ Icc 0 T, q s ∈ Icc 0 τ)
    (hy_fix : ∀ s ≤ T, picardOp α τ A B q f φ y s = y s) (n : ℕ) :
    ∀ s ≤ T, (picardOp α τ A B q f φ)^[n] y s = y s := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
    intro s hs; rw [Function.iterate_succ_apply', ← hy_fix s hs]
    rcases lt_or_ge s (-τ) with hlt | hge
    · rw [picardOp_of_lt_neg hlt, picardOp_of_lt_neg hlt]
    · rcases le_or_gt s 0 with hs0 | hs0
      · rw [picardOp_of_mem_Icc ⟨hge, hs0⟩, picardOp_of_mem_Icc ⟨hge, hs0⟩]
      · rw [picardOp_of_nonneg hτ hs0.le, picardOp_of_nonneg hτ hs0.le]
        congr 1; ext i; refine rlIntegral_congr fun u hu ↦ ?_
        have huT : u ≤ T := hu.2.le.trans hs
        have huqT : u - q u ≤ T := by linarith [(hq_mem u ⟨hu.1.le, huT⟩).1, huT]
        simp [delayRHS, ih u huT, ih (u - q u) huqT]

private lemma unique_local_picard_fixedPoint {d : ℕ} {α τ T : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ y₁ y₂ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hq : ContinuousOn q (Icc 0 T)) (hq_mem : ∀ s ∈ Icc 0 T, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Icc 0 T)) (hφ : ContinuousOn φ (Icc (-τ) 0))
    (hy₁ : ContinuousOn y₁ (Iic T)) (hy₂ : ContinuousOn y₂ (Iic T))
    (hfix₁ : ∀ s ≤ T, picardOp α τ A B q f φ y₁ s = y₁ s)
    (hfix₂ : ∀ s ≤ T, picardOp α τ A B q f φ y₂ s = y₂ s) :
    ∀ s ≤ T, y₁ s = y₂ s := fun t ht ↦ by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [← hfix₁ t ht, ← hfix₂ t ht]
    rcases lt_or_ge t (-τ) with hlt | hge
    · rw [picardOp_of_lt_neg hlt, picardOp_of_lt_neg hlt]
    · rw [picardOp_of_mem_Icc ⟨hge, ht0⟩, picardOp_of_mem_Icc ⟨hge, ht0⟩]
  · have hm : Continuous (matAbsSum (d := d)) := by unfold matAbsSum; fun_prop
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hm.comp_continuousOn hA).add (hm.comp_continuousOn hB))
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, hT⟩)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_l1Norm.comp_continuousOn ((hy₁.sub hy₂).mono fun _ hs ↦ hs.2))
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)
    have hbnd_n : ∀ n : ℕ, l1Norm (y₁ t - y₂ t) ≤
        C * ((L * T ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1)) := fun n ↦ by
      have hiter := (picardOp_iterate_bound hα0 hτ hT hL0 hC0 hA hB hq hq_mem hf hφ
        (fun s hs ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL s hs))
        hy₁ hy₂ (fun s hs ↦ by
          rw [← hfix₁ s (hs.trans hT), ← hfix₂ s (hs.trans hT)]
          rcases lt_or_ge s (-τ) with hlt | hge
          · rw [picardOp_of_lt_neg hlt, picardOp_of_lt_neg hlt]
          · rw [picardOp_of_mem_Icc ⟨hge, hs⟩, picardOp_of_mem_Icc ⟨hge, hs⟩])
        (fun s hs ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC s hs))
        n).2.2.2 t ⟨ht0.le, ht⟩
      rw [picardOp_iterate_fixed hτ hq_mem hfix₁ n t ht,
        picardOp_iterate_fixed hτ hq_mem hfix₂ n t ht] at hiter
      exact hiter.trans <| mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀
          (mul_nonneg hL0 (Real.rpow_nonneg ht0.le _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht hα0.le) hL0) n)
          (Real.Gamma_pos_of_pos (by positivity)).le) hC0
    have hlim : Tendsto (fun n : ℕ ↦ C * ((L * T ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using
        (Real.hasSum_mittagLeffler hα0 1 (L * T ^ α)).summable.tendsto_atTop_zero.const_mul C
    exact sub_eq_zero.mp (l1Norm_eq_zero_iff.mp
      (le_antisymm (ge_of_tendsto' hlim hbnd_n) (l1Norm_nonneg _)))

private lemma continuousOn_x0 {d : ℕ} {τ T : ℝ} {φ : ℝ → Fin d → ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ContinuousOn (fun s ↦ if s < -τ then φ (-τ) else if s ≤ 0 then φ s else φ 0) (Iic T) := by
  have hc12 := continuousOn_ext_Iic hτ le_rfl rfl hφ
  have hunion : Iic 0 ∪ Icc 0 T = Iic T := by
    ext s; simp only [mem_union, mem_Iic, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) And.right,
      fun h ↦ (le_total s 0).imp id fun h' ↦ ⟨h', h⟩⟩
  refine hunion ▸ continuousOn_glue le_rfl ⟨le_rfl, hT⟩ Subset.rfl (fun _ hs ↦ hs.1)
    (hc12.congr fun s hs ↦ ?_) ((continuousOn_const (c := φ 0)).congr fun s hs ↦ ?_)
  · have hs0 : s ≤ 0 := hs
    rcases lt_or_ge s (-τ) with hlt | hge
    · simp [hlt]
    · simp [not_lt.mpr hge, hs0]
  · have hnl : ¬ s < -τ := not_lt.mpr (by linarith [hs.1])
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · simp [hnl]
    · simp [hnl, not_le.mpr hpos]

private lemma exists_local_picard_fixedPoint {d : ℕ} {α τ T : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hτ : 0 ≤ τ) (hT : 0 < T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hq : ContinuousOn q (Icc 0 T)) (hq_mem : ∀ s ∈ Icc 0 T, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Icc 0 T)) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ x : ℝ → Fin d → ℝ, ContinuousOn x (Iic T) ∧
      ∀ t ≤ T, picardOp α τ A B q f φ x t = x t := by
  let P := picardOp α τ A B q f φ
  let x₀ : ℝ → Fin d → ℝ := fun t ↦ if t < -τ then φ (-τ) else if t ≤ 0 then φ t else φ 0
  have hx₀_cont : ContinuousOn x₀ (Iic T) := continuousOn_x0 hτ hT.le hφ
  have hx₁_cont := continuousOn_picardOp hα0 hτ hT.le hA hB hq hq_mem hf hφ hx₀_cont
  have hx01_eq : ∀ s ≤ 0, P x₀ s = x₀ s := fun s hs ↦ by
    rcases lt_or_ge s (-τ) with hlt | hge
    · simp [P, picardOp_of_lt_neg hlt, x₀, hlt]
    · simp [P, picardOp_of_mem_Icc ⟨hge, hs⟩, x₀, not_lt.mpr hge, hs]
  have hm : Continuous (matAbsSum (d := d)) := by unfold matAbsSum; fun_prop
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hm.comp_continuousOn hA).add (hm.comp_continuousOn hB))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, hT.le⟩)
  have hLT0 : 0 ≤ L * T ^ α := mul_nonneg hL0 (Real.rpow_nonneg hT.le _)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_l1Norm.comp_continuousOn ((hx₁_cont.sub hx₀_cont).mono fun _ hs ↦ hs.2))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT.le⟩)
  let seq : ℕ → ℝ → Fin d → ℝ := fun n ↦ P^[n] x₀
  let b : ℕ → ℝ := fun n ↦ C * ((L * T ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1))
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n ↦
    mul_nonneg hC0 (div_nonneg (pow_nonneg hLT0 _) (Real.Gamma_pos_of_pos (by positivity)).le)
  have hb_sum : Summable b :=
    (Real.hasSum_mittagLeffler hα0 1 (L * T ^ α)).summable.mul_left C
  have hseq_step : ∀ n, ContinuousOn (seq n) (Iic T) ∧
      ∀ t ≤ T, l1Norm (seq (n + 1) t - seq n t) ≤ b n := fun n ↦ by
    have hiter := picardOp_iterate_bound hα0 hτ hT.le hL0 hC0 hA hB hq hq_mem hf hφ
      (fun s hs ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL s hs))
      hx₁_cont hx₀_cont hx01_eq
      (fun s hs ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC s hs)) n
    refine ⟨hiter.2.1, fun t ht ↦ ?_⟩
    rw [show seq (n + 1) = P^[n] (P x₀) by simp [seq, Function.iterate_succ_apply]]
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hiter.2.2.1 t ht0, sub_self, l1Norm_zero]; exact hb_nonneg n
    · exact (hiter.2.2.2 t ⟨ht0.le, ht⟩).trans <| mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀
          (mul_nonneg hL0 (Real.rpow_nonneg ht0.le _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht hα0.le) hL0) n)
          (Real.Gamma_pos_of_pos (by positivity)).le) hC0
  let xLim : ℝ → Fin d → ℝ := fun t i ↦
    if t ≤ T then seq 0 t i + ∑' n : ℕ, (seq (n + 1) t i - seq n t i) else φ 0 i
  have hsum_coord : ∀ t ≤ T, ∀ i : Fin d,
      Summable (fun n ↦ seq (n + 1) t i - seq n t i) := fun t ht i ↦
    Summable.of_norm_bounded hb_sum fun n ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_apply_le_l1Norm (seq (n + 1) t - seq n t) i).trans ((hseq_step n).2 t ht)
  have htail_err : ∀ N : ℕ, ∀ t ≤ T, ∀ i : Fin d,
      |xLim t i - seq N t i| ≤ ∑' k : ℕ, b (k + N) := fun N t ht i ↦ by
    have htele : seq 0 t i + (∑ k ∈ Finset.range N, (seq (k + 1) t i - seq k t i)) = seq N t i := by
      rw [Finset.sum_range_sub (fun k ↦ seq k t i) N]; ring
    have hsplit := (Summable.sum_add_tsum_nat_add N (hsum_coord t ht i)).symm
    have hdiff : xLim t i - seq N t i = ∑' k : ℕ, (seq (k + N + 1) t i - seq (k + N) t i) := by
      simp only [xLim, ht, ↓reduceIte]; linarith
    rw [hdiff, ← Real.norm_eq_abs]
    have hsum_shift : Summable (fun k ↦ b (k + N)) := hb_sum.comp_injective (add_left_injective N)
    have hsum_shift_i : Summable (fun k ↦ ‖seq (k + N + 1) t i - seq (k + N) t i‖) :=
      (hsum_coord t ht i).norm.comp_injective (add_left_injective N)
    exact (norm_tsum_le_tsum_norm hsum_shift_i).trans
      (Summable.tsum_le_tsum (fun k ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_apply_le_l1Norm (seq (k + N + 1) t - seq (k + N) t) i).trans
          ((hseq_step (k + N)).2 t ht)) hsum_shift_i hsum_shift)
  have htail_zero : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, b (k + N)) atTop (𝓝 0) := by
    have heq : ∀ N : ℕ, (∑' k : ℕ, b (k + N)) = (∑' k : ℕ, b k) - ∑ k ∈ Finset.range N, b k :=
      fun N ↦ eq_sub_of_add_eq' (Summable.sum_add_tsum_nat_add N hb_sum)
    simp_rw [heq]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, b k)).sub
      hb_sum.hasSum.tendsto_sum_nat
  have hunif : TendstoUniformlyOn seq xLim atTop (Iic T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [htail_zero.eventually (gt_mem_nhds hε)] with N hN t ht
    refine (dist_pi_lt_iff hε).mpr fun i ↦ ?_
    rw [Real.dist_eq]; exact (htail_err N t ht i).trans_lt hN
  have hxLim_cont : ContinuousOn xLim (Iic T) :=
    hunif.continuousOn ((Eventually.of_forall fun n ↦ (hseq_step n).1).frequently)
  have hseq_succ : ∀ n, seq (n + 1) = P (seq n) :=
    fun n ↦ Function.iterate_succ_apply' P n x₀
  refine ⟨xLim, hxLim_cont, fun t ht ↦ ?_⟩
  rcases lt_or_ge t (-τ) with hlt | hge
  · have hlim1 := (hunif.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
    have hconst : ∀ n, seq (n + 1) t = φ (-τ) := fun n ↦ by
      rw [hseq_succ n]; exact picardOp_of_lt_neg hlt
    simp_rw [Function.comp_def, hconst] at hlim1
    rw [picardOp_of_lt_neg hlt, tendsto_nhds_unique hlim1 tendsto_const_nhds]
  · rcases le_or_gt t 0 with ht0 | ht0
    · have hlim1 := (hunif.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
      have hconst : ∀ n, seq (n + 1) t = φ t := fun n ↦ by
        rw [hseq_succ n]; exact picardOp_of_mem_Icc ⟨hge, ht0⟩
      simp_rw [Function.comp_def, hconst] at hlim1
      rw [picardOp_of_mem_Icc ⟨hge, ht0⟩, tendsto_nhds_unique hlim1 tendsto_const_nhds]
    · ext i
      have hlim_lhs : Tendsto (fun n ↦ P (seq n) t i) atTop (𝓝 (xLim t i)) := by
        have h1 : Tendsto (fun n ↦ seq (n + 1) t i) atTop (𝓝 (xLim t i)) := by
          simpa [Function.comp_def] using ((continuous_apply i).tendsto _).comp
            ((hunif.tendsto_at ht).comp (tendsto_add_atTop_nat 1))
        simpa [hseq_succ] using h1
      have hlim_rhs : Tendsto (fun n ↦ P (seq n) t i) atTop (𝓝 (P xLim t i)) := by
        simp only [P, picardOp_of_nonneg hτ ht0.le, Pi.add_apply, vecRlIntegral_apply]
        suffices Tendsto (fun n ↦ rlIntegral α (fun s ↦ delayRHS A B q f (seq n) s i) t -
            rlIntegral α (fun s ↦ delayRHS A B q f xLim s i) t) atTop (𝓝 0) by
          simpa using tendsto_const_nhds.add (this.add_const
            (rlIntegral α (fun s ↦ delayRHS A B q f xLim s i) t))
        have hzero_maj : Tendsto (fun n : ℕ ↦
            (L * (d : ℝ) * ∑' k : ℕ, b (k + n)) * t ^ α / Real.Gamma (α + 1)) atTop (𝓝 0) := by
          simpa using ((htail_zero.const_mul (L * (d : ℝ))).mul_const (t ^ α)).div_const
            (Real.Gamma (α + 1))
        refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) hzero_maj
        have hc_n : ContinuousOn (fun s ↦ delayRHS A B q f (seq n) s i) (Icc 0 t) :=
          ((continuous_apply i).comp_continuousOn
            (continuousOn_delayRHS_Icc hτ hA hB hq hq_mem hf
              ((hseq_step n).1.mono fun _ hs ↦ hs.2))).mono (Icc_subset_Icc_right ht)
        have hc_lim : ContinuousOn (fun s ↦ delayRHS A B q f xLim s i) (Icc 0 t) :=
          ((continuous_apply i).comp_continuousOn
            (continuousOn_delayRHS_Icc hτ hA hB hq hq_mem hf
              (hxLim_cont.mono fun _ hs ↦ hs.2))).mono (Icc_subset_Icc_right ht)
        rw [Real.norm_eq_abs, ← rlIntegral_sub_of_continuousOn hα0 hc_n hc_lim]
        refine abs_rlIntegral_le hα0 ht0.le fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht⟩
        have hsq_le : s - q s ≤ T := by linarith [(hq_mem s hsT).1, hsT.2]
        have h_err : ∀ u ≤ T, l1Norm (seq n u - xLim u) ≤ (d : ℝ) * ∑' k : ℕ, b (k + n) :=
          fun u hu ↦ by
            rw [l1Norm_def]
            refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ ∑' k : ℕ, b (k + n))
              fun j _ ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
            rw [Pi.sub_apply, abs_sub_comm]; exact htail_err n u hu j
        have hdiff_s : delayRHS A B q f (seq n) s - delayRHS A B q f xLim s =
            (A s) *ᵥ (seq n s - xLim s) + (B s) *ᵥ (seq n (s - q s) - xLim (s - q s)) := by
          ext j; simp only [delayRHS, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]; ring
        have hL_s : matAbsSum (A s) + matAbsSum (B s) ≤ L :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL s hsT)
        have hA0 : 0 ≤ matAbsSum (A s) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hB0 : 0 ≤ matAbsSum (B s) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        let E : ℝ := (d : ℝ) * ∑' k : ℕ, b (k + n)
        have hE0 : 0 ≤ E := mul_nonneg (Nat.cast_nonneg d)
          (tsum_nonneg fun k ↦ hb_nonneg (k + n))
        have h1 : l1Norm (seq n s - xLim s) ≤ E := h_err s hsT.2
        have h2 : l1Norm (seq n (s - q s) - xLim (s - q s)) ≤ E := h_err (s - q s) hsq_le
        calc |delayRHS A B q f (seq n) s i - delayRHS A B q f xLim s i|
            = |(delayRHS A B q f (seq n) s - delayRHS A B q f xLim s) i| := rfl
          _ ≤ l1Norm (delayRHS A B q f (seq n) s - delayRHS A B q f xLim s) :=
              abs_apply_le_l1Norm _ i
          _ ≤ matAbsSum (A s) * l1Norm (seq n s - xLim s) +
                matAbsSum (B s) * l1Norm (seq n (s - q s) - xLim (s - q s)) := by
              rw [hdiff_s]; exact (l1Norm_add_le _ _).trans
                (add_le_add (l1Norm_mulVec_le _ _) (l1Norm_mulVec_le _ _))
          _ ≤ (matAbsSum (A s) + matAbsSum (B s)) * E := by nlinarith
          _ ≤ L * E := mul_le_mul_of_nonneg_right hL_s hE0
          _ = L * (d : ℝ) * ∑' k : ℕ, b (k + n) := by dsimp only [E]; ring
      exact tendsto_nhds_unique hlim_rhs hlim_lhs

private lemma ext_is_local_fixedPoint {d : ℕ} {α τ T : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ x : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Ici 0)) (hx : IsForcedDelayFDESolution α τ A B q f φ x) :
    ContinuousOn (fun s ↦ if s < -τ then φ (-τ) else x s) (Iic T) ∧
      ∀ s ≤ T, picardOp α τ A B q f φ (fun u ↦ if u < -τ then φ (-τ) else x u) s =
        (if s < -τ then φ (-τ) else x s) := by
  obtain ⟨hcx, hinit, hvol⟩ :=
    (isForcedDelayFDESolution_iff_volterra hα0 hα1 hτ hA hB hq hq_mem hf).mp hx
  refine ⟨continuousOn_ext_Iic hτ hT (hinit (-τ) ⟨le_rfl, by linarith⟩)
    (hcx.mono Icc_subset_Ici_self), fun s hs ↦ ?_⟩
  rcases lt_or_ge s (-τ) with hlt | hge
  · simp [picardOp_of_lt_neg hlt, hlt]
  · rcases le_or_gt s 0 with hs0 | hs0
    · simp [picardOp_of_mem_Icc ⟨hge, hs0⟩, not_lt.mpr hge, hinit s ⟨hge, hs0⟩]
    · rw [picardOp_of_nonneg hτ hs0.le]
      simp only [not_lt.mpr hge, ↓reduceIte]
      rw [hvol s hs0.le]
      congr 1; ext i; refine rlIntegral_congr fun u hu ↦ ?_
      have hu_ge : ¬ u < -τ := not_lt.mpr (by linarith [hu.1])
      have huq_ge : ¬ u - q u < -τ := not_lt.mpr (by linarith [(hq_mem u hu.1.le).2, hu.1])
      simp [delayRHS, hu_ge, huq_ge]

/-- Any two solutions of the forced fractional delay IVP agree on $[-\tau, \infty)$. -/
theorem eqOn_of_isForcedDelayFDESolution {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ x₁ x₂ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Ici 0)) (hφ : ContinuousOn φ (Icc (-τ) 0))
    (hx₁ : IsForcedDelayFDESolution α τ A B q f φ x₁)
    (hx₂ : IsForcedDelayFDESolution α τ A B q f φ x₂) :
    EqOn x₁ x₂ (Ici (-τ)) := fun t ht ↦ by
  let T := max t 0 + 1
  have hT : 0 ≤ T := by positivity
  obtain ⟨hy₁, hf₁⟩ := ext_is_local_fixedPoint hα0 hα1 hτ hT hA hB hq hq_mem hf hx₁
  obtain ⟨hy₂, hf₂⟩ := ext_is_local_fixedPoint hα0 hα1 hτ hT hA hB hq hq_mem hf hx₂
  have heq := unique_local_picard_fixedPoint hα0 hτ hT
    (hA.mono Icc_subset_Ici_self) (hB.mono Icc_subset_Ici_self)
    (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq_mem s hs.1)
    (hf.mono Icc_subset_Ici_self) hφ hy₁ hy₂ hf₁ hf₂ t (by linarith [le_max_left t 0])
  simpa [not_lt.mpr ht] using heq

/-- **Global existence and uniqueness** of the canonical solution to the forced fractional delay IVP
on $[-\tau, \infty)$ (with $x(s) = \varphi(-\tau)$ for $s < -\tau$). -/
theorem existsUnique_isForcedDelayFDESolution {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Ici 0)) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃! x : ℝ → Fin d → ℝ, IsCanonicalForcedDelaySol α τ A B q f φ x := by
  classical
  have hloc : ∀ k : ℕ, ∃ y : ℝ → Fin d → ℝ, ContinuousOn y (Iic ((k : ℝ) + 1)) ∧
      ∀ t ≤ (k : ℝ) + 1, picardOp α τ A B q f φ y t = y t := fun k ↦
    exists_local_picard_fixedPoint hα0 hτ (by positivity)
      (hA.mono Icc_subset_Ici_self) (hB.mono Icc_subset_Ici_self)
      (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq_mem s hs.1)
      (hf.mono Icc_subset_Ici_self) hφ
  choose y hy_cont hy_fix using hloc
  have hy_compat : ∀ j k : ℕ, ∀ t, t ≤ (j : ℝ) + 1 → t ≤ (k : ℝ) + 1 → y j t = y k t :=
    fun j k t htj htk ↦
      unique_local_picard_fixedPoint (T := min ((j : ℝ) + 1) ((k : ℝ) + 1)) hα0 hτ
        (le_min (by positivity) (by positivity))
        (hA.mono Icc_subset_Ici_self) (hB.mono Icc_subset_Ici_self)
        (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq_mem s hs.1)
        (hf.mono Icc_subset_Ici_self) hφ
        ((hy_cont j).mono (Iic_subset_Iic.mpr (min_le_left _ _)))
        ((hy_cont k).mono (Iic_subset_Iic.mpr (min_le_right _ _)))
        (fun s hs ↦ hy_fix j s (hs.trans (min_le_left _ _)))
        (fun s hs ↦ hy_fix k s (hs.trans (min_le_right _ _))) t (le_min htj htk)
  let x : ℝ → Fin d → ℝ := fun t ↦ y (Nat.ceil (max t 0)) t
  have hx_eq_y : ∀ k : ℕ, ∀ t ≤ (k : ℝ) + 1, x t = y k t := fun k t ht ↦
    hy_compat (Nat.ceil (max t 0)) k t
      (by linarith [le_max_left t 0, Nat.le_ceil (max t 0)]) ht
  have hx_cont : ContinuousOn x (Ici (-τ)) := fun t _ ↦ by
    let k := Nat.ceil (max t 0)
    have ht_lt : t < (k : ℝ) + 1 := by linarith [le_max_left t 0, Nat.le_ceil (max t 0)]
    have hca : ContinuousAt (y k) t := (hy_cont k t ht_lt.le).continuousAt (Iic_mem_nhds ht_lt)
    have hev : y k =ᶠ[𝓝 t] x := Filter.mem_of_superset (Iic_mem_nhds ht_lt)
      fun s hs ↦ (hx_eq_y k s hs).symm
    exact (hca.congr hev).continuousWithinAt
  have hx_sol : IsForcedDelayFDESolution α τ A B q f φ x := by
    rw [isForcedDelayFDESolution_iff_volterra hα0 hα1 hτ hA hB hq hq_mem hf]
    refine ⟨hx_cont, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hx_eq_y 0 s (by linarith [hs.2]), ← hy_fix 0 s (by linarith [hs.2]),
        picardOp_of_mem_Icc hs]
    · let k := Nat.ceil t
      have ht_le : t ≤ (k : ℝ) + 1 := by linarith [Nat.le_ceil t]
      rw [hx_eq_y k t ht_le, ← hy_fix k t ht_le, picardOp_of_nonneg hτ ht]
      congr 1; ext i; refine rlIntegral_congr fun s hs ↦ ?_
      have hs_le : s ≤ (k : ℝ) + 1 := hs.2.le.trans ht_le
      have hsq_le : s - q s ≤ (k : ℝ) + 1 := by linarith [(hq_mem s hs.1.le).1, hs_le]
      simp [delayRHS, hx_eq_y k s hs_le, hx_eq_y k (s - q s) hsq_le]
  have hx_lt : ∀ s < -τ, x s = φ (-τ) := fun s hs ↦ by
    have hs1 : s ≤ ((0 : ℕ) : ℝ) + 1 := by simp; linarith
    rw [hx_eq_y 0 s hs1, ← hy_fix 0 s hs1, picardOp_of_lt_neg hs]
  refine ⟨x, ⟨hx_sol, hx_lt⟩, fun z ⟨hz_sol, hz_lt⟩ ↦ funext fun t ↦ ?_⟩
  rcases lt_or_ge t (-τ) with hlt | hge
  · rw [hz_lt t hlt, hx_lt t hlt]
  · exact eqOn_of_isForcedDelayFDESolution hα0 hα1 hτ hA hB hq hq_mem hf hφ hz_sol hx_sol hge

/-- Canonical global solution trajectory of the forced linear fractional delay system
${}^C D_{0^+}^\alpha x(t) = A(t) x(t) + B(t) x(t - q(t)) + f(t)$ with history $\varphi$. -/
noncomputable def forcedDelaySystemSol {d : ℕ} (α τ : ℝ)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (q : ℝ → ℝ) (f φ : ℝ → Fin d → ℝ) : ℝ → Fin d → ℝ := by
  classical
  exact if h : ∃ x, IsCanonicalForcedDelaySol α τ A B q f φ x then h.choose
    else fun s ↦ if s < -τ then φ (-τ) else φ s

@[simp] theorem forcedDelaySystemSol_of_lt_neg {d : ℕ} (α τ : ℝ)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (q : ℝ → ℝ) (f φ : ℝ → Fin d → ℝ) {s : ℝ}
    (hs : s < -τ) : forcedDelaySystemSol α τ A B q f φ s = φ (-τ) := by
  classical
  unfold forcedDelaySystemSol
  split_ifs with h
  · exact h.choose_spec.2 s hs
  · simp [hs]

@[simp] theorem forcedDelaySystemSol_of_mem_Icc {d : ℕ} (α τ : ℝ)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (q : ℝ → ℝ) (f φ : ℝ → Fin d → ℝ) {s : ℝ}
    (hs : s ∈ Icc (-τ) 0) : forcedDelaySystemSol α τ A B q f φ s = φ s := by
  classical
  unfold forcedDelaySystemSol
  split_ifs with h
  · exact h.choose_spec.1.2.1 s hs
  · simp [not_lt.mpr hs.1]

theorem isCanonicalForcedDelaySol_forcedDelaySystemSol {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Ici 0)) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    IsCanonicalForcedDelaySol α τ A B q f φ (forcedDelaySystemSol α τ A B q f φ) := by
  classical
  have hex : ∃ x, IsCanonicalForcedDelaySol α τ A B q f φ x :=
    (existsUnique_isForcedDelayFDESolution hα0 hα1 hτ hA hB hq hq_mem hf hφ).exists
  unfold forcedDelaySystemSol
  split_ifs
  exact hex.choose_spec

theorem isForcedDelayFDESolution_forcedDelaySystemSol {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Ici 0)) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    IsForcedDelayFDESolution α τ A B q f φ (forcedDelaySystemSol α τ A B q f φ) :=
  (isCanonicalForcedDelaySol_forcedDelaySystemSol hα0 hα1 hτ hA hB hq hq_mem hf hφ).1

theorem forcedDelaySystemSol_eq_of_isCanonicalForcedDelaySol {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f φ x : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hf : ContinuousOn f (Ici 0)) (hφ : ContinuousOn φ (Icc (-τ) 0))
    (hx : IsCanonicalForcedDelaySol α τ A B q f φ x) :
    forcedDelaySystemSol α τ A B q f φ = x :=
  (existsUnique_isForcedDelayFDESolution hα0 hα1 hτ hA hB hq hq_mem hf hφ).unique
    (isCanonicalForcedDelaySol_forcedDelaySystemSol hα0 hα1 hτ hA hB hq hq_mem hf hφ) hx

/-- Canonical global solution operator $\Phi(\cdot, \varphi)$ of the homogeneous linear fractional
delay system ${}^C D_{0^+}^\alpha x(t) = A(t) x(t) + B(t) x(t - q(t))$ with history $\varphi$. -/
noncomputable def delaySystemSol {d : ℕ} (α τ : ℝ)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (q : ℝ → ℝ) (φ : ℝ → Fin d → ℝ) : ℝ → Fin d → ℝ :=
  forcedDelaySystemSol α τ A B q 0 φ

lemma delaySystemSol_def {d : ℕ} (α τ : ℝ)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (q : ℝ → ℝ) (φ : ℝ → Fin d → ℝ) :
    delaySystemSol α τ A B q φ = forcedDelaySystemSol α τ A B q 0 φ := rfl

@[simp] theorem delaySystemSol_of_lt_neg {d : ℕ} (α τ : ℝ)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (q : ℝ → ℝ) (φ : ℝ → Fin d → ℝ) {s : ℝ}
    (hs : s < -τ) : delaySystemSol α τ A B q φ s = φ (-τ) :=
  forcedDelaySystemSol_of_lt_neg α τ A B q 0 φ hs

@[simp] theorem delaySystemSol_of_mem_Icc {d : ℕ} (α τ : ℝ)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (q : ℝ → ℝ) (φ : ℝ → Fin d → ℝ) {s : ℝ}
    (hs : s ∈ Icc (-τ) 0) : delaySystemSol α τ A B q φ s = φ s :=
  forcedDelaySystemSol_of_mem_Icc α τ A B q 0 φ hs

theorem isDelayFDESolution_delaySystemSol {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    IsDelayFDESolution α τ A B q φ (delaySystemSol α τ A B q φ) :=
  isForcedDelayFDESolution_forcedDelaySystemSol hα0 hα1 hτ hA hB hq hq_mem continuousOn_const hφ

theorem continuousOn_delaySystemSol {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ContinuousOn (delaySystemSol α τ A B q φ) (Ici (-τ)) :=
  (isDelayFDESolution_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ).1

theorem eqOn_delaySystemSol_of_isDelayFDESolution {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ x : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hx : IsDelayFDESolution α τ A B q φ x) :
    EqOn x (delaySystemSol α τ A B q φ) (Ici (-τ)) :=
  eqOn_of_isForcedDelayFDESolution hα0 hα1 hτ hA hB hq hq_mem continuousOn_const hφ hx
    (isDelayFDESolution_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ)

/-- Volterra integral representation of `delaySystemSol` for $t \ge 0$. -/
theorem delaySystemSol_eq_volterra {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) {t : ℝ} (ht : 0 ≤ t) :
    delaySystemSol α τ A B q φ t = φ 0 + vecRlIntegral α
      (fun s ↦ (A s) *ᵥ delaySystemSol α τ A B q φ s +
        (B s) *ᵥ delaySystemSol α τ A B q φ (s - q s)) t := by
  have hsol := (isForcedDelayFDESolution_iff_volterra hα0 hα1 hτ hA hB hq hq_mem
    (f := 0) continuousOn_const).mp
    (isDelayFDESolution_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ)
  simpa [add_zero] using hsol.2.2 t ht

/-- Local $\alpha$-Hölder continuity of `delaySystemSol` on $[0, T]$. -/
theorem exists_holder_delaySystemSol {d : ℕ} {α τ T : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ C ≥ 0, ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
      l1Norm (delaySystemSol α τ A B q φ u - delaySystemSol α τ A B q φ v) ≤ C * |u - v| ^ α := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, le_rfl, fun _ hu _ _ ↦ absurd (hu.1.trans hu.2) (not_le.mpr hT)⟩
  · have hx_cont := continuousOn_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ
    have hrhs0 := continuousOn_delayRHS_Icc (T := T) hτ
      (hA.mono Icc_subset_Ici_self) (hB.mono Icc_subset_Ici_self)
      (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq_mem s hs.1)
      (f := 0) continuousOn_const (hx_cont.mono Icc_subset_Ici_self)
    have hrhs : ContinuousOn
        (fun s ↦ (A s) *ᵥ delaySystemSol α τ A B q φ s +
          (B s) *ᵥ delaySystemSol α τ A B q φ (s - q s)) (Icc 0 T) :=
      hrhs0.congr fun s _ ↦ by simp [delayRHS]
    have hcoord : ∀ i : Fin d, ∃ C ≥ 0, ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
        |delaySystemSol α τ A B q φ u i - delaySystemSol α τ A B q φ v i| ≤
          C * |u - v| ^ α := fun i ↦ by
      obtain ⟨Ci, hCi0, hCi⟩ := abs_rlIntegral_sub_le hα0 hα1
        ((continuous_apply i).comp_continuousOn hrhs)
      refine ⟨Ci, hCi0, fun u hu v hv ↦ ?_⟩
      have hu_eq := congrFun (delaySystemSol_eq_volterra hα0 hα1 hτ hA hB hq hq_mem hφ hu.1) i
      have hv_eq := congrFun (delaySystemSol_eq_volterra hα0 hα1 hτ hA hB hq hq_mem hφ hv.1) i
      simp only [Pi.add_apply, vecRlIntegral_apply] at hu_eq hv_eq
      rw [hu_eq, hv_eq, add_sub_add_left_eq_sub]
      exact hCi u hu v hv
    choose C hC0 hC using hcoord
    refine ⟨∑ i : Fin d, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun u hu v hv ↦ ?_⟩
    rw [l1Norm_def, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ hC i u hu v hv

/-- Zero initial data yields the identically zero trajectory. -/
theorem delaySystemSol_zero {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ) :
    delaySystemSol α τ A B q 0 = 0 := by
  refine forcedDelaySystemSol_eq_of_isCanonicalForcedDelaySol hα0 hα1 hτ hA hB hq hq_mem
    continuousOn_const continuousOn_const ⟨⟨continuousOn_const, fun _ _ ↦ rfl, fun t _ ↦ ?_⟩,
      fun _ _ ↦ rfl⟩
  refine ⟨fun _ ↦ caputoDifferentiableAt_const α 0 t, ?_⟩
  ext i; simp

/-- Homogeneity of `delaySystemSol` with respect to scalar multiplication of the initial history. -/
theorem delaySystemSol_smul {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ} (c : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    delaySystemSol α τ A B q (c • φ) = c • delaySystemSol α τ A B q φ := by
  obtain ⟨⟨hcx, hinit, hode⟩, hlt⟩ := isCanonicalForcedDelaySol_forcedDelaySystemSol hα0 hα1 hτ
    hA hB hq hq_mem (f := 0) continuousOn_const hφ
  refine forcedDelaySystemSol_eq_of_isCanonicalForcedDelaySol hα0 hα1 hτ hA hB hq hq_mem
    continuousOn_const (hφ.const_smul c) ⟨⟨hcx.const_smul c,
      fun s hs ↦ by simp [delaySystemSol_def, hinit s hs], fun t ht ↦ ?_⟩,
      fun s hs ↦ by simp [delaySystemSol_def, hlt s hs]⟩
  have hd := (((hasVecCaputoDerivAt_iff_vecCaputoDifferentiableAt_and_eq ht.le).mpr
    (hode t ht)).smul c)
  have hrhs_eq : c • ((A t) *ᵥ forcedDelaySystemSol α τ A B q 0 φ t +
      (B t) *ᵥ forcedDelaySystemSol α τ A B q 0 φ (t - q t) + (0 : ℝ → Fin d → ℝ) t) =
      (A t) *ᵥ (c • delaySystemSol α τ A B q φ) t +
        (B t) *ᵥ (c • delaySystemSol α τ A B q φ) (t - q t) + (0 : ℝ → Fin d → ℝ) t := by
    simp [delaySystemSol_def, Matrix.mulVec_smul, smul_add]
  rw [hrhs_eq] at hd
  exact (hasVecCaputoDerivAt_iff_vecCaputoDifferentiableAt_and_eq ht.le).mp hd

/-- Negation invariance of `delaySystemSol` in the initial history. -/
theorem delaySystemSol_neg {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    delaySystemSol α τ A B q (-φ) = -delaySystemSol α τ A B q φ := by
  simpa [neg_one_smul] using delaySystemSol_smul (-1 : ℝ) hα0 hα1 hτ hA hB hq hq_mem hφ

/-- Superposition principle for `forcedDelaySystemSol` with respect to `(f, φ)`. -/
theorem forcedDelaySystemSol_add {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {f₁ f₂ φ₁ φ₂ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hf₁ : ContinuousOn f₁ (Ici 0)) (hf₂ : ContinuousOn f₂ (Ici 0))
    (hφ₁ : ContinuousOn φ₁ (Icc (-τ) 0)) (hφ₂ : ContinuousOn φ₂ (Icc (-τ) 0)) :
    forcedDelaySystemSol α τ A B q (f₁ + f₂) (φ₁ + φ₂) =
      forcedDelaySystemSol α τ A B q f₁ φ₁ + forcedDelaySystemSol α τ A B q f₂ φ₂ := by
  obtain ⟨⟨hcx₁, hinit₁, hode₁⟩, hlt₁⟩ := isCanonicalForcedDelaySol_forcedDelaySystemSol hα0 hα1
    hτ hA hB hq hq_mem hf₁ hφ₁
  obtain ⟨⟨hcx₂, hinit₂, hode₂⟩, hlt₂⟩ := isCanonicalForcedDelaySol_forcedDelaySystemSol hα0 hα1
    hτ hA hB hq hq_mem hf₂ hφ₂
  refine forcedDelaySystemSol_eq_of_isCanonicalForcedDelaySol hα0 hα1 hτ hA hB hq hq_mem
    (hf₁.add hf₂) (hφ₁.add hφ₂) ⟨⟨hcx₁.add hcx₂,
      fun s hs ↦ by simp [hinit₁ s hs, hinit₂ s hs], fun t ht ↦ ?_⟩,
      fun s hs ↦ by simp [hlt₁ s hs, hlt₂ s hs]⟩
  have hd := ((hasVecCaputoDerivAt_iff_vecCaputoDifferentiableAt_and_eq ht.le).mpr (hode₁ t ht)).add
    hα1 (hcx₁.mono (Ici_subset_Ici.mpr (by linarith)))
    (hcx₂.mono (Ici_subset_Ici.mpr (by linarith)))
    ((hasVecCaputoDerivAt_iff_vecCaputoDifferentiableAt_and_eq ht.le).mpr (hode₂ t ht))
  have hrhs_eq : ((A t) *ᵥ forcedDelaySystemSol α τ A B q f₁ φ₁ t +
        (B t) *ᵥ forcedDelaySystemSol α τ A B q f₁ φ₁ (t - q t) + f₁ t) +
      ((A t) *ᵥ forcedDelaySystemSol α τ A B q f₂ φ₂ t +
        (B t) *ᵥ forcedDelaySystemSol α τ A B q f₂ φ₂ (t - q t) + f₂ t) =
      (A t) *ᵥ (forcedDelaySystemSol α τ A B q f₁ φ₁ + forcedDelaySystemSol α τ A B q f₂ φ₂) t +
        (B t) *ᵥ (forcedDelaySystemSol α τ A B q f₁ φ₁ + forcedDelaySystemSol α τ A B q f₂ φ₂)
          (t - q t) + (f₁ + f₂) t := by
    ext i; simp only [Pi.add_apply, Matrix.mulVec_add]; ring
  rw [hrhs_eq] at hd
  exact (hasVecCaputoDerivAt_iff_vecCaputoDifferentiableAt_and_eq ht.le).mp hd

/-- Additivity of `delaySystemSol` in the initial history $\varphi$. -/
theorem delaySystemSol_add {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ₁ φ₂ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ₁ : ContinuousOn φ₁ (Icc (-τ) 0)) (hφ₂ : ContinuousOn φ₂ (Icc (-τ) 0)) :
    delaySystemSol α τ A B q (φ₁ + φ₂) =
      delaySystemSol α τ A B q φ₁ + delaySystemSol α τ A B q φ₂ := by
  simpa [delaySystemSol_def, add_zero] using forcedDelaySystemSol_add hα0 hα1 hτ hA hB hq hq_mem
    (f₁ := 0) (f₂ := 0) continuousOn_const continuousOn_const hφ₁ hφ₂

/-- Subtraction linearity of `delaySystemSol` in the initial history $\varphi$. -/
theorem delaySystemSol_sub {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ₁ φ₂ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ₁ : ContinuousOn φ₁ (Icc (-τ) 0)) (hφ₂ : ContinuousOn φ₂ (Icc (-τ) 0)) :
    delaySystemSol α τ A B q (φ₁ - φ₂) =
      delaySystemSol α τ A B q φ₁ - delaySystemSol α τ A B q φ₂ := by
  rw [sub_eq_add_neg, delaySystemSol_add hα0 hα1 hτ hA hB hq hq_mem hφ₁ hφ₂.neg,
    delaySystemSol_neg hα0 hα1 hτ hA hB hq hq_mem hφ₂, sub_eq_add_neg]

private lemma exists_forcedDelaySystemSol_bound {d : ℕ} {α τ T : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ) :
    ∃ K ≥ 0, ∀ (Δf Δφ : ℝ → Fin d → ℝ) (δ : ℝ), 0 ≤ δ →
      ContinuousOn Δf (Ici 0) → ContinuousOn Δφ (Icc (-τ) 0) →
      (∀ s ∈ Icc 0 T, l1Norm (Δf s) ≤ δ) →
      (∀ s ∈ Icc (-τ) 0, l1Norm (Δφ s) ≤ δ) →
      ∀ t ∈ Icc 0 T, l1Norm (forcedDelaySystemSol α τ A B q Δf Δφ t) ≤ K * δ := by
  have hm : Continuous (matAbsSum (d := d)) := by unfold matAbsSum; fun_prop
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hm.comp_continuousOn (hA.mono Icc_subset_Ici_self)).add
      (hm.comp_continuousOn (hB.mono Icc_subset_Ici_self)))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, hT⟩)
  have hLT0 : 0 ≤ L * T ^ α := mul_nonneg hL0 (Real.rpow_nonneg hT _)
  let C₁ : ℝ := (L + 1) * T ^ α / Real.Gamma (α + 1)
  have hC₁0 : 0 ≤ C₁ := div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hT α))
    (Real.Gamma_pos_of_pos (by linarith)).le
  have hML_hasSum := Real.hasSum_mittagLeffler hα0 1 (L * T ^ α)
  have hML_nonneg : 0 ≤ Real.mittagLeffler α 1 (L * T ^ α) :=
    hML_hasSum.nonneg fun n ↦ div_nonneg (pow_nonneg hLT0 _)
      (Real.Gamma_pos_of_pos (by positivity)).le
  refine ⟨1 + C₁ * Real.mittagLeffler α 1 (L * T ^ α), by positivity,
    fun Δf Δφ δ hδ0 hΔf hΔφ hb_f hb_φ t ht ↦ ?_⟩
  let P := picardOp α τ A B q Δf Δφ
  let x := forcedDelaySystemSol α τ A B q Δf Δφ
  obtain ⟨hy_cont, hy_fix⟩ := ext_is_local_fixedPoint hα0 hα1 hτ hT hA hB hq hq_mem hΔf
    (isForcedDelayFDESolution_forcedDelaySystemSol hα0 hα1 hτ hA hB hq hq_mem hΔf hΔφ)
  let x₀ : ℝ → Fin d → ℝ := fun s ↦ if s < -τ then Δφ (-τ) else if s ≤ 0 then Δφ s else Δφ 0
  have hx₀_cont : ContinuousOn x₀ (Iic T) := continuousOn_x0 hτ hT hΔφ
  have hx₀_le : ∀ s, l1Norm (x₀ s) ≤ δ := fun s ↦ by
    dsimp only [x₀]; split_ifs with h1 h2
    · exact hb_φ (-τ) ⟨le_rfl, by linarith⟩
    · exact hb_φ s ⟨not_lt.mp h1, h2⟩
    · exact hb_φ 0 ⟨by linarith, le_rfl⟩
  have hPx₀_sub : ∀ u ∈ Icc 0 T, l1Norm (P x₀ u - x₀ u) ≤ C₁ * δ := fun u hu ↦ by
    have hu_nlt : ¬ u < -τ := not_lt.mpr (by linarith [hu.1])
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [show P x₀ 0 = Δφ 0 from picardOp_of_mem_Icc ⟨by linarith, le_rfl⟩,
        show x₀ 0 = Δφ 0 by simp [x₀, hu_nlt], sub_self, l1Norm_zero]
      exact mul_nonneg hC₁0 hδ0
    · rw [show P x₀ u = Δφ 0 + vecRlIntegral α (delayRHS A B q Δf x₀) u from
        picardOp_of_nonneg hτ hu.1,
        show x₀ u = Δφ 0 by simp [x₀, hu_nlt, not_le.mpr hu0], add_sub_cancel_left]
      have hrhs0 := continuousOn_delayRHS_Icc hτ (hA.mono Icc_subset_Ici_self)
        (hB.mono Icc_subset_Ici_self) (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq_mem s hs.1)
        (hΔf.mono Icc_subset_Ici_self) (hx₀_cont.mono fun _ hs ↦ hs.2)
      refine (l1Norm_vecRlIntegral_le hα0 (hrhs0.mono (Icc_subset_Icc_right hu.2))).trans ?_
      refine (le_abs_self _).trans ((abs_rlIntegral_le (M := (L + 1) * δ) hα0 hu.1
        fun s hs ↦ ?_).trans ?_)
      · rw [abs_of_nonneg (l1Norm_nonneg _)]
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hu.2⟩
        have hLs : matAbsSum (A s) + matAbsSum (B s) ≤ L :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL s hsT)
        have hA0 : 0 ≤ matAbsSum (A s) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hB0 : 0 ≤ matAbsSum (B s) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have h1 := hx₀_le s; have h2 := hx₀_le (s - q s); have h3 := hb_f s hsT
        calc l1Norm (delayRHS A B q Δf x₀ s)
            ≤ matAbsSum (A s) * l1Norm (x₀ s) + matAbsSum (B s) * l1Norm (x₀ (s - q s)) +
                l1Norm (Δf s) :=
              (l1Norm_add_le _ _).trans (add_le_add ((l1Norm_add_le _ _).trans
                (add_le_add (l1Norm_mulVec_le _ _) (l1Norm_mulVec_le _ _))) le_rfl)
          _ ≤ (L + 1) * δ := by nlinarith
      · dsimp only [C₁]
        have hrpow : u ^ α ≤ T ^ α := Real.rpow_le_rpow hu.1 hu.2 hα0.le
        have hGpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
        calc (L + 1) * δ * u ^ α / Real.Gamma (α + 1)
            = ((L + 1) * u ^ α / Real.Gamma (α + 1)) * δ := by ring
          _ ≤ ((L + 1) * T ^ α / Real.Gamma (α + 1)) * δ :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrpow (by linarith)) hGpos.le) hδ0
  have hx₁_cont := continuousOn_picardOp hα0 hτ hT (hA.mono Icc_subset_Ici_self)
    (hB.mono Icc_subset_Ici_self) (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq_mem s hs.1)
    (hΔf.mono Icc_subset_Ici_self) hΔφ hx₀_cont
  have hx01_eq : ∀ s ≤ 0, P x₀ s = x₀ s := fun s hs ↦ by
    rcases lt_or_ge s (-τ) with hlt | hge
    · simp [P, picardOp_of_lt_neg hlt, x₀, hlt]
    · simp [P, picardOp_of_mem_Icc ⟨hge, hs⟩, x₀, not_lt.mpr hge, hs]
  have hLt0 : 0 ≤ L * t ^ α := mul_nonneg hL0 (Real.rpow_nonneg ht.1 _)
  have hstep : ∀ k : ℕ, l1Norm (P^[k + 1] x₀ t - P^[k] x₀ t) ≤
      (C₁ * δ) * ((L * T ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)) := fun k ↦ by
    have hiter := (picardOp_iterate_bound hα0 hτ hT hL0 (mul_nonneg hC₁0 hδ0)
      (hA.mono Icc_subset_Ici_self) (hB.mono Icc_subset_Ici_self)
      (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq_mem s hs.1)
      (hΔf.mono Icc_subset_Ici_self) hΔφ
      (fun s hs ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL s hs))
      hx₁_cont hx₀_cont hx01_eq hPx₀_sub k).2.2.2 t ht
    rw [Function.iterate_succ_apply]
    exact hiter.trans <| mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hLt0
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hα0.le) hL0) k)
        (Real.Gamma_pos_of_pos (by positivity)).le) (mul_nonneg hC₁0 hδ0)
  have hpart : ∀ N : ℕ, l1Norm (P^[N] x₀ t) ≤
      δ + (C₁ * δ) * ∑ k ∈ Finset.range N, (L * T ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1) := by
    intro N; induction N with
    | zero => simpa using hx₀_le t
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have htri : l1Norm (P^[N + 1] x₀ t) ≤
          l1Norm (P^[N] x₀ t) + l1Norm (P^[N + 1] x₀ t - P^[N] x₀ t) := by
        simpa using l1Norm_add_le (P^[N] x₀ t) (P^[N + 1] x₀ t - P^[N] x₀ t)
      linarith [hstep N]
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_l1Norm.comp_continuousOn ((hy_cont.sub hx₀_cont).mono fun _ hs ↦ hs.2))
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 ⟨le_rfl, hT⟩)
  have hconv : Tendsto (fun N : ℕ ↦ l1Norm (P^[N] x₀ t)) atTop (𝓝 (l1Norm (x t))) := by
    have hy_eq : (if t < -τ then Δφ (-τ) else x t) = x t := by
      simp [not_lt.mpr (by linarith [ht.1] : -τ ≤ t)]
    suffices Tendsto (fun N : ℕ ↦ P^[N] x₀ t - (if t < -τ then Δφ (-τ) else x t)) atTop (𝓝 0) by
      have hlim_pt : Tendsto (fun N : ℕ ↦ P^[N] x₀ t) atTop (𝓝 (x t)) := by
        simpa [hy_eq] using this.add_const (if t < -τ then Δφ (-τ) else x t)
      exact (continuous_l1Norm.tendsto (x t)).comp hlim_pt
    rw [tendsto_zero_iff_l1Norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ l1Norm_nonneg _) (fun N ↦ ?_)
      (by simpa using hML_hasSum.summable.tendsto_atTop_zero.const_mul C₀)
    have hiter := (picardOp_iterate_bound hα0 hτ hT hL0 hC₀0
      (hA.mono Icc_subset_Ici_self) (hB.mono Icc_subset_Ici_self)
      (hq.mono Icc_subset_Ici_self) (fun s hs ↦ hq_mem s hs.1)
      (hΔf.mono Icc_subset_Ici_self) hΔφ
      (fun s hs ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL s hs))
      hy_cont hx₀_cont (fun s hs ↦ by
        rcases lt_or_ge s (-τ) with hlt | hge
        · simp [x₀, hlt]
        · simp [x₀, not_lt.mpr hge, hs,
            forcedDelaySystemSol_of_mem_Icc _ _ _ _ _ _ _ ⟨hge, hs⟩])
      (fun s hs ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₀ s hs))
      N).2.2.2 t ht
    rw [picardOp_iterate_fixed hτ (fun s hs ↦ hq_mem s hs.1) hy_fix N t ht.2] at hiter
    rw [← l1Norm_neg, neg_sub]
    exact hiter.trans <| mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hLt0
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hα0.le) hL0) N)
        (Real.Gamma_pos_of_pos (by positivity)).le) hC₀0
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      δ + (C₁ * δ) * ∑ k ∈ Finset.range N, (L * T ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1))
      atTop (𝓝 ((1 + C₁ * Real.mittagLeffler α 1 (L * T ^ α)) * δ)) := by
    rw [show (1 + C₁ * Real.mittagLeffler α 1 (L * T ^ α)) * δ =
      δ + (C₁ * δ) * Real.mittagLeffler α 1 (L * T ^ α) by ring]
    exact tendsto_const_nhds.add (hML_hasSum.tendsto_sum_nat.const_mul (C₁ * δ))
  exact le_of_tendsto_of_tendsto hconv hlim_rhs (Eventually.of_forall hpart)

/-- Pointwise convergence of the $\varepsilon$-perturbed forced trajectory to the homogeneous
trajectory `delaySystemSol` as $\varepsilon \to 0$. -/
theorem tendsto_forcedDelaySystemSol_delaySystemSol {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦
      forcedDelaySystemSol α τ A B q (fun _ _ ↦ ε) (fun s i ↦ φ s i + ε) t)
      (𝓝 0) (𝓝 (delaySystemSol α τ A B q φ t)) := by
  have hsplit : ∀ ε : ℝ, forcedDelaySystemSol α τ A B q (fun _ _ ↦ ε) (fun s i ↦ φ s i + ε) t =
      delaySystemSol α τ A B q φ t +
        forcedDelaySystemSol α τ A B q (fun _ _ ↦ ε) (fun _ _ ↦ ε) t := fun ε ↦ by
    have hadd := congrFun (forcedDelaySystemSol_add hα0 hα1 hτ hA hB hq hq_mem
      (f₁ := 0) (f₂ := fun _ _ ↦ ε) (φ₁ := φ) (φ₂ := fun _ _ ↦ ε)
      continuousOn_const continuousOn_const hφ continuousOn_const) t
    simpa [delaySystemSol_def, zero_add, Pi.add_def] using hadd
  simp_rw [hsplit]
  suffices Tendsto (fun ε : ℝ ↦ forcedDelaySystemSol α τ A B q (fun _ _ ↦ ε) (fun _ _ ↦ ε) t)
      (𝓝 0) (𝓝 0) by simpa using tendsto_const_nhds.add this
  rcases lt_or_ge t (-τ) with hlt | hge
  · simp_rw [forcedDelaySystemSol_of_lt_neg _ _ _ _ _ _ _ hlt]
    exact tendsto_pi_nhds.mpr fun _ ↦ tendsto_id
  · rcases le_or_gt t 0 with ht0 | ht0
    · simp_rw [forcedDelaySystemSol_of_mem_Icc _ _ _ _ _ _ _ ⟨hge, ht0⟩]
      exact tendsto_pi_nhds.mpr fun _ ↦ tendsto_id
    · obtain ⟨K, _, hK⟩ := exists_forcedDelaySystemSol_bound (T := t) hα0 hα1 hτ ht0.le
        hA hB hq hq_mem
      rw [tendsto_zero_iff_l1Norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ l1Norm_nonneg _) (fun ε ↦ ?_)
        (show Tendsto (fun ε : ℝ ↦ K * ((d : ℝ) * |ε|)) (𝓝 0) (𝓝 0) by
          simpa using (continuous_abs.tendsto 0).const_mul (d : ℝ) |>.const_mul K)
      refine hK _ _ ((d : ℝ) * |ε|) (by positivity) continuousOn_const continuousOn_const
        (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) t ⟨ht0.le, le_rfl⟩ <;>
      · simp [l1Norm_def, nsmul_eq_mul]

end Papers.arxiv_2410_09370
