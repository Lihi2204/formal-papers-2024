module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Issa Allassane Kaboye, Mamadou Ciss, Abdoul
   Salam Diallo, "On a family of Einstein like Walker metrics", arXiv:2410.06445v1
   (arXiv:2410.06445), https://arxiv.org/abs/2410.06445v1,
   DOI: https://doi.org/10.22098/jfga.2025.16924.1150. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06445.EinsteinLike

/-!
# Gray Classes $\mathcal{A}$, $\mathcal{B}$, and Inclusion Hierarchy on Affine Walker Metrics

This module completes the formalization of Section 3 of Kaboye–Ciss–Diallo (`arXiv:2410.06445v1`)
under standard Lean axioms, treating cyclic-Ricci parallel (class $\mathcal{A}$),
Ricci-Codazzi (class $\mathcal{B}$), and Gray's hierarchy
$\mathcal{E} \subset \mathcal{P} = \mathcal{A} \cap \mathcal{B} \subset \mathcal{A} \cup
\mathcal{B} \subset \mathcal{C}$ for the affine Walker family
$a(x_1, x_2, x_3, x_4) = x_1 b(x_3, x_4) + x_2 c(x_3, x_4) + d(x_3, x_4)$.

## Main declarations

- `Papers.arxiv_2410_06445.cyclicRicciParallel_two_pde_of_isCyclicRicciParallelMetric`,
  `isCyclicRicciParallelMetric_affineWalkerMetric_iff`,
  `isCyclicRicciParallelMetric_affineWalkerMetricUniv_iff`, and
  `counterexample_cyclicRicciParallel_two_pde`: sharp four-PDE characterization of cyclic-Ricci
  parallel affine Walker metrics (class $\mathcal{A}$), together with an explicit smooth global
  counterexample showing the two-equation condition is strictly weaker.
- `Papers.arxiv_2410_06445.isRicciCodazziMetric_affineWalkerMetric_iff_derivRicci`,
  `isRicciCodazziMetric_affineWalkerMetric_iff`,
  `isRicciCodazziMetric_affineWalkerMetricUniv_iff`, and
  `counterexample_ricciCodazzi_printed_coeff`: coordinate-derivative and sharp two-PDE
  characterizations of Ricci-Codazzi affine Walker metrics (class $\mathcal{B}$), together with an
  explicit smooth global counterexample to the printed coefficient $2$ on $c c_4 - c_{44}$ and
  $b b_3 - b_{33}$.
- `Papers.arxiv_2410_06445.IsEinsteinMetric.isRicciParallelMetric_affineWalkerMetric`,
  `IsEinsteinMetric.isRicciParallelMetric_affineWalkerMetricUniv`,
  `gray_hierarchy_affineWalkerMetric`, `gray_hierarchy_affineWalkerMetricUniv`,
  `strict_inclusion_einstein_subset_parallel_witness`,
  `strict_inclusion_parallel_subset_codazzi_witness`, and
  `strict_inclusion_union_subset_constScalar_witness`: Gray's full inclusion chain
  $\mathcal{E} \subset \mathcal{P} = \mathcal{A} \cap \mathcal{B} \subset \mathcal{A} \cup
  \mathcal{B} \subset \mathcal{C}$ and smooth global strict-separation witnesses on $\mathbb{R}^4$.

## Source correspondence

`main.tex` (`arXiv:2410.06445v1`, Section 3, lines 387–454):
- Theorem 3.4 and `\label{eq33}`–`\label{eq34}` (lines 387–419): cyclic-parallel Ricci condition
  ($\mathcal{A}$).
- Theorem 3.5 and `\label{eq35}` (lines 421–448): Ricci-Codazzi condition ($\mathcal{B}$).
- Lines 450–453: Gray class hierarchy $\mathcal{E} \subset \mathcal{P} = \mathcal{A} \cap
  \mathcal{B} \subset \mathcal{A} \cup \mathcal{B} \subset \mathcal{C}$.

## Formalization Notes

1. **Section 3, Theorem 3.4 (`arXiv:2410.06445v1`, `main.tex` lines 387–419)**:
   Theorem 3.4 states that the affine Walker metric $g_a$ belongs to class $\mathcal{A}$
   (cyclic-parallel Ricci tensor) if and only if $b$ and $c$ satisfy the two PDEs
   $3 c c_3 - 2 c_{34} - 2 b c_4 + c b_4 = 0$ and $3 b b_4 - 2 b_{34} + b c_3 - 2 c b_3 = 0$. In
   the proof (lines 404–413), the Killing-tensor identity $(\nabla_X \rho)(X, X) = 0$ is evaluated
   only on the coordinate basis vectors $X = \partial_3$ and $X = \partial_4$, omitting the mixed
   cubic terms $2(\nabla_{\partial_3} \rho)_{34} + (\nabla_{\partial_4} \rho)_{33} = 0$ and
   $2(\nabla_{\partial_4} \rho)_{34} + (\nabla_{\partial_3} \rho)_{44} = 0$ arising from general
   combinations $X = \alpha \partial_3 + \beta \partial_4$. On $\mathbb{R}^4$ with smooth
   $b = 0$, $c(x_3, x_4) = x_4$, $d = 0$ ($a(x) = x_2 x_4$), both displayed PDEs hold identically
   on $\mathbb{R}^2$, yet at $x = (0, 0, 0, 1)$ and $X = \partial_3 + \partial_4$ one has
   $(\nabla_X \rho)(X, X) = 1 \neq 0$, so $g_a \notin \mathcal{A}$
   (`counterexample_cyclicRicciParallel_two_pde`). The sharp four-PDE characterization is proved
   in `isCyclicRicciParallelMetric_affineWalkerMetric_iff`.

2. **Section 3, Theorem 3.5 (`arXiv:2410.06445v1`, `main.tex` lines 421–448)**:
   In the proof of Theorem 3.5 (lines 440–441), the Ricci-Codazzi condition $g_a \in \mathcal{B}$
   is shown to be equivalent to $(\nabla_{\partial_3} \rho)_{34} = (\nabla_{\partial_4} \rho)_{33}$
   and $(\nabla_{\partial_3} \rho)_{44} = (\nabla_{\partial_4} \rho)_{34}$
   (`isRicciCodazziMetric_affineWalkerMetric_iff_derivRicci`). Because
   $(\nabla_{\partial_3} \rho)_{34}$ and $(\nabla_{\partial_4} \rho)_{34}$ carry prefactor
   $-\frac{1}{4}$ whereas $(\nabla_{\partial_4} \rho)_{33} = c c_4 - c_{44}$ and
   $(\nabla_{\partial_3} \rho)_{44} = b b_3 - b_{33}$ carry prefactor $1 = \frac{1}{2} \cdot 2$,
   clearing $-\frac{1}{4}$ produces $+ 4 c c_4 - 4 c_{44}$ and $+ 4 b b_3 - 4 b_{33}$ rather than
   the printed $+ 2 c c_4 - 2 c_{44}$ and $+ 2 b b_3 - 2 b_{33}$ on lines 426–427 and 445–446. On
   $\mathbb{R}^4$ with smooth $b(x_3, x_4) = -x_3$, $c(x_3, x_4) = x_4$, $d = 0$
   ($a(x) = -x_1 x_3 + x_2 x_4$), the metric is Ricci-Codazzi (`IsRicciCodazziMetric` holds),
   whereas both printed expressions evaluate to $-2 \neq 0$ at $(x_3, x_4) = (1, 1)$
   (`counterexample_ricciCodazzi_printed_coeff`). The sharp repaired two-PDE characterization is
   proved in `isRicciCodazziMetric_affineWalkerMetric_iff`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TopologicalSpace
  VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2410_06445

private theorem forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro i; rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

private theorem mem_affineWalkerOpen_lift {U : Opens (ℝ × ℝ)} {u : ℝ × ℝ} (hu : u ∈ U) :
    (![0, 0, u.1, u.2] : Fin 4 → ℝ) ∈ affineWalkerOpen U := by
  simpa [mem_affineWalkerOpen_iff] using hu

/-! ### 1. Cyclic-Ricci parallel affine Walker metrics (Class $\mathcal{A}$) -/

/-- The two coordinate-diagonal cyclic-Ricci PDEs
$3 c c_3 - 2 c_{34} - 2 b c_4 + c b_4 = 0$ and $3 b b_4 - 2 b_{34} + b c_3 - 2 c b_3 = 0$ are
necessary conditions for `IsCyclicRicciParallelMetric` on the affine Walker family. -/
theorem cyclicRicciParallel_two_pde_of_isCyclicRicciParallelMetric (U : Opens (ℝ × ℝ))
    (b c d : ℝ × ℝ → ℝ) (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U)
    (hd : ContDiffOn ℝ ∞ d U)
    (h : IsCyclicRicciParallelMetric (affineWalkerMetric U b c d hb hc hd)) :
    ∀ u ∈ U,
      3 * c u * planeDeriv3 c u - 2 * planeDeriv34 c u -
        2 * b u * planeDeriv4 c u + planeDeriv4 b u * c u = 0 ∧
      3 * b u * planeDeriv4 b u - 2 * planeDeriv34 b u +
        b u * planeDeriv3 c u - 2 * c u * planeDeriv3 b u = 0 := by
  rw [affineWalkerMetric_def, isCyclicRicciParallelMetric_walkerMetric_iff] at h
  intro u hu
  have hx := mem_affineWalkerOpen_lift hu
  have h222 := h ![0, 0, u.1, u.2] hx 2 2 2
  have h333 := h ![0, 0, u.1, u.2] hx 3 3 3
  rw [walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb hc hd hx] at h222
  rw [walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb hc hd hx] at h333
  have hx2 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 2 = u.1 := rfl
  have hx3 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 3 = u.2 := rfl
  rw [hx2, hx3] at h222 h333
  exact ⟨by linarith, by linarith⟩

/-- **Sharp four-PDE characterization of cyclic-Ricci parallel affine Walker metrics (Class
$\mathcal{A}$)**: `affineWalkerMetric U b c d hb hc hd` belongs to class $\mathcal{A}$ if and
only if all four homogeneous cubic coefficients on $\mathrm{span}\{\partial_3, \partial_4\}$
vanish on $U$. -/
theorem isCyclicRicciParallelMetric_affineWalkerMetric_iff (U : Opens (ℝ × ℝ))
    (b c d : ℝ × ℝ → ℝ) (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U)
    (hd : ContDiffOn ℝ ∞ d U) :
    IsCyclicRicciParallelMetric (affineWalkerMetric U b c d hb hc hd) ↔
      ∀ u ∈ U,
        3 * c u * planeDeriv3 c u - 2 * planeDeriv34 c u -
          2 * b u * planeDeriv4 c u + planeDeriv4 b u * c u = 0 ∧
        3 * b u * planeDeriv4 b u - 2 * planeDeriv34 b u +
          b u * planeDeriv3 c u - 2 * c u * planeDeriv3 b u = 0 ∧
        (4 * c u * planeDeriv3 b u + b u * planeDeriv3 c u -
          2 * planeDeriv34 b u - 2 * planeDeriv33 c u - b u * planeDeriv4 b u) -
          2 * (c u * planeDeriv4 c u - planeDeriv44 c u) = 0 ∧
        (c u * planeDeriv4 b u + 4 * b u * planeDeriv4 c u -
          2 * planeDeriv44 b u - 2 * planeDeriv34 c u - c u * planeDeriv3 c u) -
          2 * (b u * planeDeriv3 b u - planeDeriv33 b u) = 0 := by
  rw [affineWalkerMetric_def, isCyclicRicciParallelMetric_walkerMetric_iff]
  constructor
  · intro h u hu
    have hx := mem_affineWalkerOpen_lift hu
    have h222 := h ![0, 0, u.1, u.2] hx 2 2 2
    have h333 := h ![0, 0, u.1, u.2] hx 3 3 3
    have h223 := h ![0, 0, u.1, u.2] hx 2 2 3
    have h233 := h ![0, 0, u.1, u.2] hx 2 3 3
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb hc hd hx] at h222
    rw [walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb hc hd hx] at h333
    rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) ![0, 0, u.1, u.2] 2 3 2] at h223
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb hc hd hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb hc hd hx] at h223
    rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) ![0, 0, u.1, u.2] 3 3 2] at h233
    rw [walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb hc hd hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb hc hd hx] at h233
    have hx2 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 2 = u.1 := rfl
    have hx3 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 3 = u.2 := rfl
    rw [hx2, hx3] at h222 h333 h223 h233
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro h x hx i j k
    obtain ⟨h1, h2, h3, h4⟩ := h (x 2, x 3) hx
    have h222 : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 2 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 2 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 2 = 0 := by
      rw [walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb hc hd hx]; linarith
    have h333 : walkerDerivRicciEntry (affineWalkerFun b c d) x 3 3 3 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 3 3 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 3 3 = 0 := by
      rw [walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb hc hd hx]; linarith
    have h223 : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 3 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 2 3 2 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 2 = 0 := by
      rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) x 2 3 2,
        walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb hc hd hx,
        walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb hc hd hx]; linarith
    have h233 : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 3 3 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 3 2 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 3 = 0 := by
      rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) x 3 3 2,
        walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb hc hd hx,
        walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb hc hd hx]; linarith
    have hall : ∀ a0 a1 a2 : Fin 4,
        walkerDerivRicciEntry (affineWalkerFun b c d) x a0 a1 a2 +
          walkerDerivRicciEntry (affineWalkerFun b c d) x a1 a2 a0 +
          walkerDerivRicciEntry (affineWalkerFun b c d) x a2 a0 a1 = 0 := by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_
      all_goals
        first
        | exact h222
        | exact h333
        | linarith
        | (simp (disch := decide) only [walkerDerivRicciEntry_affineWalkerFun_of_lt hb hc hd hx];
            ring)
    exact hall i j k

/-- **Global sharp four-PDE characterization of cyclic-Ricci parallel `affineWalkerMetricUniv`**
(Class $\mathcal{A}$). -/
theorem isCyclicRicciParallelMetric_affineWalkerMetricUniv_iff (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    IsCyclicRicciParallelMetric (affineWalkerMetricUniv b c d hb hc hd) ↔
      ∀ u : ℝ × ℝ,
        3 * c u * planeDeriv3 c u - 2 * planeDeriv34 c u -
          2 * b u * planeDeriv4 c u + planeDeriv4 b u * c u = 0 ∧
        3 * b u * planeDeriv4 b u - 2 * planeDeriv34 b u +
          b u * planeDeriv3 c u - 2 * c u * planeDeriv3 b u = 0 ∧
        (4 * c u * planeDeriv3 b u + b u * planeDeriv3 c u -
          2 * planeDeriv34 b u - 2 * planeDeriv33 c u - b u * planeDeriv4 b u) -
          2 * (c u * planeDeriv4 c u - planeDeriv44 c u) = 0 ∧
        (c u * planeDeriv4 b u + 4 * b u * planeDeriv4 c u -
          2 * planeDeriv44 b u - 2 * planeDeriv34 c u - c u * planeDeriv3 c u) -
          2 * (b u * planeDeriv3 b u - planeDeriv33 b u) = 0 := by
  rw [affineWalkerMetricUniv_def, walkerMetricUniv_def,
    isCyclicRicciParallelMetric_walkerMetric_iff]
  constructor
  · intro h u
    have hu : u ∈ (⊤ : Opens (ℝ × ℝ)) := trivial
    have hx := mem_affineWalkerOpen_lift hu
    have h222 := h ![0, 0, u.1, u.2] (mem_univ _) 2 2 2
    have h333 := h ![0, 0, u.1, u.2] (mem_univ _) 3 3 3
    have h223 := h ![0, 0, u.1, u.2] (mem_univ _) 2 2 3
    have h233 := h ![0, 0, u.1, u.2] (mem_univ _) 2 3 3
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb.contDiffOn hc.contDiffOn
      hd.contDiffOn hx] at h222
    rw [walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb.contDiffOn hc.contDiffOn
      hd.contDiffOn hx] at h333
    rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) ![0, 0, u.1, u.2] 2 3 2] at h223
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]
      at h223
    rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) ![0, 0, u.1, u.2] 3 3 2] at h233
    rw [walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]
      at h233
    have hx2 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 2 = u.1 := rfl
    have hx3 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 3 = u.2 := rfl
    rw [hx2, hx3] at h222 h333 h223 h233
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro h x _ i j k
    have hx : x ∈ affineWalkerOpen ⊤ := mem_affineWalkerOpen_iff ⊤ x |>.mpr trivial
    obtain ⟨h1, h2, h3, h4⟩ := h (x 2, x 3)
    have h222 : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 2 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 2 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 2 = 0 := by
      rw [walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb.contDiffOn hc.contDiffOn
        hd.contDiffOn hx]; linarith
    have h333 : walkerDerivRicciEntry (affineWalkerFun b c d) x 3 3 3 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 3 3 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 3 3 = 0 := by
      rw [walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb.contDiffOn hc.contDiffOn
        hd.contDiffOn hx]; linarith
    have h223 : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 3 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 2 3 2 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 2 = 0 := by
      rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) x 2 3 2,
        walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx,
        walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]
      linarith
    have h233 : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 3 3 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 3 2 +
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 3 = 0 := by
      rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) x 3 3 2,
        walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx,
        walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]
      linarith
    have hall : ∀ a0 a1 a2 : Fin 4,
        walkerDerivRicciEntry (affineWalkerFun b c d) x a0 a1 a2 +
          walkerDerivRicciEntry (affineWalkerFun b c d) x a1 a2 a0 +
          walkerDerivRicciEntry (affineWalkerFun b c d) x a2 a0 a1 = 0 := by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_
      all_goals
        first
        | exact h222
        | exact h333
        | linarith
        | (simp (disch := decide) only [walkerDerivRicciEntry_affineWalkerFun_of_lt
              hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]; ring)
    exact hall i j k

/-- **Counterexample to two-PDE sufficiency for cyclic-Ricci parallelism**: on $\mathbb{R}^4$, the
smooth affine Walker metric with $b = 0$, $c(x_3, x_4) = x_4$, $d = 0$ (i.e., $a(x) = x_2 x_4$)
satisfies both coordinate-diagonal PDEs $3 c c_3 - 2 c_{34} - 2 b c_4 + c b_4 = 0$ and
$3 b b_4 - 2 b_{34} + b c_3 - 2 c b_3 = 0$ identically on $\mathbb{R}^2$, yet fails to be
cyclic-Ricci parallel: at $x = (0, 0, 0, 1)$ and $X = \partial_3 + \partial_4$,
$(\nabla_X \rho)(X, X) = 1 \neq 0$. -/
theorem counterexample_cyclicRicciParallel_two_pde :
    let b : ℝ × ℝ → ℝ := fun _ ↦ 0
    let c : ℝ × ℝ → ℝ := fun u ↦ u.2
    let d : ℝ × ℝ → ℝ := fun _ ↦ 0
    have hb : ContDiff ℝ ∞ b := contDiff_const
    have hc : ContDiff ℝ ∞ c := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
    have hd : ContDiff ℝ ∞ d := contDiff_const
    let g := affineWalkerMetricUniv b c d hb hc hd
    let x0 : (⊤ : Opens (Fin 4 → ℝ)) := ⟨![0, 0, 0, 1], trivial⟩
    let X := coordField ⊤ 2 x0 + coordField ⊤ 3 x0
    IsWalkerMetric g ∧
      (∀ u : ℝ × ℝ,
        3 * c u * planeDeriv3 c u - 2 * planeDeriv34 c u -
          2 * b u * planeDeriv4 c u + planeDeriv4 b u * c u = 0 ∧
        3 * b u * planeDeriv4 b u - 2 * planeDeriv34 b u +
          b u * planeDeriv3 c u - 2 * c u * planeDeriv3 b u = 0) ∧
      g.leviCivitaConnection.derivRicciTensor x0 X X X = 1 ∧
      ¬ IsCyclicRicciParallelMetric g := by
  intro b c d hb hc hd g x0 X
  have hc3 : ∀ u : ℝ × ℝ, planeDeriv3 c u = 0 := fun u ↦ planeDeriv3_snd u
  have hc4 : ∀ u : ℝ × ℝ, planeDeriv4 c u = 1 := fun u ↦ planeDeriv4_snd u
  have hc34 : ∀ u : ℝ × ℝ, planeDeriv34 c u = 0 := fun u ↦ by
    rw [planeDeriv34_apply, show planeDeriv3 c = fun _ ↦ 0 from funext hc3, planeDeriv4_const]
  have hc44 : ∀ u : ℝ × ℝ, planeDeriv44 c u = 0 := fun u ↦ by
    rw [planeDeriv44_apply, show planeDeriv4 c = fun _ ↦ 1 from funext hc4, planeDeriv4_const]
  have h2eq : ∀ u : ℝ × ℝ,
      3 * c u * planeDeriv3 c u - 2 * planeDeriv34 c u -
        2 * b u * planeDeriv4 c u + planeDeriv4 b u * c u = 0 ∧
      3 * b u * planeDeriv4 b u - 2 * planeDeriv34 b u +
        b u * planeDeriv3 c u - 2 * c u * planeDeriv3 b u = 0 := fun u ↦ by
    have hb3 : planeDeriv3 b u = 0 := planeDeriv3_const 0 u
    have hb4 : planeDeriv4 b u = 0 := planeDeriv4_const 0 u
    have hb34 : planeDeriv34 b u = 0 := by
      rw [planeDeriv34_apply, show planeDeriv3 b = fun _ ↦ 0 from funext (planeDeriv3_const 0),
        planeDeriv4_const]
    rw [hc3 u, hc34 u, hb3, hb4, hb34]
    refine ⟨by change 3 * u.2 * 0 - 2 * 0 - 2 * 0 * planeDeriv4 c u + 0 * u.2 = 0; ring,
      by change 3 * 0 * 0 - 2 * 0 + 0 * 0 - 2 * u.2 * 0 = 0; ring⟩
  have hdiag : g.leviCivitaConnection.derivRicciTensor x0 X X X = 1 := by
    let T := g.leviCivitaConnection.derivRicciTensor x0
    have hT (i j k : Fin 4) :
        T (coordField ⊤ j x0) (coordField ⊤ k x0) (coordField ⊤ i x0) =
          walkerDerivRicciEntry (affineWalkerFun b c d) x0.1 i j k := by
      have hg : g = walkerMetricUniv (affineWalkerFun b c d)
          (contDiff_affineWalkerFun hb hc hd) := affineWalkerMetricUniv_def b c d hb hc hd
      have hcongr : ∀ {g₁ g₂ : TauCeti.Manifold.ContMDiffNondegenerateMetric
            (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := (⊤ : Opens (Fin 4 → ℝ)))}, g₁ = g₂ →
          g₁.leviCivitaConnection.derivRicciTensor =
            g₂.leviCivitaConnection.derivRicciTensor := by
        intro g₁ g₂ h; subst h; rfl
      change ((g.leviCivitaConnection.derivRicciTensor x0) (coordField ⊤ j x0)
          (coordField ⊤ k x0)) (coordField ⊤ i x0) = _
      rw [hcongr hg]
      exact derivRicciTensor_walkerMetricUniv_coordField (affineWalkerFun b c d)
        (contDiff_affineWalkerFun hb hc hd) x0 i j k
    have hx : x0.1 ∈ affineWalkerOpen ⊤ := mem_affineWalkerOpen_iff ⊤ x0.1 |>.mpr trivial
    have hb3_0 : planeDeriv3 b (x0.1 2, x0.1 3) = 0 := planeDeriv3_const 0 _
    have hb4_0 : planeDeriv4 b (x0.1 2, x0.1 3) = 0 := planeDeriv4_const 0 _
    have hb34_0 : planeDeriv34 b (x0.1 2, x0.1 3) = 0 := by
      rw [planeDeriv34_apply, show planeDeriv3 b = fun _ ↦ 0 from funext (planeDeriv3_const 0),
        planeDeriv4_const]
    have hb44_0 : planeDeriv44 b (x0.1 2, x0.1 3) = 0 := by
      rw [planeDeriv44_apply, show planeDeriv4 b = fun _ ↦ 0 from funext (planeDeriv4_const 0),
        planeDeriv4_const]
    have hb33_0 : planeDeriv33 b (x0.1 2, x0.1 3) = 0 := by
      rw [planeDeriv33_apply, show planeDeriv3 b = fun _ ↦ 0 from funext (planeDeriv3_const 0),
        planeDeriv3_const]
    have hc33_0 : planeDeriv33 c (x0.1 2, x0.1 3) = 0 := by
      rw [planeDeriv33_apply, show planeDeriv3 c = fun _ ↦ 0 from funext hc3, planeDeriv3_const]
    have hx3 : x0.1 3 = 1 := rfl
    have h222 : T (coordField ⊤ 2 x0) (coordField ⊤ 2 x0) (coordField ⊤ 2 x0) = 0 := by
      rw [hT 2 2 2, walkerDerivRicciEntry_affineWalkerFun_2_2_2 hb.contDiffOn hc.contDiffOn
        hd.contDiffOn hx, hc3, hc34, hb4_0]
      change (1 / 2 : ℝ) * (3 * x0.1 3 * 0 - 2 * 0 - 2 * 0 * planeDeriv4 c _ + 0 * x0.1 3) = 0
      ring
    have h333 : T (coordField ⊤ 3 x0) (coordField ⊤ 3 x0) (coordField ⊤ 3 x0) = 0 := by
      rw [hT 3 3 3, walkerDerivRicciEntry_affineWalkerFun_3_3_3 hb.contDiffOn hc.contDiffOn
        hd.contDiffOn hx, hc3, hb3_0, hb4_0, hb34_0]
      change (1 / 2 : ℝ) * (3 * 0 * 0 - 2 * 0 + 0 * 0 - 2 * x0.1 3 * 0) = 0
      ring
    have h223 : T (coordField ⊤ 2 x0) (coordField ⊤ 3 x0) (coordField ⊤ 2 x0) = 0 := by
      rw [hT 2 2 3, walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb.contDiffOn hc.contDiffOn
        hd.contDiffOn hx, hc3, hb3_0, hb4_0, hb34_0, hc33_0]
      change -(1 / 4 : ℝ) * (4 * x0.1 3 * 0 + 0 * 0 - 2 * 0 - 2 * 0 - 0 * 0) = 0
      ring
    have h232 : T (coordField ⊤ 3 x0) (coordField ⊤ 2 x0) (coordField ⊤ 2 x0) = 0 := by
      rw [hT 2 3 2, walkerDerivRicciEntry_comm, walkerDerivRicciEntry_affineWalkerFun_2_2_3
        hb.contDiffOn hc.contDiffOn hd.contDiffOn hx, hc3, hb3_0, hb4_0, hb34_0, hc33_0]
      change -(1 / 4 : ℝ) * (4 * x0.1 3 * 0 + 0 * 0 - 2 * 0 - 2 * 0 - 0 * 0) = 0
      ring
    have h322 : T (coordField ⊤ 2 x0) (coordField ⊤ 2 x0) (coordField ⊤ 3 x0) = 1 := by
      rw [hT 3 2 2, walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb.contDiffOn hc.contDiffOn
        hd.contDiffOn hx, hc4, hc44]
      change x0.1 3 * 1 - 0 = 1
      rw [hx3]; ring
    have h233 : T (coordField ⊤ 3 x0) (coordField ⊤ 3 x0) (coordField ⊤ 2 x0) = 0 := by
      rw [hT 2 3 3, walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb.contDiffOn hc.contDiffOn
        hd.contDiffOn hx, hb3_0, hb33_0]
      change (0 : ℝ) * 0 - 0 = 0
      ring
    have h323 : T (coordField ⊤ 2 x0) (coordField ⊤ 3 x0) (coordField ⊤ 3 x0) = 0 := by
      rw [hT 3 2 3, walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb.contDiffOn hc.contDiffOn
        hd.contDiffOn hx, hc3, hc34, hb4_0, hb44_0]
      change -(1 / 4 : ℝ) * (x0.1 3 * 0 + 4 * 0 * planeDeriv4 c _ - 2 * 0 - 2 * 0 - x0.1 3 * 0) =
        0
      ring
    have h332 : T (coordField ⊤ 3 x0) (coordField ⊤ 2 x0) (coordField ⊤ 3 x0) = 0 := by
      rw [hT 3 3 2, walkerDerivRicciEntry_comm, walkerDerivRicciEntry_affineWalkerFun_3_2_3
        hb.contDiffOn hc.contDiffOn hd.contDiffOn hx, hc3, hc34, hb4_0, hb44_0]
      change -(1 / 4 : ℝ) * (x0.1 3 * 0 + 4 * 0 * planeDeriv4 c _ - 2 * 0 - 2 * 0 - x0.1 3 * 0) =
        0
      ring
    change T X X X = 1
    dsimp only [X]
    simp only [map_add, add_apply]
    rw [h222, h232, h223, h233, h322, h332, h323, h333]
    ring
  have hnotA : ¬ IsCyclicRicciParallelMetric g := by
    intro hA
    rw [isCyclicRicciParallelMetric_iff_diag] at hA
    have h0 := hA x0 X
    rw [hdiag] at h0
    norm_num at h0
  exact ⟨isWalkerMetric_affineWalkerMetricUniv b c d hb hc hd, h2eq, hdiag, hnotA⟩

/-! ### 2. Ricci-Codazzi affine Walker metrics (Class $\mathcal{B}$) -/

/-- **Coordinate-derivative criterion for Ricci-Codazzi affine Walker metrics**:
`affineWalkerMetric U b c d hb hc hd` belongs to class $\mathcal{B}$ if and only if
$(\nabla_{\partial_3} \rho)_{34} = (\nabla_{\partial_4} \rho)_{33}$ and
$(\nabla_{\partial_3} \rho)_{44} = (\nabla_{\partial_4} \rho)_{34}$ everywhere on
`affineWalkerOpen U`. -/
theorem isRicciCodazziMetric_affineWalkerMetric_iff_derivRicci (U : Opens (ℝ × ℝ))
    (b c d : ℝ × ℝ → ℝ) (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U)
    (hd : ContDiffOn ℝ ∞ d U) :
    IsRicciCodazziMetric (affineWalkerMetric U b c d hb hc hd) ↔
      ∀ x ∈ affineWalkerOpen U,
        walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 3 =
          walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 2 ∧
        walkerDerivRicciEntry (affineWalkerFun b c d) x 2 3 3 =
          walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 3 := by
  rw [affineWalkerMetric_def, isRicciCodazziMetric_walkerMetric_iff]
  constructor
  · intro h x hx
    have h232 := h x hx 2 3 2
    rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) x 2 3 2] at h232
    exact ⟨h232, h x hx 2 3 3⟩
  · intro h x hx i j k
    obtain ⟨hA, hB⟩ := h x hx
    have h232 : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 3 2 =
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 2 := by
      rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) x 2 3 2]; exact hA
    have hall : ∀ a0 a1 a2 : Fin 4,
        walkerDerivRicciEntry (affineWalkerFun b c d) x a0 a1 a2 =
          walkerDerivRicciEntry (affineWalkerFun b c d) x a1 a0 a2 := by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_
      all_goals
        first
        | rfl
        | exact h232
        | exact h232.symm
        | exact hB
        | exact hB.symm
        | (simp (disch := decide) only [walkerDerivRicciEntry_affineWalkerFun_of_lt hb hc hd hx])
    exact hall i j k

/-- **Sharp two-PDE characterization of Ricci-Codazzi affine Walker metrics (Class $\mathcal{B}$,
local)**: `affineWalkerMetric U b c d hb hc hd` is Ricci-Codazzi if and only if on $U$ the
functions $b, c$ satisfy the Codazzi PDEs with coefficient $+4$ on $c c_4 - c_{44}$ and
$b b_3 - b_{33}$. -/
theorem isRicciCodazziMetric_affineWalkerMetric_iff (U : Opens (ℝ × ℝ))
    (b c d : ℝ × ℝ → ℝ) (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U)
    (hd : ContDiffOn ℝ ∞ d U) :
    IsRicciCodazziMetric (affineWalkerMetric U b c d hb hc hd) ↔
      ∀ u ∈ U,
        4 * c u * planeDeriv3 b u + b u * planeDeriv3 c u -
          2 * planeDeriv34 b u - 2 * planeDeriv33 c u - b u * planeDeriv4 b u +
          4 * c u * planeDeriv4 c u - 4 * planeDeriv44 c u = 0 ∧
        c u * planeDeriv4 b u + 4 * b u * planeDeriv4 c u -
          2 * planeDeriv44 b u - 2 * planeDeriv34 c u - c u * planeDeriv3 c u +
          4 * b u * planeDeriv3 b u - 4 * planeDeriv33 b u = 0 := by
  rw [isRicciCodazziMetric_affineWalkerMetric_iff_derivRicci]
  constructor
  · intro h u hu
    have hx := mem_affineWalkerOpen_lift hu
    obtain ⟨hA, hB⟩ := h ![0, 0, u.1, u.2] hx
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb hc hd hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb hc hd hx] at hA
    rw [walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb hc hd hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb hc hd hx] at hB
    have hx2 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 2 = u.1 := rfl
    have hx3 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 3 = u.2 := rfl
    rw [hx2, hx3] at hA hB
    exact ⟨by linarith, by linarith⟩
  · intro h x hx
    obtain ⟨h1, h2⟩ := h (x 2, x 3) hx
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb hc hd hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb hc hd hx,
      walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb hc hd hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb hc hd hx]
    exact ⟨by linarith, by linarith⟩

/-- **Sharp two-PDE characterization of Ricci-Codazzi affine Walker metrics (Class $\mathcal{B}$,
global)**: on $\mathbb{R}^4$, `affineWalkerMetricUniv b c d hb hc hd` is Ricci-Codazzi if and only
if the repaired two-PDE system holds everywhere on $\mathbb{R}^2$. -/
theorem isRicciCodazziMetric_affineWalkerMetricUniv_iff (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    IsRicciCodazziMetric (affineWalkerMetricUniv b c d hb hc hd) ↔
      ∀ u : ℝ × ℝ,
        4 * c u * planeDeriv3 b u + b u * planeDeriv3 c u -
          2 * planeDeriv34 b u - 2 * planeDeriv33 c u - b u * planeDeriv4 b u +
          4 * c u * planeDeriv4 c u - 4 * planeDeriv44 c u = 0 ∧
        c u * planeDeriv4 b u + 4 * b u * planeDeriv4 c u -
          2 * planeDeriv44 b u - 2 * planeDeriv34 c u - c u * planeDeriv3 c u +
          4 * b u * planeDeriv3 b u - 4 * planeDeriv33 b u = 0 := by
  rw [affineWalkerMetricUniv_def, walkerMetricUniv_def, isRicciCodazziMetric_walkerMetric_iff]
  constructor
  · intro h u
    have hu : u ∈ (⊤ : Opens (ℝ × ℝ)) := trivial
    have hx := mem_affineWalkerOpen_lift hu
    have hA := h ![0, 0, u.1, u.2] (mem_univ _) 2 3 2
    have hB := h ![0, 0, u.1, u.2] (mem_univ _) 2 3 3
    rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) ![0, 0, u.1, u.2] 2 3 2] at hA
    rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]
      at hA
    rw [walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx,
      walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]
      at hB
    have hx2 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 2 = u.1 := rfl
    have hx3 : (![0, 0, u.1, u.2] : Fin 4 → ℝ) 3 = u.2 := rfl
    rw [hx2, hx3] at hA hB
    exact ⟨by linarith, by linarith⟩
  · intro h x _ i j k
    have hx : x ∈ affineWalkerOpen ⊤ := mem_affineWalkerOpen_iff ⊤ x |>.mpr trivial
    obtain ⟨h1, h2⟩ := h (x 2, x 3)
    have hA : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 2 3 =
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 2 := by
      rw [walkerDerivRicciEntry_affineWalkerFun_2_2_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx,
        walkerDerivRicciEntry_affineWalkerFun_3_2_2 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]
      linarith
    have hB : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 3 3 =
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 3 := by
      rw [walkerDerivRicciEntry_affineWalkerFun_2_3_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx,
        walkerDerivRicciEntry_affineWalkerFun_3_2_3 hb.contDiffOn hc.contDiffOn hd.contDiffOn hx]
      linarith
    have h232 : walkerDerivRicciEntry (affineWalkerFun b c d) x 2 3 2 =
        walkerDerivRicciEntry (affineWalkerFun b c d) x 3 2 2 := by
      rw [walkerDerivRicciEntry_comm (affineWalkerFun b c d) x 2 3 2]; exact hA
    have hall : ∀ a0 a1 a2 : Fin 4,
        walkerDerivRicciEntry (affineWalkerFun b c d) x a0 a1 a2 =
          walkerDerivRicciEntry (affineWalkerFun b c d) x a1 a0 a2 := by
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        refine forall_fin4 ?_ ?_ ?_ ?_
      all_goals
        first
        | rfl
        | exact h232
        | exact h232.symm
        | exact hB
        | exact hB.symm
        | (simp (disch := decide) only [walkerDerivRicciEntry_affineWalkerFun_of_lt
              hb.contDiffOn hc.contDiffOn hd.contDiffOn hx])
    exact hall i j k

/-- **Counterexample to coefficient $2$ on $c c_4 - c_{44}$ and $b b_3 - b_{33}$ in the
Ricci-Codazzi PDEs**: on $\mathbb{R}^4$, the smooth affine Walker metric with $b(x_3, x_4) = -x_3$,
$c(x_3, x_4) = x_4$, $d = 0$ (i.e., $a(x) = -x_1 x_3 + x_2 x_4$) is genuinely Ricci-Codazzi
(`IsRicciCodazziMetric`), yet both expressions with $+2 c c_4 - 2 c_{44}$ and
$+2 b b_3 - 2 b_{33}$ evaluate to $-2 \neq 0$ at $(x_3, x_4) = (1, 1)$. -/
theorem counterexample_ricciCodazzi_printed_coeff :
    let b : ℝ × ℝ → ℝ := fun u ↦ -u.1
    let c : ℝ × ℝ → ℝ := fun u ↦ u.2
    let d : ℝ × ℝ → ℝ := fun _ ↦ 0
    have hb : ContDiff ℝ ∞ b := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.neg
    have hc : ContDiff ℝ ∞ c := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
    have hd : ContDiff ℝ ∞ d := contDiff_const
    let g := affineWalkerMetricUniv b c d hb hc hd
    let u0 : ℝ × ℝ := (1, 1)
    IsWalkerMetric g ∧
      IsRicciCodazziMetric g ∧
      (4 * c u0 * planeDeriv3 b u0 + b u0 * planeDeriv3 c u0 -
        2 * planeDeriv34 b u0 - 2 * planeDeriv33 c u0 - b u0 * planeDeriv4 b u0 +
        2 * c u0 * planeDeriv4 c u0 - 2 * planeDeriv44 c u0 = -2) ∧
      (c u0 * planeDeriv4 b u0 + 4 * b u0 * planeDeriv4 c u0 -
        2 * planeDeriv44 b u0 - 2 * planeDeriv34 c u0 - c u0 * planeDeriv3 c u0 +
        2 * b u0 * planeDeriv3 b u0 - 2 * planeDeriv33 b u0 = -2) := by
  intro b c d hb hc hd g u0
  have hb3 : ∀ u : ℝ × ℝ, planeDeriv3 b u = -1 := fun u ↦ by
    change planeDeriv3 (fun v ↦ -Prod.fst v) u = -1
    rw [planeDeriv3_neg, planeDeriv3_fst]
  have hb4 : ∀ u : ℝ × ℝ, planeDeriv4 b u = 0 := fun u ↦ by
    change planeDeriv4 (fun v ↦ -Prod.fst v) u = 0
    rw [planeDeriv4_neg, planeDeriv4_fst, neg_zero]
  have hb33 : ∀ u : ℝ × ℝ, planeDeriv33 b u = 0 := fun u ↦ by
    rw [planeDeriv33_apply, show planeDeriv3 b = fun _ ↦ -1 from funext hb3, planeDeriv3_const]
  have hb34 : ∀ u : ℝ × ℝ, planeDeriv34 b u = 0 := fun u ↦ by
    rw [planeDeriv34_apply, show planeDeriv3 b = fun _ ↦ -1 from funext hb3, planeDeriv4_const]
  have hb44 : ∀ u : ℝ × ℝ, planeDeriv44 b u = 0 := fun u ↦ by
    rw [planeDeriv44_apply, show planeDeriv4 b = fun _ ↦ 0 from funext hb4, planeDeriv4_const]
  have hc3 : ∀ u : ℝ × ℝ, planeDeriv3 c u = 0 := fun u ↦ planeDeriv3_snd u
  have hc4 : ∀ u : ℝ × ℝ, planeDeriv4 c u = 1 := fun u ↦ planeDeriv4_snd u
  have hc33 : ∀ u : ℝ × ℝ, planeDeriv33 c u = 0 := fun u ↦ by
    rw [planeDeriv33_apply, show planeDeriv3 c = fun _ ↦ 0 from funext hc3, planeDeriv3_const]
  have hc34 : ∀ u : ℝ × ℝ, planeDeriv34 c u = 0 := fun u ↦ by
    rw [planeDeriv34_apply, show planeDeriv3 c = fun _ ↦ 0 from funext hc3, planeDeriv4_const]
  have hc44 : ∀ u : ℝ × ℝ, planeDeriv44 c u = 0 := fun u ↦ by
    rw [planeDeriv44_apply, show planeDeriv4 c = fun _ ↦ 1 from funext hc4, planeDeriv4_const]
  have hB : IsRicciCodazziMetric g := by
    dsimp only [g]
    rw [isRicciCodazziMetric_affineWalkerMetricUniv_iff]
    intro u
    rw [hb3 u, hb4 u, hb33 u, hb34 u, hb44 u, hc3 u, hc4 u, hc33 u, hc34 u, hc44 u]
    refine ⟨by change 4 * u.2 * (-1) + (-u.1) * 0 - 2 * 0 - 2 * 0 - (-u.1) * 0 +
        4 * u.2 * 1 - 4 * 0 = 0; ring,
      by change u.2 * 0 + 4 * (-u.1) * 1 - 2 * 0 - 2 * 0 - u.2 * 0 +
        4 * (-u.1) * (-1) - 4 * 0 = 0; ring⟩
  refine ⟨isWalkerMetric_affineWalkerMetricUniv b c d hb hc hd, hB, ?_, ?_⟩
  · rw [hb3 u0, hb4 u0, hb34 u0, hc3 u0, hc4 u0, hc33 u0, hc44 u0]
    change 4 * (1 : ℝ) * (-1) + (-1) * 0 - 2 * 0 - 2 * 0 - (-1) * 0 +
      2 * (1 : ℝ) * 1 - 2 * 0 = -2
    ring
  · rw [hb3 u0, hb4 u0, hb33 u0, hb44 u0, hc3 u0, hc4 u0, hc34 u0]
    change (1 : ℝ) * 0 + 4 * (-1) * 1 - 2 * 0 - 2 * 0 - (1 : ℝ) * 0 +
      2 * (-1) * (-1) - 2 * 0 = -2
    ring

/-! ### 3. Gray's inclusion hierarchy and strict-separation witnesses -/

/-- Every Einstein affine Walker metric is Ricci-parallel ($\mathcal{E} \subseteq \mathcal{P}$). -/
theorem IsEinsteinMetric.isRicciParallelMetric_affineWalkerMetric {U : Opens (ℝ × ℝ)}
    {b c d : ℝ × ℝ → ℝ} (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U)
    (hd : ContDiffOn ℝ ∞ d U)
    (hE : IsEinsteinMetric (affineWalkerMetric U b c d hb hc hd)) :
    IsRicciParallelMetric (affineWalkerMetric U b c d hb hc hd) :=
  hE.isRicciParallelMetric_of_isScalarFlat (isScalarFlat_affineWalkerMetric U b c d hb hc hd)

/-- Every global Einstein affine Walker metric is Ricci-parallel
($\mathcal{E} \subseteq \mathcal{P}$). -/
theorem IsEinsteinMetric.isRicciParallelMetric_affineWalkerMetricUniv {b c d : ℝ × ℝ → ℝ}
    {hb : ContDiff ℝ ∞ b} {hc : ContDiff ℝ ∞ c} {hd : ContDiff ℝ ∞ d}
    (hE : IsEinsteinMetric (affineWalkerMetricUniv b c d hb hc hd)) :
    IsRicciParallelMetric (affineWalkerMetricUniv b c d hb hc hd) :=
  hE.isRicciParallelMetric_of_isScalarFlat (isScalarFlat_affineWalkerMetricUniv b c d hb hc hd)

/-- **Gray's hierarchy on local affine Walker metrics**:
$\mathcal{E} \subseteq \mathcal{P} = \mathcal{A} \cap \mathcal{B} \subseteq \mathcal{A} \cup
\mathcal{B} \subseteq \mathcal{C}$. -/
theorem gray_hierarchy_affineWalkerMetric (U : Opens (ℝ × ℝ)) (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    let g := affineWalkerMetric U b c d hb hc hd
    (IsEinsteinMetric g → IsRicciParallelMetric g) ∧
      (IsRicciParallelMetric g ↔ IsCyclicRicciParallelMetric g ∧ IsRicciCodazziMetric g) ∧
      ((IsCyclicRicciParallelMetric g ∨ IsRicciCodazziMetric g) → HasConstScalarCurvature g) := by
  intro g
  exact ⟨fun hE ↦ hE.isRicciParallelMetric_affineWalkerMetric hb hc hd,
    isRicciParallelMetric_iff_cyclic_and_codazzi g,
    fun _ ↦ hasConstScalarCurvature_affineWalkerMetric U b c d hb hc hd⟩

/-- **Gray's hierarchy on global affine Walker metrics on $\mathbb{R}^4$**:
$\mathcal{E} \subseteq \mathcal{P} = \mathcal{A} \cap \mathcal{B} \subseteq \mathcal{A} \cup
\mathcal{B} \subseteq \mathcal{C}$. -/
theorem gray_hierarchy_affineWalkerMetricUniv (b c d : ℝ × ℝ → ℝ)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    let g := affineWalkerMetricUniv b c d hb hc hd
    (IsEinsteinMetric g → IsRicciParallelMetric g) ∧
      (IsRicciParallelMetric g ↔ IsCyclicRicciParallelMetric g ∧ IsRicciCodazziMetric g) ∧
      ((IsCyclicRicciParallelMetric g ∨ IsRicciCodazziMetric g) → HasConstScalarCurvature g) := by
  intro g
  exact ⟨fun hE ↦ hE.isRicciParallelMetric_affineWalkerMetricUniv,
    isRicciParallelMetric_iff_cyclic_and_codazzi g,
    fun _ ↦ hasConstScalarCurvature_affineWalkerMetricUniv b c d hb hc hd⟩

/-- **Strict inclusion $\mathcal{E} \subsetneq \mathcal{P}$**: on $\mathbb{R}^4$, the affine
Walker metric with constant $b = 1$, $c = 0$, $d = 0$ (i.e., $a(x) = x_1$) is Ricci-parallel (and
hence in $\mathcal{A}$ and $\mathcal{B}$) but not Einstein. -/
theorem strict_inclusion_einstein_subset_parallel_witness :
    let b : ℝ × ℝ → ℝ := fun _ ↦ 1
    let c : ℝ × ℝ → ℝ := fun _ ↦ 0
    let d : ℝ × ℝ → ℝ := fun _ ↦ 0
    have hb : ContDiff ℝ ∞ b := contDiff_const
    have hc : ContDiff ℝ ∞ c := contDiff_const
    have hd : ContDiff ℝ ∞ d := contDiff_const
    let g := affineWalkerMetricUniv b c d hb hc hd
    IsWalkerMetric g ∧ IsRicciParallelMetric g ∧ ¬ IsEinsteinMetric g := by
  intro b c d hb hc hd g
  have hP : IsRicciParallelMetric g := by
    dsimp only [g]
    rw [isRicciParallelMetric_affineWalkerMetricUniv_iff_smooth]
    intro u
    have hb3 : planeDeriv3 b u = 0 := planeDeriv3_const 1 u
    have hb4 : planeDeriv4 b u = 0 := planeDeriv4_const 1 u
    have hc3 : planeDeriv3 c u = 0 := planeDeriv3_const 0 u
    have hc4 : planeDeriv4 c u = 0 := planeDeriv4_const 0 u
    have hb33 : planeDeriv33 b u = 0 := by
      rw [planeDeriv33_apply, show planeDeriv3 b = fun _ ↦ 0 from funext (planeDeriv3_const 1),
        planeDeriv3_const]
    have hb34 : planeDeriv34 b u = 0 := by
      rw [planeDeriv34_apply, show planeDeriv3 b = fun _ ↦ 0 from funext (planeDeriv3_const 1),
        planeDeriv4_const]
    have hb44 : planeDeriv44 b u = 0 := by
      rw [planeDeriv44_apply, show planeDeriv4 b = fun _ ↦ 0 from funext (planeDeriv4_const 1),
        planeDeriv4_const]
    have hc33 : planeDeriv33 c u = 0 := by
      rw [planeDeriv33_apply, show planeDeriv3 c = fun _ ↦ 0 from funext (planeDeriv3_const 0),
        planeDeriv3_const]
    have hc34 : planeDeriv34 c u = 0 := by
      rw [planeDeriv34_apply, show planeDeriv3 c = fun _ ↦ 0 from funext (planeDeriv3_const 0),
        planeDeriv4_const]
    have hc44 : planeDeriv44 c u = 0 := by
      rw [planeDeriv44_apply, show planeDeriv4 c = fun _ ↦ 0 from funext (planeDeriv4_const 0),
        planeDeriv4_const]
    rw [hb3, hb4, hc3, hc4, hb33, hb34, hb44, hc33, hc34, hc44]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hnotE : ¬ IsEinsteinMetric g := by
    intro hE
    dsimp only [g] at hE
    rw [isEinsteinMetric_affineWalkerMetricUniv_iff] at hE
    have h0 := (hE (0, 0)).1
    rw [planeDeriv3_const] at h0
    norm_num [b] at h0
  exact ⟨isWalkerMetric_affineWalkerMetricUniv b c d hb hc hd, hP, hnotE⟩

/-- **Strict inclusion $\mathcal{P} \subsetneq \mathcal{B} \subseteq \mathcal{A} \cup
\mathcal{B}$**: on $\mathbb{R}^4$, $b(x_3, x_4) = -x_3$, $c(x_3, x_4) = x_4$, $d = 0$ is
Ricci-Codazzi but neither cyclic-Ricci parallel nor Ricci-parallel. -/
theorem strict_inclusion_parallel_subset_codazzi_witness :
    let b : ℝ × ℝ → ℝ := fun u ↦ -u.1
    let c : ℝ × ℝ → ℝ := fun u ↦ u.2
    let d : ℝ × ℝ → ℝ := fun _ ↦ 0
    have hb : ContDiff ℝ ∞ b := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.neg
    have hc : ContDiff ℝ ∞ c := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
    have hd : ContDiff ℝ ∞ d := contDiff_const
    let g := affineWalkerMetricUniv b c d hb hc hd
    IsWalkerMetric g ∧ IsRicciCodazziMetric g ∧
      ¬ IsCyclicRicciParallelMetric g ∧ ¬ IsRicciParallelMetric g := by
  intro b c d hb hc hd g
  have hB : IsRicciCodazziMetric g := counterexample_ricciCodazzi_printed_coeff.2.1
  have hnotA : ¬ IsCyclicRicciParallelMetric g := by
    intro hA
    have h2 := hA
    dsimp only [g] at h2
    rw [isCyclicRicciParallelMetric_affineWalkerMetricUniv_iff] at h2
    have h0 := (h2 (1, 1)).2.2.1
    have hb3 : ∀ u : ℝ × ℝ, planeDeriv3 b u = -1 := fun u ↦ by
      change planeDeriv3 (fun v ↦ -Prod.fst v) u = -1
      rw [planeDeriv3_neg, planeDeriv3_fst]
    have hb4 : ∀ u : ℝ × ℝ, planeDeriv4 b u = 0 := fun u ↦ by
      change planeDeriv4 (fun v ↦ -Prod.fst v) u = 0
      rw [planeDeriv4_neg, planeDeriv4_fst, neg_zero]
    have hb34 : planeDeriv34 b (1, 1) = 0 := by
      rw [planeDeriv34_apply, show planeDeriv3 b = fun _ ↦ -1 from funext hb3, planeDeriv4_const]
    have hc3 : ∀ u : ℝ × ℝ, planeDeriv3 c u = 0 := fun u ↦ planeDeriv3_snd u
    have hc4 : ∀ u : ℝ × ℝ, planeDeriv4 c u = 1 := fun u ↦ planeDeriv4_snd u
    have hc33 : planeDeriv33 c (1, 1) = 0 := by
      rw [planeDeriv33_apply, show planeDeriv3 c = fun _ ↦ 0 from funext hc3, planeDeriv3_const]
    have hc44 : planeDeriv44 c (1, 1) = 0 := by
      rw [planeDeriv44_apply, show planeDeriv4 c = fun _ ↦ 1 from funext hc4, planeDeriv4_const]
    rw [hb3 (1, 1), hb4 (1, 1), hb34, hc3 (1, 1), hc4 (1, 1), hc33, hc44] at h0
    norm_num [b, c] at h0
  exact ⟨isWalkerMetric_affineWalkerMetricUniv b c d hb hc hd, hB, hnotA,
    fun hP ↦ hnotA hP.isCyclicRicciParallelMetric⟩

/-- **Strict inclusion $\mathcal{A} \cup \mathcal{B} \subsetneq \mathcal{C}$**: on $\mathbb{R}^4$,
$b = 0$, $c(x_3, x_4) = x_4$, $d = 0$ belongs to class $\mathcal{C}$ (scalar-flat) but lies in
neither $\mathcal{A}$ nor $\mathcal{B}$. -/
theorem strict_inclusion_union_subset_constScalar_witness :
    let b : ℝ × ℝ → ℝ := fun _ ↦ 0
    let c : ℝ × ℝ → ℝ := fun u ↦ u.2
    let d : ℝ × ℝ → ℝ := fun _ ↦ 0
    have hb : ContDiff ℝ ∞ b := contDiff_const
    have hc : ContDiff ℝ ∞ c := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
    have hd : ContDiff ℝ ∞ d := contDiff_const
    let g := affineWalkerMetricUniv b c d hb hc hd
    IsWalkerMetric g ∧ HasConstScalarCurvature g ∧
      ¬ IsCyclicRicciParallelMetric g ∧ ¬ IsRicciCodazziMetric g := by
  intro b c d hb hc hd g
  have hC : HasConstScalarCurvature g :=
    hasConstScalarCurvature_affineWalkerMetricUniv b c d hb hc hd
  have hnotA : ¬ IsCyclicRicciParallelMetric g := counterexample_cyclicRicciParallel_two_pde.2.2.2
  have hnotB : ¬ IsRicciCodazziMetric g := by
    intro hB
    dsimp only [g] at hB
    rw [isRicciCodazziMetric_affineWalkerMetricUniv_iff] at hB
    have h0 := (hB (0, 1)).1
    have hb3 : planeDeriv3 b (0, 1) = 0 := planeDeriv3_const 0 _
    have hb4 : planeDeriv4 b (0, 1) = 0 := planeDeriv4_const 0 _
    have hb34 : planeDeriv34 b (0, 1) = 0 := by
      rw [planeDeriv34_apply, show planeDeriv3 b = fun _ ↦ 0 from funext (planeDeriv3_const 0),
        planeDeriv4_const]
    have hc3 : ∀ u : ℝ × ℝ, planeDeriv3 c u = 0 := fun u ↦ planeDeriv3_snd u
    have hc4 : planeDeriv4 c (0, 1) = 1 := planeDeriv4_snd (0, 1)
    have hc33 : planeDeriv33 c (0, 1) = 0 := by
      rw [planeDeriv33_apply, show planeDeriv3 c = fun _ ↦ 0 from funext hc3, planeDeriv3_const]
    have hc44 : planeDeriv44 c (0, 1) = 0 := by
      rw [planeDeriv44_apply, show planeDeriv4 c = fun _ ↦ 1 from funext fun u ↦ planeDeriv4_snd u,
        planeDeriv4_const]
    rw [hb3, hb4, hb34, hc3, hc4, hc33, hc44] at h0
    norm_num [b, c] at h0
  exact ⟨isWalkerMetric_affineWalkerMetricUniv b c d hb hc hd, hC, hnotA, hnotB⟩

end Papers.arxiv_2410_06445

end
