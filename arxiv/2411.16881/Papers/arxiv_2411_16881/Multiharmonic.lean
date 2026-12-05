module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Axinn, Calvin Osborne, Kasso A.
   Okoudjou, Olivia Rigatti, Helen Shi, "Orthogonal Polynomials on Bubble-Diamond Fractals",
   arXiv:2411.16881v1, https://arxiv.org/abs/2411.16881. Copyright (c) 2025 Elena Axinn, Calvin
   Osborne, Kasso A. Okoudjou, Olivia Rigatti, Helen Shi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16881.DirichletExistence
import Mathlib.Data.Matrix.Basic

/-!
# Polynomials (Multiharmonic Functions) on Bubble-Diamond Fractals

This module formalizes Section 3 of Axinn, Osborne, Okoudjou, Rigatti, and Shi
(`arXiv:2411.16881`):

- **Iterated weak Laplacian and multiharmonic spaces $\mathcal{H}_j$**
  (`HasIteratedWeakLaplacian`, `iteratedWeakLaplacian`, `InMultiharmonicSpace`,
  Definition `def:poly`).
- **Multiharmonic basis $\{f_{jk}\}$** (`multiharmonicBasis`, Proposition `prop:polyexpan`):
  constructed recursively by $f_{01} = \psi_{q_1}^{(0)}$, $f_{02} = \psi_{q_2}^{(0)}$, and
  $f_{(j+1)k} = G_{\mathrm{op}}(f_{jk})$ so that $\Delta^{j+1} f_{jk} = 0$ and
  $\Delta^m f_{jk}(q_n) = \delta_{jm}\delta_{kn}$.
- **Basis expansion and cell scaling** (`multiharmonic_expansion`,
  `multiharmonicBasis_linearIndependent`, `multiharmonicBasis_cell_scaling`,
  Equations `\eqref{basisexpan}` and `\eqref{eq:}`).
- **Harmonic extension matrices** (`harmonicExtMatrix`, `harmonic_cell_matrix`,
  Equation `\eqref{eq:harmonicExtension}`).
- **Basis inner products $I(jk, j'k')$ and recursive parameters $a_\ell, b_\ell, p_\ell, q_\ell$**
  (`multiharmonicInner`, `polyInnerA`, `polyInnerB`, `polyCellP`, `polyCellQ`,
  Theorems `prop:recinner` and `recurvaluesgraphs`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

/-! ### Linearity of the Weak Laplacian and Iterated Laplacians -/

theorem hasWeakLaplacian_add {b : ℕ} (hb : 1 ≤ b)
    {u₁ u₂ f₁ f₂ : BubbleDiamondFractal b → ℝ}
    (h₁ : HasWeakLaplacian b u₁ f₁) (h₂ : HasWeakLaplacian b u₂ f₂) :
    HasWeakLaplacian b (u₁ + u₂) (f₁ + f₂) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  refine ⟨inEnergyDom_add hb h₁.1 h₂.1, h₁.2.1.add h₂.2.1, fun g hg hq1 hq2 ↦ ?_⟩
  have he1 := h₁.2.2 g hg hq1 hq2
  have he2 := h₂.2.2 g hg hq1 hq2
  have hres : restrictStar (u₁ + u₂) = restrictStar u₁ + restrictStar u₂ := rfl
  rw [hres, energyForm_symm, energyForm_add_right hb hg.2 h₁.1.2 h₂.1.2,
    energyForm_symm b (restrictStar g) _, energyForm_symm b (restrictStar g) _, he1, he2]
  have hint1 : Integrable (fun p ↦ f₁ p * g p) (selfSimilarMeasure b) :=
    (h₁.2.1.mul hg.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun p ↦ f₂ p * g p) (selfSimilarMeasure b) :=
    (h₂.2.1.mul hg.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun : (fun p ↦ (f₁ + f₂) p * g p) = fun p ↦ f₁ p * g p + f₂ p * g p := by
    ext p; simp [add_mul]
  rw [hfun, integral_add hint1 hint2]
  ring

theorem hasWeakLaplacian_sub {b : ℕ} (hb : 1 ≤ b)
    {u₁ u₂ f₁ f₂ : BubbleDiamondFractal b → ℝ}
    (h₁ : HasWeakLaplacian b u₁ f₁) (h₂ : HasWeakLaplacian b u₂ f₂) :
    HasWeakLaplacian b (u₁ - u₂) (f₁ - f₂) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  refine ⟨inEnergyDom_sub hb h₁.1 h₂.1, h₁.2.1.sub h₂.2.1, fun g hg hq1 hq2 ↦ ?_⟩
  have he1 := h₁.2.2 g hg hq1 hq2
  have he2 := h₂.2.2 g hg hq1 hq2
  have hres : restrictStar (u₁ - u₂) = restrictStar u₁ - restrictStar u₂ := rfl
  rw [hres, energyForm_symm, energyForm_sub_right hb hg.2 h₁.1.2 h₂.1.2,
    energyForm_symm b (restrictStar g) _, energyForm_symm b (restrictStar g) _, he1, he2]
  have hint1 : Integrable (fun p ↦ f₁ p * g p) (selfSimilarMeasure b) :=
    (h₁.2.1.mul hg.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun p ↦ f₂ p * g p) (selfSimilarMeasure b) :=
    (h₂.2.1.mul hg.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun : (fun p ↦ (f₁ - f₂) p * g p) = fun p ↦ f₁ p * g p - f₂ p * g p := by
    ext p; simp [sub_mul]
  rw [hfun, integral_sub hint1 hint2]
  ring

theorem hasWeakLaplacian_smul {b : ℕ} (hb : 1 ≤ b) (c : ℝ)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f) :
    HasWeakLaplacian b (c • u) (c • f) := by
  refine ⟨inEnergyDom_smul c hu.1, hu.2.1.const_smul c, fun g hg hq1 hq2 ↦ ?_⟩
  have he := hu.2.2 g hg hq1 hq2
  have hres : restrictStar (c • u) = c • restrictStar u := rfl
  rw [hres, energyForm_symm, energyForm_smul_right hb c hg.2 hu.1.2,
    energyForm_symm b (restrictStar g) _, he]
  have hfun : (fun p ↦ (c • f) p * g p) = fun p ↦ c * (f p * g p) := by
    ext p; simp [mul_assoc]
  rw [hfun, integral_const_mul]
  ring

/-- Relational predicate for the $m$-th iterated weak Laplacian $\Delta^m u = f$. -/
def HasIteratedWeakLaplacian (b : ℕ) :
    ℕ → (BubbleDiamondFractal b → ℝ) → (BubbleDiamondFractal b → ℝ) → Prop
  | 0, u, f => Continuous u ∧ u = f
  | m + 1, u, f => ∃ g, HasWeakLaplacian b u g ∧ HasIteratedWeakLaplacian b m g f

/-- Canonical $m$-th iterated weak Laplacian $\Delta^m u : K_b \to \mathbb{R}$. -/
def iteratedWeakLaplacian (b : ℕ) :
    ℕ → (BubbleDiamondFractal b → ℝ) → (BubbleDiamondFractal b → ℝ)
  | 0, u => u
  | m + 1, u => iteratedWeakLaplacian b m (weakLaplacian b u)

theorem iteratedWeakLaplacian_zero (b : ℕ) (u : BubbleDiamondFractal b → ℝ) :
    iteratedWeakLaplacian b 0 u = u :=
  rfl

theorem iteratedWeakLaplacian_succ (b m : ℕ) (u : BubbleDiamondFractal b → ℝ) :
    iteratedWeakLaplacian b (m + 1) u = iteratedWeakLaplacian b m (weakLaplacian b u) :=
  rfl

theorem HasIteratedWeakLaplacian.eq_iteratedWeakLaplacian {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) → {u f : BubbleDiamondFractal b → ℝ} →
      HasIteratedWeakLaplacian b m u f → iteratedWeakLaplacian b m u = f
  | 0, _, _, ⟨_, rfl⟩ => rfl
  | m + 1, u, f, ⟨g, hg, hgm⟩ => by
      unfold iteratedWeakLaplacian
      rw [hg.eq_weakLaplacian hb]
      exact hgm.eq_iteratedWeakLaplacian hb m

theorem HasIteratedWeakLaplacian.continuous {b : ℕ} :
    (m : ℕ) → {u f : BubbleDiamondFractal b → ℝ} →
      HasIteratedWeakLaplacian b m u f → Continuous u
  | 0, _, _, ⟨hu, _⟩ => hu
  | _ + 1, _, _, ⟨_, hg, _⟩ => hg.1.1

theorem hasIteratedWeakLaplacian_zero {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) → HasIteratedWeakLaplacian b m 0 0
  | 0 => ⟨continuous_const, rfl⟩
  | m + 1 => ⟨0, hasWeakLaplacian_zero hb 0, hasIteratedWeakLaplacian_zero hb m⟩

theorem hasIteratedWeakLaplacian_add {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) → {u₁ u₂ f₁ f₂ : BubbleDiamondFractal b → ℝ} →
      HasIteratedWeakLaplacian b m u₁ f₁ → HasIteratedWeakLaplacian b m u₂ f₂ →
      HasIteratedWeakLaplacian b m (u₁ + u₂) (f₁ + f₂)
  | 0, _, _, _, _, ⟨hu₁, rfl⟩, ⟨hu₂, rfl⟩ => ⟨hu₁.add hu₂, rfl⟩
  | m + 1, _, _, _, _, ⟨g₁, hg₁, hm₁⟩, ⟨g₂, hg₂, hm₂⟩ =>
      ⟨g₁ + g₂, hasWeakLaplacian_add hb hg₁ hg₂, hasIteratedWeakLaplacian_add hb m hm₁ hm₂⟩

theorem hasIteratedWeakLaplacian_sub {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) → {u₁ u₂ f₁ f₂ : BubbleDiamondFractal b → ℝ} →
      HasIteratedWeakLaplacian b m u₁ f₁ → HasIteratedWeakLaplacian b m u₂ f₂ →
      HasIteratedWeakLaplacian b m (u₁ - u₂) (f₁ - f₂)
  | 0, _, _, _, _, ⟨hu₁, rfl⟩, ⟨hu₂, rfl⟩ => ⟨hu₁.sub hu₂, rfl⟩
  | m + 1, _, _, _, _, ⟨g₁, hg₁, hm₁⟩, ⟨g₂, hg₂, hm₂⟩ =>
      ⟨g₁ - g₂, hasWeakLaplacian_sub hb hg₁ hg₂, hasIteratedWeakLaplacian_sub hb m hm₁ hm₂⟩

theorem hasIteratedWeakLaplacian_smul {b : ℕ} (hb : 1 ≤ b) (c : ℝ) :
    (m : ℕ) → {u f : BubbleDiamondFractal b → ℝ} →
      HasIteratedWeakLaplacian b m u f → HasIteratedWeakLaplacian b m (c • u) (c • f)
  | 0, _, _, ⟨hu, rfl⟩ => ⟨hu.const_smul c, rfl⟩
  | m + 1, _, _, ⟨g, hg, hm⟩ =>
      ⟨c • g, hasWeakLaplacian_smul hb c hg, hasIteratedWeakLaplacian_smul hb c m hm⟩

/-- The space $\mathcal{H}_j = \{f : \Delta^{j+1} f = 0\}$ of polynomials of degree at most $j$
on $K_b$ (Definition `def:poly`). -/
def InMultiharmonicSpace (b j : ℕ) (u : BubbleDiamondFractal b → ℝ) : Prop :=
  HasIteratedWeakLaplacian b (j + 1) u 0

theorem InMultiharmonicSpace_def (b j : ℕ) (u : BubbleDiamondFractal b → ℝ) :
    InMultiharmonicSpace b j u ↔ HasIteratedWeakLaplacian b (j + 1) u 0 :=
  Iff.rfl

theorem inMultiharmonicSpace_zero {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    InMultiharmonicSpace b j 0 :=
  hasIteratedWeakLaplacian_zero hb (j + 1)

theorem inMultiharmonicSpace_add {b : ℕ} (hb : 1 ≤ b) (j : ℕ)
    {u v : BubbleDiamondFractal b → ℝ}
    (hu : InMultiharmonicSpace b j u) (hv : InMultiharmonicSpace b j v) :
    InMultiharmonicSpace b j (u + v) := by
  simpa only [InMultiharmonicSpace, add_zero] using hasIteratedWeakLaplacian_add hb (j + 1) hu hv

theorem inMultiharmonicSpace_sub {b : ℕ} (hb : 1 ≤ b) (j : ℕ)
    {u v : BubbleDiamondFractal b → ℝ}
    (hu : InMultiharmonicSpace b j u) (hv : InMultiharmonicSpace b j v) :
    InMultiharmonicSpace b j (u - v) := by
  simpa only [InMultiharmonicSpace, sub_zero] using hasIteratedWeakLaplacian_sub hb (j + 1) hu hv

theorem inMultiharmonicSpace_smul {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (c : ℝ)
    {u : BubbleDiamondFractal b → ℝ} (hu : InMultiharmonicSpace b j u) :
    InMultiharmonicSpace b j (c • u) := by
  simpa only [InMultiharmonicSpace, smul_zero] using
    hasIteratedWeakLaplacian_smul hb c (j + 1) hu

private theorem hasIteratedWeakLaplacian_step {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) → {u g f : BubbleDiamondFractal b → ℝ} →
      HasIteratedWeakLaplacian b m u g → HasWeakLaplacian b g f →
      HasIteratedWeakLaplacian b (m + 1) u f
  | 0, _, _, _, ⟨_, rfl⟩, hgf => ⟨_, hgf, hgf.2.1, rfl⟩
  | m + 1, _, _, _, ⟨g', hug', hgm⟩, hgf =>
      ⟨g', hug', hasIteratedWeakLaplacian_step hb m hgm hgf⟩

theorem inMultiharmonicSpace_succ {b : ℕ} (hb : 1 ≤ b) (j : ℕ)
    {u : BubbleDiamondFractal b → ℝ} (hu : InMultiharmonicSpace b j u) :
    InMultiharmonicSpace b (j + 1) u :=
  hasIteratedWeakLaplacian_step hb (j + 1) hu (hasWeakLaplacian_zero hb 0)

/-! ### Multiharmonic Basis $\{f_{jk}\}$ and Proposition `prop:polyexpan` -/

/-- Recursive multiharmonic basis functions $f_{jk}$ on $K_b$ ($j \ge 0$, $k \in \mathrm{Fin}\,2$),
where $f_{01} = \psi_{q_1}^{(0)}$, $f_{02} = \psi_{q_2}^{(0)}$, and
$f_{(j+1)k} = G_{\mathrm{op}}(f_{jk})$ satisfies $\Delta f_{(j+1)k} = f_{jk}$ with zero
Dirichlet boundary values. -/
def multiharmonicBasis (b : ℕ) : ℕ → Fin 2 → BubbleDiamondFractal b → ℝ
  | 0, ⟨0, _⟩ => harmonicBasis01 b
  | 0, ⟨1, _⟩ => harmonicBasis02 b
  | j + 1, k => greenOperator b (multiharmonicBasis b j k)

theorem multiharmonicBasis_zero_zero (b : ℕ) :
    multiharmonicBasis b 0 0 = harmonicBasis01 b :=
  rfl

theorem multiharmonicBasis_zero_one (b : ℕ) :
    multiharmonicBasis b 0 1 = harmonicBasis02 b :=
  rfl

theorem multiharmonicBasis_succ (b j : ℕ) (k : Fin 2) :
    multiharmonicBasis b (j + 1) k = greenOperator b (multiharmonicBasis b j k) :=
  rfl

theorem continuous_multiharmonicBasis {b : ℕ} (hb : 1 ≤ b) :
    (j : ℕ) → (k : Fin 2) → Continuous (multiharmonicBasis b j k)
  | 0, ⟨0, _⟩ => tentFunction_continuous b 0 _
  | 0, ⟨1, _⟩ => tentFunction_continuous b 0 _
  | j + 1, k => continuous_greenOperator hb (continuous_multiharmonicBasis hb j k)

theorem hasWeakLaplacian_multiharmonicBasis_zero {b : ℕ} (hb : 1 ≤ b) :
    (k : Fin 2) → HasWeakLaplacian b (multiharmonicBasis b 0 k) 0
  | ⟨0, _⟩ => hasWeakLaplacian_harmonicBasis01 hb
  | ⟨1, _⟩ => hasWeakLaplacian_harmonicBasis02 hb

theorem hasWeakLaplacian_multiharmonicBasis_succ {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (k : Fin 2) :
    HasWeakLaplacian b (multiharmonicBasis b (j + 1) k) (multiharmonicBasis b j k) :=
  (dirichlet_solver hb (continuous_multiharmonicBasis hb j k)).1

theorem multiharmonicBasis_zero_q1 {b : ℕ} (hb : 1 ≤ b) (k : Fin 2) :
    multiharmonicBasis b 0 k (q1Fractal b) = if k = 0 then 1 else 0 := by
  fin_cases k
  · unfold multiharmonicBasis
    rw [harmonicBasis01_def, q1Fractal_def, ← toVertexStar_q1Vertex b 0,
      tentFunction_toVertexStar hb]
    simp
  · unfold multiharmonicBasis
    rw [harmonicBasis02_def]
    simpa using tentFunction_q1Fractal_eq_zero hb 0 (q1Vertex_ne_q2Vertex b 0).symm

theorem multiharmonicBasis_zero_q2 {b : ℕ} (hb : 1 ≤ b) (k : Fin 2) :
    multiharmonicBasis b 0 k (q2Fractal b) = if k = 1 then 1 else 0 := by
  fin_cases k
  · unfold multiharmonicBasis
    rw [harmonicBasis01_def]
    simpa using tentFunction_q2Fractal_eq_zero hb 0 (q1Vertex_ne_q2Vertex b 0)
  · unfold multiharmonicBasis
    rw [harmonicBasis02_def, q2Fractal_def, ← toVertexStar_q2Vertex b 0,
      tentFunction_toVertexStar hb]
    simp

theorem multiharmonicBasis_succ_q1 {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (k : Fin 2) :
    multiharmonicBasis b (j + 1) k (q1Fractal b) = 0 :=
  greenOperator_q1 hb _

theorem multiharmonicBasis_succ_q2 {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (k : Fin 2) :
    multiharmonicBasis b (j + 1) k (q2Fractal b) = 0 :=
  greenOperator_q2 hb _

theorem hasIteratedWeakLaplacian_multiharmonicBasis_le {b : ℕ} (hb : 1 ≤ b) :
    (m j : ℕ) → (hm : m ≤ j) → (k : Fin 2) →
      HasIteratedWeakLaplacian b m (multiharmonicBasis b j k) (multiharmonicBasis b (j - m) k)
  | 0, j, _, k => ⟨continuous_multiharmonicBasis hb j k, by simp⟩
  | m + 1, 0, hm, _ => by omega
  | m + 1, j + 1, hm, k => by
      have hm' : m ≤ j := by omega
      refine ⟨multiharmonicBasis b j k, hasWeakLaplacian_multiharmonicBasis_succ hb j k, ?_⟩
      simpa [Nat.succ_sub_succ] using hasIteratedWeakLaplacian_multiharmonicBasis_le hb m j hm' k

theorem multiharmonicBasis_inMultiharmonicSpace {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (k : Fin 2) :
    InMultiharmonicSpace b j (multiharmonicBasis b j k) := by
  unfold InMultiharmonicSpace
  have h1 := hasIteratedWeakLaplacian_multiharmonicBasis_le hb j j le_rfl k
  rw [Nat.sub_self] at h1
  exact hasIteratedWeakLaplacian_step hb j h1 (hasWeakLaplacian_multiharmonicBasis_zero hb k)

/-- Boundary delta property $\Delta^m f_{jk}(q_{n+1}) = \delta_{jm}\delta_{kn}$
(Proposition `prop:polyexpan`). -/
theorem multiharmonicBasis_boundary_delta {b : ℕ} (hb : 1 ≤ b)
    (m j : ℕ) (hm : m ≤ j) (k n : Fin 2) :
    iteratedWeakLaplacian b m (multiharmonicBasis b j k)
        (if n = 0 then q1Fractal b else q2Fractal b) =
      (if j = m then 1 else 0) * (if k = n then 1 else 0) := by
  rw [(hasIteratedWeakLaplacian_multiharmonicBasis_le hb m j hm k).eq_iteratedWeakLaplacian hb m]
  by_cases hjm : j = m
  · subst hjm
    rw [Nat.sub_self]
    fin_cases n <;> fin_cases k <;>
      simp [multiharmonicBasis_zero_q1 hb, multiharmonicBasis_zero_q2 hb]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hd : d ≠ 0 := by omega
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    have hsub : m + (d' + 1) - m = d' + 1 := by omega
    rw [hsub]
    fin_cases n <;> simp [multiharmonicBasis_succ_q1 hb, multiharmonicBasis_succ_q2 hb]

/-- Polynomial basis expansion (Proposition `prop:polyexpan`(a), Equation `\eqref{basisexpan}`):
every $f \in \mathcal{H}_j$ decomposes uniquely as
$f = \sum_{m=0}^j \sum_{k=0}^1 (\Delta^m f(q_{k+1})) f_{mk}$. -/
theorem multiharmonic_expansion {b : ℕ} (hb : 1 ≤ b) :
    (j : ℕ) → {f : BubbleDiamondFractal b → ℝ} → InMultiharmonicSpace b j f →
      f = ∑ m ∈ Finset.range (j + 1),
        (iteratedWeakLaplacian b m f (q1Fractal b) • multiharmonicBasis b m 0 +
          iteratedWeakLaplacian b m f (q2Fractal b) • multiharmonicBasis b m 1)
  | 0, f, hf => by
      rcases hf with ⟨g, hg, _, rfl⟩
      let h : BubbleDiamondFractal b → ℝ :=
        f - (f (q1Fractal b) • multiharmonicBasis b 0 0 +
          f (q2Fractal b) • multiharmonicBasis b 0 1)
      have hh_lap : HasWeakLaplacian b h 0 := by
        have h0 := hasWeakLaplacian_add hb
          (hasWeakLaplacian_smul hb (f (q1Fractal b))
            (hasWeakLaplacian_multiharmonicBasis_zero hb 0))
          (hasWeakLaplacian_smul hb (f (q2Fractal b))
            (hasWeakLaplacian_multiharmonicBasis_zero hb 1))
        simpa [h] using hasWeakLaplacian_sub hb hg h0
      have hh_q1 : h (q1Fractal b) = 0 := by
        dsimp only [h, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [multiharmonicBasis_zero_q1 hb 0, multiharmonicBasis_zero_q1 hb 1]
        simp
      have hh_q2 : h (q2Fractal b) = 0 := by
        dsimp only [h, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [multiharmonicBasis_zero_q2 hb 0, multiharmonicBasis_zero_q2 hb 1]
        simp
      have hh_zero : h = 0 :=
        dirichlet_unique hb hh_lap (hasWeakLaplacian_zero hb 0) hh_q1 hh_q2
      rw [Finset.sum_range_one]
      ext p
      have hp := congrFun hh_zero p
      simp only [h, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
      unfold iteratedWeakLaplacian
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  | j + 1, f, hf => by
      rcases hf with ⟨g, hg, hgm⟩
      have hlap_eq : weakLaplacian b f = g := hg.eq_weakLaplacian hb
      have hg_exp := multiharmonic_expansion hb j hgm
      let S_hi : BubbleDiamondFractal b → ℝ := ∑ m ∈ Finset.range (j + 1),
        (iteratedWeakLaplacian b m g (q1Fractal b) • multiharmonicBasis b (m + 1) 0 +
          iteratedWeakLaplacian b m g (q2Fractal b) • multiharmonicBasis b (m + 1) 1)
      have hS_hi_lap : HasWeakLaplacian b S_hi g := by
        have hsum_lap : ∀ N : ℕ, HasWeakLaplacian b
            (∑ m ∈ Finset.range N,
              (iteratedWeakLaplacian b m g (q1Fractal b) • multiharmonicBasis b (m + 1) 0 +
                iteratedWeakLaplacian b m g (q2Fractal b) • multiharmonicBasis b (m + 1) 1))
            (∑ m ∈ Finset.range N,
              (iteratedWeakLaplacian b m g (q1Fractal b) • multiharmonicBasis b m 0 +
                iteratedWeakLaplacian b m g (q2Fractal b) • multiharmonicBasis b m 1)) := by
          intro N
          induction N with
          | zero =>
              simp only [Finset.range_zero, Finset.sum_empty]
              exact hasWeakLaplacian_zero hb 0
          | succ N ih =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              exact hasWeakLaplacian_add hb ih
                (hasWeakLaplacian_add hb
                  (hasWeakLaplacian_smul hb _
                    (hasWeakLaplacian_multiharmonicBasis_succ hb N 0))
                  (hasWeakLaplacian_smul hb _
                    (hasWeakLaplacian_multiharmonicBasis_succ hb N 1)))
        have h1 := hsum_lap (j + 1)
        rwa [← hg_exp] at h1
      have hS_hi_q1 : S_hi (q1Fractal b) = 0 := by
        dsimp only [S_hi]
        simp [Finset.sum_apply, multiharmonicBasis_succ_q1 hb]
      have hS_hi_q2 : S_hi (q2Fractal b) = 0 := by
        dsimp only [S_hi]
        simp [Finset.sum_apply, multiharmonicBasis_succ_q2 hb]
      let h : BubbleDiamondFractal b → ℝ :=
        f - S_hi - (f (q1Fractal b) • multiharmonicBasis b 0 0 +
          f (q2Fractal b) • multiharmonicBasis b 0 1)
      have hh_lap : HasWeakLaplacian b h 0 := by
        have h1 := hasWeakLaplacian_sub hb hg hS_hi_lap
        rw [sub_self] at h1
        have h0 := hasWeakLaplacian_add hb
          (hasWeakLaplacian_smul hb (f (q1Fractal b))
            (hasWeakLaplacian_multiharmonicBasis_zero hb 0))
          (hasWeakLaplacian_smul hb (f (q2Fractal b))
            (hasWeakLaplacian_multiharmonicBasis_zero hb 1))
        simpa [h] using hasWeakLaplacian_sub hb h1 h0
      have hh_q1 : h (q1Fractal b) = 0 := by
        dsimp only [h, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hS_hi_q1, multiharmonicBasis_zero_q1 hb 0, multiharmonicBasis_zero_q1 hb 1]
        simp
      have hh_q2 : h (q2Fractal b) = 0 := by
        dsimp only [h, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hS_hi_q2, multiharmonicBasis_zero_q2 hb 0, multiharmonicBasis_zero_q2 hb 1]
        simp
      have hh_zero : h = 0 :=
        dirichlet_unique hb hh_lap (hasWeakLaplacian_zero hb 0) hh_q1 hh_q2
      rw [Finset.sum_range_succ']
      ext p
      have hp := congrFun hh_zero p
      simp only [h, S_hi, Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hp
      simp only [iteratedWeakLaplacian, hlap_eq, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith

/-- Self-similar cell scaling of multiharmonic basis functions
(Proposition `prop:polyexpan`(b), Equation `\eqref{eq:}`):
$$f_{jk} \circ F_i = \sum_{m=0}^j \sum_{n=0}^1 \left(\frac{r}{b+2}\right)^m
f_{(j-m)k}(F_i q_{n+1})\, f_{mn}.$$ -/
theorem multiharmonicBasis_cell_scaling {b : ℕ} (hb : 1 ≤ b)
    (i : Fin (b + 2)) (j : ℕ) (k : Fin 2) :
    (fun z ↦ multiharmonicBasis b j k (fractalCellMap b i z)) =
      ∑ m ∈ Finset.range (j + 1),
        (((laplacianScale b) ^ m *
            multiharmonicBasis b (j - m) k (fractalCellMap b i (q1Fractal b))) •
          multiharmonicBasis b m 0 +
         ((laplacianScale b) ^ m *
            multiharmonicBasis b (j - m) k (fractalCellMap b i (q2Fractal b))) •
          multiharmonicBasis b m 1) := by
  have hiter_le : ∀ m ≤ j, HasIteratedWeakLaplacian b m
      (fun z ↦ multiharmonicBasis b j k (fractalCellMap b i z))
      ((laplacianScale b) ^ m •
        fun z ↦ multiharmonicBasis b (j - m) k (fractalCellMap b i z)) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨(continuous_multiharmonicBasis hb j k).comp
          (fractalCellMap_lipschitz hb i).continuous, ?_⟩
        ext z; simp
    | succ m ih =>
        intro hm
        have hm' : m ≤ j := by omega
        have hstep : HasWeakLaplacian b
            ((laplacianScale b) ^ m •
              fun z ↦ multiharmonicBasis b (j - m) k (fractalCellMap b i z))
            ((laplacianScale b) ^ (m + 1) •
              fun z ↦ multiharmonicBasis b (j - (m + 1)) k (fractalCellMap b i z)) := by
          have hsub1 : j - m = (j - (m + 1)) + 1 := by omega
          rw [hsub1]
          have hcell := hasWeakLaplacian_cellMap hb
            (hasWeakLaplacian_multiharmonicBasis_succ hb (j - (m + 1)) k) i
          have hsm := hasWeakLaplacian_smul hb ((laplacianScale b) ^ m) hcell
          convert hsm using 1
          · rfl
          · ext z
            simp [laplacianScale_def, measureWeight_def]
            ring
        exact hasIteratedWeakLaplacian_step hb m (ih hm') hstep
  have hin : InMultiharmonicSpace b j
      (fun z ↦ multiharmonicBasis b j k (fractalCellMap b i z)) := by
    unfold InMultiharmonicSpace
    have hj := hiter_le j le_rfl
    rw [Nat.sub_self] at hj
    have hstep0 : HasWeakLaplacian b
        ((laplacianScale b) ^ j •
          fun z ↦ multiharmonicBasis b 0 k (fractalCellMap b i z)) 0 := by
      have h0 := hasWeakLaplacian_smul hb ((laplacianScale b) ^ j)
        (hasWeakLaplacian_cellMap hb (hasWeakLaplacian_multiharmonicBasis_zero hb k) i)
      convert h0 using 1
      · rfl
      · ext z
        simp
    exact hasIteratedWeakLaplacian_step hb j hj hstep0
  have hexp := multiharmonic_expansion hb j hin
  rw [hexp]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hval := (hiter_le m hm_le).eq_iteratedWeakLaplacian hb m
  rw [hval]
  simp [Pi.smul_apply, smul_eq_mul]

/-! ### Harmonic Extension Matrices (`Equation \eqref{eq:harmonicExtension}`) -/

theorem fractalCellMap_q1_val {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2))
    (f : BubbleDiamondFractal b → ℝ) :
    f (fractalCellMap b i (q1Fractal b)) =
      if i.val = b then f (q1Fractal b)
      else if i.val = b + 1 then
        f (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b)
      else f (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) := by
  have h1 : fractalCellMap b i (q1Fractal b) =
      (toVertexStar b 1 (cellMap b 0 i (q1Vertex b 0)) : BubbleDiamondFractal b) := by
    rw [q1Fractal_def, fractalCellMap_coe hb, ← toVertexStar_q1Vertex b 0]
    rfl
  rw [h1]
  split_ifs with hib hib1
  · have hi_eq : i = ⟨b, by omega⟩ := Fin.ext hib
    rw [hi_eq, cellMap_left_q1, toVertexStar_q1Vertex]
    rfl
  · have hi_eq : i = ⟨b + 1, by omega⟩ := Fin.ext hib1
    rw [hi_eq]
    rfl
  · have hi_lt : i.val < b := by omega
    rw [cellMap_middle_q1 b 0 i hi_lt]

theorem fractalCellMap_q2_val {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2))
    (f : BubbleDiamondFractal b → ℝ) :
    f (fractalCellMap b i (q2Fractal b)) =
      if i.val = b + 1 then f (q2Fractal b)
      else if i.val = b then
        f (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b)
      else f (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) := by
  have h2 : fractalCellMap b i (q2Fractal b) =
      (toVertexStar b 1 (cellMap b 0 i (q2Vertex b 0)) : BubbleDiamondFractal b) := by
    rw [q2Fractal_def, fractalCellMap_coe hb, ← toVertexStar_q2Vertex b 0]
    rfl
  rw [h2]
  split_ifs with hib1 hib
  · have hi_eq : i = ⟨b + 1, by omega⟩ := Fin.ext hib1
    rw [hi_eq, cellMap_right_q2, toVertexStar_q2Vertex]
    rfl
  · have hi_eq : i = ⟨b, by omega⟩ := Fin.ext hib
    rw [hi_eq]
    rfl
  · have hi_lt : i.val < b := by omega
    rw [cellMap_middle_q2 b 0 i hi_lt]

/-- Harmonic extension matrix identity (`Equation \eqref{eq:harmonicExtension}`) for
$f_{01}$ and $f_{02}$ on every cell $F_i$. -/
theorem multiharmonicBasis_zero_cell_matrix {b : ℕ} (hb : 1 ≤ b)
    (i : Fin (b + 2)) (k n : Fin 2) :
    multiharmonicBasis b 0 k (fractalCellMap b i (if n = 0 then q1Fractal b else q2Fractal b)) =
      ∑ m : Fin 2, harmonicExtMatrix b i n m *
        multiharmonicBasis b 0 k (if m = 0 then q1Fractal b else q2Fractal b) := by
  have hq12 := q1Vertex_ne_q2Vertex b 0
  have hp1_01 : harmonicBasis01 b
      (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) =
      ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) := by
    rw [harmonicBasis01_def, tentFunction_def,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    have hge := congrFun (harmonicExtStar_toVertexStar_ge b 0 1 (Nat.zero_le 1)
      (fun y ↦ if y = q1Vertex b 0 then 1 else 0)) (innerLeftVertex b 0)
    dsimp only [Function.comp_apply] at hge
    rw [hge]
    change cellHarmonicExt b 0 (fun y ↦ if y = q1Vertex b 0 then 1 else 0) (innerLeftVertex b 0) = _
    rw [cellHarmonicExt_zero_innerLeft]
    simp [hq12.symm]
  have hp2_01 : harmonicBasis01 b
      (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) =
      (b : ℝ) / (2 * (b : ℝ) + 1) := by
    rw [harmonicBasis01_def, tentFunction_def,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    have hge := congrFun (harmonicExtStar_toVertexStar_ge b 0 1 (Nat.zero_le 1)
      (fun y ↦ if y = q1Vertex b 0 then 1 else 0)) (innerRightVertex b 0)
    dsimp only [Function.comp_apply] at hge
    rw [hge]
    change cellHarmonicExt b 0
      (fun y ↦ if y = q1Vertex b 0 then 1 else 0) (innerRightVertex b 0) = _
    rw [cellHarmonicExt_zero_innerRight]
    simp [hq12.symm, renormConst_def]
  have hp1_02 : harmonicBasis02 b
      (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) =
      (b : ℝ) / (2 * (b : ℝ) + 1) := by
    rw [harmonicBasis02_def, tentFunction_def,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    have hge := congrFun (harmonicExtStar_toVertexStar_ge b 0 1 (Nat.zero_le 1)
      (fun y ↦ if y = q2Vertex b 0 then 1 else 0)) (innerLeftVertex b 0)
    dsimp only [Function.comp_apply] at hge
    rw [hge]
    change cellHarmonicExt b 0 (fun y ↦ if y = q2Vertex b 0 then 1 else 0) (innerLeftVertex b 0) = _
    rw [cellHarmonicExt_zero_innerLeft]
    simp [hq12, renormConst_def]
  have hp2_02 : harmonicBasis02 b
      (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) =
      ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) := by
    rw [harmonicBasis02_def, tentFunction_def,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    have hge := congrFun (harmonicExtStar_toVertexStar_ge b 0 1 (Nat.zero_le 1)
      (fun y ↦ if y = q2Vertex b 0 then 1 else 0)) (innerRightVertex b 0)
    dsimp only [Function.comp_apply] at hge
    rw [hge]
    change cellHarmonicExt b 0
      (fun y ↦ if y = q2Vertex b 0 then 1 else 0) (innerRightVertex b 0) = _
    rw [cellHarmonicExt_zero_innerRight]
    simp [hq12]
  have hq1_0 : ∀ j : Fin (b + 2),
      multiharmonicBasis b 0 0 (fractalCellMap b j (q1Fractal b)) =
        if j.val = b then 1
        else if j.val = b + 1 then (b : ℝ) / (2 * (b : ℝ) + 1)
        else ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) := fun j ↦ by
    rw [fractalCellMap_q1_val hb j (multiharmonicBasis b 0 0),
      multiharmonicBasis_zero_q1 hb 0]
    simp only [↓reduceIte, multiharmonicBasis, hp1_01, hp2_01]
  have hq2_0 : ∀ j : Fin (b + 2),
      multiharmonicBasis b 0 0 (fractalCellMap b j (q2Fractal b)) =
        if j.val = b + 1 then 0
        else if j.val = b then ((b : ℝ) + 1) / (2 * (b : ℝ) + 1)
        else (b : ℝ) / (2 * (b : ℝ) + 1) := fun j ↦ by
    rw [fractalCellMap_q2_val hb j (multiharmonicBasis b 0 0),
      multiharmonicBasis_zero_q2 hb 0]
    simp only [zero_ne_one, ↓reduceIte, multiharmonicBasis, hp1_01, hp2_01]
  have hq1_1 : ∀ j : Fin (b + 2),
      multiharmonicBasis b 0 1 (fractalCellMap b j (q1Fractal b)) =
        if j.val = b then 0
        else if j.val = b + 1 then ((b : ℝ) + 1) / (2 * (b : ℝ) + 1)
        else (b : ℝ) / (2 * (b : ℝ) + 1) := fun j ↦ by
    rw [fractalCellMap_q1_val hb j (multiharmonicBasis b 0 1),
      multiharmonicBasis_zero_q1 hb 1]
    simp only [one_ne_zero, ↓reduceIte, multiharmonicBasis, hp1_02, hp2_02]
  have hq2_1 : ∀ j : Fin (b + 2),
      multiharmonicBasis b 0 1 (fractalCellMap b j (q2Fractal b)) =
        if j.val = b + 1 then 1
        else if j.val = b then (b : ℝ) / (2 * (b : ℝ) + 1)
        else ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) := fun j ↦ by
    rw [fractalCellMap_q2_val hb j (multiharmonicBasis b 0 1),
      multiharmonicBasis_zero_q2 hb 1]
    simp only [↓reduceIte, multiharmonicBasis, hp1_02, hp2_02]
  by_cases hib : i.val = b
  · have hib1 : i.val ≠ b + 1 := by omega
    fin_cases n <;> fin_cases k <;>
      simp [Fin.sum_univ_two, hq1_0, hq1_1, hq2_0, hq2_1,
        multiharmonicBasis_zero_q1 hb, multiharmonicBasis_zero_q2 hb,
        harmonicExtMatrix_def, hib, renormConst_def]
  · by_cases hib1 : i.val = b + 1
    · fin_cases n <;> fin_cases k <;>
        simp [Fin.sum_univ_two, hq1_0, hq1_1, hq2_0, hq2_1,
          multiharmonicBasis_zero_q1 hb, multiharmonicBasis_zero_q2 hb,
          harmonicExtMatrix_def, hib1, renormConst_def]
    · fin_cases n <;> fin_cases k <;>
        simp [Fin.sum_univ_two, hq1_0, hq1_1, hq2_0, hq2_1,
          multiharmonicBasis_zero_q1 hb, multiharmonicBasis_zero_q2 hb,
          harmonicExtMatrix_def, hib, hib1, renormConst_def]

/-! ### Inner Products $I(jk, j'k')$ and Recursive Parameters (`Theorems 3.3 and 3.4`) -/

/-- Basis inner product $I(jk, j'k') = \int_{K_b} f_{jk} f_{j'k'}\,d\mu$
(`Equation \eqref{eqforI}`). -/
def multiharmonicInner (b j : ℕ) (k : Fin 2) (j' : ℕ) (k' : Fin 2) : ℝ :=
  ∫ p, multiharmonicBasis b j k p * multiharmonicBasis b j' k' p ∂(selfSimilarMeasure b)

theorem multiharmonicInner_def (b j : ℕ) (k : Fin 2) (j' : ℕ) (k' : Fin 2) :
    multiharmonicInner b j k j' k' =
      ∫ p, multiharmonicBasis b j k p * multiharmonicBasis b j' k' p ∂(selfSimilarMeasure b) :=
  rfl

/-- Diagonal inner-product sequence $a_\ell = I(\ell 1, 0 1)$ (`Equation \eqref{eq:Defabpq}`). -/
def polyInnerA (b ℓ : ℕ) : ℝ :=
  multiharmonicInner b ℓ 0 0 0

theorem polyInnerA_def (b ℓ : ℕ) :
    polyInnerA b ℓ = multiharmonicInner b ℓ 0 0 0 :=
  rfl

/-- Off-diagonal inner-product sequence $b_\ell = I(\ell 1, 0 2)$
(`Equation \eqref{eq:Defabpq}`). -/
def polyInnerB (b ℓ : ℕ) : ℝ :=
  multiharmonicInner b ℓ 0 0 1

theorem polyInnerB_def (b ℓ : ℕ) :
    polyInnerB b ℓ = multiharmonicInner b ℓ 0 0 1 :=
  rfl

/-- Scaled junction value $p_\ell = (r/(b+2))^\ell f_{\ell 1}(p_1)$
(`Equation \eqref{eq:Defabpq}`). -/
def polyCellP (b ℓ : ℕ) : ℝ :=
  (laplacianScale b) ^ ℓ *
    multiharmonicBasis b ℓ 0 (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b)

theorem polyCellP_def (b ℓ : ℕ) :
    polyCellP b ℓ =
      (laplacianScale b) ^ ℓ *
        multiharmonicBasis b ℓ 0
          (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) :=
  rfl

/-- Scaled opposite-junction value $q_\ell = (r/(b+2))^\ell f_{\ell 1}(p_2)$
(`Equation \eqref{eq:Defabpq}`). -/
def polyCellQ (b ℓ : ℕ) : ℝ :=
  (laplacianScale b) ^ ℓ *
    multiharmonicBasis b ℓ 0 (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b)

theorem polyCellQ_def (b ℓ : ℕ) :
    polyCellQ b ℓ =
      (laplacianScale b) ^ ℓ *
        multiharmonicBasis b ℓ 0
          (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) :=
  rfl

/-- Initial values $p_0 = (b+1)/(2b+1)$ and $q_0 = b/(2b+1)$ (`Equation \eqref{eqLinitialp0q0}`). -/
theorem polyCellPQ_zero {b : ℕ} (hb : 1 ≤ b) :
    polyCellP b 0 = ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) ∧
      polyCellQ b 0 = (b : ℝ) / (2 * (b : ℝ) + 1) := by
  have hp1 := multiharmonicBasis_zero_cell_matrix hb ⟨b, by omega⟩ 0 1
  have hp2 := multiharmonicBasis_zero_cell_matrix hb ⟨b + 1, by omega⟩ 0 0
  have hq1_val := fractalCellMap_q2_val hb ⟨b, by omega⟩ (multiharmonicBasis b 0 0)
  have hq2_val := fractalCellMap_q1_val hb ⟨b + 1, by omega⟩ (multiharmonicBasis b 0 0)
  simp only [one_ne_zero, ↓reduceIte] at hp1
  simp only [↓reduceIte] at hp2
  simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte,
    Nat.ne_of_lt (Nat.lt_succ_self b)] at hq1_val hq2_val
  suffices hgoal :
      (∑ m : Fin 2, harmonicExtMatrix b ⟨b, by omega⟩ 1 m *
        multiharmonicBasis b 0 0 (if m = 0 then q1Fractal b else q2Fractal b)) =
      ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) ∧
      (∑ m : Fin 2, harmonicExtMatrix b ⟨b + 1, by omega⟩ 0 m *
        multiharmonicBasis b 0 0 (if m = 0 then q1Fractal b else q2Fractal b)) =
      (b : ℝ) / (2 * (b : ℝ) + 1) by
    unfold polyCellP polyCellQ
    simp only [pow_zero, one_mul, ← hq1_val, ← hq2_val, hp1, hp2]
    exact hgoal
  simp [Fin.sum_univ_two, harmonicExtMatrix_def, multiharmonicBasis_zero_q1 hb,
    multiharmonicBasis_zero_q2 hb, renormConst_def]

/-- Partition of unity $f_{01} + f_{02} = 1$ on $K_b$. -/
theorem multiharmonicBasis_zero_sum {b : ℕ} (hb : 1 ≤ b) (p : BubbleDiamondFractal b) :
    multiharmonicBasis b 0 0 p + multiharmonicBasis b 0 1 p = 1 := by
  unfold multiharmonicBasis
  exact harmonicBasis01_add_02 hb p

private theorem integral_add_apply {b : ℕ} {f g : BubbleDiamondFractal b → ℝ}
    (hf : Integrable f (selfSimilarMeasure b)) (hg : Integrable g (selfSimilarMeasure b)) :
    ∫ x, (f x + g x) ∂(selfSimilarMeasure b) =
      (∫ x, f x ∂(selfSimilarMeasure b)) + ∫ x, g x ∂(selfSimilarMeasure b) :=
  integral_add hf hg

private theorem integral_sub_apply {b : ℕ} {f g : BubbleDiamondFractal b → ℝ}
    (hf : Integrable f (selfSimilarMeasure b)) (hg : Integrable g (selfSimilarMeasure b)) :
    ∫ x, (f x - g x) ∂(selfSimilarMeasure b) =
      (∫ x, f x ∂(selfSimilarMeasure b)) - ∫ x, g x ∂(selfSimilarMeasure b) :=
  integral_sub hf hg

/-- Initial values $a_0 = (b+1)/(2+4b)$ and $b_0 = b/(2+4b)$ (`Equation \eqref{eqLinitiala0b0}`). -/
theorem polyInnerAB_zero {b : ℕ} (hb : 1 ≤ b) :
    polyInnerA b 0 = ((b : ℝ) + 1) / (2 + 4 * (b : ℝ)) ∧
      polyInnerB b 0 = (b : ℝ) / (2 + 4 * (b : ℝ)) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) :=
    isProbabilityMeasure_selfSimilarMeasure hb
  have hsum_ab : polyInnerA b 0 + polyInnerB b 0 = 1 / 2 := by
    have h1 : multiharmonicInner b 0 0 0 0 + multiharmonicInner b 0 0 0 1 =
        ∫ p, multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b) := by
      unfold multiharmonicInner
      have hi0 : Integrable (fun p ↦ multiharmonicBasis b 0 0 p * multiharmonicBasis b 0 0 p)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb 0 0).mul
          (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi1 : Integrable (fun p ↦ multiharmonicBasis b 0 0 p * multiharmonicBasis b 0 1 p)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb 0 0).mul
          (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_add_apply hi0 hi1]
      congr 1; ext p
      calc
        multiharmonicBasis b 0 0 p * multiharmonicBasis b 0 0 p +
            multiharmonicBasis b 0 0 p * multiharmonicBasis b 0 1 p =
          multiharmonicBasis b 0 0 p *
            (multiharmonicBasis b 0 0 p + multiharmonicBasis b 0 1 p) := by ring
        _ = multiharmonicBasis b 0 0 p := by rw [multiharmonicBasis_zero_sum hb p, mul_one]
    have hmass : ∫ p, multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b) = 1 / 2 :=
      integral_harmonicBasis01 hb
    unfold polyInnerA polyInnerB
    linarith
  have hself : polyInnerA b 0 =
      (1 / ((b : ℝ) + 2)) *
        ((1 + ((b : ℝ) + 1) * (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) ^ 2 +
            ((b : ℝ) + 1) * ((b : ℝ) / (2 * (b : ℝ) + 1)) ^ 2) * polyInnerA b 0 +
          (2 * ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) +
            2 * (b : ℝ) ^ 2 * ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) ^ 2) * polyInnerB b 0) := by
    have hsymm_diag : multiharmonicInner b 0 1 0 1 = polyInnerA b 0 := by
      have h02 : multiharmonicBasis b 0 1 = fun p ↦ 1 - multiharmonicBasis b 0 0 p := by
        ext p; linarith [multiharmonicBasis_zero_sum hb p]
      unfold polyInnerA multiharmonicInner
      rw [h02]
      have hif : Integrable (fun p ↦ multiharmonicBasis b 0 0 p) (selfSimilarMeasure b) :=
        (continuous_multiharmonicBasis hb 0 0).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hiff : Integrable (fun p ↦ multiharmonicBasis b 0 0 p * multiharmonicBasis b 0 0 p)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb 0 0).mul
          (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hlin : Integrable (fun p ↦ 1 - 2 * multiharmonicBasis b 0 0 p)
          (selfSimilarMeasure b) :=
        (integrable_const (1 : ℝ)).sub (hif.const_mul 2)
      have hfun : (fun p ↦ (1 - multiharmonicBasis b 0 0 p) * (1 - multiharmonicBasis b 0 0 p)) =
          fun p ↦ (1 - 2 * multiharmonicBasis b 0 0 p) +
            multiharmonicBasis b 0 0 p * multiharmonicBasis b 0 0 p := by
        ext p; ring
      rw [hfun, integral_add_apply hlin hiff,
        integral_sub_apply (integrable_const (1 : ℝ)) (hif.const_mul 2), integral_const_mul,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have hmass : ∫ p, multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b) = 1 / 2 :=
        integral_harmonicBasis01 hb
      rw [hmass]; ring
    let φ : ContinuousMap (BubbleDiamondFractal b) ℝ :=
      ⟨fun p ↦ multiharmonicBasis b 0 0 p * multiharmonicBasis b 0 0 p,
       (continuous_multiharmonicBasis hb 0 0).mul (continuous_multiharmonicBasis hb 0 0)⟩
    have hmeas : ∫ p, φ p ∂(selfSimilarMeasure b) =
        (1 / ((b : ℝ) + 2)) * ∑ i : Fin (b + 2),
          ∫ z, φ (fractalCellMap b i z) ∂(selfSimilarMeasure b) := by
      have hw := selfSimilarMeasure_word_integral hb φ 1
      rw [pow_one] at hw
      rw [hw]
      congr 1
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (b + 2))) _ _ fun w ↦ ?_
      have hlist : List.ofFn w = [w 0] := by simp
      rw [fractalCellMap_def, hlist]
      rfl
    have hcell : ∀ i : Fin (b + 2),
        ∫ z, φ (fractalCellMap b i z) ∂(selfSimilarMeasure b) =
          let c1 := multiharmonicBasis b 0 0 (fractalCellMap b i (q1Fractal b))
          let c2 := multiharmonicBasis b 0 0 (fractalCellMap b i (q2Fractal b))
          (c1 ^ 2 + c2 ^ 2) * polyInnerA b 0 + 2 * c1 * c2 * polyInnerB b 0 := by
      intro i
      have hsc := multiharmonicBasis_cell_scaling hb i 0 0
      rw [Finset.sum_range_one] at hsc
      simp only [pow_zero, one_mul, Nat.sub_zero] at hsc
      have hi00 : Integrable (fun z ↦ multiharmonicBasis b 0 0 z * multiharmonicBasis b 0 0 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb 0 0).mul
          (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi01 : Integrable (fun z ↦ multiharmonicBasis b 0 0 z * multiharmonicBasis b 0 1 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb 0 0).mul
          (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi11 : Integrable (fun z ↦ multiharmonicBasis b 0 1 z * multiharmonicBasis b 0 1 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb 0 1).mul
          (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      set a1 := (multiharmonicBasis b 0 0 (fractalCellMap b i (q1Fractal b))) ^ 2
      set a2 := 2 * multiharmonicBasis b 0 0 (fractalCellMap b i (q1Fractal b)) *
        multiharmonicBasis b 0 0 (fractalCellMap b i (q2Fractal b))
      set a3 := (multiharmonicBasis b 0 0 (fractalCellMap b i (q2Fractal b))) ^ 2
      have h12 : Integrable
          (fun z ↦ a1 * (multiharmonicBasis b 0 0 z * multiharmonicBasis b 0 0 z) +
            a2 * (multiharmonicBasis b 0 0 z * multiharmonicBasis b 0 1 z))
          (selfSimilarMeasure b) :=
        (hi00.const_mul a1).add (hi01.const_mul a2)
      have hfun : (fun z ↦ φ (fractalCellMap b i z)) = fun z ↦
          (a1 * (multiharmonicBasis b 0 0 z * multiharmonicBasis b 0 0 z) +
            a2 * (multiharmonicBasis b 0 0 z * multiharmonicBasis b 0 1 z)) +
          a3 * (multiharmonicBasis b 0 1 z * multiharmonicBasis b 0 1 z) := by
        ext z
        dsimp only [φ, ContinuousMap.coe_mk, a1, a2, a3]
        have hz := congrFun hsc z
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
        rw [hz]
        ring
      rw [hfun, integral_add_apply h12 (hi11.const_mul a3),
        integral_add_apply (hi00.const_mul a1) (hi01.const_mul a2),
        integral_const_mul, integral_const_mul, integral_const_mul]
      change a1 * multiharmonicInner b 0 0 0 0 +
        a2 * multiharmonicInner b 0 0 0 1 +
        a3 * multiharmonicInner b 0 1 0 1 = _
      rw [hsymm_diag]
      unfold polyInnerA polyInnerB
      dsimp only [a1, a2, a3]
      ring
    have hsum_cells : ∑ i : Fin (b + 2),
        ∫ z, φ (fractalCellMap b i z) ∂(selfSimilarMeasure b) =
        (1 + ((b : ℝ) + 1) * (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) ^ 2 +
            ((b : ℝ) + 1) * ((b : ℝ) / (2 * (b : ℝ) + 1)) ^ 2) * polyInnerA b 0 +
          (2 * ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) +
            2 * (b : ℝ) ^ 2 * ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) ^ 2) * polyInnerB b 0 := by
      simp_rw [hcell]
      have hsplit : ∑ i : Fin (b + 2),
          (let c1 := multiharmonicBasis b 0 0 (fractalCellMap b i (q1Fractal b))
           let c2 := multiharmonicBasis b 0 0 (fractalCellMap b i (q2Fractal b))
           (c1 ^ 2 + c2 ^ 2) * polyInnerA b 0 + 2 * c1 * c2 * polyInnerB b 0) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
            (let c1 := multiharmonicBasis b 0 0 (fractalCellMap b i (q1Fractal b))
             let c2 := multiharmonicBasis b 0 0 (fractalCellMap b i (q2Fractal b))
             (c1 ^ 2 + c2 ^ 2) * polyInnerA b 0 + 2 * c1 * c2 * polyInnerB b 0)) +
          (let c1 := multiharmonicBasis b 0 0 (fractalCellMap b ⟨b, by omega⟩ (q1Fractal b))
           let c2 := multiharmonicBasis b 0 0 (fractalCellMap b ⟨b, by omega⟩ (q2Fractal b))
           (c1 ^ 2 + c2 ^ 2) * polyInnerA b 0 + 2 * c1 * c2 * polyInnerB b 0) +
          (let c1 := multiharmonicBasis b 0 0 (fractalCellMap b ⟨b + 1, by omega⟩ (q1Fractal b))
           let c2 := multiharmonicBasis b 0 0 (fractalCellMap b ⟨b + 1, by omega⟩ (q2Fractal b))
           (c1 ^ 2 + c2 ^ 2) * polyInnerA b 0 + 2 * c1 * c2 * polyInnerB b 0) := by
        have huniv : (Finset.univ : Finset (Fin (b + 2))) =
            insert ⟨b + 1, by omega⟩
              (insert ⟨b, by omega⟩
                (Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b))) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
            Fin.ext_iff]
          omega
        conv_lhs => rw [huniv]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        ring
      rw [hsplit]
      have hmid_val : ∀ i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
          (let c1 := multiharmonicBasis b 0 0 (fractalCellMap b i (q1Fractal b))
           let c2 := multiharmonicBasis b 0 0 (fractalCellMap b i (q2Fractal b))
           (c1 ^ 2 + c2 ^ 2) * polyInnerA b 0 + 2 * c1 * c2 * polyInnerB b 0) =
          ((((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) ^ 2 + ((b : ℝ) / (2 * (b : ℝ) + 1)) ^ 2) *
              polyInnerA b 0 +
            2 * (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) * ((b : ℝ) / (2 * (b : ℝ) + 1)) *
              polyInnerB b 0 := by
        intro i hi
        have hilt : i.val < b := (Finset.mem_filter.mp hi).2
        have h1 := multiharmonicBasis_zero_cell_matrix hb i 0 0
        have h2 := multiharmonicBasis_zero_cell_matrix hb i 0 1
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte] at h1 h2
        dsimp only
        rw [h1, h2]
        simp [Fin.sum_univ_two, harmonicExtMatrix_def, Nat.ne_of_lt hilt,
          (Nat.ne_of_lt (by omega : i.val < b + 1)),
          multiharmonicBasis_zero_q1 hb, multiharmonicBasis_zero_q2 hb, renormConst_def]
      rw [Finset.sum_congr rfl hmid_val, Finset.sum_const]
      have hcard : (Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b)).card = b := by
        have hbij : Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b) =
            (Finset.univ : Finset (Fin b)).image (fun k ↦ ⟨k.val, by omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
          exact ⟨fun h ↦ ⟨⟨i.val, h⟩, rfl⟩, fun ⟨k, he⟩ ↦ he ▸ k.isLt⟩
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
          Finset.card_fin]
      rw [hcard, nsmul_eq_mul]
      have hb1 := multiharmonicBasis_zero_cell_matrix hb ⟨b, by omega⟩ 0 0
      have hb2 := multiharmonicBasis_zero_cell_matrix hb ⟨b, by omega⟩ 0 1
      have hc1 := multiharmonicBasis_zero_cell_matrix hb ⟨b + 1, by omega⟩ 0 0
      have hc2 := multiharmonicBasis_zero_cell_matrix hb ⟨b + 1, by omega⟩ 0 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte] at hb1 hb2 hc1 hc2
      dsimp only
      rw [hb1, hb2, hc1, hc2]
      suffices hgoal :
          (b : ℝ) *
              (((((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) ^ 2 + ((b : ℝ) / (2 * (b : ℝ) + 1)) ^ 2) *
                  polyInnerA b 0 +
                2 * (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) * ((b : ℝ) / (2 * (b : ℝ) + 1)) *
                  polyInnerB b 0) +
            ((1 ^ 2 + (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) ^ 2) * polyInnerA b 0 +
              2 * 1 * (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) * polyInnerB b 0) +
            ((((b : ℝ) / (2 * (b : ℝ) + 1)) ^ 2 + 0 ^ 2) * polyInnerA b 0 +
              2 * ((b : ℝ) / (2 * (b : ℝ) + 1)) * 0 * polyInnerB b 0) =
          (1 + ((b : ℝ) + 1) * (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) ^ 2 +
              ((b : ℝ) + 1) * ((b : ℝ) / (2 * (b : ℝ) + 1)) ^ 2) * polyInnerA b 0 +
            (2 * ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) +
              2 * (b : ℝ) ^ 2 * ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) ^ 2) * polyInnerB b 0 by
        simpa [Fin.sum_univ_two, harmonicExtMatrix_def, multiharmonicBasis_zero_q1 hb,
          multiharmonicBasis_zero_q2 hb, renormConst_def] using hgoal
      have h2b1 : (2 * (b : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h2b1]
      ring
    change ∫ p, φ p ∂(selfSimilarMeasure b) = _
    rw [hmeas, hsum_cells]
  have hb_pos : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  have h2b1_pos : (0 : ℝ) < 2 * (b : ℝ) + 1 := by positivity
  have h4b2_pos : (0 : ℝ) < 2 + 4 * (b : ℝ) := by positivity
  have ha0 : polyInnerA b 0 = ((b : ℝ) + 1) / (2 + 4 * (b : ℝ)) := by
    have hb0_eq : polyInnerB b 0 = 1 / 2 - polyInnerA b 0 := by linarith
    rw [hb0_eq] at hself
    field_simp [hb_pos.ne', h2b1_pos.ne', h4b2_pos.ne'] at hself ⊢
    nlinarith
  refine ⟨ha0, ?_⟩
  rw [ha0] at hsum_ab
  field_simp [h4b2_pos.ne'] at hsum_ab ⊢
  linarith

end Papers.arxiv_2411_16881
