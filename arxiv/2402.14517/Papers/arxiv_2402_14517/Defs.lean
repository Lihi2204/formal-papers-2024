module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijiu Shang, Yang Xu, "The elliptical
   invariant tori of nearly integrable Hamiltonian system through symplectic algorithms",
   arXiv:2402.14517, https://arxiv.org/abs/2402.14517. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Definitions for arXiv:2402.14517

Core mathematical definitions from Zaijiu Shang and Yang Xu,
*The elliptical invariant tori of nearly integrable Hamiltonian system through symplectic
algorithms* (`arXiv:2402.14517`, 2024), stated on canonical Mathlib carriers:

- Euclidean action/parameter space `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`,
- Torus `Fin n → AddCircle (2 * Real.pi)` and phase space `TorusPhaseSpace n m`,
- Normal form Hamiltonian $t N$ (eq. (1.2)), implicit generating-function relation (eq. (1.1)),
  unperturbed normal matrix $\Omega$ (§2), and elliptic diagonal parameterization
  $\underline{A_t} = \sec \theta^t$, $B_t = C_t = \tan \theta^t$,
- Elliptic non-resonance condition (eq. (2.2)), Rüssmann's non-degeneracy condition
  (Remark 2.1, eq. (2.6)), and Lipschitz condition (eq. (2.3)),
- Complex strip domains $T_s, V_r, W_r, D(s, r)$ (§2) and small-divisor sets
  $\bar{V}, \bar{\bar{V}}, V_\gamma$ (§5, eqs. (5.1)–(5.6)),
- Joint standing-hypothesis non-vacuity on a genuine multi-dimensional example (`n = 2, m = 2`).
-/

namespace Papers.arxiv_2402_14517

public section

open scoped RealInnerProductSpace Matrix

/-- The standard $n$-torus $\mathbb{T}^n = (\mathbb{R} / 2\pi\mathbb{Z})^n$. -/
public abbrev Torus (n : ℕ) : Type := Fin n → AddCircle (2 * Real.pi)

/-- The phase space $\mathbb{T}^n \times \mathbb{R}^m \times \mathbb{R}^n \times \mathbb{R}^m$
for the symplectic mapping with a small twist (§1, p. 2). -/
public abbrev TorusPhaseSpace (n m : ℕ) : Type :=
  Torus n × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)

/-- The lifted (universal-cover) phase space
$\mathbb{R}^n \times \mathbb{R}^m \times \mathbb{R}^n \times \mathbb{R}^m$. -/
public abbrev LiftPhaseSpace (n m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)

/-- The unperturbed $n$-dimensional invariant torus
$\mathbb{T}_\xi = \mathbb{T}^n \times \{0\} \times \{\xi\} \times \{0\}$ (§2, eq. after (2.1)). -/
def invariantTorus {n m : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : Set (TorusPhaseSpace n m) :=
  {p | p.2.1 = 0 ∧ p.2.2.1 = ξ ∧ p.2.2.2 = 0}

lemma invariantTorus_def {n m : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    invariantTorus (m := m) ξ = {p | p.2.1 = 0 ∧ p.2.2.1 = ξ ∧ p.2.2.2 = 0} := by
  rfl

@[simp]
lemma mem_invariantTorus_iff {n m : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    {p : TorusPhaseSpace n m} :
    p ∈ invariantTorus ξ ↔ p.2.1 = 0 ∧ p.2.2.1 = ξ ∧ p.2.2.2 = 0 := by
  rfl

/-- Compactness of the unperturbed torus $\mathbb{T}_\xi$. -/
theorem isCompact_invariantTorus {n m : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    IsCompact (invariantTorus (m := m) ξ) := by
  have h : invariantTorus (m := m) ξ =
      (fun x : Torus n => ((x, 0, ξ, 0) : TorusPhaseSpace n m)) '' Set.univ := by
    ext ⟨x, u, y, v⟩
    simp only [mem_invariantTorus_iff, Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨x, rfl, rfl, rfl, rfl⟩
    · rintro ⟨x', _, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  rw [h]
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact isCompact_univ.image (by fun_prop)

/-- The $\ell^1$-norm $|k| = \sum_{j=1}^n |k_j|$ of an integer vector $k \in \mathbb{Z}^n$
(Remark 2.1, line 320). -/
def l1IntNorm {n : ℕ} (k : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (k i).natAbs

lemma l1IntNorm_def {n : ℕ} (k : Fin n → ℤ) :
    l1IntNorm k = ∑ i : Fin n, (k i).natAbs := by
  rfl

@[simp]
lemma l1IntNorm_zero {n : ℕ} : l1IntNorm (0 : Fin n → ℤ) = 0 := by
  simp [l1IntNorm_def]

lemma l1IntNorm_pos_of_ne_zero {n : ℕ} {k : Fin n → ℤ} (hk : k ≠ 0) :
    0 < l1IntNorm k := by
  have ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  rw [l1IntNorm_def]
  exact Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, Int.natAbs_pos.mpr hi⟩

/-- The pairing $\langle k, \omega \rangle = \sum_{j=1}^n k_j \omega_j$ for $k \in \mathbb{Z}^n$
and $\omega \in \mathbb{R}^n$ (Remark 2.1, line 314). -/
def intDot {n : ℕ} (k : Fin n → ℤ) (ω : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (k i : ℝ) * ω i

lemma intDot_def {n : ℕ} (k : Fin n → ℤ) (ω : EuclideanSpace ℝ (Fin n)) :
    intDot k ω = ∑ i : Fin n, (k i : ℝ) * ω i := by
  rfl

@[simp]
lemma intDot_smul {n : ℕ} (k : Fin n → ℤ) (t : ℝ) (ω : EuclideanSpace ℝ (Fin n)) :
    intDot k (t • ω) = t * intDot k ω := by
  simp only [intDot_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The normal-form generating function
$t N(x, u, \hat{y}, \hat{v}) = t h(\hat{y}) + \langle A_t u, \hat{v} \rangle
+ \frac{1}{2} \langle B_t u, u \rangle + \frac{1}{2} \langle C_t \hat{v}, \hat{v} \rangle$
(eq. (1.2), `main.tex:188`). -/
noncomputable def normalForm {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_t B_t C_t : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (z : LiftPhaseSpace n m) : ℝ :=
  let u : Fin m → ℝ := z.2.1.ofLp
  let yHat := z.2.2.1
  let vHat : Fin m → ℝ := z.2.2.2.ofLp
  t * h yHat + dotProduct (A_t.mulVec u) vHat +
    (1 / 2 : ℝ) * dotProduct (B_t.mulVec u) u +
    (1 / 2 : ℝ) * dotProduct (C_t.mulVec vHat) vHat

lemma normalForm_def {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (A_t B_t C_t : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (z : LiftPhaseSpace n m) :
    normalForm h A_t B_t C_t t z =
      t * h z.2.2.1 + dotProduct (A_t.mulVec z.2.1.ofLp) z.2.2.2.ofLp +
      (1 / 2 : ℝ) * dotProduct (B_t.mulVec z.2.1.ofLp) z.2.1.ofLp +
      (1 / 2 : ℝ) * dotProduct (C_t.mulVec z.2.2.2.ofLp) z.2.2.2.ofLp := by
  rfl

/-- The implicit generating-function relation (eq. (1.1), `main.tex:180-185`) for a mapping
$F : (x, u, y, v) \mapsto (\hat{x}, \hat{u}, \hat{y}, \hat{v})$ generated by $t H$.
Partial gradients are represented by coordinate Fréchet derivatives at
$(x, u, \hat{y}, \hat{v})$. -/
def SatisfiesImplicitGenEq {n m : ℕ} (tH : LiftPhaseSpace n m → ℝ)
    (F : LiftPhaseSpace n m → LiftPhaseSpace n m) : Prop :=
  ∀ x u y v,
    let pHat := F (x, u, y, v)
    let xHat := pHat.1
    let uHat := pHat.2.1
    let yHat := pHat.2.2.1
    let vHat := pHat.2.2.2
    (∀ ξ : EuclideanSpace ℝ (Fin n),
      inner ℝ (xHat - x) ξ = fderiv ℝ (fun y' => tH (x, u, y', vHat)) yHat ξ) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin n),
      inner ℝ (y - yHat) ξ = fderiv ℝ (fun x' => tH (x', u, yHat, vHat)) x ξ) ∧
    (∀ η : EuclideanSpace ℝ (Fin m),
      inner ℝ (uHat - u) η = fderiv ℝ (fun v' => tH (x, u, yHat, v')) vHat η) ∧
    (∀ η : EuclideanSpace ℝ (Fin m),
      inner ℝ (v - vHat) η = fderiv ℝ (fun u' => tH (x, u', yHat, vHat)) u η)

lemma satisfiesImplicitGenEq_def {n m : ℕ} (tH : LiftPhaseSpace n m → ℝ)
    (F : LiftPhaseSpace n m → LiftPhaseSpace n m) :
    SatisfiesImplicitGenEq tH F ↔
      ∀ x u y v,
        let pHat := F (x, u, y, v)
        (∀ ξ, inner ℝ (pHat.1 - x) ξ =
          fderiv ℝ (fun y' => tH (x, u, y', pHat.2.2.2)) pHat.2.2.1 ξ) ∧
        (∀ ξ, inner ℝ (y - pHat.2.2.1) ξ =
          fderiv ℝ (fun x' => tH (x', u, pHat.2.2.1, pHat.2.2.2)) x ξ) ∧
        (∀ η, inner ℝ (pHat.2.1 - u) η =
          fderiv ℝ (fun v' => tH (x, u, pHat.2.2.1, v')) pHat.2.2.2 η) ∧
        (∀ η, inner ℝ (v - pHat.2.2.2) η =
          fderiv ℝ (fun u' => tH (x, u', pHat.2.2.1, pHat.2.2.2)) u η) := by
  rfl

/-- The $2m \times 2m$ normal-form monodromy matrix $\Omega$ (§2, `main.tex:256-263`)
with top blocks $\underline{A_t} - C_t (\underline{A_t}^T)^{-1} B_t$ and
$C_t (\underline{A_t}^T)^{-1}$, and bottom blocks $-(\underline{A_t}^T)^{-1} B_t$ and
$(\underline{A_t}^T)^{-1}$. -/
noncomputable def normalFormMatrix {m : ℕ}
    (A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (A_under - C_t * (A_underᵀ)⁻¹ * B_t) (C_t * (A_underᵀ)⁻¹)
    (-((A_underᵀ)⁻¹ * B_t)) (A_underᵀ)⁻¹

lemma normalFormMatrix_def {m : ℕ} (A_under B_t C_t : Matrix (Fin m) (Fin m) ℝ) :
    normalFormMatrix A_under B_t C_t =
      Matrix.fromBlocks
        (A_under - C_t * (A_underᵀ)⁻¹ * B_t) (C_t * (A_underᵀ)⁻¹)
        (-((A_underᵀ)⁻¹ * B_t)) (A_underᵀ)⁻¹ := by
  rfl

/-- Diagonal matrix $\sec \theta = \mathrm{diag}(\sec \theta_1, \dots, \sec \theta_m)$
(eq. (2.1), `main.tex:270-274`). -/
noncomputable def secDiag {m : ℕ} (θ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j => (Real.cos (θ j))⁻¹)

/-- Diagonal matrix $\tan \theta = \mathrm{diag}(\tan \theta_1, \dots, \tan \theta_m)$
(eq. (2.1), `main.tex:271`). -/
noncomputable def tanDiag {m : ℕ} (θ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j => Real.tan (θ j))

/-- Elliptic block rotation matrix with diagonal $\cos \theta$ and off-diagonal $\pm \sin \theta$
blocks (§2, `main.tex:277-284`). -/
noncomputable def ellipticRotMatrix {m : ℕ} (θ : Fin m → ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal (fun j => Real.cos (θ j)))
    (Matrix.diagonal (fun j => Real.sin (θ j)))
    (Matrix.diagonal (fun j => -Real.sin (θ j)))
    (Matrix.diagonal (fun j => Real.cos (θ j)))

lemma secDiag_def {m : ℕ} (θ : Fin m → ℝ) :
    secDiag θ = Matrix.diagonal (fun j => (Real.cos (θ j))⁻¹) := by
  rfl

lemma tanDiag_def {m : ℕ} (θ : Fin m → ℝ) :
    tanDiag θ = Matrix.diagonal (fun j => Real.tan (θ j)) := by
  rfl

lemma ellipticRotMatrix_def {m : ℕ} (θ : Fin m → ℝ) :
    ellipticRotMatrix θ =
      Matrix.fromBlocks
        (Matrix.diagonal (fun j => Real.cos (θ j)))
        (Matrix.diagonal (fun j => Real.sin (θ j)))
        (Matrix.diagonal (fun j => -Real.sin (θ j)))
        (Matrix.diagonal (fun j => Real.cos (θ j))) := by
  rfl

/-- The elliptic non-resonance condition (eq. (2.2) `\label{e04}`, `main.tex:287-292`):
for all $l \in \mathbb{Z}$ and $i, j \in \{1, \dots, m\}$,
$\theta_j^t - 2\pi l \neq 0$, and $\theta_j^t \pm \theta_i^t - 2\pi l \neq 0$ whenever
$|l| + |i - j| \neq 0$. -/
def IsEllipticNonResonant {m : ℕ} (θ : Fin m → ℝ) : Prop :=
  ∀ (l : ℤ) (i j : Fin m),
    θ j - 2 * Real.pi * l ≠ 0 ∧
    (l ≠ 0 ∨ i ≠ j →
      θ j + θ i - 2 * Real.pi * l ≠ 0 ∧
      θ j - θ i - 2 * Real.pi * l ≠ 0)

lemma isEllipticNonResonant_def {m : ℕ} (θ : Fin m → ℝ) :
    IsEllipticNonResonant θ ↔
      ∀ (l : ℤ) (i j : Fin m),
        θ j - 2 * Real.pi * l ≠ 0 ∧
        (l ≠ 0 ∨ i ≠ j →
          θ j + θ i - 2 * Real.pi * l ≠ 0 ∧
          θ j - θ i - 2 * Real.pi * l ≠ 0) := by
  rfl

/-- Stronger form of (2.2) where $\theta_j + \theta_i - 2\pi l \neq 0$ holds even for
$l = 0, i = j$ (i.e. $2\theta_j \notin 2\pi\mathbb{Z}$). -/
def IsStrongEllipticNonResonant {m : ℕ} (θ : Fin m → ℝ) : Prop :=
  ∀ (l : ℤ) (i j : Fin m),
    θ j - 2 * Real.pi * l ≠ 0 ∧
    θ j + θ i - 2 * Real.pi * l ≠ 0 ∧
    (l ≠ 0 ∨ i ≠ j → θ j - θ i - 2 * Real.pi * l ≠ 0)

lemma IsStrongEllipticNonResonant.toWeak {m : ℕ} {θ : Fin m → ℝ}
    (h : IsStrongEllipticNonResonant θ) : IsEllipticNonResonant θ := by
  intro l i j
  obtain ⟨h1, h2, h3⟩ := h l i j
  exact ⟨h1, fun hne => ⟨h2, h3 hne⟩⟩

/-- Rüssmann's non-degeneracy condition as explicitly stated in Remark 2.1 (`main.tex:304`) and
Lemma 5.3 (`main.tex:927`): $\langle \omega(\xi), y \rangle \not\equiv 0$ on $V$ for all
$y \in \mathbb{R}^n \setminus \{0\}$. -/
def IsRussmannNondegenerate {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → ∃ ξ ∈ V, inner ℝ (ω ξ) y ≠ 0

lemma isRussmannNondegenerate_def {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) :
    IsRussmannNondegenerate ω V ↔
      ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 → ∃ ξ ∈ V, inner ℝ (ω ξ) y ≠ 0 := by
  rfl

/-- Rüssmann's quantitative index $\bar{n}$ and amount $\beta > 0$ (Remark 2.1, eq. (2.6)
`\label{4}`, `main.tex:321-325`):
$\min_{\xi \in V} \max_{0 \le v \le \bar{n}} |D^v \langle k, \omega(\xi) \rangle| \ge \beta |k|$
for all $k \in \mathbb{Z}^n \setminus \{0\}$. -/
def HasRussmannIndexAmount {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (nBar : ℕ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ k : Fin n → ℤ, k ≠ 0 → ∀ ξ ∈ V,
    ∃ v ≤ nBar,
      β * (l1IntNorm k : ℝ) ≤ ‖iteratedFDeriv ℝ v (fun ζ => intDot k (ω ζ)) ξ‖

lemma hasRussmannIndexAmount_def {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (nBar : ℕ) (β : ℝ) :
    HasRussmannIndexAmount ω V nBar β ↔
      0 < β ∧ ∀ k : Fin n → ℤ, k ≠ 0 → ∀ ξ ∈ V,
        ∃ v ≤ nBar,
          β * (l1IntNorm k : ℝ) ≤ ‖iteratedFDeriv ℝ v (fun ζ => intDot k (ω ζ)) ξ‖ := by
  rfl

/-- The Lipschitz condition (eq. (2.3) `\label{001}`, `main.tex:298-300`):
$|\omega(\xi_1) - \omega(\xi_2)| \le \Theta |\xi_1 - \xi_2|$ on a domain $S$. -/
def IsFreqLipschitzOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) : Prop :=
  0 ≤ Θ ∧ ∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S, ‖ω ξ₁ - ω ξ₂‖ ≤ Θ * ‖ξ₁ - ξ₂‖

lemma isFreqLipschitzOn_def {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) :
    IsFreqLipschitzOn ω S Θ ↔
      0 ≤ Θ ∧ ∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S, ‖ω ξ₁ - ω ξ₂‖ ≤ Θ * ‖ξ₁ - ξ₂‖ := by
  rfl

/-- Complex torus strip $T_s = \{x \in \mathbb{C}^n : |\Im x|_\infty \le s\}$
(§2, `main.tex:329`). -/
def torusStrip (n : ℕ) (s : ℝ) : Set (Fin n → ℂ) :=
  {x | ∀ j : Fin n, |(x j).im| ≤ s}

@[simp]
lemma mem_torusStrip_iff {n : ℕ} {s : ℝ} {x : Fin n → ℂ} :
    x ∈ torusStrip n s ↔ ∀ j : Fin n, |(x j).im| ≤ s := by
  rfl

/-- Complex action ball $V_r = \{y \in \mathbb{C}^n : |y|_1 \le r^2\}$
(§2, `main.tex:332`). -/
def actionBall (n : ℕ) (r : ℝ) : Set (Fin n → ℂ) :=
  {y | ∑ j : Fin n, ‖y j‖ ≤ r ^ 2}

@[simp]
lemma mem_actionBall_iff {n : ℕ} {r : ℝ} {y : Fin n → ℂ} :
    y ∈ actionBall n r ↔ ∑ j : Fin n, ‖y j‖ ≤ r ^ 2 := by
  rfl

/-- Complex normal ball $W_r = \{w \in \mathbb{C}^m : |w|_2 \le r\}$
(§2, `main.tex:333`). -/
def normalBall (m : ℕ) (r : ℝ) : Set (Fin m → ℂ) :=
  {w | Real.sqrt (∑ j : Fin m, ‖w j‖ ^ 2) ≤ r}

@[simp]
lemma mem_normalBall_iff {m : ℕ} {r : ℝ} {w : Fin m → ℂ} :
    w ∈ normalBall m r ↔ Real.sqrt (∑ j : Fin m, ‖w j‖ ^ 2) ≤ r := by
  rfl

/-- Complex domain $D(s, r) = T_s \times W_r \times V_r \times W_r$ (§2, `main.tex:335`). -/
def complexDomain (n m : ℕ) (s r : ℝ) :
    Set ((Fin n → ℂ) × (Fin m → ℂ) × (Fin n → ℂ) × (Fin m → ℂ)) :=
  torusStrip n s ×ˢ normalBall m r ×ˢ actionBall n r ×ˢ normalBall m r

lemma mem_complexDomain_iff {n m : ℕ} {s r : ℝ}
    {z : (Fin n → ℂ) × (Fin m → ℂ) × (Fin n → ℂ) × (Fin m → ℂ)} :
    z ∈ complexDomain n m s r ↔
      z.1 ∈ torusStrip n s ∧ z.2.1 ∈ normalBall m r ∧
      z.2.2.1 ∈ actionBall n r ∧ z.2.2.2 ∈ normalBall m r := by
  rfl

/-- First Melnikov / Diophantine step set $\bar{V}_v$ (Theorem 5.1, `main.tex:789`):
$\bar{V}_v = \{\xi \in V : |\langle k, t \omega_v(\xi) \rangle - 2\pi l| \ge t\gamma_v |k|^{-\tau},
\forall k \in \mathbb{Z}^n \setminus \{0\}, \forall l \in \mathbb{Z}\}$. -/
def firstMelnikovStep {n : ℕ} (V : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ω_v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (γ_v τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ ∈ V | ∀ (k : Fin n → ℤ), k ≠ 0 → ∀ l : ℤ,
    t * γ_v / (l1IntNorm k : ℝ) ^ τ ≤ |intDot k (t • ω_v ξ) - 2 * Real.pi * l|}

/-- Intersection $\bar{V} = \bigcap_{v=0}^\infty \bar{V}_v$ (eq. (5.6) `\label{201}`,
`main.tex:792`). -/
def firstMelnikovSet {n : ℕ} (V : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γSeq : ℕ → ℝ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ v : ℕ, firstMelnikovStep V t (ωSeq v) (γSeq v) τ

/-- Second Melnikov step set $\bar{\bar{V}}_v$ (Theorem 5.2, `main.tex:891`):
$\bar{\bar{V}}_v = \{\xi \in V : |\langle k, t\omega_v(\xi) \rangle - \theta_j^{t,v}(\xi) - 2\pi l|
\ge t\gamma_v |k|^{-\tau}, \forall k \neq 0, l \in \mathbb{Z}, 1 \le j \le m\}$. -/
def secondMelnikovStep {n m : ℕ} (V : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ω_v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ_v : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (γ_v τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ ∈ V | ∀ (k : Fin n → ℤ), k ≠ 0 → ∀ (l : ℤ) (j : Fin m),
    t * γ_v / (l1IntNorm k : ℝ) ^ τ ≤ |intDot k (t • ω_v ξ) - θ_v ξ j - 2 * Real.pi * l|}

/-- Intersection $\bar{\bar{V}} = \bigcap_{v=1}^\infty \bar{\bar{V}}_v$ (eq. (5.9) `\label{202}`,
`main.tex:894`). -/
def secondMelnikovSet {n m : ℕ} (V : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θSeq : ℕ → EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (γSeq : ℕ → ℝ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ v : ℕ, secondMelnikovStep V t (ωSeq (v + 1)) (θSeq (v + 1)) (γSeq (v + 1)) τ

/-- Combined small-divisor set $V_\gamma$ satisfying (5.1), (5.2), (5.3), and (5.4) for all
$v \in \mathbb{N}$ (Theorem 5.3 `\label{t5}`, `main.tex:1045`). -/
def fullMelnikovSet {n m : ℕ} (V : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θSeq : ℕ → EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (γSeq : ℕ → ℝ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ ∈ V | ∀ (v : ℕ) (k : Fin n → ℤ), k ≠ 0 → ∀ l : ℤ,
    let rhs := t * γSeq v / (l1IntNorm k : ℝ) ^ τ
    rhs ≤ |intDot k (t • ωSeq v ξ) - 2 * Real.pi * l| ∧
    (∀ j : Fin m, rhs ≤ |intDot k (t • ωSeq v ξ) - θSeq v ξ j - 2 * Real.pi * l|) ∧
    (∀ i j : Fin m, i ≠ j →
      rhs ≤ |intDot k (t • ωSeq v ξ) - θSeq v ξ i - θSeq v ξ j - 2 * Real.pi * l| ∧
      rhs ≤ |intDot k (t • ωSeq v ξ) + θSeq v ξ i - θSeq v ξ j - 2 * Real.pi * l|)}

@[simp]
lemma mem_firstMelnikovStep_iff {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))} {t γ_v τ : ℝ}
    {ω_v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ firstMelnikovStep V t ω_v γ_v τ ↔
      ξ ∈ V ∧ ∀ (k : Fin n → ℤ), k ≠ 0 → ∀ l : ℤ,
        t * γ_v / (l1IntNorm k : ℝ) ^ τ ≤ |intDot k (t • ω_v ξ) - 2 * Real.pi * l| := by
  rfl

@[simp]
lemma mem_firstMelnikovSet_iff {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))} {t τ : ℝ}
    {ωSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γSeq : ℕ → ℝ} {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ firstMelnikovSet V t ωSeq γSeq τ ↔
      ∀ v : ℕ, ξ ∈ firstMelnikovStep V t (ωSeq v) (γSeq v) τ :=
  Set.mem_iInter

@[simp]
lemma mem_secondMelnikovStep_iff {n m : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))} {t γ_v τ : ℝ}
    {ω_v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ_v : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ secondMelnikovStep V t ω_v θ_v γ_v τ ↔
      ξ ∈ V ∧ ∀ (k : Fin n → ℤ), k ≠ 0 → ∀ (l : ℤ) (j : Fin m),
        t * γ_v / (l1IntNorm k : ℝ) ^ τ ≤
          |intDot k (t • ω_v ξ) - θ_v ξ j - 2 * Real.pi * l| := by
  rfl

@[simp]
lemma mem_secondMelnikovSet_iff {n m : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))} {t τ : ℝ}
    {ωSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θSeq : ℕ → EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {γSeq : ℕ → ℝ} {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ secondMelnikovSet V t ωSeq θSeq γSeq τ ↔
      ∀ v : ℕ, ξ ∈ secondMelnikovStep V t (ωSeq (v + 1)) (θSeq (v + 1)) (γSeq (v + 1)) τ :=
  Set.mem_iInter

lemma fullMelnikovSet_subset_firstMelnikovSet {n m : ℕ}
    (V : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θSeq : ℕ → EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (γSeq : ℕ → ℝ) (τ : ℝ) :
    fullMelnikovSet V t ωSeq θSeq γSeq τ ⊆ firstMelnikovSet V t ωSeq γSeq τ := by
  intro ξ hξ
  rw [mem_firstMelnikovSet_iff]
  intro v
  exact ⟨hξ.1, fun k hk l => (hξ.2 v k hk l).1⟩

/-- The unit cube $V = [-1, 1]^n \subset \mathbb{R}^n$, a closed, bounded, connected, compact
domain around the origin with positive Lebesgue measure $2^n$. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ | ∀ i : Fin n, ξ i ∈ Set.Icc (-1 : ℝ) 1}

lemma unitCube_def (n : ℕ) :
    unitCube n = {ξ | ∀ i : Fin n, ξ i ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

@[simp]
lemma mem_unitCube_iff {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ unitCube n ↔ ∀ i : Fin n, -1 ≤ ξ i ∧ ξ i ≤ 1 := by
  rfl

lemma zero_mem_unitCube (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitCube n := by
  simp

lemma isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have h : unitCube n =
      (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1) := by
    ext ξ
    simp only [unitCube_def, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_const]
    rfl
  rw [h]
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

lemma isConnected_unitCube (n : ℕ) : IsConnected (unitCube n) := by
  refine ⟨⟨0, zero_mem_unitCube n⟩, ?_⟩
  have hconv : Convex ℝ (unitCube n) := by
    intro x hx y hy a b ha hb hab
    rw [mem_unitCube_iff] at hx hy ⊢
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  exact hconv.isPreconnected

lemma volume_unitCube (n : ℕ) :
    MeasureTheory.volume (unitCube n) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
  have hmeas : MeasurableSet (unitCube n) := (isCompact_unitCube n).measurableSet
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' unitCube n =
      Set.univ.pi (fun _ : Fin n => Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [Set.mem_preimage, unitCube_def, Set.mem_ofPred_eq,
      Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_const]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hmeas.nullMeasurableSet,
    hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- The standard positive-diagonal elliptic normal frequencies
$\theta_j^t = \arctan(t \cdot (j + 1))$ ($j = 0, \dots, m - 1$), corresponding to
$B = C = \mathrm{diag}(1, 2, \dots, m)$. -/
noncomputable def stdEllipticAngles (m : ℕ) (t : ℝ) : Fin m → ℝ :=
  fun j => Real.arctan (t * ((j : ℕ) + 1 : ℝ))

lemma stdEllipticAngles_def (m : ℕ) (t : ℝ) (j : Fin m) :
    stdEllipticAngles m t j = Real.arctan (t * ((j : ℕ) + 1 : ℝ)) := by
  rfl

lemma stdEllipticAngles_pos {m : ℕ} {t : ℝ} (ht : 0 < t) (j : Fin m) :
    0 < stdEllipticAngles m t j := by
  rw [stdEllipticAngles_def, Real.arctan_pos]
  positivity

lemma stdEllipticAngles_lt_pi_div_four {m : ℕ} {t : ℝ} (ht : 0 < t)
    (ht' : t * (m : ℝ) < 1) (j : Fin m) :
    stdEllipticAngles m t j < Real.pi / 4 := by
  rw [stdEllipticAngles_def, ← Real.arctan_one]
  refine Real.arctan_strictMono ?_
  have hj : ((j : ℕ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj ht.le) ht'

lemma stdEllipticAngles_strictMono {m : ℕ} {t : ℝ} (ht : 0 < t) :
    StrictMono (stdEllipticAngles m t) := by
  intro i j hij
  rw [stdEllipticAngles_def, stdEllipticAngles_def]
  refine Real.arctan_strictMono ?_
  have hij' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  nlinarith

/-- For every $m \ge 1$ and $0 < t < 1/m$, the elliptic frequencies
$\theta_j^t = \arctan(t(j + 1))$ satisfy the strong (hence also standard) non-resonance
condition (2.2) `\label{e04}`. -/
theorem isStrongEllipticNonResonant_stdEllipticAngles {m : ℕ} {t : ℝ}
    (ht : 0 < t) (ht' : t * (m : ℝ) < 1) :
    IsStrongEllipticNonResonant (stdEllipticAngles m t) := by
  intro l i j
  have hpi : 0 < Real.pi := Real.pi_pos
  have hi0 := stdEllipticAngles_pos ht i
  have hj0 := stdEllipticAngles_pos ht j
  have hi1 := stdEllipticAngles_lt_pi_div_four ht ht' i
  have hj1 := stdEllipticAngles_lt_pi_div_four ht ht' j
  have hmono := stdEllipticAngles_strictMono (m := m) ht
  have not_two_pi_mul : ∀ x : ℝ, -Real.pi < x → x < Real.pi → x ≠ 0 →
      x - 2 * Real.pi * (l : ℝ) ≠ 0 := by
    intro x hlo hhi hne heq
    rcases lt_trichotomy l 0 with hlt | rfl | hgt
    · have hl1 : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have : x ≤ -2 * Real.pi := by nlinarith
      linarith
    · rw [Int.cast_zero, mul_zero, sub_zero] at heq
      exact hne heq
    · have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hgt
      have : 2 * Real.pi ≤ x := by nlinarith
      linarith
  refine ⟨?_, ?_, ?_⟩
  · exact not_two_pi_mul _ (by linarith) (by linarith) (ne_of_gt hj0)
  · exact not_two_pi_mul _ (by linarith) (by linarith) (ne_of_gt (by linarith))
  · intro hne
    rcases eq_or_ne i j with rfl | hij
    · have hl : l ≠ 0 := hne.resolve_right (not_not.mpr rfl)
      simp only [sub_self, zero_sub, neg_ne_zero]
      exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hl)
    · refine not_two_pi_mul _ (by linarith) (by linarith) ?_
      exact sub_ne_zero.mpr (hmono.injective.ne hij.symm)

/-- Joint standing-hypothesis non-vacuity on a genuine multi-dimensional Kolmogorov-nondegenerate
system ($n = 2, m = 2$, $V = [-1, 1]^2$, $h(y) = \frac{1}{2}(y_0^2 + y_1^2)$, $\omega(y) = y$,
$t = 1/4$): all domain, analyticity, Rüssmann non-degeneracy, Lipschitz (2.3), and elliptic
non-resonance (2.2) hypotheses hold simultaneously. -/
theorem standing_hypotheses_nonvacuous :
    let V := unitCube 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2)
    let ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let θ := stdEllipticAngles 2 (1 / 4)
    IsCompact V ∧ IsConnected V ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ V ∧
      0 < MeasureTheory.volume V ∧
      AnalyticOnNhd ℝ h Set.univ ∧
      (∀ y ξ, inner ℝ (ω y) ξ = fderiv ℝ h y ξ) ∧
      IsRussmannNondegenerate ω V ∧
      HasRussmannIndexAmount ω V 1 (1 / 2) ∧
      IsFreqLipschitzOn ω Set.univ 1 ∧
      IsEllipticNonResonant θ := by
  refine ⟨isCompact_unitCube 2, isConnected_unitCube 2, zero_mem_unitCube 2, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [volume_unitCube 2]
    norm_num
  · intro y _
    have h0 : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) => z 0) y :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt y
    have h1 : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) => z 1) y :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt y
    exact analyticAt_const.mul ((h0.pow 2).add (h1.pow 2))
  · intro y ξ
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z 1)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => (z 0) ^ 2)
        ((2 * y 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
      have hm := hp0.mul hp0
      have hsq : (fun z : EuclideanSpace ℝ (Fin 2) => (z 0) ^ 2) =
          fun z => z 0 * z 0 := by ext z; ring
      rw [hsq]
      convert hm using 1
      ext ξ
      simp [smul_apply, add_apply, EuclideanSpace.proj, PiLp.proj_apply]
      ring
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => (z 1) ^ 2)
        ((2 * y 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
      have hm := hp1.mul hp1
      have hsq : (fun z : EuclideanSpace ℝ (Fin 2) => (z 1) ^ 2) =
          fun z => z 1 * z 1 := by ext z; ring
      rw [hsq]
      convert hm using 1
      ext ξ
      simp [smul_apply, add_apply, EuclideanSpace.proj, PiLp.proj_apply]
      ring
    have htot := (h0.fun_add h1).const_mul (1 / 2 : ℝ)
    rw [htot.fderiv]
    simp only [id_eq, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      smul_apply, add_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    ring
  · intro y hy
    have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
    refine ⟨(‖y‖⁻¹ : ℝ) • y, ?_, ?_⟩
    · rw [mem_unitCube_iff]
      intro i
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hcoord : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
      have habs : |‖y‖⁻¹ * y i| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_of_pos hnorm]
        exact (inv_mul_le_iff₀ hnorm).mpr (by simpa using hcoord)
      exact abs_le.mp habs
    · simp only [id_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
      positivity
  · refine ⟨by positivity, fun k _ ξ _ => ?_⟩
    refine ⟨1, le_rfl, ?_⟩
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      ((k 0 : ℝ) • EuclideanSpace.proj (0 : Fin 2)) +
      ((k 1 : ℝ) • EuclideanSpace.proj (1 : Fin 2))
    have hfun : (fun ζ : EuclideanSpace ℝ (Fin 2) => intDot k (id ζ)) = fun ζ => L ζ := by
      ext ζ
      simp [L, intDot_def, Fin.sum_univ_two]
    rw [hfun, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    have hle : ∀ i : Fin 2, |(k i : ℝ)| ≤ ‖L‖ := by
      intro i
      let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
      have h1 : ‖L e‖ ≤ ‖L‖ * ‖e‖ := L.le_opNorm e
      have h2 : ‖e‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        fin_cases i <;> simp [e, Fin.sum_univ_two]
      rw [h2, mul_one] at h1
      fin_cases i
      · simpa [L, e, Real.norm_eq_abs] using h1
      · simpa [L, e, Real.norm_eq_abs] using h1
    have h0 := hle 0
    have h1 := hle 1
    rw [l1IntNorm_def, Fin.sum_univ_two]
    push_cast
    have ha0 : ((k 0).natAbs : ℝ) = |(k 0 : ℝ)| := by simp [Int.cast_abs]
    have ha1 : ((k 1).natAbs : ℝ) = |(k 1 : ℝ)| := by simp [Int.cast_abs]
    linarith
  · exact ⟨by positivity, fun ξ₁ _ ξ₂ _ => by simp⟩
  · exact (isStrongEllipticNonResonant_stdEllipticAngles (m := 2) (t := 1 / 4)
      (by norm_num) (by norm_num)).toWeak

end

end Papers.arxiv_2402_14517
