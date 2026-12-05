module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cicolani and Cristina Pignotti,
   "Opinion dynamics of two populations with time-delayed coupling", arXiv:2404.07007 (v1),
   https://arxiv.org/abs/2404.07007v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Monotone

/-!
# Model Definitions and Preliminary Scalar Estimates (`arXiv:2404.07007`)

Formalizes the two-population Hegselmann-Krause opinion formation model with time-delayed
inter-population leader coupling from Sections 1 and 2 of Chiara Cicolani and Cristina Pignotti,
*Opinion dynamics of two populations with time-delayed coupling* (`arXiv:2404.07007v1`).

## Main declarations

- `Papers.arxiv_2404_07007.IsInfluenceKernel`: continuity, strict positivity, and
  boundedness of an interaction kernel
  `K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ`.
- `Papers.arxiv_2404_07007.weightA`, `Papers.arxiv_2404_07007.weightB`,
  `Papers.arxiv_2404_07007.weightEps`, `Papers.arxiv_2404_07007.weightEta`: intra-
  and inter-population interaction weights `(1.2)`, `(1.3)`, and `(1.4)`.
- `Papers.arxiv_2404_07007.kernelSup`, `Papers.arxiv_2404_07007.maxWeight`: uniform
  upper bound `Λ = max { ‖ψ‖_∞, ‖ψ*‖_∞, ‖φ‖_∞, ‖φ*‖_∞ }`.
- `Papers.arxiv_2404_07007.MatchesInitialData`,
  `Papers.arxiv_2404_07007.IsGlobalSolution`: initial conditions `(1.5)` and global
  classical solutions of `(1.1)`.
- `Papers.arxiv_2404_07007.popDiam`, `Papers.arxiv_2404_07007.globalDiam`,
  `Papers.arxiv_2404_07007.ConvergesToConsensus`: population diameters `d_X(t)`, `d_Y(t)`,
  global diameter `d(t)`, and Definition 1.1 (`\label{def1}`).
- `Papers.arxiv_2404_07007.stepInterval`, `Papers.arxiv_2404_07007.minProj`,
  `Papers.arxiv_2404_07007.maxProj`, `Papers.arxiv_2404_07007.initMinProj`,
  `Papers.arxiv_2404_07007.initMaxProj`: directional extrema `m_n`, `M_n` on
  `I_n = [(6n - 1)τ, 6nτ]` (`(2.1)`, `(2.2)`, `(3.1)`, `(3.2)`).
- `Papers.arxiv_2404_07007.initNormBound`, `Papers.arxiv_2404_07007.kernelMinOnBall`,
  `Papers.arxiv_2404_07007.minWeight`: state bound `C_0`, compact-ball kernel minima
  `ψ_0, ψ*_0, φ_0, φ*_0`, and `Γ = min { ψ_0, ψ*_0, φ_0, φ*_0 }` (`(2.13)`).
- `Papers.arxiv_2404_07007.gronwall_upper_affine`,
  `Papers.arxiv_2404_07007.gronwall_lower_affine`: scalar affine Grönwall comparison lemmas
  used throughout Section 2.

## Source correspondence

- Equations `(1.1)`–`(1.5)` (`\label{eq1}`, `\label{eq2}`, `\label{eq3}`, `\label{init}`) and
  Definition 1.1 (`\label{def1}`) in `opinion_10_April_2024.tex:164–225`.
- Equations `(2.1)`–`(2.2)` (`\label{m0}`, `\label{M0}`), Lemma 2.2 (`C_0`), Remark 2.3
  (`\label{2.5}`), and `(2.13)` (`\label{Gamma}`) in `opinion_10_April_2024.tex:236–380`.
- Definition 3.1 (`\label{mn}`, `\label{Mn}`) in `opinion_10_April_2024.tex:742–757`.
-/

@[expose] public section

open Set Filter Metric Real
open scoped Topology InnerProductSpace BigOperators Pointwise

namespace Papers.arxiv_2404_07007

/-- Euclidean `d`-space `ℝ^d` used as the opinion state space of each agent. -/
abbrev EuclideanVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An interaction influence function `K : ℝ^d × ℝ^d → ℝ` is continuous, strictly positive
everywhere, and uniformly bounded above. -/
structure IsInfluenceKernel {d : ℕ} (K : EuclideanVec d × EuclideanVec d → ℝ) : Prop where
  /-- Continuity of the influence kernel on `ℝ^d × ℝ^d`. -/
  continuous_kernel : Continuous K
  /-- Pointwise strict positivity `0 < K p` for all pairs of opinions `p`. -/
  pos : ∀ p, 0 < K p
  /-- Uniform boundedness above on `ℝ^d × ℝ^d` (`BddAbove (Set.range K)`). -/
  bddAbove_range : BddAbove (range K)

section Weights

variable {d N M k h : ℕ}

/-- Intra-population interaction weight `a_{ij}(t)` in the first population (`\label{eq2}`):
`(N + h - 1)⁻¹ * ψ(x_i(t), x_j(t))` for leaders `i < k`, and `(N - 1)⁻¹ * ψ(x_i(t), x_j(t))` for
followers `k ≤ i`. -/
noncomputable def weightA (N k h : ℕ) (ψ : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (t : ℝ) (i j : Fin N) : ℝ :=
  if (i : ℕ) < k then ((N + h - 1 : ℕ) : ℝ)⁻¹ * ψ (x t i, x t j)
  else ((N - 1 : ℕ) : ℝ)⁻¹ * ψ (x t i, x t j)

lemma weightA_def (N k h : ℕ) (ψ : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (t : ℝ) (i j : Fin N) :
    weightA N k h ψ x t i j =
      if (i : ℕ) < k then ((N + h - 1 : ℕ) : ℝ)⁻¹ * ψ (x t i, x t j)
      else ((N - 1 : ℕ) : ℝ)⁻¹ * ψ (x t i, x t j) := rfl

@[simp]
lemma weightA_of_lt {ψ : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {t : ℝ} {i j : Fin N} (hi : (i : ℕ) < k) :
    weightA N k h ψ x t i j = ((N + h - 1 : ℕ) : ℝ)⁻¹ * ψ (x t i, x t j) :=
  ite_eq_left hi

@[simp]
lemma weightA_of_ge {ψ : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {t : ℝ} {i j : Fin N} (hi : k ≤ (i : ℕ)) :
    weightA N k h ψ x t i j = ((N - 1 : ℕ) : ℝ)⁻¹ * ψ (x t i, x t j) :=
  ite_eq_right (not_lt.mpr hi)

/-- Intra-population interaction weight `b_{ij}(t)` in the second population (`\label{eq3}`):
`(M + k - 1)⁻¹ * ψ*(y_i(t), y_j(t))` for leaders `i < h`, and `(M - 1)⁻¹ * ψ*(y_i(t), y_j(t))` for
followers `h ≤ i`. -/
noncomputable def weightB (M k h : ℕ) (ψStar : EuclideanVec d × EuclideanVec d → ℝ)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) (i j : Fin M) : ℝ :=
  if (i : ℕ) < h then ((M + k - 1 : ℕ) : ℝ)⁻¹ * ψStar (y t i, y t j)
  else ((M - 1 : ℕ) : ℝ)⁻¹ * ψStar (y t i, y t j)

lemma weightB_def (M k h : ℕ) (ψStar : EuclideanVec d × EuclideanVec d → ℝ)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) (i j : Fin M) :
    weightB M k h ψStar y t i j =
      if (i : ℕ) < h then ((M + k - 1 : ℕ) : ℝ)⁻¹ * ψStar (y t i, y t j)
      else ((M - 1 : ℕ) : ℝ)⁻¹ * ψStar (y t i, y t j) := rfl

@[simp]
lemma weightB_of_lt {ψStar : EuclideanVec d × EuclideanVec d → ℝ}
    {y : ℝ → Fin M → EuclideanVec d} {t : ℝ} {i j : Fin M} (hi : (i : ℕ) < h) :
    weightB M k h ψStar y t i j = ((M + k - 1 : ℕ) : ℝ)⁻¹ * ψStar (y t i, y t j) :=
  ite_eq_left hi

@[simp]
lemma weightB_of_ge {ψStar : EuclideanVec d × EuclideanVec d → ℝ}
    {y : ℝ → Fin M → EuclideanVec d} {t : ℝ} {i j : Fin M} (hi : h ≤ (i : ℕ)) :
    weightB M k h ψStar y t i j = ((M - 1 : ℕ) : ℝ)⁻¹ * ψStar (y t i, y t j) :=
  ite_eq_right (not_lt.mpr hi)

/-- Delayed cross-population weight `ε_{ij}(t) = (N + h - 1)⁻¹ * φ(x_i(t), y_j(t - τ))`. -/
noncomputable def weightEps (N h : ℕ) (τ : ℝ) (φ : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin N) (j : Fin M) : ℝ :=
  ((N + h - 1 : ℕ) : ℝ)⁻¹ * φ (x t i, y (t - τ) j)

@[simp]
lemma weightEps_apply (N h : ℕ) (τ : ℝ) (φ : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin N) (j : Fin M) :
    weightEps N h τ φ x y t i j = ((N + h - 1 : ℕ) : ℝ)⁻¹ * φ (x t i, y (t - τ) j) := rfl

/-- Delayed cross-population weight `η_{ij}(t) = (M + k - 1)⁻¹ * φ*(y_i(t), x_j(t - τ))`. -/
noncomputable def weightEta (M k : ℕ) (τ : ℝ) (φStar : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin M) (j : Fin N) : ℝ :=
  ((M + k - 1 : ℕ) : ℝ)⁻¹ * φStar (y t i, x (t - τ) j)

@[simp]
lemma weightEta_apply (M k : ℕ) (τ : ℝ) (φStar : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin M) (j : Fin N) :
    weightEta M k τ φStar x y t i j = ((M + k - 1 : ℕ) : ℝ)⁻¹ * φStar (y t i, x (t - τ) j) := rfl

/-- Uniform supremum `‖K‖_∞ = sSup (Set.range |K|)` of an influence kernel `K`. -/
noncomputable def kernelSup (K : EuclideanVec d × EuclideanVec d → ℝ) : ℝ :=
  sSup (range fun p ↦ |K p|)

lemma kernelSup_def (K : EuclideanVec d × EuclideanVec d → ℝ) :
    kernelSup K = sSup (range fun p ↦ |K p|) := rfl

/-- Uniform upper bound `Λ = max { ‖ψ‖_∞, ‖ψ*‖_∞, ‖φ‖_∞, ‖φ*‖_∞ }` of the four influence
functions. -/
noncomputable def maxWeight (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ) : ℝ :=
  max (max (kernelSup ψ) (kernelSup ψStar)) (max (kernelSup φ) (kernelSup φStar))

lemma maxWeight_def (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ) :
    maxWeight ψ ψStar φ φStar =
      max (max (kernelSup ψ) (kernelSup ψStar)) (max (kernelSup φ) (kernelSup φStar)) := rfl

lemma bddAbove_abs_range_of_isInfluenceKernel {K : EuclideanVec d × EuclideanVec d → ℝ}
    (hK : IsInfluenceKernel K) : BddAbove (range fun p ↦ |K p|) := by
  obtain ⟨B, hB⟩ := hK.bddAbove_range
  refine ⟨B, ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [abs_of_pos (hK.pos p)]
  exact hB ⟨p, rfl⟩

lemma le_kernelSup {K : EuclideanVec d × EuclideanVec d → ℝ} (hK : IsInfluenceKernel K)
    (p : EuclideanVec d × EuclideanVec d) : K p ≤ kernelSup K := by
  have habs : K p ≤ |K p| := le_abs_self (K p)
  exact habs.trans (le_csSup (bddAbove_abs_range_of_isInfluenceKernel hK) ⟨p, rfl⟩)

lemma kernelSup_pos {K : EuclideanVec d × EuclideanVec d → ℝ} (hK : IsInfluenceKernel K) :
    0 < kernelSup K :=
  (hK.pos (0, 0)).trans_le (le_kernelSup hK (0, 0))

lemma maxWeight_pos {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) :
    0 < maxWeight ψ ψStar φ φStar :=
  (kernelSup_pos hψ).trans_le ((le_max_left _ _).trans (le_max_left _ _))

lemma le_maxWeight_psi {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (p : EuclideanVec d × EuclideanVec d) :
    ψ p ≤ maxWeight ψ ψStar φ φStar :=
  (le_kernelSup hψ p).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma le_maxWeight_psiStar {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψS : IsInfluenceKernel ψStar) (p : EuclideanVec d × EuclideanVec d) :
    ψStar p ≤ maxWeight ψ ψStar φ φStar :=
  (le_kernelSup hψS p).trans ((le_max_right _ _).trans (le_max_left _ _))

lemma le_maxWeight_phi {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hφ : IsInfluenceKernel φ) (p : EuclideanVec d × EuclideanVec d) :
    φ p ≤ maxWeight ψ ψStar φ φStar :=
  (le_kernelSup hφ p).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma le_maxWeight_phiStar {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hφS : IsInfluenceKernel φStar) (p : EuclideanVec d × EuclideanVec d) :
    φStar p ≤ maxWeight ψ ψStar φ φStar :=
  (le_kernelSup hφS p).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Right-hand side vector field for agent `i` of the first population (`\label{eq1}`). -/
noncomputable def rhsX (N M k h : ℕ) (τ : ℝ)
    (ψ φ : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin N) : EuclideanVec d :=
  (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j • (x t j - x t i)) +
    if (i : ℕ) < k then
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
        weightEps N h τ φ x y t i j • (y (t - τ) j - x t i)
    else 0

lemma rhsX_def (N M k h : ℕ) (τ : ℝ)
    (ψ φ : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin N) :
    rhsX N M k h τ ψ φ x y t i =
      (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j • (x t j - x t i)) +
        if (i : ℕ) < k then
          ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
            weightEps N h τ φ x y t i j • (y (t - τ) j - x t i)
        else 0 := rfl

@[simp]
lemma rhsX_of_lt {τ : ℝ} {ψ φ : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {t : ℝ} {i : Fin N} (hi : (i : ℕ) < k) :
    rhsX N M k h τ ψ φ x y t i =
      (∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j • (x t j - x t i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (j : ℕ) < h),
          weightEps N h τ φ x y t i j • (y (t - τ) j - x t i) := by
  simp [rhsX, hi]

@[simp]
lemma rhsX_of_ge {τ : ℝ} {ψ φ : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {t : ℝ} {i : Fin N} (hi : k ≤ (i : ℕ)) :
    rhsX N M k h τ ψ φ x y t i =
      ∑ j ∈ Finset.univ.erase i, weightA N k h ψ x t i j • (x t j - x t i) := by
  simp [rhsX, not_lt.mpr hi]

/-- Right-hand side vector field for agent `i` of the second population (`\label{eq1}`). -/
noncomputable def rhsY (N M k h : ℕ) (τ : ℝ)
    (ψStar φStar : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin M) : EuclideanVec d :=
  (∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j • (y t j - y t i)) +
    if (i : ℕ) < h then
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
        weightEta M k τ φStar x y t i j • (x (t - τ) j - y t i)
    else 0

lemma rhsY_def (N M k h : ℕ) (τ : ℝ)
    (ψStar φStar : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (t : ℝ) (i : Fin M) :
    rhsY N M k h τ ψStar φStar x y t i =
      (∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j • (y t j - y t i)) +
        if (i : ℕ) < h then
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
            weightEta M k τ φStar x y t i j • (x (t - τ) j - y t i)
        else 0 := rfl

@[simp]
lemma rhsY_of_lt {τ : ℝ} {ψStar φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {t : ℝ} {i : Fin M} (hi : (i : ℕ) < h) :
    rhsY N M k h τ ψStar φStar x y t i =
      (∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j • (y t j - y t i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
          weightEta M k τ φStar x y t i j • (x (t - τ) j - y t i) := by
  simp [rhsY, hi]

@[simp]
lemma rhsY_of_ge {τ : ℝ} {ψStar φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {t : ℝ} {i : Fin M} (hi : h ≤ (i : ℕ)) :
    rhsY N M k h τ ψStar φStar x y t i =
      ∑ j ∈ Finset.univ.erase i, weightB M k h ψStar y t i j • (y t j - y t i) := by
  simp [rhsY, not_lt.mpr hi]

/-- Initial condition relation (`\label{init}`): leader trajectories agree with `x0Hist` and
`y0Hist` on `[-τ, 0]`, and follower states at `t = 0` agree with `x0Init` and `y0Init`. -/
def MatchesInitialData (k h : ℕ) (τ : ℝ)
    (x0Hist : Fin k → ℝ → EuclideanVec d) (x0Init : Fin (N - k) → EuclideanVec d)
    (y0Hist : Fin h → ℝ → EuclideanVec d) (y0Init : Fin (M - h) → EuclideanVec d)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) : Prop :=
  (∀ (i : Fin N) (hi : (i : ℕ) < k), ∀ t ∈ Icc (-τ) 0, x t i = x0Hist ⟨i, hi⟩ t) ∧
  (∀ (i : Fin N) (hi : k ≤ (i : ℕ)),
    x 0 i = x0Init ⟨i - k, Nat.sub_lt_left_of_lt_add hi (by omega)⟩) ∧
  (∀ (j : Fin M) (hj : (j : ℕ) < h), ∀ t ∈ Icc (-τ) 0, y t j = y0Hist ⟨j, hj⟩ t) ∧
  (∀ (j : Fin M) (hj : h ≤ (j : ℕ)),
    y 0 j = y0Init ⟨j - h, Nat.sub_lt_left_of_lt_add hj (by omega)⟩)

/-- A global classical solution `(x, y)` of the two-population time-delayed Hegselmann-Krause
system (`\label{eq1}`): leaders are continuous on `[-τ, ∞)`, followers are continuous on `[0, ∞)`,
and every trajectory satisfies the coupled differential equations for all `t > 0`. -/
structure IsGlobalSolution (N M k h : ℕ) (τ : ℝ)
    (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) : Prop where
  /-- Continuity of first-population leader trajectories on `[-τ, ∞)`. -/
  continuousOn_leader_x : ∀ i : Fin N, (i : ℕ) < k → ContinuousOn (fun t ↦ x t i) (Ici (-τ))
  /-- Continuity of first-population follower trajectories on `[0, ∞)`. -/
  continuousOn_follower_x : ∀ i : Fin N, k ≤ (i : ℕ) → ContinuousOn (fun t ↦ x t i) (Ici 0)
  /-- Continuity of second-population leader trajectories on `[-τ, ∞)`. -/
  continuousOn_leader_y : ∀ j : Fin M, (j : ℕ) < h → ContinuousOn (fun t ↦ y t j) (Ici (-τ))
  /-- Continuity of second-population follower trajectories on `[0, ∞)`. -/
  continuousOn_follower_y : ∀ j : Fin M, h ≤ (j : ℕ) → ContinuousOn (fun t ↦ y t j) (Ici 0)
  /-- Coupled differential equation (`\label{eq1}`) for the first population on `(0, ∞)`. -/
  hasDerivAt_x : ∀ i : Fin N, ∀ t > 0,
    HasDerivAt (fun s ↦ x s i) (rhsX N M k h τ ψ φ x y t i) t
  /-- Coupled differential equation (`\label{eq1}`) for the second population on `(0, ∞)`. -/
  hasDerivAt_y : ∀ j : Fin M, ∀ t > 0,
    HasDerivAt (fun s ↦ y s j) (rhsY N M k h τ ψStar φStar x y t j) t

lemma IsGlobalSolution.continuousOn_x_Ici_zero {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) (i : Fin N) :
    ContinuousOn (fun t ↦ x t i) (Ici 0) := by
  by_cases hi : (i : ℕ) < k
  · exact (hsol.continuousOn_leader_x i hi).mono (Ici_subset_Ici.mpr (by linarith))
  · exact hsol.continuousOn_follower_x i (not_lt.mp hi)

lemma IsGlobalSolution.continuousOn_y_Ici_zero {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) (j : Fin M) :
    ContinuousOn (fun t ↦ y t j) (Ici 0) := by
  by_cases hj : (j : ℕ) < h
  · exact (hsol.continuousOn_leader_y j hj).mono (Ici_subset_Ici.mpr (by linarith))
  · exact hsol.continuousOn_follower_y j (not_lt.mp hj)

end Weights

section DiametersAndConsensus

variable {d N M : ℕ}

/-- Population diameter `d_X(t) = max_{i, j} ‖x_i(t) - x_j(t)‖` of a finite agent family. -/
noncomputable def popDiam (z : ℝ → Fin N → EuclideanVec d) (t : ℝ) : ℝ :=
  sSup ({0} ∪ range fun p : Fin N × Fin N ↦ ‖z t p.1 - z t p.2‖)

lemma popDiam_def (z : ℝ → Fin N → EuclideanVec d) (t : ℝ) :
    popDiam z t = sSup ({0} ∪ range fun p : Fin N × Fin N ↦ ‖z t p.1 - z t p.2‖) := rfl

/-- Cross-population maximum distance `max_{i, j} ‖x_i(t) - y_j(t)‖`. -/
noncomputable def crossDiam (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) : ℝ :=
  sSup ({0} ∪ range fun p : Fin N × Fin M ↦ ‖x t p.1 - y t p.2‖)

lemma crossDiam_def (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) :
    crossDiam x y t = sSup ({0} ∪ range fun p : Fin N × Fin M ↦ ‖x t p.1 - y t p.2‖) := rfl

/-- Global diameter `d(t) = max { d_X(t), d_Y(t), max_{i, j} ‖x_i(t) - y_j(t)‖ }` of the
two-population system. -/
noncomputable def globalDiam (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) : ℝ :=
  max (max (popDiam x t) (popDiam y t)) (crossDiam x y t)

lemma globalDiam_def (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) :
    globalDiam x y t = max (max (popDiam x t) (popDiam y t)) (crossDiam x y t) := rfl

private lemma finite_singleton_union_range {α : Type*} [Finite α] (f : α → ℝ) :
    Set.Finite ({0} ∪ range f) :=
  (finite_singleton 0).union (finite_range f)

lemma popDiam_nonneg (z : ℝ → Fin N → EuclideanVec d) (t : ℝ) :
    0 ≤ popDiam z t :=
  le_csSup (finite_singleton_union_range _).bddAbove (Or.inl rfl)

lemma crossDiam_nonneg (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) :
    0 ≤ crossDiam x y t :=
  le_csSup (finite_singleton_union_range _).bddAbove (Or.inl rfl)

lemma globalDiam_nonneg (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) :
    0 ≤ globalDiam x y t :=
  (popDiam_nonneg x t).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma norm_sub_le_popDiam (z : ℝ → Fin N → EuclideanVec d) (t : ℝ) (i j : Fin N) :
    ‖z t i - z t j‖ ≤ popDiam z t :=
  le_csSup (finite_singleton_union_range _).bddAbove (Or.inr ⟨(i, j), rfl⟩)

lemma norm_sub_le_crossDiam (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) (i : Fin N) (j : Fin M) :
    ‖x t i - y t j‖ ≤ crossDiam x y t :=
  le_csSup (finite_singleton_union_range _).bddAbove (Or.inr ⟨(i, j), rfl⟩)

lemma norm_sub_x_le_globalDiam (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) (i j : Fin N) :
    ‖x t i - x t j‖ ≤ globalDiam x y t :=
  (norm_sub_le_popDiam x t i j).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma norm_sub_y_le_globalDiam (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) (i j : Fin M) :
    ‖y t i - y t j‖ ≤ globalDiam x y t :=
  (norm_sub_le_popDiam y t i j).trans ((le_max_right _ _).trans (le_max_left _ _))

lemma norm_sub_xy_le_globalDiam (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) (i : Fin N) (j : Fin M) :
    ‖x t i - y t j‖ ≤ globalDiam x y t :=
  (norm_sub_le_crossDiam x y t i j).trans (le_max_right _ _)

lemma popDiam_eq_sSup_range (hN : 0 < N) (z : ℝ → Fin N → EuclideanVec d) (t : ℝ) :
    popDiam z t = sSup (range fun p : Fin N × Fin N ↦ ‖z t p.1 - z t p.2‖) := by
  let i₀ : Fin N := ⟨0, hN⟩
  have h0 : (0 : ℝ) ∈ range fun p : Fin N × Fin N ↦ ‖z t p.1 - z t p.2‖ :=
    ⟨(i₀, i₀), by simp⟩
  rw [popDiam_def, singleton_union, insert_eq_of_mem h0]

lemma crossDiam_eq_sSup_range (hN : 0 < N) (hM : 0 < M)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) (t : ℝ) :
    crossDiam x y t = sSup (range fun p : Fin N × Fin M ↦ ‖x t p.1 - y t p.2‖) := by
  let p₀ : Fin N × Fin M := (⟨0, hN⟩, ⟨0, hM⟩)
  apply le_antisymm
  · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro _ (rfl | ⟨p, rfl⟩)
    · exact (norm_nonneg (x t p₀.1 - y t p₀.2)).trans
        (le_csSup (finite_range _).bddAbove ⟨p₀, rfl⟩)
    · exact le_csSup (finite_range _).bddAbove ⟨p, rfl⟩
  · exact csSup_le_csSup (finite_singleton_union_range _).bddAbove ⟨_, ⟨p₀, rfl⟩⟩ subset_union_right

lemma popDiam_le_iff {z : ℝ → Fin N → EuclideanVec d} {t B : ℝ} (hB : 0 ≤ B) :
    popDiam z t ≤ B ↔ ∀ i j : Fin N, ‖z t i - z t j‖ ≤ B := by
  constructor
  · intro h i j
    exact (norm_sub_le_popDiam z t i j).trans h
  · intro h
    apply csSup_le ⟨0, Or.inl rfl⟩
    rintro _ (rfl | ⟨⟨i, j⟩, rfl⟩)
    · exact hB
    · exact h i j

lemma crossDiam_le_iff {x : ℝ → Fin N → EuclideanVec d}
    {y : ℝ → Fin M → EuclideanVec d} {t B : ℝ} (hB : 0 ≤ B) :
    crossDiam x y t ≤ B ↔ ∀ (i : Fin N) (j : Fin M), ‖x t i - y t j‖ ≤ B := by
  constructor
  · intro h i j
    exact (norm_sub_le_crossDiam x y t i j).trans h
  · intro h
    apply csSup_le ⟨0, Or.inl rfl⟩
    rintro _ (rfl | ⟨⟨i, j⟩, rfl⟩)
    · exact hB
    · exact h i j

lemma globalDiam_le_iff {x : ℝ → Fin N → EuclideanVec d}
    {y : ℝ → Fin M → EuclideanVec d} {t B : ℝ} (hB : 0 ≤ B) :
    globalDiam x y t ≤ B ↔
      (∀ i j : Fin N, ‖x t i - x t j‖ ≤ B) ∧
      (∀ i j : Fin M, ‖y t i - y t j‖ ≤ B) ∧
      (∀ (i : Fin N) (j : Fin M), ‖x t i - y t j‖ ≤ B) := by
  rw [globalDiam, max_le_iff, max_le_iff, popDiam_le_iff hB, popDiam_le_iff hB,
    crossDiam_le_iff hB, and_assoc]

/-- A trajectory `(x, y)` converges to consensus (`\label{def1}`) if its global diameter `d(t)`
tends to `0` as `t → +∞`. -/
def ConvergesToConsensus (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) : Prop :=
  Tendsto (globalDiam x y) atTop (𝓝 0)

@[simp]
lemma convergesToConsensus_iff (x : ℝ → Fin N → EuclideanVec d)
    (y : ℝ → Fin M → EuclideanVec d) :
    ConvergesToConsensus x y ↔ Tendsto (globalDiam x y) atTop (𝓝 0) := Iff.rfl

end DiametersAndConsensus

section ProjectionsAndBounds

variable {d N M k h : ℕ}

/-- The `n`-th delay window `I_n = [(6n - 1)τ, 6nτ]`. For `n = 0` this equals `[-τ, 0]`. -/
def stepInterval (τ : ℝ) (n : ℕ) : Set ℝ :=
  Icc ((6 * (n : ℝ) - 1) * τ) (6 * (n : ℝ) * τ)

lemma stepInterval_def (τ : ℝ) (n : ℕ) :
    stepInterval τ n = Icc ((6 * (n : ℝ) - 1) * τ) (6 * (n : ℝ) * τ) := rfl

@[simp]
lemma stepInterval_zero (τ : ℝ) : stepInterval τ 0 = Icc (-τ) 0 := by
  simp [stepInterval]

lemma stepInterval_nonempty {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    (stepInterval τ n).Nonempty := by
  refine nonempty_Icc.mpr ?_
  nlinarith

/-- Set of scalar inner-product values sampled at step `n` (`\label{m0}`, `\label{M0}`,
`\label{mn}`, `\label{Mn}`): leader inner products `⟪x_i(t), v⟫` and `⟪y_j(t), v⟫` over
`t ∈ I_n`, together with follower inner products `⟪x_i(6nτ), v⟫` and `⟪y_j(6nτ), v⟫` at
`t = 6nτ`. -/
noncomputable def stepProjSet (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) : Set ℝ :=
  (⋃ i : {i : Fin N // (i : ℕ) < k}, (fun t ↦ ⟪x t i.1, v⟫_ℝ) '' stepInterval τ n) ∪
  (⋃ i : {i : Fin N // k ≤ (i : ℕ)}, {⟪x (6 * (n : ℝ) * τ) i.1, v⟫_ℝ}) ∪
  (⋃ j : {j : Fin M // (j : ℕ) < h}, (fun t ↦ ⟪y t j.1, v⟫_ℝ) '' stepInterval τ n) ∪
  (⋃ j : {j : Fin M // h ≤ (j : ℕ)}, {⟪y (6 * (n : ℝ) * τ) j.1, v⟫_ℝ})

lemma stepProjSet_def (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    stepProjSet k h τ x y v n =
      (⋃ i : {i : Fin N // (i : ℕ) < k}, (fun t ↦ ⟪x t i.1, v⟫_ℝ) '' stepInterval τ n) ∪
      (⋃ i : {i : Fin N // k ≤ (i : ℕ)}, {⟪x (6 * (n : ℝ) * τ) i.1, v⟫_ℝ}) ∪
      (⋃ j : {j : Fin M // (j : ℕ) < h}, (fun t ↦ ⟪y t j.1, v⟫_ℝ) '' stepInterval τ n) ∪
      (⋃ j : {j : Fin M // h ≤ (j : ℕ)}, {⟪y (6 * (n : ℝ) * τ) j.1, v⟫_ℝ}) := rfl

/-- Minimum directional projection `m_n` (`\label{mn}`, and `m_0` `\label{m0}` for `n = 0`). -/
noncomputable def minProj (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) : ℝ :=
  sInf (stepProjSet k h τ x y v n)

lemma minProj_def (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    minProj k h τ x y v n = sInf (stepProjSet k h τ x y v n) := rfl

/-- Maximum directional projection `M_n` (`\label{Mn}`, and `M_0` `\label{M0}` for `n = 0`). -/
noncomputable def maxProj (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) : ℝ :=
  sSup (stepProjSet k h τ x y v n)

lemma maxProj_def (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    maxProj k h τ x y v n = sSup (stepProjSet k h τ x y v n) := rfl

/-- Initial minimum directional projection `m_0` (`\label{m0}`). -/
noncomputable abbrev initMinProj (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) : ℝ :=
  minProj k h τ x y v 0

/-- Initial maximum directional projection `M_0` (`\label{M0}`). -/
noncomputable abbrev initMaxProj (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) : ℝ :=
  maxProj k h τ x y v 0

lemma isCompact_stepProjSet {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) :
    IsCompact (stepProjSet k h τ x y v n) := by
  have hSub : stepInterval τ n ⊆ Ici (-τ) := by
    intro t ht
    change -τ ≤ t
    have h1 : (6 * (n : ℝ) - 1) * τ ≤ t := ht.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hCompX : IsCompact (⋃ i : {i : Fin N // (i : ℕ) < k},
      (fun t ↦ ⟪x t i.1, v⟫_ℝ) '' stepInterval τ n) := by
    refine isCompact_iUnion fun i ↦ isCompact_Icc.image_of_continuousOn ?_
    exact ((hsol.continuousOn_leader_x i.1 i.2).mono hSub).inner continuousOn_const
  have hCompFX : IsCompact (⋃ i : {i : Fin N // k ≤ (i : ℕ)},
      ({⟪x (6 * (n : ℝ) * τ) i.1, v⟫_ℝ} : Set ℝ)) :=
    isCompact_iUnion fun _ ↦ isCompact_singleton
  have hCompY : IsCompact (⋃ j : {j : Fin M // (j : ℕ) < h},
      (fun t ↦ ⟪y t j.1, v⟫_ℝ) '' stepInterval τ n) := by
    refine isCompact_iUnion fun j ↦ isCompact_Icc.image_of_continuousOn ?_
    exact ((hsol.continuousOn_leader_y j.1 j.2).mono hSub).inner continuousOn_const
  have hCompFY : IsCompact (⋃ j : {j : Fin M // h ≤ (j : ℕ)},
      ({⟪y (6 * (n : ℝ) * τ) j.1, v⟫_ℝ} : Set ℝ)) :=
    isCompact_iUnion fun _ ↦ isCompact_singleton
  exact ((hCompX.union hCompFX).union hCompY).union hCompFY

lemma stepProjSet_nonempty (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    (stepProjSet k h τ x y v n).Nonempty := by
  let i0 : Fin N := ⟨0, hN⟩
  by_cases hi0 : (i0 : ℕ) < k
  · obtain ⟨t0, ht0⟩ := stepInterval_nonempty hτ n
    refine ⟨⟪x t0 i0, v⟫_ℝ, Or.inl (Or.inl (Or.inl ?_))⟩
    exact mem_iUnion.mpr ⟨⟨i0, hi0⟩, t0, ht0, rfl⟩
  · refine ⟨⟪x (6 * (n : ℝ) * τ) i0, v⟫_ℝ, Or.inl (Or.inl (Or.inr ?_))⟩
    exact mem_iUnion.mpr ⟨⟨i0, not_lt.mp hi0⟩, rfl⟩

lemma mem_stepProjSet_leader_x {τ : ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {v : EuclideanVec d} {n : ℕ} {i : Fin N} (hi : (i : ℕ) < k)
    {t : ℝ} (ht : t ∈ stepInterval τ n) :
    ⟪x t i, v⟫_ℝ ∈ stepProjSet k h τ x y v n :=
  Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨i, hi⟩, t, ht, rfl⟩)))

lemma mem_stepProjSet_follower_x {τ : ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {v : EuclideanVec d} {n : ℕ} {i : Fin N} (hi : k ≤ (i : ℕ)) :
    ⟪x (6 * (n : ℝ) * τ) i, v⟫_ℝ ∈ stepProjSet k h τ x y v n :=
  Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, rfl⟩)))

lemma mem_stepProjSet_leader_y {τ : ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {v : EuclideanVec d} {n : ℕ} {j : Fin M} (hj : (j : ℕ) < h)
    {t : ℝ} (ht : t ∈ stepInterval τ n) :
    ⟪y t j, v⟫_ℝ ∈ stepProjSet k h τ x y v n :=
  Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, t, ht, rfl⟩))

lemma mem_stepProjSet_follower_y {τ : ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    {v : EuclideanVec d} {n : ℕ} {j : Fin M} (hj : h ≤ (j : ℕ)) :
    ⟪y (6 * (n : ℝ) * τ) j, v⟫_ℝ ∈ stepProjSet k h τ x y v n :=
  Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, rfl⟩)

lemma minProj_le_maxProj (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) :
    minProj k h τ x y v n ≤ maxProj k h τ x y v n := by
  have hc := isCompact_stepProjSet hτ hsol v n
  obtain ⟨r, hr⟩ := stepProjSet_nonempty hN hτ x y v n
  exact (csInf_le hc.bddBelow hr).trans (le_csSup hc.bddAbove hr)

lemma minProj_mem_stepProjSet (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) :
    minProj k h τ x y v n ∈ stepProjSet k h τ x y v n :=
  (isCompact_stepProjSet hτ hsol v n).sInf_mem (stepProjSet_nonempty hN hτ x y v n)

lemma maxProj_mem_stepProjSet (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y)
    (v : EuclideanVec d) (n : ℕ) :
    maxProj k h τ x y v n ∈ stepProjSet k h τ x y v n :=
  (isCompact_stepProjSet hτ hsol v n).sSup_mem (stepProjSet_nonempty hN hτ x y v n)

lemma stepProjSet_neg (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    stepProjSet k h τ x y (-v) n = -stepProjSet k h τ x y v n := by
  ext r
  simp only [stepProjSet, mem_union, mem_iUnion, mem_image, mem_singleton_iff,
    Set.mem_neg, inner_neg_right]
  constructor
  · rintro (((⟨i, t, ht, hxt⟩ | ⟨i, hxt⟩) | ⟨j, t, ht, hyt⟩) | ⟨j, hyt⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, t, ht, by linarith⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, by linarith⟩))
    · exact Or.inl (Or.inr ⟨j, t, ht, by linarith⟩)
    · exact Or.inr ⟨j, by linarith⟩
  · rintro (((⟨i, t, ht, hxt⟩ | ⟨i, hxt⟩) | ⟨j, t, ht, hyt⟩) | ⟨j, hyt⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, t, ht, by linarith⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, by linarith⟩))
    · exact Or.inl (Or.inr ⟨j, t, ht, by linarith⟩)
    · exact Or.inr ⟨j, by linarith⟩

lemma maxProj_neg (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d)
    (v : EuclideanVec d) (n : ℕ) :
    maxProj k h τ x y (-v) n = -minProj k h τ x y v n := by
  rw [maxProj, minProj, stepProjSet_neg, Real.sSup_neg]

/-- Set of initial state norms (`\label{2.4}`): leader norms over `[-τ, 0]` together with follower
norms at `t = 0` and `{0}`. -/
noncomputable def initNormSet (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) : Set ℝ :=
  {0} ∪
  (⋃ i : {i : Fin N // (i : ℕ) < k}, (fun t ↦ ‖x t i.1‖) '' Icc (-τ) 0) ∪
  (⋃ i : {i : Fin N // k ≤ (i : ℕ)}, {‖x 0 i.1‖}) ∪
  (⋃ j : {j : Fin M // (j : ℕ) < h}, (fun t ↦ ‖y t j.1‖) '' Icc (-τ) 0) ∪
  (⋃ j : {j : Fin M // h ≤ (j : ℕ)}, {‖y 0 j.1‖})

lemma initNormSet_def (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) :
    initNormSet k h τ x y =
      {0} ∪
      (⋃ i : {i : Fin N // (i : ℕ) < k}, (fun t ↦ ‖x t i.1‖) '' Icc (-τ) 0) ∪
      (⋃ i : {i : Fin N // k ≤ (i : ℕ)}, {‖x 0 i.1‖}) ∪
      (⋃ j : {j : Fin M // (j : ℕ) < h}, (fun t ↦ ‖y t j.1‖) '' Icc (-τ) 0) ∪
      (⋃ j : {j : Fin M // h ≤ (j : ℕ)}, {‖y 0 j.1‖}) := rfl

/-- Initial state norm bound `C_0` (`\label{2.4}`). -/
noncomputable def initNormBound (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) : ℝ :=
  sSup (initNormSet k h τ x y)

lemma initNormBound_def (k h : ℕ) (τ : ℝ)
    (x : ℝ → Fin N → EuclideanVec d) (y : ℝ → Fin M → EuclideanVec d) :
    initNormBound k h τ x y = sSup (initNormSet k h τ x y) := rfl

lemma isCompact_initNormSet {τ : ℝ}
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) :
    IsCompact (initNormSet k h τ x y) := by
  have hSub : Icc (-τ) 0 ⊆ Ici (-τ) := fun _ ht ↦ ht.1
  have hX : IsCompact (⋃ i : {i : Fin N // (i : ℕ) < k},
      (fun t ↦ ‖x t i.1‖) '' Icc (-τ) 0) :=
    isCompact_iUnion fun i ↦ isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn ((hsol.continuousOn_leader_x i.1 i.2).mono hSub))
  have hFX : IsCompact (⋃ i : {i : Fin N // k ≤ (i : ℕ)}, ({‖x 0 i.1‖} : Set ℝ)) :=
    isCompact_iUnion fun _ ↦ isCompact_singleton
  have hY : IsCompact (⋃ j : {j : Fin M // (j : ℕ) < h},
      (fun t ↦ ‖y t j.1‖) '' Icc (-τ) 0) :=
    isCompact_iUnion fun j ↦ isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn ((hsol.continuousOn_leader_y j.1 j.2).mono hSub))
  have hFY : IsCompact (⋃ j : {j : Fin M // h ≤ (j : ℕ)}, ({‖y 0 j.1‖} : Set ℝ)) :=
    isCompact_iUnion fun _ ↦ isCompact_singleton
  exact (((isCompact_singleton.union hX).union hFX).union hY).union hFY

lemma initNormBound_nonneg {τ : ℝ}
    {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    {x : ℝ → Fin N → EuclideanVec d} {y : ℝ → Fin M → EuclideanVec d}
    (hsol : IsGlobalSolution N M k h τ ψ ψStar φ φStar x y) :
    0 ≤ initNormBound k h τ x y :=
  le_csSup (isCompact_initNormSet hsol).bddAbove (Or.inl (Or.inl (Or.inl (Or.inl rfl))))

/-- Minimum of an influence kernel `K` on `closedBall 0 R × closedBall 0 R` (`\label{2.5}`). -/
noncomputable def kernelMinOnBall (K : EuclideanVec d × EuclideanVec d → ℝ) (R : ℝ) : ℝ :=
  sInf (K '' (closedBall (0 : EuclideanVec d) R ×ˢ closedBall (0 : EuclideanVec d) R))

lemma kernelMinOnBall_def (K : EuclideanVec d × EuclideanVec d → ℝ) (R : ℝ) :
    kernelMinOnBall K R =
      sInf (K '' (closedBall (0 : EuclideanVec d) R ×ˢ closedBall (0 : EuclideanVec d) R)) := rfl

lemma kernelMinOnBall_pos {K : EuclideanVec d × EuclideanVec d → ℝ}
    (hK : IsInfluenceKernel K) {R : ℝ} (hR : 0 ≤ R) :
    0 < kernelMinOnBall K R := by
  let S := closedBall (0 : EuclideanVec d) R ×ˢ closedBall (0 : EuclideanVec d) R
  have hS_comp : IsCompact S := (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
  have hS_ne : S.Nonempty := ⟨(0, 0), mem_closedBall_self hR, mem_closedBall_self hR⟩
  have hImg_comp : IsCompact (K '' S) := hS_comp.image hK.continuous_kernel
  have hMem : kernelMinOnBall K R ∈ K '' S := hImg_comp.sInf_mem (hS_ne.image K)
  rcases hMem with ⟨p, _, hp⟩
  rw [← hp]
  exact hK.pos p

lemma kernelMinOnBall_le {K : EuclideanVec d × EuclideanVec d → ℝ}
    (hK : IsInfluenceKernel K) {R : ℝ} {z₁ z₂ : EuclideanVec d}
    (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) :
    kernelMinOnBall K R ≤ K (z₁, z₂) := by
  let S := closedBall (0 : EuclideanVec d) R ×ˢ closedBall (0 : EuclideanVec d) R
  have hS_comp : IsCompact S := (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
  have hImg_comp : IsCompact (K '' S) := hS_comp.image hK.continuous_kernel
  refine csInf_le hImg_comp.bddBelow ⟨(z₁, z₂), ⟨?_, ?_⟩, rfl⟩
  · simpa [mem_closedBall, dist_zero_right] using hz₁
  · simpa [mem_closedBall, dist_zero_right] using hz₂

/-- Positive lower bound `Γ = min { ψ_0, ψ*_0, φ_0, φ*_0 }` on compact balls of radius `R`
(`\label{Gamma}`). -/
noncomputable def minWeight (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ) (R : ℝ) : ℝ :=
  min (min (kernelMinOnBall ψ R) (kernelMinOnBall ψStar R))
    (min (kernelMinOnBall φ R) (kernelMinOnBall φStar R))

lemma minWeight_def (ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ) (R : ℝ) :
    minWeight ψ ψStar φ φStar R =
      min (min (kernelMinOnBall ψ R) (kernelMinOnBall ψStar R))
        (min (kernelMinOnBall φ R) (kernelMinOnBall φStar R)) := rfl

lemma minWeight_pos {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) (hψS : IsInfluenceKernel ψStar)
    (hφ : IsInfluenceKernel φ) (hφS : IsInfluenceKernel φStar)
    {R : ℝ} (hR : 0 ≤ R) :
    0 < minWeight ψ ψStar φ φStar R := by
  simp only [minWeight, lt_min_iff]
  exact ⟨⟨kernelMinOnBall_pos hψ hR, kernelMinOnBall_pos hψS hR⟩,
    ⟨kernelMinOnBall_pos hφ hR, kernelMinOnBall_pos hφS hR⟩⟩

lemma minWeight_le_maxWeight {ψ ψStar φ φStar : EuclideanVec d × EuclideanVec d → ℝ}
    (hψ : IsInfluenceKernel ψ) {R : ℝ} (hR : 0 ≤ R) :
    minWeight ψ ψStar φ φStar R ≤ maxWeight ψ ψStar φ φStar := by
  have h1 : minWeight ψ ψStar φ φStar R ≤ kernelMinOnBall ψ R :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h2 : kernelMinOnBall ψ R ≤ ψ (0, 0) :=
    kernelMinOnBall_le hψ (by simpa using hR) (by simpa using hR)
  exact (h1.trans h2).trans (le_maxWeight_psi hψ (0, 0))

end ProjectionsAndBounds

section ScalarGronwall

/-- Scalar affine Grönwall upper bound: if `g` is continuous on `[a, b]` and satisfies
`g'(s) ≤ Λ * B - Λ * g(s)` on `(a, b]`, then
`g(t) ≤ exp(-Λ(t - a)) * g(a) + B * (1 - exp(-Λ(t - a)))` for all `t ∈ [a, b]`. -/
lemma gronwall_upper_affine {g g' : ℝ → ℝ} {a b Λ B : ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ s ∈ Ioc a b, HasDerivAt g (g' s) s)
    (hineq : ∀ s ∈ Ioc a b, g' s ≤ Λ * B - Λ * g s) :
    ∀ t ∈ Icc a b,
      g t ≤ exp (-Λ * (t - a)) * g a + B * (1 - exp (-Λ * (t - a))) := by
  intro t ht
  let F : ℝ → ℝ := fun s ↦ exp (Λ * (s - a)) * (g s - B)
  have hF_cont : ContinuousOn F (Icc a t) := by
    refine ContinuousOn.mul ?_ ((hg_cont.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const)
    exact Continuous.continuousOn (by fun_prop)
  have hF_deriv : ∀ s ∈ interior (Icc a t),
      HasDerivWithinAt F (exp (Λ * (s - a)) * (g' s + Λ * (g s - B))) (interior (Icc a t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_Ioc : s ∈ Ioc a b := ⟨hs.1, hs.2.le.trans ht.2⟩
    have h1 : HasDerivAt (fun u ↦ exp (Λ * (u - a))) (exp (Λ * (s - a)) * Λ) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).sub_const a).const_mul Λ).exp
    have h2 : HasDerivAt (fun u ↦ g u - B) (g' s) s := (hg_deriv s hs_Ioc).sub_const B
    refine ((h1.mul h2).congr_deriv ?_).hasDerivWithinAt
    ring
  have hF_nonpos : ∀ s ∈ interior (Icc a t),
      exp (Λ * (s - a)) * (g' s + Λ * (g s - B)) ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_Ioc : s ∈ Ioc a b := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hlin : g' s + Λ * (g s - B) ≤ 0 := by linarith [hineq s hs_Ioc]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hlin
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t) hF_cont hF_deriv hF_nonpos
  have hFt_le : F t ≤ F a := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  dsimp only [F] at hFt_le
  rw [sub_self, mul_zero, exp_zero, one_mul] at hFt_le
  have hmult := mul_le_mul_of_nonneg_left hFt_le (exp_pos (-Λ * (t - a))).le
  have hexp_cancel : exp (-Λ * (t - a)) * (exp (Λ * (t - a)) * (g t - B)) = g t - B := by
    rw [← mul_assoc, ← exp_add]
    have hz : -Λ * (t - a) + Λ * (t - a) = 0 := by ring
    rw [hz, exp_zero, one_mul]
  rw [hexp_cancel] at hmult
  linarith

/-- Dual scalar affine Grönwall lower bound: if `g` is continuous on `[a, b]` and satisfies
`g'(s) ≥ Λ * A - Λ * g(s)` on `(a, b]`, then
`g(t) ≥ exp(-Λ(t - a)) * g(a) + A * (1 - exp(-Λ(t - a)))` for all `t ∈ [a, b]`. -/
lemma gronwall_lower_affine {g g' : ℝ → ℝ} {a b Λ A : ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ s ∈ Ioc a b, HasDerivAt g (g' s) s)
    (hineq : ∀ s ∈ Ioc a b, Λ * A - Λ * g s ≤ g' s) :
    ∀ t ∈ Icc a b,
      exp (-Λ * (t - a)) * g a + A * (1 - exp (-Λ * (t - a))) ≤ g t := by
  intro t ht
  have h := gronwall_upper_affine (g := fun s ↦ -g s) (g' := fun s ↦ -g' s)
    (B := -A) (Λ := Λ) hg_cont.neg
    (fun s hs ↦ (hg_deriv s hs).neg)
    (fun s hs ↦ by linarith [hineq s hs]) t ht
  linarith

end ScalarGronwall

end Papers.arxiv_2404_07007
