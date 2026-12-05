module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lénaïc Chizat, "Annealed Sinkhorn for
   Optimal Transport: convergence, regularization path and debiasing", arXiv:2408.11620 (v1),
   https://arxiv.org/abs/2408.11620v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Data.Matrix.Scaling.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for Annealed Sinkhorn

Foundational carriers, simplices, transport polytopes, Kullback-Leibler divergences,
optimal transport (OT) and entropic optimal transport (EOT) objectives, Altschuler-Weed-Rigollet
rounding projection, Annealed Sinkhorn iterations, Debiased and Symmetric Annealed Sinkhorn
variants, and regularization path objectives.

## Main declarations

* `Papers.arxiv_2408_11620.InOpenSimplex`, `InSimplex`, `InMatSimplex`: probability simplices.
* `Papers.arxiv_2408_11620.InTransportPolytope`, `InRowFreePolytope`: coupling constraints.
* `Papers.arxiv_2408_11620.klVec`, `klMat`: vector and matrix Kullback-Leibler divergences.
* `Papers.arxiv_2408_11620.otVal`, `eotVal`, `eotDualObj`: primal/dual OT and EOT values.
* `Papers.arxiv_2408_11620.projectTransportPlan`: rounding projection onto $\Gamma(p, q)$.
* `Papers.arxiv_2408_11620.annealedSinkhornPlan`, `debiasedAnnealedSinkhornPlan`,
  `symmetricAnnealedSinkhornPlan`: iterates of the three Sinkhorn algorithms.
* `Papers.arxiv_2408_11620.regPathObj`, `regPathDualObj`, `symRegPathObj`: regularization paths.

## Source correspondence

* `main.tex`: Section 1 (`eq:OT`, `eq:EOT`, `alg:annealed-sinkhorn`,
  Section 1.1 Notation), Section 2 (`thm:AS-qualitative`, `lem:OMD-sinkhorn`, `alg:projection`),
  Section 3 (`eq:online-path`, `eq:Fprox`), Section 4 (`alg:debiased-annealed-sinkhorn`,
  `eq:debiasing`), Section 5 (`eq:Fprox-sym`, `alg:symmetric-annealed-sinkhorn`), and
  Appendix B (`eq:schrodinger-system`).

## Formalization notes

None in this core definition file.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2408_11620

/-! ### Simplices, marginals, and transport polytopes -/

/-- A vector `p : Fin d → ℝ` belongs to the open probability simplex `Δ_d^*` when every coordinate
is strictly positive and the coordinates sum to `1`. -/
def InOpenSimplex {d : ℕ} (p : Fin d → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

theorem inOpenSimplex_def {d : ℕ} (p : Fin d → ℝ) :
    InOpenSimplex p ↔ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 :=
  (Iff.rfl)

/-- A vector `p : Fin d → ℝ` belongs to the closed probability simplex `Δ_d` when every coordinate
is nonnegative and the coordinates sum to `1`. -/
def InSimplex {d : ℕ} (p : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

theorem inSimplex_def {d : ℕ} (p : Fin d → ℝ) :
    InSimplex p ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  (Iff.rfl)

/-- Every point of the open simplex lies in the closed simplex. -/
theorem InOpenSimplex.inSimplex {d : ℕ} {p : Fin d → ℝ} (hp : InOpenSimplex p) :
    InSimplex p :=
  ⟨fun i ↦ (hp.1 i).le, hp.2⟩

/-- A matrix `π : Matrix (Fin m) (Fin n) ℝ` belongs to the matrix simplex `Δ_{m × n}` when its
entries are nonnegative and sum to `1`. -/
def InMatSimplex {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ ∑ i, ∑ j, π i j = 1

theorem inMatSimplex_def {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) :
    InMatSimplex π ↔ (∀ i j, 0 ≤ π i j) ∧ ∑ i, ∑ j, π i j = 1 :=
  (Iff.rfl)

/-- Row marginal vector `(π 1)_i = ∑ j, π i j`. -/
def rowMarginals {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) : Fin m → ℝ :=
  fun i ↦ ∑ j, π i j

@[simp]
theorem rowMarginals_apply {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowMarginals π i = ∑ j, π i j :=
  (rfl)

/-- Column marginal vector `(πᵀ 1)_j = ∑ i, π i j`. -/
def colMarginals {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun j ↦ ∑ i, π i j

@[simp]
theorem colMarginals_apply {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colMarginals π j = ∑ i, π i j :=
  (rfl)

/-- A matrix `π` belongs to the transport polytope `Γ(p, q)` when it has nonnegative entries and
row marginals `p` and column marginals `q`. -/
def InTransportPolytope {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ Matrix.HasMarginals π p q

theorem inTransportPolytope_def {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) :
    InTransportPolytope p q π ↔ (∀ i j, 0 ≤ π i j) ∧ Matrix.HasMarginals π p q :=
  (Iff.rfl)

/-- A matrix `π` belongs to the one-sided marginal set `Γ(*, q)` when it has nonnegative entries
and column marginals `q`. -/
def InRowFreePolytope {m n : ℕ} (q : Fin n → ℝ) (π : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ ∀ j, colMarginals π j = q j

theorem inRowFreePolytope_def {m n : ℕ} (q : Fin n → ℝ) (π : Matrix (Fin m) (Fin n) ℝ) :
    InRowFreePolytope q π ↔ (∀ i j, 0 ≤ π i j) ∧ ∀ j, colMarginals π j = q j :=
  (Iff.rfl)

/-- Every transport plan in `Γ(p, q)` belongs to `Γ(*, q)`. -/
theorem InTransportPolytope.inRowFreePolytope {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InTransportPolytope p q π) :
    InRowFreePolytope q π :=
  ⟨hπ.1, ((Matrix.hasMarginals_def _ _ _).mp hπ.2).2⟩

/-- Every plan in `Γ(*, q)` for `q ∈ Δ_n` lies in the matrix simplex `Δ_{m × n}`. -/
theorem InRowFreePolytope.inMatSimplex {m n : ℕ} {q : Fin n → ℝ} (hq : InSimplex q)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π) :
    InMatSimplex π := by
  refine ⟨hπ.1, ?_⟩
  calc ∑ i, ∑ j, π i j = ∑ j, ∑ i, π i j := Finset.sum_comm
    _ = ∑ j, q j := Finset.sum_congr rfl fun j _ ↦ hπ.2 j
    _ = 1 := hq.2

/-- Every plan in `Γ(*, q)` for `q ∈ Δ_n` has row marginal in `Δ_m`. -/
theorem InRowFreePolytope.rowMarginals_inSimplex {m n : ℕ} {q : Fin n → ℝ} (hq : InSimplex q)
    {π : Matrix (Fin m) (Fin n) ℝ} (hπ : InRowFreePolytope q π) :
    InSimplex (rowMarginals π) :=
  ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ hπ.1 i j, (hπ.inMatSimplex hq).2⟩

/-- Reference uniform product measure `π^ref = (m * n)⁻¹ 1_m 1_nᵀ`. -/
noncomputable def refPlan (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ ((m : ℝ) * (n : ℝ))⁻¹

@[simp]
theorem refPlan_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    refPlan m n i j = ((m : ℝ) * (n : ℝ))⁻¹ :=
  (rfl)

/-- The reference plan `refPlan m n` belongs to `Δ_{m × n}` whenever `m, n ≥ 1`. -/
theorem refPlan_inMatSimplex (m n : ℕ) [NeZero m] [NeZero n] :
    InMatSimplex (refPlan m n) := by
  refine ⟨fun _ _ ↦ inv_nonneg.mpr (by positivity), ?_⟩
  simp only [refPlan_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

/-- Gibbs kernel `K_{i,j} = exp(-β c_{i,j})`. -/
noncomputable def gibbsKernel {m n : ℕ} (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-β * c i j)

@[simp]
theorem gibbsKernel_apply {m n : ℕ} (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    gibbsKernel β c i j = Real.exp (-β * c i j) :=
  (rfl)

/-- Diagonal scaling `diag(a) K diag(b)` with entries `a_i * K_{i,j} * b_j`. -/
def diagScale {m n : ℕ} (a : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ a i * K i j * b j

@[simp]
theorem diagScale_apply {m n : ℕ} (a : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    diagScale a K b i j = a i * K i j * b j :=
  (rfl)

/-- `diagScale a K b` satisfies `Matrix.IsDiagonalScaling`. -/
theorem diagScale_isDiagonalScaling {m n : ℕ} (a : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin n → ℝ) :
    Matrix.IsDiagonalScaling (diagScale a K b) K a b :=
  (Matrix.isDiagonalScaling_def _ _ _ _).mpr fun _ _ ↦ (rfl)

/-- The Gibbs cone `C_β = { diag(a) exp(-β c) diag(b) : a ∈ ℝ_+^m, b ∈ ℝ_+^n }`. -/
def InGibbsCone {m n : ℕ} (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (a : Fin m → ℝ) (b : Fin n → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ π = diagScale a (gibbsKernel β c) b

theorem inGibbsCone_def {m n : ℕ} (β : ℝ) (c : Matrix (Fin m) (Fin n) ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) :
    InGibbsCone β c π ↔
      ∃ (a : Fin m → ℝ) (b : Fin n → ℝ),
        (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ π = diagScale a (gibbsKernel β c) b :=
  (Iff.rfl)

/-! ### Inner products, norms, and Kullback-Leibler divergences -/

/-- Euclidean inner product `⟨u, v⟩ = ∑ i, u_i v_i`. -/
def vecInner {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i, u i * v i

theorem vecInner_def {d : ℕ} (u v : Fin d → ℝ) :
    vecInner u v = ∑ i, u i * v i :=
  (rfl)

/-- Frobenius inner product `⟨c, π⟩ = ∑ i, ∑ j, c_{i,j} π_{i,j}`. -/
def matInner {m n : ℕ} (c π : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * π i j

theorem matInner_def {m n : ℕ} (c π : Matrix (Fin m) (Fin n) ℝ) :
    matInner c π = ∑ i, ∑ j, c i j * π i j :=
  (rfl)

/-- Vector `ℓ_1` norm `‖u‖_1 = ∑ i, |u_i|`. -/
def l1NormVec {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∑ i, |u i|

theorem l1NormVec_def {d : ℕ} (u : Fin d → ℝ) :
    l1NormVec u = ∑ i, |u i| :=
  (rfl)

/-- Matrix entrywise `ℓ_1` norm `‖π‖_1 = ∑ i, ∑ j, |π_{i,j}|`. -/
def l1NormMat {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |π i j|

theorem l1NormMat_def {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℝ) :
    l1NormMat π = ∑ i, ∑ j, |π i j| :=
  (rfl)

/-- Vector supremum norm `‖u‖_∞ = max_i |u_i|` for `d ≥ 1`. -/
def supNormVec {d : ℕ} [NeZero d] (u : Fin d → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ |u i|

theorem supNormVec_def {d : ℕ} [NeZero d] (u : Fin d → ℝ) :
    supNormVec u = Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ |u i| :=
  (rfl)

/-- Oscillation seminorm `‖c‖_osc = max_{i,j} c_{i,j} - min_{i,j} c_{i,j}` for `m, n ≥ 1`. -/
def oscNorm {m n : ℕ} [NeZero m] [NeZero n] (c : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Finset.sup' Finset.univ Finset.univ_nonempty fun p : Fin m × Fin n ↦ c p.1 p.2) -
    (Finset.inf' Finset.univ Finset.univ_nonempty fun p : Fin m × Fin n ↦ c p.1 p.2)

theorem oscNorm_def {m n : ℕ} [NeZero m] [NeZero n] (c : Matrix (Fin m) (Fin n) ℝ) :
    oscNorm c =
      (Finset.sup' Finset.univ Finset.univ_nonempty fun p : Fin m × Fin n ↦ c p.1 p.2) -
        (Finset.inf' Finset.univ Finset.univ_nonempty fun p : Fin m × Fin n ↦ c p.1 p.2) :=
  (rfl)

/-- Shift-invariant potential seminorm
`‖(u, v)‖_{o,∞} = inf_{λ ∈ ℝ} (‖u - λ 1‖_∞ + ‖v + λ 1‖_∞)`. -/
noncomputable def shiftOscSemiNorm {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin m → ℝ) (v : Fin n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ lam : ℝ,
    r = supNormVec (fun i ↦ u i - lam) + supNormVec (fun j ↦ v j + lam) }

theorem shiftOscSemiNorm_def {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    shiftOscSemiNorm u v = sInf { r : ℝ | ∃ lam : ℝ,
      r = supNormVec (fun i ↦ u i - lam) + supNormVec (fun j ↦ v j + lam) } :=
  (rfl)

/-- Generalized Kullback-Leibler divergence `KL(a | b) = ∑ i, (a_i log(a_i / b_i) - a_i + b_i)`.
For `a_i = 0`, Lean's `0 * Real.log _ = 0` matches the standard convention `0 log 0 = 0`. -/
noncomputable def klVec {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∑ i, (a i * Real.log (a i / b i) - a i + b i)

theorem klVec_def {d : ℕ} (a b : Fin d → ℝ) :
    klVec a b = ∑ i, (a i * Real.log (a i / b i) - a i + b i) :=
  (rfl)

/-- Matrix Kullback-Leibler divergence
`KL(π | γ) = ∑ i, ∑ j, (π_{i,j} log(π_{i,j} / γ_{i,j}) - π_{i,j} + γ_{i,j})`. -/
noncomputable def klMat {m n : ℕ} (π γ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (π i j * Real.log (π i j / γ i j) - π i j + γ i j)

theorem klMat_def {m n : ℕ} (π γ : Matrix (Fin m) (Fin n) ℝ) :
    klMat π γ = ∑ i, ∑ j, (π i j * Real.log (π i j / γ i j) - π i j + γ i j) :=
  (rfl)

/-! ### Optimal transport and entropic optimal transport -/

/-- Optimal transport value `OT(p, q) = inf_{π ∈ Γ(p, q)} ⟨c, π⟩`. -/
noncomputable def otVal {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ π, InTransportPolytope p q π ∧ r = matInner c π }

theorem otVal_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) :
    otVal c p q = sInf { r : ℝ | ∃ π, InTransportPolytope p q π ∧ r = matInner c π } :=
  (rfl)

/-- Entropic optimal transport objective `⟨c, π⟩ + β⁻¹ KL(π | π^ref)`. -/
noncomputable def eotObj {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) (β : ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  matInner c π + β⁻¹ * klMat π (refPlan m n)

theorem eotObj_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) (β : ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) :
    eotObj c β π = matInner c π + β⁻¹ * klMat π (refPlan m n) :=
  (rfl)

/-- Entropic optimal transport value
`EOT_β(p, q) = inf_{π ∈ Γ(p, q)} (⟨c, π⟩ + β⁻¹ KL(π | π^ref))`. -/
noncomputable def eotVal {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ π, InTransportPolytope p q π ∧ r = eotObj c β π }

theorem eotVal_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℝ) :
    eotVal c p q β = sInf { r : ℝ | ∃ π, InTransportPolytope p q π ∧ r = eotObj c β π } :=
  (rfl)

/-- Dual entropic optimal transport objective
`⟨p, u⟩ + ⟨q, v⟩ + β⁻¹ (1 - ⟨π^ref, exp(β(u 1ᵀ + 1 vᵀ - c))⟩)`. -/
noncomputable def eotDualObj {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : ℝ :=
  vecInner p u + vecInner q v +
    β⁻¹ * (1 - matInner (refPlan m n) (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j))))

theorem eotDualObj_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    eotDualObj c p q β u v =
      vecInner p u + vecInner q v +
        β⁻¹ * (1 - matInner (refPlan m n)
          (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j)))) :=
  (rfl)

/-- A pair `(u, v)` is a Kantorovich potential pair for `OT(p, q)` when `u_i + v_j ≤ c_{i,j}`
everywhere and `⟨u, p⟩ + ⟨v, q⟩ = OT(p, q)`. -/
def IsKantorovichPotential {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : Prop :=
  (∀ i j, u i + v j ≤ c i j) ∧ vecInner u p + vecInner v q = otVal c p q

theorem isKantorovichPotential_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    IsKantorovichPotential c p q u v ↔
      (∀ i j, u i + v j ≤ c i j) ∧ vecInner u p + vecInner v q = otVal c p q :=
  (Iff.rfl)

/-- Kantorovich potentials are unique up to constant shifts `(u + λ 1, v - λ 1)`. -/
def HasUniqueKantorovichPotentials {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ) : Prop :=
  IsKantorovichPotential c p q u₀ v₀ ∧
    ∀ u v, IsKantorovichPotential c p q u v →
      ∃ lam : ℝ, (∀ i, u i = u₀ i + lam) ∧ ∀ j, v j = v₀ j - lam

theorem hasUniqueKantorovichPotentials_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ) :
    HasUniqueKantorovichPotentials c p q u₀ v₀ ↔
      IsKantorovichPotential c p q u₀ v₀ ∧
        ∀ u v, IsKantorovichPotential c p q u v →
          ∃ lam : ℝ, (∀ i, u i = u₀ i + lam) ∧ ∀ j, v j = v₀ j - lam :=
  (Iff.rfl)

/-! ### Altschuler-Weed-Rigollet projection onto `Γ(p, q)` -/

/-- Rounding projection `proj_{Γ(p, q)}(π)` from Altschuler-Weed-Rigollet (2017):
first rescales rows by `a_i = min(1, p_i / (π 1)_i)`, then columns by
`b_j = min(1, q_j / (π'ᵀ 1)_j)`, and adds the rank-one remainder `Δ_p Δ_qᵀ / ‖Δ_p‖_1`. -/
noncomputable def projectTransportPlan {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  let a : Fin m → ℝ := fun i ↦ min 1 (p i / rowMarginals π i)
  let π₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ a i * π i j
  let b : Fin n → ℝ := fun j ↦ min 1 (q j / colMarginals π₁ j)
  let π₂ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ π₁ i j * b j
  let Δp : Fin m → ℝ := fun i ↦ p i - rowMarginals π₂ i
  let Δq : Fin n → ℝ := fun j ↦ q j - colMarginals π₂ j
  let mass : ℝ := l1NormVec Δp
  Matrix.of fun i j ↦ π₂ i j + Δp i * Δq j / mass

theorem projectTransportPlan_apply {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ)
    (π : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    projectTransportPlan p q π i j =
      let a : Fin m → ℝ := fun i' ↦ min 1 (p i' / rowMarginals π i')
      let π₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i' j' ↦ a i' * π i' j'
      let b : Fin n → ℝ := fun j' ↦ min 1 (q j' / colMarginals π₁ j')
      let π₂ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i' j' ↦ π₁ i' j' * b j'
      let Δp : Fin m → ℝ := fun i' ↦ p i' - rowMarginals π₂ i'
      let Δq : Fin n → ℝ := fun j' ↦ q j' - colMarginals π₂ j'
      π₂ i j + Δp i * Δq j / l1NormVec Δp :=
  (rfl)

/-! ### Annealing schedules and Sinkhorn algorithms -/

/-- Forward difference `α_t = β_t - β_{t-1}` of an annealing schedule (for `t ≥ 1`). -/
def scheduleDiff (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  β t - β (t - 1)

theorem scheduleDiff_def (β : ℕ → ℝ) (t : ℕ) :
    scheduleDiff β t = β t - β (t - 1) :=
  (rfl)

@[simp]
theorem scheduleDiff_succ (β : ℕ → ℝ) (t : ℕ) :
    scheduleDiff β (t + 1) = β (t + 1) - β t :=
  (rfl)

/-- A positive, nondecreasing, concave annealing schedule `(β_t)_{t ≥ 0}`: `β_t > 0` for all `t`,
`β` is nondecreasing, and its increment sequence `α_t = β_t - β_{t-1}` (`t ≥ 1`) is
nonincreasing. -/
def IsConcaveSchedule (β : ℕ → ℝ) : Prop :=
  (∀ t, 0 < β t) ∧ Monotone β ∧ ∀ t ≥ 1, scheduleDiff β (t + 1) ≤ scheduleDiff β t

theorem isConcaveSchedule_def (β : ℕ → ℝ) :
    IsConcaveSchedule β ↔
      (∀ t, 0 < β t) ∧ Monotone β ∧ ∀ t ≥ 1, scheduleDiff β (t + 1) ≤ scheduleDiff β t :=
  (Iff.rfl)

/-- Scaling vector pair `(a_t, b_t) ∈ ℝ^m × ℝ^n` maintained by Sinkhorn-type iterations. -/
@[ext]
structure AnnealedSinkhornFactors (m n : ℕ) where
  /-- Left scaling vector `a ∈ ℝ^m`. -/
  a : Fin m → ℝ
  /-- Right scaling vector `b ∈ ℝ^n`. -/
  b : Fin n → ℝ

/-- Scaling factors `(a_t, b_t)` generated by Annealed Sinkhorn (`alg:annealed-sinkhorn`):
`a_0 = 1`, `b_0 = 1`, and for `t ≥ 1`, `a_t = p ⊘ (K_{t-1} b_{t-1})`, `b_t = q ⊘ (K_tᵀ a_t)`
where `K_t = exp(-β_t c)`. -/
noncomputable def annealedSinkhornFactors {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) : ℕ → AnnealedSinkhornFactors m n
  | 0 => ⟨fun _ ↦ 1, fun _ ↦ 1⟩
  | t + 1 =>
    let prev := annealedSinkhornFactors c p q β t
    let Kprev := gibbsKernel (β t) c
    let Kcurr := gibbsKernel (β (t + 1)) c
    let aNext : Fin m → ℝ := fun i ↦ p i / (∑ j, Kprev i j * prev.b j)
    let bNext : Fin n → ℝ := fun j ↦ q j / (∑ i, Kcurr i j * aNext i)
    ⟨aNext, bNext⟩

@[simp]
theorem annealedSinkhornFactors_zero {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) :
    annealedSinkhornFactors c p q β 0 = ⟨fun _ ↦ 1, fun _ ↦ 1⟩ :=
  (rfl)

theorem annealedSinkhornFactors_succ_a {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) (i : Fin m) :
    (annealedSinkhornFactors c p q β (t + 1)).a i =
      p i / (∑ j, gibbsKernel (β t) c i j * (annealedSinkhornFactors c p q β t).b j) :=
  (rfl)

theorem annealedSinkhornFactors_succ_b {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) (j : Fin n) :
    (annealedSinkhornFactors c p q β (t + 1)).b j =
      q j / (∑ i, gibbsKernel (β (t + 1)) c i j * (annealedSinkhornFactors c p q β (t + 1)).a i) :=
  (rfl)

/-- Primal iterate `π_t = diag(a_t) exp(-β_t c) diag(b_t)` of Annealed Sinkhorn. -/
noncomputable def annealedSinkhornPlan {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  let f := annealedSinkhornFactors c p q β t
  diagScale f.a (gibbsKernel (β t) c) f.b

theorem annealedSinkhornPlan_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) :
    annealedSinkhornPlan c p q β t =
      diagScale (annealedSinkhornFactors c p q β t).a (gibbsKernel (β t) c)
        (annealedSinkhornFactors c p q β t).b :=
  (rfl)

/-- Scaling factors `(a_t, b_t)` generated by Debiased Annealed Sinkhorn
(`alg:debiased-annealed-sinkhorn`). -/
noncomputable def debiasedAnnealedSinkhornFactors {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) : ℕ → AnnealedSinkhornFactors m n
  | 0 => ⟨fun _ ↦ 1, fun _ ↦ 1⟩
  | t + 1 =>
    let prev := debiasedAnnealedSinkhornFactors c p q β t
    let Kprev := gibbsKernel (β t) c
    let Kcurr := gibbsKernel (β (t + 1)) c
    let debiasExp : ℝ := 1 - β (t - 1) / β t
    let aNext : Fin m → ℝ := fun i ↦ (prev.a i ^ debiasExp * p i) / (∑ j, Kprev i j * prev.b j)
    let bNext : Fin n → ℝ := fun j ↦ q j / (∑ i, Kcurr i j * aNext i)
    ⟨aNext, bNext⟩

@[simp]
theorem debiasedAnnealedSinkhornFactors_zero {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) :
    debiasedAnnealedSinkhornFactors c p q β 0 = ⟨fun _ ↦ 1, fun _ ↦ 1⟩ :=
  (rfl)

theorem debiasedAnnealedSinkhornFactors_succ_a {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) (i : Fin m) :
    (debiasedAnnealedSinkhornFactors c p q β (t + 1)).a i =
      ((debiasedAnnealedSinkhornFactors c p q β t).a i ^ (1 - β (t - 1) / β t) * p i) /
        (∑ j, gibbsKernel (β t) c i j * (debiasedAnnealedSinkhornFactors c p q β t).b j) :=
  (rfl)

theorem debiasedAnnealedSinkhornFactors_succ_b {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) (j : Fin n) :
    (debiasedAnnealedSinkhornFactors c p q β (t + 1)).b j =
      q j / (∑ i, gibbsKernel (β (t + 1)) c i j *
        (debiasedAnnealedSinkhornFactors c p q β (t + 1)).a i) :=
  (rfl)

/-- Primal iterate `π_t = diag(a_t) exp(-β_t c) diag(b_t)` of Debiased Annealed Sinkhorn. -/
noncomputable def debiasedAnnealedSinkhornPlan {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  let f := debiasedAnnealedSinkhornFactors c p q β t
  diagScale f.a (gibbsKernel (β t) c) f.b

theorem debiasedAnnealedSinkhornPlan_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) :
    debiasedAnnealedSinkhornPlan c p q β t =
      diagScale (debiasedAnnealedSinkhornFactors c p q β t).a (gibbsKernel (β t) c)
        (debiasedAnnealedSinkhornFactors c p q β t).b :=
  (rfl)

/-- Scaling factors `(a_t, b_t)` generated by Symmetric Annealed Sinkhorn
(`alg:symmetric-annealed-sinkhorn`; `debiased = false` gives the standard symmetric version,
`debiased = true` adds the debiasing exponent `1 - β_{(t-2)∨0} / β_{t-1}`). -/
noncomputable def symmetricAnnealedSinkhornFactors {m n : ℕ} (debiased : Bool)
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) :
    ℕ → AnnealedSinkhornFactors m n
  | 0 => ⟨fun _ ↦ 1, fun _ ↦ 1⟩
  | t + 1 =>
    let prev := symmetricAnnealedSinkhornFactors debiased c p q β t
    let Kprev := gibbsKernel (β t) c
    let debiasExp : ℝ := if debiased then 1 - β (t - 1) / β t else 0
    let aNext : Fin m → ℝ := fun i ↦
      prev.a i ^ ((1 : ℝ) / 2 + debiasExp) * (p i / (∑ j, Kprev i j * prev.b j)) ^ ((1 : ℝ) / 2)
    let bNext : Fin n → ℝ := fun j ↦
      prev.b j ^ ((1 : ℝ) / 2 + debiasExp) * (q j / (∑ i, Kprev i j * prev.a i)) ^ ((1 : ℝ) / 2)
    ⟨aNext, bNext⟩

@[simp]
theorem symmetricAnnealedSinkhornFactors_zero {m n : ℕ} (debiased : Bool)
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) :
    symmetricAnnealedSinkhornFactors debiased c p q β 0 = ⟨fun _ ↦ 1, fun _ ↦ 1⟩ :=
  (rfl)

theorem symmetricAnnealedSinkhornFactors_succ_a {m n : ℕ} (debiased : Bool)
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ)
    (t : ℕ) (i : Fin m) :
    (symmetricAnnealedSinkhornFactors debiased c p q β (t + 1)).a i =
      (symmetricAnnealedSinkhornFactors debiased c p q β t).a i ^
          ((1 : ℝ) / 2 + if debiased then 1 - β (t - 1) / β t else 0) *
        (p i / (∑ j, gibbsKernel (β t) c i j *
          (symmetricAnnealedSinkhornFactors debiased c p q β t).b j)) ^ ((1 : ℝ) / 2) :=
  (rfl)

theorem symmetricAnnealedSinkhornFactors_succ_b {m n : ℕ} (debiased : Bool)
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ)
    (t : ℕ) (j : Fin n) :
    (symmetricAnnealedSinkhornFactors debiased c p q β (t + 1)).b j =
      (symmetricAnnealedSinkhornFactors debiased c p q β t).b j ^
          ((1 : ℝ) / 2 + if debiased then 1 - β (t - 1) / β t else 0) *
        (q j / (∑ i, gibbsKernel (β t) c i j *
          (symmetricAnnealedSinkhornFactors debiased c p q β t).a i)) ^ ((1 : ℝ) / 2) :=
  (rfl)

/-- Unnormalized Gibbs matrix `diag(a_t) exp(-β_t c) diag(b_t)` of Symmetric Annealed Sinkhorn. -/
noncomputable def symmetricAnnealedSinkhornRawPlan {m n : ℕ} (debiased : Bool)
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let f := symmetricAnnealedSinkhornFactors debiased c p q β t
  diagScale f.a (gibbsKernel (β t) c) f.b

theorem symmetricAnnealedSinkhornRawPlan_def {m n : ℕ} (debiased : Bool)
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) :
    symmetricAnnealedSinkhornRawPlan debiased c p q β t =
      diagScale (symmetricAnnealedSinkhornFactors debiased c p q β t).a (gibbsKernel (β t) c)
        (symmetricAnnealedSinkhornFactors debiased c p q β t).b :=
  (rfl)

/-- Normalized primal iterate `π_t = normalize(diag(a_t) exp(-β_t c) diag(b_t))` of Symmetric
Annealed Sinkhorn (`alg:symmetric-annealed-sinkhorn`). -/
noncomputable def symmetricAnnealedSinkhornPlan {m n : ℕ} (debiased : Bool)
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let raw := symmetricAnnealedSinkhornRawPlan debiased c p q β t
  let mass := l1NormMat raw
  Matrix.of fun i j ↦ raw i j / mass

theorem symmetricAnnealedSinkhornPlan_apply {m n : ℕ} (debiased : Bool)
    (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (t : ℕ)
    (i : Fin m) (j : Fin n) :
    symmetricAnnealedSinkhornPlan debiased c p q β t i j =
      symmetricAnnealedSinkhornRawPlan debiased c p q β t i j /
        l1NormMat (symmetricAnnealedSinkhornRawPlan debiased c p q β t) :=
  (rfl)

/-! ### Regularization path and online mirror descent objectives -/

/-- Online mirror descent step objective `F_t(π) = α ⟨c, π⟩ + KL(π 1 | p)` (`eq:OMD-sinkhorn`). -/
noncomputable def omdStepObj {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ)
    (α : ℝ) (π : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  α * matInner c π + klVec (rowMarginals π) p

theorem omdStepObj_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ)
    (α : ℝ) (π : Matrix (Fin m) (Fin n) ℝ) :
    omdStepObj c p α π = α * matInner c π + klVec (rowMarginals π) p :=
  (rfl)

/-- Doubly regularized objective
`F_{α, β}(π) = ⟨c, π⟩ + α⁻¹ KL(π 1 | p) + β⁻¹ KL(π | π^ref)` for `α, β > 0`
(`eq:doubly-regularized`, `eq:Fprox`). -/
noncomputable def regPathObj {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ)
    (α β : ℝ) (π : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  matInner c π + α⁻¹ * klVec (rowMarginals π) p + β⁻¹ * klMat π (refPlan m n)

theorem regPathObj_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ)
    (α β : ℝ) (π : Matrix (Fin m) (Fin n) ℝ) :
    regPathObj c p α β π =
      matInner c π + α⁻¹ * klVec (rowMarginals π) p + β⁻¹ * klMat π (refPlan m n) :=
  (rfl)

/-- Dual regularization path objective (`eq:proxy-dual`):
`α⁻¹ ⟨1 - exp(-α u), p⟩ + ⟨v, q⟩ - β⁻¹ ⟨exp(β(u 1ᵀ + 1 vᵀ - c)), π^ref⟩ + β⁻¹`. -/
noncomputable def regPathDualObj {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (α β : ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : ℝ :=
  α⁻¹ * (∑ i, (1 - Real.exp (-α * u i)) * p i) + vecInner v q -
    β⁻¹ * matInner (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j))) (refPlan m n) + β⁻¹

theorem regPathDualObj_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (α β : ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    regPathDualObj c p q α β u v =
      α⁻¹ * (∑ i, (1 - Real.exp (-α * u i)) * p i) + vecInner v q -
        β⁻¹ * matInner (Matrix.of fun i j ↦ Real.exp (β * (u i + v j - c i j))) (refPlan m n) +
          β⁻¹ :=
  (rfl)

/-- Symmetric doubly regularized objective (`eq:Fprox-sym`):
`⟨c, π⟩ + α⁻¹ KL(π 1 | p) + α⁻¹ KL(πᵀ 1 | q) + β⁻¹ KL(π | π^ref)`. -/
noncomputable def symRegPathObj {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (α β : ℝ) (π : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  matInner c π + α⁻¹ * klVec (rowMarginals π) p + α⁻¹ * klVec (colMarginals π) q +
    β⁻¹ * klMat π (refPlan m n)

theorem symRegPathObj_def {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (α β : ℝ) (π : Matrix (Fin m) (Fin n) ℝ) :
    symRegPathObj c p q α β π =
      matInner c π + α⁻¹ * klVec (rowMarginals π) p + α⁻¹ * klVec (colMarginals π) q +
        β⁻¹ * klMat π (refPlan m n) :=
  (rfl)

end Papers.arxiv_2408_11620
