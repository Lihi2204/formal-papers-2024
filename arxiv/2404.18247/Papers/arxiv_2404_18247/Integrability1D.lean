module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v3), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.Reduction1D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Diagonal Lax Pairs, Conserved Currents `Π_I`, and Symplectic Involution
  (`arXiv:2404.18247v3`)

Formalization of the canonical diagonal Lax pair construction, `V = 0` integration, conserved
scalar currents `Π_I` directly along Euler–Lagrange flows, Minkowski `(994)` and general `(1021)`
regularizations, shifted/pullback involution `{Π_I, Π_J} = 0` `(992), (1024)`, and linear
independence of `(H, Π_I)` and `(P_A, Π_I)` under standard Lean axioms.

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v3`), lines `955-1029`.
-/

public section

namespace Papers.arxiv_2404_18247

open Matrix
open scoped InnerProductSpace Topology

/-! ### 1. Canonical Diagonal Lax Pair Equivalence and Liouville Involution -/

section CanonicalLaxPair

/-- Canonical diagonal Lax matrix `L(t)_{ij} = P_i(γ(t)) δ_{ij}`. -/
def canonicalLaxMatrix {ι Phase : Type*} [DecidableEq ι]
    (P : ι → Phase → ℝ) (γ : ℝ → Phase) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ P i (γ t))

theorem canonicalLaxMatrix_def {ι Phase : Type*} [DecidableEq ι]
    (P : ι → Phase → ℝ) (γ : ℝ → Phase) (t : ℝ) :
    canonicalLaxMatrix P γ t = Matrix.diagonal (fun i ↦ P i (γ t)) := by
  rfl

@[simp] theorem canonicalLaxMatrix_apply_same {ι Phase : Type*} [DecidableEq ι]
    (P : ι → Phase → ℝ) (γ : ℝ → Phase) (t : ℝ) (i : ι) :
    canonicalLaxMatrix P γ t i i = P i (γ t) := by
  simp [canonicalLaxMatrix]

@[simp] theorem canonicalLaxMatrix_apply_ne {ι Phase : Type*} [DecidableEq ι]
    (P : ι → Phase → ℝ) (γ : ℝ → Phase) (t : ℝ) {i j : ι} (hij : i ≠ j) :
    canonicalLaxMatrix P γ t i j = 0 := by
  simp [canonicalLaxMatrix, hij]

/-- Equivalence: `(L, 1)` with `L = diag(P_i ∘ γ)` is a Lax pair at `t` iff every `P_i ∘ γ`
has derivative `0` at `t`. -/
theorem isLaxPairAt_canonicalLaxMatrix_iff {ι Phase : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Phase → ℝ) (γ : ℝ → Phase) (t : ℝ) :
    Matrix.IsLaxPairAt (canonicalLaxMatrix P γ) (fun _ ↦ (1 : Matrix ι ι ℝ)) t ↔
      ∀ i : ι, HasDerivAt (fun s ↦ P i (γ s)) 0 t := by
  rw [Matrix.isLaxPairAt_iff, Matrix.hasEntryDerivAt_iff]
  have hcomm : adCommutator (canonicalLaxMatrix P γ t) (1 : Matrix ι ι ℝ) = 0 := by
    simp [adCommutator_apply]
  rw [hcomm]
  constructor
  · intro h i; simpa using h i i
  · intro h i j
    by_cases hij : i = j
    · subst hij; simpa using h i
    · simpa [hij] using hasDerivAt_const t (0 : ℝ)

/-- Every power trace of `canonicalLaxMatrix` is constant along a convex interval where `(L, 1)`
is a Lax pair. -/
theorem trace_pow_eq_of_canonicalLaxMatrixOn {ι Phase : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Phase → ℝ} {γ : ℝ → Phase} {s : Set ℝ} (hs : Convex ℝ s)
    (hLM : ∀ t ∈ s, Matrix.IsLaxPairAt (canonicalLaxMatrix P γ) (fun _ ↦ 1) t)
    (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (canonicalLaxMatrix P γ t₁ ^ k).trace = (canonicalLaxMatrix P γ t₂ ^ k).trace :=
  Matrix.trace_pow_eq_of_isLaxPairOn hs hLM k ht₁ ht₂

/-- Along a Hamiltonian trajectory in `TauCeti.stdSymplecticForm`, the time derivative of any
differentiable observable `F` equals `{F, H}(γ t)`. -/
theorem hasDerivAt_comp_stdSymplecticFlow {n : ℕ}
    {H F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {a b : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hH : HasFDerivAt H ((innerSL ℝ a).coprod (innerSL ℝ b)) (γ t))
    (hγ : HasDerivAt γ (b, -a) t) (hF : DifferentiableAt ℝ F (γ t)) :
    HasDerivAt (fun s ↦ F (γ s))
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket F H (γ t))
      t := by
  have hflow : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
        H (γ t)) t := by
    simpa [TauCeti.stdSymplecticForm_hamiltonianVectorField hH] using hγ
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
  exact hF.hasFDerivAt.comp_hasDerivAt t hflow

/-- Equivalence between the canonical Lax pair condition and Poisson-commuting with `H` along
a Hamiltonian trajectory in `TauCeti.stdSymplecticForm`. -/
theorem isLaxPairAt_canonicalLaxMatrix_iff_poissonBracket_zero {n m : ℕ}
    {P : Fin m → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hγ : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
        H (γ t)) t)
    (hP : ∀ i : Fin m, DifferentiableAt ℝ (P i) (γ t)) :
    Matrix.IsLaxPairAt (canonicalLaxMatrix P γ) (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) t ↔
      ∀ i : Fin m,
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket
          (P i) H (γ t) = 0 := by
  rw [isLaxPairAt_canonicalLaxMatrix_iff]
  refine forall_congr' fun i ↦ ?_
  have hd : HasDerivAt (fun s ↦ P i (γ s))
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket
        (P i) H (γ t)) t := by
    rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
    exact (hP i).hasFDerivAt.comp_hasDerivAt t hγ
  exact ⟨fun h0 ↦ hd.unique h0, fun h0 ↦ h0 ▸ hd⟩

/-- Liouville involution implies the canonical Lax pair condition and conservation of all
observables along Hamilton's flow. -/
theorem isLaxPairAt_canonicalLaxMatrix_of_involution {n : ℕ} (hn : 1 ≤ n)
    {P : Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hP0 : P ⟨0, hn⟩ = H)
    (hinv : ∀ i j : Fin n,
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket
        (P i) (P j) (γ t) = 0)
    (hP : ∀ i : Fin n, DifferentiableAt ℝ (P i) (γ t))
    (hγ : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
        H (γ t)) t) :
    Matrix.IsLaxPairAt (canonicalLaxMatrix P γ) (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) t ∧
      (∀ i : Fin n, HasDerivAt (fun s ↦ P i (γ s)) 0 t) ∧
      (∀ i : Fin n,
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket
          (P i) H (γ t) = 0) := by
  have hPB : ∀ i : Fin n,
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket
        (P i) H (γ t) = 0 := fun i ↦ by
    rw [← hP0]; exact hinv i ⟨0, hn⟩
  have hLax := (isLaxPairAt_canonicalLaxMatrix_iff_poissonBracket_zero hγ hP).mpr hPB
  exact ⟨hLax, (isLaxPairAt_canonicalLaxMatrix_iff P γ t).mp hLax, hPB⟩

end CanonicalLaxPair

/-! ### 2. `V = 0` Integration, Conserved Currents `Π_I`, and Asymptotic Regularization -/

section ZeroPotentialAndCurrents

private lemma eq_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {r r₀ : ℝ} (hr : r ∈ s) (hr₀ : r₀ ∈ s) :
    f r = f r₀ := by
  have hfd : ∀ t ∈ s, HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) s t := fun t ht ↦ by
    have h0 : ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 := by ext; simp
    rw [← h0]; exact (hf t ht).hasFDerivWithinAt
  have hle := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := (0 : ℝ))
    hfd (fun _ _ ↦ by simp) hr₀ hr
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma inner_single_right {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (k : Fin M) :
    inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = x k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, PiLp.single_apply]

private lemma inner_single_left {M : ℕ} (k : Fin M) (x : EuclideanSpace ℝ (Fin M)) :
    inner ℝ (EuclideanSpace.single k (1 : ℝ)) x = x k := by
  rw [real_inner_comm, inner_single_right]

/-- Integrating `(A B)'' = 2 (α - β)` on a convex interval yields the quadratic formula
`A(r) B(r) = (α - β) r² + c₁ r + c₂`. -/
theorem integrate_secondDeriv_eq_two_mul {A B dAB : ℝ → ℝ} {α β r₀ : ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hr₀ : r₀ ∈ s)
    (h1 : ∀ r ∈ s, HasDerivAt (fun t ↦ A t * B t) (dAB r) r)
    (h2 : ∀ r ∈ s, HasDerivAt dAB (2 * (α - β)) r) :
    ∃ c₁ c₂ : ℝ, ∀ r ∈ s,
      A r * B r = (α - β) * r ^ 2 + c₁ * r + c₂ ∧
        (B r ≠ 0 → A r = ((α - β) * r ^ 2 + c₁ * r + c₂) / B r) := by
  let c₁ : ℝ := dAB r₀ - 2 * (α - β) * r₀
  let c₂ : ℝ := A r₀ * B r₀ - ((α - β) * r₀ ^ 2 + c₁ * r₀)
  refine ⟨c₁, c₂, fun r hr ↦ ?_⟩
  have hd1 : ∀ t ∈ s, HasDerivWithinAt (fun x ↦ dAB x - 2 * (α - β) * x) 0 s t := fun t ht ↦ by
    have hlin : HasDerivAt (fun x ↦ 2 * (α - β) * x) (2 * (α - β)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (α - β))
    simpa [sub_self] using ((h2 t ht).fun_sub hlin).hasDerivWithinAt
  have hd2 : ∀ t ∈ s,
      HasDerivWithinAt (fun x ↦ A x * B x - ((α - β) * x ^ 2 + c₁ * x)) 0 s t := fun t ht ↦ by
    have hconst_t := eq_of_hasDerivWithinAt_zero hs hd1 ht hr₀
    have hquad : HasDerivAt (fun x ↦ (α - β) * x ^ 2 + c₁ * x) (2 * (α - β) * t + c₁) t :=
      (((hasDerivAt_pow 2 t).const_mul (α - β)).add
        ((hasDerivAt_id t).const_mul c₁)).congr_deriv (by simp; ring)
    exact (((h1 t ht).fun_sub hquad).congr_deriv (by linarith [hconst_t])).hasDerivWithinAt
  have hconst2 := eq_of_hasDerivWithinAt_zero hs hd2 hr hr₀
  have hAB : A r * B r = (α - β) * r ^ 2 + c₁ * r + c₂ := by linarith
  exact ⟨hAB, fun hBr ↦ (eq_div_iff hBr).mpr hAB⟩

/-- When `V = 0`, any bulk Euler–Lagrange solution with `H_total = β` integrates to
`A(r) = ((α - β) r² + c₁ r + c₂) / B(r)` wherever `B(r) ≠ 0`. -/
theorem integrate_zeroPotential_of_eulerLagrange {N : ℕ} (α β : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {V_EM : EuclideanSpace ℝ (Fin N) → ℝ}
    {q v : ℝ → EuclideanSpace ℝ (Fin (2 + N))} {r₀ : ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hr₀ : r₀ ∈ s)
    (hq : ∀ r ∈ s, HasDerivAt q (v r) r) (hqB : ∀ r ∈ s, q r (idxB N) ≠ 0)
    (hV_EM : ∀ r ∈ s, DifferentiableAt ℝ V_EM (scalarProj (q r)))
    (hEL : ∀ r ∈ s, HasDerivAt
      (fun t ↦ fderiv ℝ (fun u ↦ bulkLagrangian G V_EM (fun _ ↦ 0) (q t, u)) (v t))
      (fderiv ℝ (fun y ↦ bulkLagrangian G V_EM (fun _ ↦ 0) (y, v r)) (q r)) r)
    (hH : ∀ r ∈ s, totalHamiltonian α G V_EM (fun _ ↦ 0) (q r) (v r) = β) :
    ∃ c₁ c₂ : ℝ, ∀ r ∈ s,
      q r (idxA N) * q r (idxB N) = (α - β) * r ^ 2 + c₁ * r + c₂ ∧
        q r (idxA N) = ((α - β) * r ^ 2 + c₁ * r + c₂) / q r (idxB N) := by
  let A : ℝ → ℝ := fun r ↦ q r (idxA N)
  let B : ℝ → ℝ := fun r ↦ q r (idxB N)
  let dAB : ℝ → ℝ := fun r ↦ v r (idxA N) * q r (idxB N) + q r (idxA N) * v r (idxB N)
  have h12 : ∀ r ∈ s, HasDerivAt (fun t ↦ A t * B t) (dAB r) r ∧
      HasDerivAt dAB (2 * (α - β)) r := fun r hr ↦ by
    have h0 := secondDeriv_AB_of_eulerLagrange α β hG (hq r hr) (hqB r hr) (hV_EM r hr)
      (differentiableAt_const (0 : ℝ)) (hEL r hr) (hH r hr)
    simpa [A, B, dAB] using h0
  rcases integrate_secondDeriv_eq_two_mul hs hr₀ (fun r hr ↦ (h12 r hr).1)
      (fun r hr ↦ (h12 r hr).2) with ⟨c₁, c₂, hres⟩
  exact ⟨c₁, c₂, fun r hr ↦ ⟨(hres r hr).1, (hres r hr).2 (hqB r hr)⟩⟩

/-- Canonical scalar momentum `P_I(r) = 2 A(r) B(r) ∑ J, G I J * (φ^J)'(r)`. -/
def scalarMomentum {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (A B : ℝ → ℝ)
    (φ' : ℝ → EuclideanSpace ℝ (Fin N)) (I : Fin N) (r : ℝ) : ℝ :=
  2 * A r * B r * ∑ J : Fin N, G I J * φ' r J

theorem scalarMomentum_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (A B : ℝ → ℝ)
    (φ' : ℝ → EuclideanSpace ℝ (Fin N)) (I : Fin N) (r : ℝ) :
    scalarMomentum G A B φ' I r = 2 * A r * B r * ∑ J : Fin N, G I J * φ' r J := by
  rfl

/-- Compatibility with the Legendre momentum map `TauCeti.linearLegendreMap`. -/
theorem linearLegendreMap_bulkLagrangian_scalar {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) (I : Fin N) :
    (TauCeti.linearLegendreMap (bulkLagrangian G V_EM V) (q, v)).2
        (EuclideanSpace.single (idxPhi I) 1) =
      2 * q (idxA N) * q (idxB N) * ∑ J : Fin N, G I J * v (idxPhi J) := by
  rw [TauCeti.linearLegendreMap_snd, (hasFDerivAt_bulkLagrangian_snd hG V_EM V q v).fderiv]
  change inner ℝ (bulkMomentumVec G q v) (EuclideanSpace.single (idxPhi I) 1) = _
  rw [inner_single_right]; simp

/-- Conserved current
`Π_I(r) = P_I(r) - ∫ s in r₀..r, (∂_I V_EM(φ s) / B(s)² + B(s)² ∂_I V(φ s))`. -/
noncomputable def conservedCurrent {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ) (A B : ℝ → ℝ)
    (φ φ' : ℝ → EuclideanSpace ℝ (Fin N)) (r₀ : ℝ) (I : Fin N) (r : ℝ) : ℝ :=
  scalarMomentum G A B φ' I r -
    ∫ s in r₀..r,
      (fderiv ℝ V_EM (φ s) (EuclideanSpace.single I 1) / B s ^ 2 +
        B s ^ 2 * fderiv ℝ V (φ s) (EuclideanSpace.single I 1))

theorem conservedCurrent_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ) (A B : ℝ → ℝ)
    (φ φ' : ℝ → EuclideanSpace ℝ (Fin N)) (r₀ : ℝ) (I : Fin N) (r : ℝ) :
    conservedCurrent G V_EM V A B φ φ' r₀ I r =
      scalarMomentum G A B φ' I r -
        ∫ s in r₀..r,
          (fderiv ℝ V_EM (φ s) (EuclideanSpace.single I 1) / B s ^ 2 +
            B s ^ 2 * fderiv ℝ V (φ s) (EuclideanSpace.single I 1)) := by
  rfl

/-- Conservation of `Π_I` along the scalar Euler–Lagrange equation: `dΠ_I / dr = 0`. -/
theorem hasDerivAt_conservedCurrent_zero {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ) (A B : ℝ → ℝ)
    (φ φ' : ℝ → EuclideanSpace ℝ (Fin N)) (r₀ : ℝ) (I : Fin N) (r : ℝ)
    (heq : HasDerivAt (fun s ↦ A s * B s * ∑ J : Fin N, G I J * φ' s J)
      ((1 / 2 : ℝ) * (fderiv ℝ V_EM (φ r) (EuclideanSpace.single I 1) / B r ^ 2 +
        B r ^ 2 * fderiv ℝ V (φ r) (EuclideanSpace.single I 1))) r)
    (hint : IntervalIntegrable (fun s ↦
      fderiv ℝ V_EM (φ s) (EuclideanSpace.single I 1) / B s ^ 2 +
        B s ^ 2 * fderiv ℝ V (φ s) (EuclideanSpace.single I 1)) MeasureTheory.volume r₀ r)
    (hmeas : StronglyMeasurableAtFilter (fun s ↦
      fderiv ℝ V_EM (φ s) (EuclideanSpace.single I 1) / B s ^ 2 +
        B s ^ 2 * fderiv ℝ V (φ s) (EuclideanSpace.single I 1)) (nhds r) MeasureTheory.volume)
    (hcont : ContinuousAt (fun s ↦
      fderiv ℝ V_EM (φ s) (EuclideanSpace.single I 1) / B s ^ 2 +
        B s ^ 2 * fderiv ℝ V (φ s) (EuclideanSpace.single I 1)) r) :
    HasDerivAt (conservedCurrent G V_EM V A B φ φ' r₀ I) 0 r := by
  have hP : HasDerivAt (scalarMomentum G A B φ' I)
      (fderiv ℝ V_EM (φ r) (EuclideanSpace.single I 1) / B r ^ 2 +
        B r ^ 2 * fderiv ℝ V (φ r) (EuclideanSpace.single I 1)) r := by
    refine ((heq.const_mul 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
    simp only [scalarMomentum]; ring
  have hI := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hsub : HasDerivAt (conservedCurrent G V_EM V A B φ φ' r₀ I)
      ((fderiv ℝ V_EM (φ r) (EuclideanSpace.single I 1) / B r ^ 2 +
          B r ^ 2 * fderiv ℝ V (φ r) (EuclideanSpace.single I 1)) -
        (fderiv ℝ V_EM (φ r) (EuclideanSpace.single I 1) / B r ^ 2 +
          B r ^ 2 * fderiv ℝ V (φ r) (EuclideanSpace.single I 1))) r :=
    (hP.fun_sub hI).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (conservedCurrent_def G V_EM V A B φ φ' r₀ I s).symm)
  exact hsub.congr_deriv (sub_self _)

/-- Direct conservation `dΠ_I / dr = 0` along any Euler–Lagrange trajectory `(q, v)` of
`bulkLagrangian`, without assuming a pre-differentiated current equation. -/
theorem hasDerivAt_conservedCurrent_of_eulerLagrange {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    {q v : ℝ → EuclideanSpace ℝ (Fin (2 + N))} {r₀ r : ℝ} (I : Fin N)
    (hqB : q r (idxB N) ≠ 0) (hV_EM : DifferentiableAt ℝ V_EM (scalarProj (q r)))
    (hV : DifferentiableAt ℝ V (scalarProj (q r)))
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ bulkLagrangian G V_EM V (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ bulkLagrangian G V_EM V (y, v r)) (q r)) r)
    (hint : IntervalIntegrable (fun s ↦
      fderiv ℝ V_EM (scalarProj (q s)) (EuclideanSpace.single I 1) / (q s (idxB N)) ^ 2 +
        (q s (idxB N)) ^ 2 * fderiv ℝ V (scalarProj (q s)) (EuclideanSpace.single I 1))
      MeasureTheory.volume r₀ r)
    (hmeas : StronglyMeasurableAtFilter (fun s ↦
      fderiv ℝ V_EM (scalarProj (q s)) (EuclideanSpace.single I 1) / (q s (idxB N)) ^ 2 +
        (q s (idxB N)) ^ 2 * fderiv ℝ V (scalarProj (q s)) (EuclideanSpace.single I 1))
      (nhds r) MeasureTheory.volume)
    (hcont : ContinuousAt (fun s ↦
      fderiv ℝ V_EM (scalarProj (q s)) (EuclideanSpace.single I 1) / (q s (idxB N)) ^ 2 +
        (q s (idxB N)) ^ 2 * fderiv ℝ V (scalarProj (q s)) (EuclideanSpace.single I 1)) r) :
    HasDerivAt (conservedCurrent G V_EM V (fun s ↦ q s (idxA N)) (fun s ↦ q s (idxB N))
      (fun s ↦ scalarProj (q s)) (fun s ↦ scalarProj (v s)) r₀ I) 0 r := by
  obtain ⟨_, _, hPhi⟩ := (eulerLagrange_bulkLagrangian_iff hG hqB hV_EM hV).mp hEL
  have heq : HasDerivAt (fun s ↦ q s (idxA N) * q s (idxB N) *
      ∑ J : Fin N, G I J * scalarProj (v s) J)
      ((1 / 2 : ℝ) * (fderiv ℝ V_EM (scalarProj (q r)) (EuclideanSpace.single I 1) /
          (q r (idxB N)) ^ 2 +
        (q r (idxB N)) ^ 2 * fderiv ℝ V (scalarProj (q r)) (EuclideanSpace.single I 1))) r := by
    have hI := (hPhi I).const_mul (1 / 2 : ℝ)
    refine (hI.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [scalarProj_apply]; ring
    · ring
  exact hasDerivAt_conservedCurrent_zero G V_EM V (fun s ↦ q s (idxA N))
    (fun s ↦ q s (idxB N)) (fun s ↦ scalarProj (q s)) (fun s ↦ scalarProj (v s))
    r₀ I r heq hint hmeas hcont

/-- Coordinate canonical momentum function `z ↦ z.2 k` on `EuclideanSpace ℝ (Fin n) × ...`. -/
def canonMomentum {n : ℕ} (k : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  z.2 k

theorem canonMomentum_def {n : ℕ} (k : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    canonMomentum k z = z.2 k := by
  rfl

@[simp] theorem canonMomentum_apply {n : ℕ} (k : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    canonMomentum k z = z.2 k := by
  rfl

private lemma hasFDerivAt_canonMomentum {n : ℕ} (k : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (canonMomentum k)
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin n))).coprod
        (innerSL ℝ (EuclideanSpace.single k 1))) z := by
  have h := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _)).hasFDerivAt (x := z)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dq, dv⟩
  simp [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_single_left]

/-- Mutual Poisson commutativity of canonical momenta `{P_i, P_j} = 0` in
`TauCeti.stdSymplecticForm`. -/
theorem poissonBracket_canonMomentum_eq_zero {n : ℕ} (i j : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket
      (canonMomentum i) (canonMomentum j) z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_canonMomentum i z) (hasFDerivAt_canonMomentum j z)]
  simp

private lemma hasFDerivAt_shiftedMomentum {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hW : ContDiffAt ℝ 2 W z.1)
    (k : Fin n) :
    let H := fderiv ℝ (fderiv ℝ W) z.1
    let g := ∑ m : Fin n,
      H (EuclideanSpace.single m 1) (EuclideanSpace.single k 1) • EuclideanSpace.single m (1 : ℝ)
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        w.2 k + fderiv ℝ W w.1 (EuclideanSpace.single k 1))
      ((innerSL ℝ g).coprod (innerSL ℝ (EuclideanSpace.single k 1))) z := by
  intro H g
  have hHd : HasFDerivAt (fderiv ℝ W) H z.1 :=
    ((hW.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2 k)
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin n))).coprod
        (innerSL ℝ (EuclideanSpace.single k 1))) z :=
    hasFDerivAt_canonMomentum k z
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ W w.1 (EuclideanSpace.single k 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
        (H.comp (ContinuousLinearMap.fst ℝ _ _))) z := by
    have hcomp := hHd.comp z (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp z hcomp
  refine (h1.fun_add h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dq, dv⟩
  have hdq : dq = ∑ m : Fin n, dq m • EuclideanSpace.single m (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hg_inner : inner ℝ g dq = H dq (EuclideanSpace.single k 1) := by
    dsimp only [g]
    rw [sum_inner]
    conv_rhs => rw [hdq, map_sum]
    simp only [real_inner_smul_left, inner_single_left, sum_apply,
      map_smul, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ ↦
      mul_comm (H (EuclideanSpace.single m 1) (EuclideanSpace.single k 1)) (dq m)
  simp [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, hg_inner,
    inner_single_left, add_comm]

/-- Mutual Poisson commutativity `{Π_i, Π_j} = 0` for shifted momenta
`Π_i(q, p) = p_i + ∂_i W(q)` generated by any `C²` potential `W : EuclideanSpace ℝ (Fin n) → ℝ`
(`fortschr.tex:992, 1024`). -/
theorem poissonBracket_shiftedMomentum_eq_zero {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hW : ContDiffAt ℝ 2 W z.1)
    (i j : Fin n) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket
      (fun w ↦ w.2 i + fderiv ℝ W w.1 (EuclideanSpace.single i 1))
      (fun w ↦ w.2 j + fderiv ℝ W w.1 (EuclideanSpace.single j 1)) z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_shiftedMomentum hW i) (hasFDerivAt_shiftedMomentum hW j)]
  have hs1 : inner ℝ
      (∑ m : Fin n, fderiv ℝ (fderiv ℝ W) z.1 (EuclideanSpace.single m 1)
        (EuclideanSpace.single i 1) • EuclideanSpace.single m (1 : ℝ))
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ W) z.1 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    rw [sum_inner]
    simp [real_inner_smul_left, inner_single_right, PiLp.single_apply]
  have hs2 : inner ℝ (EuclideanSpace.single i 1)
      (∑ m : Fin n, fderiv ℝ (fderiv ℝ W) z.1 (EuclideanSpace.single m 1)
        (EuclideanSpace.single j 1) • EuclideanSpace.single m (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ W) z.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [inner_sum]
    simp [real_inner_smul_right, inner_single_left, PiLp.single_apply]
  rw [hs1, hs2]
  have hsymm := hW.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  linarith

/-- Pullback invariance: for any map `Ψ` whose differential `dΨ` at `z` is a linear
symplectomorphism of `TauCeti.stdSymplecticForm`, pulled-back canonical momenta Poisson-commute
(`fortschr.tex:992, 1024`). -/
theorem poissonBracket_symplectic_pullback_momentum {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {dΨ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hΨ : HasFDerivAt Ψ (dΨ : _ →L[ℝ] _) z)
    (hdΨ : TauCeti.SymplecticForm.IsSymplectomorphism
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n)))
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) dΨ.toLinearEquiv)
    (i j : Fin n) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).poissonBracket
      (canonMomentum i ∘ Ψ) (canonMomentum j ∘ Ψ) z = 0 := by
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  have hvf : ∀ k : Fin n,
      ω.hamiltonianVectorField (canonMomentum k ∘ Ψ) z =
        dΨ.symm (ω.hamiltonianVectorField (canonMomentum k) (Ψ z)) := fun k ↦ by
    symm
    rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    have hcomp : HasFDerivAt (canonMomentum k ∘ Ψ)
        ((fderiv ℝ (canonMomentum k) (Ψ z)).comp (dΨ : _ →L[ℝ] _)) z :=
      ((hasFDerivAt_canonMomentum k (Ψ z)).differentiableAt.hasFDerivAt).comp z hΨ
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hsym : ω (dΨ.symm (ω.hamiltonianVectorField (canonMomentum k) (Ψ z))) v =
        ω (ω.hamiltonianVectorField (canonMomentum k) (Ψ z)) (dΨ v) := by
      have h := hdΨ.apply (dΨ.symm (ω.hamiltonianVectorField (canonMomentum k) (Ψ z))) v
      rw [ContinuousLinearEquiv.coe_toLinearEquiv, dΨ.apply_symm_apply] at h
      exact h.symm
    exact hsym.trans (ω.apply_hamiltonianVectorField (canonMomentum k) (Ψ z) (dΨ v))
  rw [TauCeti.SymplecticForm.poissonBracket_def]
  have hpb_eq :
      ω (ω.hamiltonianVectorField (canonMomentum i ∘ Ψ) z)
        (ω.hamiltonianVectorField (canonMomentum j ∘ Ψ) z) =
      ω (ω.hamiltonianVectorField (canonMomentum i) (Ψ z))
        (ω.hamiltonianVectorField (canonMomentum j) (Ψ z)) := by
    rw [hvf i, hvf j]
    have h := hdΨ.apply (dΨ.symm (ω.hamiltonianVectorField (canonMomentum i) (Ψ z)))
      (dΨ.symm (ω.hamiltonianVectorField (canonMomentum j) (Ψ z)))
    rw [ContinuousLinearEquiv.coe_toLinearEquiv, dΨ.apply_symm_apply, dΨ.apply_symm_apply] at h
    exact h.symm
  exact hpb_eq.trans <| by
    rw [← TauCeti.SymplecticForm.poissonBracket_def]
    exact poissonBracket_canonMomentum_eq_zero i j (Ψ z)

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun r ↦ ∑ i ∈ s, f i r) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Asymptotic regularization of scalar momenta: if `(A B)(r) / r^m → 1` and
`r^l * (φ^J)'(r) → sig^J` as `r → +∞`, then `r^{-(m - l)} * P_I(r) → 2 ∑ J, G I J * sig^J`. -/
theorem tendsto_regularized_scalarMomentum {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (A B : ℝ → ℝ) (φ' : ℝ → EuclideanSpace ℝ (Fin N)) (sig : Fin N → ℝ) (m l : ℝ) (I : Fin N)
    (hAB : Filter.Tendsto (fun r ↦ A r * B r / r ^ m) Filter.atTop (nhds 1))
    (hφ : ∀ J : Fin N, Filter.Tendsto (fun r ↦ r ^ l * φ' r J) Filter.atTop (nhds (sig J))) :
    Filter.Tendsto (fun r ↦ r ^ (-(m - l)) * scalarMomentum G A B φ' I r)
      Filter.atTop (nhds (2 * ∑ J : Fin N, G I J * sig J)) := by
  have hlim : Filter.Tendsto
      (fun r ↦ 2 * (A r * B r / r ^ m) * ∑ J : Fin N, G I J * (r ^ l * φ' r J))
      Filter.atTop (nhds (2 * 1 * ∑ J : Fin N, G I J * sig J)) := by
    refine ((tendsto_const_nhds.mul hAB)).mul ?_
    exact tendsto_sum_atTop Finset.univ fun J _ ↦ tendsto_const_nhds.mul (hφ J)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  have hrp : r ^ (-(m - l)) * r ^ m = r ^ l := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hrm : r ^ m ≠ 0 := (Real.rpow_pos_of_pos hr m).ne'
  simp only [scalarMomentum]
  calc
    2 * (A r * B r / r ^ m) * ∑ J : Fin N, G I J * (r ^ l * φ' r J)
        = 2 * (A r * B r / r ^ m) * ∑ J : Fin N, r ^ l * (G I J * φ' r J) := by
          congr 1; refine Finset.sum_congr rfl fun J _ ↦ by ring
    _ = 2 * (A r * B r / r ^ m) * (r ^ l * ∑ J : Fin N, G I J * φ' r J) := by
          rw [← Finset.mul_sum]
    _ = 2 * (A r * B r / r ^ m * r ^ l) * ∑ J : Fin N, G I J * φ' r J := by ring
    _ = 2 * (A r * B r / r ^ m * (r ^ (-(m - l)) * r ^ m)) *
          ∑ J : Fin N, G I J * φ' r J := by rw [hrp]
    _ = r ^ (-(m - l)) * (2 * A r * B r * ∑ J : Fin N, G I J * φ' r J) := by
          field_simp [hrm]

/-- Minkowski `V = 0` specialization (`m = 2, l = 2`, `A/r → 1`, `B/r → 1`,
`r² (φ^J)' → -Σ^J`): `P_I(r) → -2 ∑ J, G I J * Σ^J` (`fortschr.tex:994`). -/
theorem tendsto_minkowski_scalarMomentum {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (A B : ℝ → ℝ) (φ' : ℝ → EuclideanSpace ℝ (Fin N)) (sig : Fin N → ℝ) (I : Fin N)
    (hA : Filter.Tendsto (fun r ↦ A r / r) Filter.atTop (nhds 1))
    (hB : Filter.Tendsto (fun r ↦ B r / r) Filter.atTop (nhds 1))
    (hφ : ∀ J : Fin N,
      Filter.Tendsto (fun r ↦ r ^ 2 * φ' r J) Filter.atTop (nhds (-sig J))) :
    Filter.Tendsto (fun r ↦ scalarMomentum G A B φ' I r)
      Filter.atTop (nhds (-2 * ∑ J : Fin N, G I J * sig J)) := by
  have hAB : Filter.Tendsto (fun r ↦ A r * B r / r ^ (2 : ℝ)) Filter.atTop (nhds 1) := by
    refine ((hA.mul hB).congr' ?_).trans (by rw [mul_one])
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    rw [show r ^ (2 : ℝ) = r ^ (2 : ℕ) by norm_cast]
    field_simp [hr.ne']
  have hφ' : ∀ J : Fin N,
      Filter.Tendsto (fun r ↦ r ^ (2 : ℝ) * φ' r J) Filter.atTop (nhds (-sig J)) := fun J ↦
    (hφ J).congr' (Filter.Eventually.of_forall fun r ↦ by norm_cast)
  have hreg := tendsto_regularized_scalarMomentum G A B φ' (fun J ↦ -sig J) 2 2 I hAB hφ'
  have hlim_eq : 2 * ∑ J : Fin N, G I J * (-sig J) = -2 * ∑ J : Fin N, G I J * sig J := by
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  rw [hlim_eq] at hreg
  refine hreg.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r _
  simp

private lemma differentiableAt_bulkHamiltonian {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N))}
    (hzB : z.1 (idxB N) ≠ 0) (hV_EM : DifferentiableAt ℝ V_EM (scalarProj z.1))
    (hV : DifferentiableAt ℝ V (scalarProj z.1)) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N)) ↦
      bulkHamiltonian G V_EM V w.1 w.2) z := by
  let E := EuclideanSpace ℝ (Fin (2 + N))
  have hd_q : ∀ k : Fin (2 + N), DifferentiableAt ℝ (fun w : E × E ↦ w.1 k) z := fun k ↦
    ((EuclideanSpace.proj k : E →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E E)).differentiableAt
  have hd_v : ∀ k : Fin (2 + N), DifferentiableAt ℝ (fun w : E × E ↦ w.2 k) z := fun k ↦
    ((EuclideanSpace.proj k : E →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E E)).differentiableAt
  have hd_proj1 : DifferentiableAt ℝ (fun w : E × E ↦ scalarProj w.1) z := by
    let pCLM : EuclideanSpace ℝ (Fin (2 + N)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      { toFun := scalarProj
        map_add' := fun (x y : EuclideanSpace ℝ (Fin (2 + N))) ↦ by
          ext _; simp [scalarProj_apply]
        map_smul' := fun (c : ℝ) (x : EuclideanSpace ℝ (Fin (2 + N))) ↦ by
          ext _; simp [scalarProj_apply]
        cont := by
          have heq : (scalarProj : E → EuclideanSpace ℝ (Fin N)) = fun x ↦
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
                (fun I ↦ EuclideanSpace.proj (idxPhi I) x) := by
            ext x I; simp [scalarProj_apply]
          rw [heq]
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.comp
            (continuous_pi fun I ↦ (EuclideanSpace.proj (idxPhi I)).continuous) }
    exact (pCLM.comp (ContinuousLinearMap.fst ℝ E E)).differentiableAt
  have hd_kin : DifferentiableAt ℝ (fun w : E × E ↦ scalarKinetic G (scalarProj w.2)) z := by
    have hkin_eq : (fun w : E × E ↦ scalarKinetic G (scalarProj w.2)) =
        fun w ↦ ∑ I : Fin N, ∑ J : Fin N, G I J * w.2 (idxPhi I) * w.2 (idxPhi J) :=
      funext fun w ↦ by simp [scalarKinetic_def, scalarProj_apply]
    rw [hkin_eq]
    exact DifferentiableAt.fun_sum fun I _ ↦ DifferentiableAt.fun_sum fun J _ ↦
      ((hd_v (idxPhi I)).const_mul (G I J)).fun_mul (hd_v (idxPhi J))
  have h1 : DifferentiableAt ℝ (fun w : E × E ↦ -(w.2 (idxA N) * w.2 (idxB N))) z :=
    ((hd_v (idxA N)).fun_mul (hd_v (idxB N))).neg
  have h2 : DifferentiableAt ℝ
      (fun w : E × E ↦ w.1 (idxA N) * w.1 (idxB N) * scalarKinetic G (scalarProj w.2)) z :=
    ((hd_q (idxA N)).fun_mul (hd_q (idxB N))).fun_mul hd_kin
  have h3 : DifferentiableAt ℝ
      (fun w : E × E ↦ V_EM (scalarProj w.1) / (w.1 (idxB N)) ^ 2) z := by
    rw [show (fun w : E × E ↦ V_EM (scalarProj w.1) / (w.1 (idxB N)) ^ 2) =
        fun w : E × E ↦ V_EM (scalarProj w.1) * ((w.1 (idxB N)) ^ 2)⁻¹
      from funext fun w ↦ div_eq_mul_inv _ _]
    exact (hV_EM.comp z hd_proj1).fun_mul (((hd_q (idxB N)).fun_pow 2).fun_inv (pow_ne_zero 2 hzB))
  have h4 : DifferentiableAt ℝ
      (fun w : E × E ↦ (w.1 (idxB N)) ^ 2 * V (scalarProj w.1)) z :=
    ((hd_q (idxB N)).fun_pow 2).fun_mul (hV.comp z hd_proj1)
  have heq : (fun w : E × E ↦ bulkHamiltonian G V_EM V w.1 w.2) =
      fun w ↦ -(w.2 (idxA N) * w.2 (idxB N)) +
        w.1 (idxA N) * w.1 (idxB N) * scalarKinetic G (scalarProj w.2) -
        V_EM (scalarProj w.1) / (w.1 (idxB N)) ^ 2 -
        (w.1 (idxB N)) ^ 2 * V (scalarProj w.1) :=
    funext fun w ↦ bulkHamiltonian_def G V_EM V w.1 w.2
  rw [heq]
  exact ((h1.fun_add h2).fun_sub h3).fun_sub h4

private lemma fderiv_bulkHamiltonian_snd_single_A {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ}
    {z : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N))}
    (hzB : z.1 (idxB N) ≠ 0) (hV_EM : DifferentiableAt ℝ V_EM (scalarProj z.1))
    (hV : DifferentiableAt ℝ V (scalarProj z.1)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N)) ↦
        bulkHamiltonian G V_EM V w.1 w.2) z (0, EuclideanSpace.single (idxA N) 1) =
      -(z.2 (idxB N)) := by
  let E := EuclideanSpace ℝ (Fin (2 + N))
  have hd_full := (differentiableAt_bulkHamiltonian G hzB hV_EM hV).hasFDerivAt
  have hd_at : HasFDerivAt (fun w : E × E ↦ bulkHamiltonian G V_EM V w.1 w.2)
      (fderiv ℝ (fun w : E × E ↦ bulkHamiltonian G V_EM V w.1 w.2) z)
      (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single (idxA N) (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hd_full
  have hline : HasDerivAt (fun t : ℝ ↦ (z.1, z.2 + t • EuclideanSpace.single (idxA N) (1 : ℝ)))
      (0, EuclideanSpace.single (idxA N) (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) z.1).prodMk
      (((hasDerivAt_const (0 : ℝ) z.2).fun_add
        ((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single (idxA N) (1 : ℝ)))).congr_deriv (by simp))
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ bulkHamiltonian G V_EM V z.1 (z.2 + t • EuclideanSpace.single (idxA N) 1))
      (fderiv ℝ (fun w : E × E ↦ bulkHamiltonian G V_EM V w.1 w.2) z
        (0, EuclideanSpace.single (idxA N) 1)) 0 :=
    (hd_at.comp_hasDerivAt (0 : ℝ) hline).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hconst_fn : (fun t : ℝ ↦ bulkHamiltonian G V_EM V z.1
      (z.2 + t • EuclideanSpace.single (idxA N) (1 : ℝ))) =
      fun t ↦ bulkHamiltonian G V_EM V z.1 z.2 - t * z.2 (idxB N) := by
    ext t
    have hA : (z.2 + t • EuclideanSpace.single (idxA N) (1 : ℝ)) (idxA N) = z.2 (idxA N) + t := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    have hB : (z.2 + t • EuclideanSpace.single (idxA N) (1 : ℝ)) (idxB N) = z.2 (idxB N) := by
      simp [PiLp.add_apply, PiLp.smul_apply, idxB_ne_idxA]
    have hsc : scalarProj (z.2 + t • EuclideanSpace.single (idxA N) (1 : ℝ)) = scalarProj z.2 := by
      ext I
      simp [scalarProj_apply, PiLp.add_apply, PiLp.smul_apply, idxPhi_ne_idxA]
    rw [bulkHamiltonian_def, bulkHamiltonian_def, hA, hB, hsc]
    ring
  have hd_line : HasDerivAt (fun t : ℝ ↦ bulkHamiltonian G V_EM V z.1
      (z.2 + t • EuclideanSpace.single (idxA N) (1 : ℝ))) (-(z.2 (idxB N))) 0 := by
    rw [hconst_fn]
    refine ((hasDerivAt_const (0 : ℝ) (bulkHamiltonian G V_EM V z.1 z.2)).sub
      ((hasDerivAt_id' 0).mul_const (z.2 (idxB N)))).congr_deriv ?_
    ring
  exact (hcomp.unique hd_line).symm ▸ rfl

/-- Linear independence of `(dH_bulk, dΠ_I)` for any differentiable potentials `V_EM, V, Φ_I`
when `q_B ≠ 0` and `v_B ≠ 0` (`fortschr.tex:992, 1024`). -/
theorem linearIndependent_bulkHamiltonian_and_momenta {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin (2 + N)) → ℝ)
    {z : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N))}
    (hzB : z.1 (idxB N) ≠ 0) (hvB : z.2 (idxB N) ≠ 0)
    (hV_EM : DifferentiableAt ℝ V_EM (scalarProj z.1))
    (hV : DifferentiableAt ℝ V (scalarProj z.1))
    (hΦ : ∀ I : Fin N, DifferentiableAt ℝ (Φ I) z.1) :
    LinearIndependent ℝ (Fin.cons
      (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N)) ↦
        bulkHamiltonian G V_EM V w.1 w.2) z)
      (fun I : Fin N ↦ fderiv ℝ
        (fun w : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N)) ↦
          w.2 (idxPhi I) + Φ I w.1) z)) := by
  let E := EuclideanSpace ℝ (Fin (2 + N))
  have hf_mom (I : Fin N) : HasFDerivAt (fun w : E × E ↦ w.2 (idxPhi I) + Φ I w.1)
      ((EuclideanSpace.proj (idxPhi I) : E →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E E) +
        (fderiv ℝ (Φ I) z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    (((EuclideanSpace.proj (idxPhi I) : E →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt (x := z)).add
      ((hΦ I).hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ E E).hasFDerivAt)
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hc0 : c 0 = 0 := by
    have heval := congrArg (fun L : (E × E) →L[ℝ] ℝ ↦
      L (0, EuclideanSpace.single (idxA N) (1 : ℝ))) hc
    have hmom0 : ∀ I : Fin N,
        fderiv ℝ (fun w : E × E ↦ w.2 (idxPhi I) + Φ I w.1) z
          (0, EuclideanSpace.single (idxA N) (1 : ℝ)) = 0 := fun I ↦ by
      rw [(hf_mom I).fderiv]
      simp [idxPhi_ne_idxA]
    simp only [Fin.sum_univ_succ, add_apply, sum_apply, smul_apply,
      Fin.cons_zero, Fin.cons_succ, smul_eq_mul, zero_apply] at heval
    have hsum : (∑ I : Fin N, c I.succ *
        fderiv ℝ (fun w : E × E ↦ w.2 (idxPhi I) + Φ I w.1) z
          (0, EuclideanSpace.single (idxA N) (1 : ℝ))) = 0 :=
      Finset.sum_eq_zero fun I _ ↦ by rw [hmom0 I, mul_zero]
    rw [fderiv_bulkHamiltonian_snd_single_A G hzB hV_EM hV, hsum, add_zero] at heval
    exact (mul_eq_zero.mp heval).resolve_right (neg_ne_zero.mpr hvB)
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨I, rfl⟩
  · exact hc0
  · have heval := congrArg (fun L : (E × E) →L[ℝ] ℝ ↦
      L (0, EuclideanSpace.single (idxPhi I) (1 : ℝ))) hc
    have hmom_delta (J : Fin N) :
        fderiv ℝ (fun w : E × E ↦ w.2 (idxPhi J) + Φ J w.1) z
          (0, EuclideanSpace.single (idxPhi I) (1 : ℝ)) = if J = I then 1 else 0 := by
      rw [(hf_mom J).fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', map_zero, add_zero]
      change (EuclideanSpace.single (idxPhi I) (1 : ℝ)) (idxPhi J) = _
      by_cases hJI : J = I
      · subst hJI; simp
      · have hne : idxPhi J ≠ idxPhi I := fun h ↦ hJI (idxPhi_inj.mp h)
        simp [hne, hJI]
    simp only [Fin.sum_univ_succ, add_apply, sum_apply, smul_apply,
      Fin.cons_zero, Fin.cons_succ, smul_eq_mul, zero_apply, hc0, zero_mul, zero_add] at heval
    have hsum : (∑ J : Fin N, c J.succ *
        fderiv ℝ (fun w : E × E ↦ w.2 (idxPhi J) + Φ J w.1) z
          (0, EuclideanSpace.single (idxPhi I) (1 : ℝ))) = c I.succ := by
      rw [Finset.sum_eq_single I (fun J _ hJI ↦ by simp [hmom_delta J, hJI])
        (fun h ↦ absurd (Finset.mem_univ I) h), hmom_delta I]
      simp
    rwa [hsum] at heval

/-- Linear independence of `(d(canonMomentum idxA), dΠ_I)` on phase space for the `H = 0, V = 0`
subspace (`fortschr.tex:994`). -/
theorem linearIndependent_zeroPotential_momenta {N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin (2 + N)) → ℝ)
    {z : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N))}
    (hΦ : ∀ I : Fin N, DifferentiableAt ℝ (Φ I) z.1) :
    LinearIndependent ℝ (Fin.cons
      (fderiv ℝ (canonMomentum (idxA N)) z)
      (fun I : Fin N ↦ fderiv ℝ
        (fun w : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N)) ↦
          w.2 (idxPhi I) + Φ I w.1) z)) := by
  let E := EuclideanSpace ℝ (Fin (2 + N))
  have hf_mom (I : Fin N) : HasFDerivAt (fun w : E × E ↦ w.2 (idxPhi I) + Φ I w.1)
      ((EuclideanSpace.proj (idxPhi I) : E →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E E) +
        (fderiv ℝ (Φ I) z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    (((EuclideanSpace.proj (idxPhi I) : E →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt (x := z)).add
      ((hΦ I).hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ E E).hasFDerivAt)
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hc0 : c 0 = 0 := by
    have heval := congrArg (fun L : (E × E) →L[ℝ] ℝ ↦
      L (0, EuclideanSpace.single (idxA N) (1 : ℝ))) hc
    have hA : fderiv ℝ (canonMomentum (idxA N)) z (0, EuclideanSpace.single (idxA N) 1) = 1 := by
      rw [(hasFDerivAt_canonMomentum (idxA N) z).fderiv]
      simp [ContinuousLinearMap.coprod_apply, innerSL_apply_apply]
    have hmom0 : ∀ I : Fin N,
        fderiv ℝ (fun w : E × E ↦ w.2 (idxPhi I) + Φ I w.1) z
          (0, EuclideanSpace.single (idxA N) (1 : ℝ)) = 0 := fun I ↦ by
      rw [(hf_mom I).fderiv]
      simp [idxPhi_ne_idxA]
    simp only [Fin.sum_univ_succ, add_apply, sum_apply, smul_apply,
      Fin.cons_zero, Fin.cons_succ, smul_eq_mul, zero_apply] at heval
    have hsum : (∑ I : Fin N, c I.succ *
        fderiv ℝ (fun w : E × E ↦ w.2 (idxPhi I) + Φ I w.1) z
          (0, EuclideanSpace.single (idxA N) (1 : ℝ))) = 0 :=
      Finset.sum_eq_zero fun I _ ↦ by rw [hmom0 I, mul_zero]
    rw [hA, hsum, mul_one, add_zero] at heval
    exact heval
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨I, rfl⟩
  · exact hc0
  · have heval := congrArg (fun L : (E × E) →L[ℝ] ℝ ↦
      L (0, EuclideanSpace.single (idxPhi I) (1 : ℝ))) hc
    have hmom_delta (J : Fin N) :
        fderiv ℝ (fun w : E × E ↦ w.2 (idxPhi J) + Φ J w.1) z
          (0, EuclideanSpace.single (idxPhi I) (1 : ℝ)) = if J = I then 1 else 0 := by
      rw [(hf_mom J).fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', map_zero, add_zero]
      change (EuclideanSpace.single (idxPhi I) (1 : ℝ)) (idxPhi J) = _
      by_cases hJI : J = I
      · subst hJI; simp
      · have hne : idxPhi J ≠ idxPhi I := fun h ↦ hJI (idxPhi_inj.mp h)
        simp [hne, hJI]
    simp only [Fin.sum_univ_succ, add_apply, sum_apply, smul_apply,
      Fin.cons_zero, Fin.cons_succ, smul_eq_mul, zero_apply, hc0, zero_mul, zero_add] at heval
    have hsum : (∑ J : Fin N, c J.succ *
        fderiv ℝ (fun w : E × E ↦ w.2 (idxPhi J) + Φ J w.1) z
          (0, EuclideanSpace.single (idxPhi I) (1 : ℝ))) = c I.succ := by
      rw [Finset.sum_eq_single I (fun J _ hJI ↦ by simp [hmom_delta J, hJI])
        (fun h ↦ absurd (Finset.mem_univ I) h), hmom_delta I]
      simp
    rwa [hsum] at heval

end ZeroPotentialAndCurrents

end Papers.arxiv_2404_18247
