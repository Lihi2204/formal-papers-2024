module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "Toda field theories and
   Calogero models associated to infinite Weyl groups", arXiv:2409.19161 (v1),
   https://arxiv.org/abs/2409.19161, DOI: https://doi.org/10.1088/1742-6596/2912/1/012021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19161.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Calogero Hamiltonians, Coxeter Orbits, `A₂^{(2)}` Lattice, and Affine Diophantine Solutions

Formalization of the Coxeter-orbit representation of Calogero Hamiltonians
with `A₂` specialization, the 7D realization of `A₂^{(2)}`, its `5 × 5` Cartan matrix, the
root-length Diophantine equation, its five simple Weyl reflection symmetries, the closed-form
integer powers of the affine Coxeter element, and the classification of affine `A₂^{(0)}` roots
(`p = q = 0`)
from Andreas Fring (2024), `arXiv:2409.19161v1`, under standard Lean axioms.

## Main declarations

* `calogeroPotential`, `calogeroHamiltonian`, `calogeroOrbitPotential`,
  `calogeroHamiltonian_eq_orbitSum`, `a2OrbitEquiv`: Eq. `\label{calodef}` and `A₂` orbits.
* `a22IdxOrder`, `a22CartanExpected`, `a22CartanMatrix_eq`: `A₂^{(2)}` simple roots and Cartan.
* `a22Vec`, `a22RootVec`, `a22Diophantine`, `lorentzDot_a22RootVec_self`: `\label{Dioph}` and
  `\label{LWeylref}` (clarifying `(p,q,q,m,n)` prose typo to `(p,q,l,m,n)` as in
  `\label{alphagen}`).
* `sigmaAff`, `sigmaAffInv`, `sigmaAffEquiv`, `sigmaAffPow`, `sigmaAffPow_apply`,
  `sigmaAffPow_alpha2`, `lorentzDot_sigmaAffPow_alpha2`: `\label{Coxeteraffgen}` and `α₂` pairing.
* `affineDiophantine`, `affineDiophantine_iff`: complete `p = q = 0` classification.
-/

public section

namespace Papers.arxiv_2409_19161

/-! ### 1. Calogero Hamiltonians, Coxeter Orbits, and `A₂` Specialization -/

/-- Multi-particle Calogero potential `∑_{α ∈ Δ} c_α / (α · q)^2` on `Fin dim → ℝ`. -/
noncomputable def calogeroPotential {dim : ℕ} (Δ : Finset (Fin dim → ℝ))
    (c : (Fin dim → ℝ) → ℝ) (q : Fin dim → ℝ) : ℝ :=
  ∑ α ∈ Δ, c α / (eucDot dim α q) ^ 2
@[simp] theorem calogeroPotential_apply {dim : ℕ} (Δ : Finset (Fin dim → ℝ))
    (c : (Fin dim → ℝ) → ℝ) (q : Fin dim → ℝ) :
    calogeroPotential Δ c q = ∑ α ∈ Δ, c α / (eucDot dim α q) ^ 2 := by rw [calogeroPotential]

/-- Multi-particle Calogero Hamiltonian `H = (1 / 2) p^2 + ∑_{α ∈ Δ} c_α / (α · q)^2`. -/
noncomputable def calogeroHamiltonian {dim : ℕ} (Δ : Finset (Fin dim → ℝ))
    (c : (Fin dim → ℝ) → ℝ) (p q : Fin dim → ℝ) : ℝ :=
  (1 / 2 : ℝ) * eucDot dim p p + calogeroPotential Δ c q
@[simp] theorem calogeroHamiltonian_apply {dim : ℕ} (Δ : Finset (Fin dim → ℝ))
    (c : (Fin dim → ℝ) → ℝ) (p q : Fin dim → ℝ) :
    calogeroHamiltonian Δ c p q = (1 / 2 : ℝ) * eucDot dim p p + calogeroPotential Δ c q := by
  rw [calogeroHamiltonian]

/-- Orbit-sum Calogero potential `∑_{i=1}^r ∑_{n=0}^{h-1} c_{in} / (σ^n(γ_i) · q)^2`. -/
noncomputable def calogeroOrbitPotential {dim r h : ℕ}
    (σ : (Fin dim → ℝ) → (Fin dim → ℝ)) (γ : Fin r → (Fin dim → ℝ))
    (cOrbit : Fin r → Fin h → ℝ) (q : Fin dim → ℝ) : ℝ :=
  ∑ i : Fin r, ∑ n : Fin h, cOrbit i n / (eucDot dim (σ^[n.1] (γ i)) q) ^ 2
@[simp] theorem calogeroOrbitPotential_apply {dim r h : ℕ}
    (σ : (Fin dim → ℝ) → (Fin dim → ℝ)) (γ : Fin r → (Fin dim → ℝ))
    (cOrbit : Fin r → Fin h → ℝ) (q : Fin dim → ℝ) :
    calogeroOrbitPotential σ γ cOrbit q =
      ∑ i : Fin r, ∑ n : Fin h, cOrbit i n / (eucDot dim (σ^[n.1] (γ i)) q) ^ 2 := by
  rw [calogeroOrbitPotential]

/-- General finite Coxeter-orbit equivalence for the Calogero Hamiltonian: whenever
`(i, n) ↦ σ^[n] (γ i)` bijects `Fin r × Fin h` onto `Δ` with matching couplings, the root-sum
and orbit-sum Hamiltonians coincide. -/
theorem calogeroHamiltonian_eq_orbitSum {dim r h : ℕ}
    (Δ : Finset (Fin dim → ℝ)) (c : (Fin dim → ℝ) → ℝ)
    (σ : (Fin dim → ℝ) → (Fin dim → ℝ)) (γ : Fin r → (Fin dim → ℝ))
    (cOrbit : Fin r → Fin h → ℝ) (e : Fin r × Fin h ≃ Δ)
    (he : ∀ (i : Fin r) (n : Fin h), (e (i, n) : Fin dim → ℝ) = σ^[n.1] (γ i))
    (hc : ∀ (i : Fin r) (n : Fin h), cOrbit i n = c (σ^[n.1] (γ i)))
    (p q : Fin dim → ℝ) :
    calogeroHamiltonian Δ c p q =
      (1 / 2 : ℝ) * eucDot dim p p + calogeroOrbitPotential σ γ cOrbit q := by
  rw [calogeroHamiltonian_apply, calogeroPotential_apply, calogeroOrbitPotential_apply]
  congr 1
  rw [← Finset.sum_coe_sort Δ, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [he i n, hc i n]

/-- One-indexed (`1 ≤ n ≤ h`) Coxeter-orbit equivalence when `σ^[h] (γ i) = γ i`. -/
theorem calogeroHamiltonian_eq_orbitSum_succ {dim r h : ℕ} (hpos : 0 < h)
    (Δ : Finset (Fin dim → ℝ)) (c : (Fin dim → ℝ) → ℝ)
    (σ : (Fin dim → ℝ) → (Fin dim → ℝ)) (γ : Fin r → (Fin dim → ℝ))
    (cOrbit : Fin r → Fin h → ℝ) (e : Fin r × Fin h ≃ Δ)
    (he : ∀ (i : Fin r) (n : Fin h), (e (i, n) : Fin dim → ℝ) = σ^[n.1] (γ i))
    (horder : ∀ i : Fin r, σ^[h] (γ i) = γ i)
    (hc : ∀ (i : Fin r) (n : Fin h), cOrbit i n = c (σ^[n.1 + 1] (γ i)))
    (p q : Fin dim → ℝ) :
    calogeroHamiltonian Δ c p q =
      (1 / 2 : ℝ) * eucDot dim p p +
        ∑ i : Fin r, ∑ n : Fin h, cOrbit i n / (eucDot dim (σ^[n.1 + 1] (γ i)) q) ^ 2 := by
  have : NeZero h := ⟨Nat.ne_of_gt hpos⟩
  let c₀ : Fin r → Fin h → ℝ := fun i n ↦ c (σ^[n.1] (γ i))
  rw [calogeroHamiltonian_eq_orbitSum Δ c σ γ c₀ e he (fun _ _ ↦ rfl) p q,
    calogeroOrbitPotential_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin h))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hstep : σ^[(n + 1 : Fin h).1] (γ i) = σ^[n.1 + 1] (γ i) := by
    by_cases hlt : n.1 + 1 < h
    · have h1lt : 1 < h := by omega
      rw [show (n + 1 : Fin h).1 = n.1 + 1 from by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hlt]]
    · have heq : n.1 + 1 = h := by have := n.isLt; omega
      rw [show (n + 1 : Fin h).1 = 0 from by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, heq, Nat.mod_self],
        heq, Function.iterate_zero_apply, horder i]
  dsimp only [c₀, Equiv.coe_addRight]; rw [hstep, hc i n]

/-- Euclidean Weyl reflection `σ_α(x) = x - (α · x) α` on `Fin dim → ℝ`. -/
def eucWeylRefl (dim : ℕ) (α : Fin dim → ℝ) : (Fin dim → ℝ) →ₗ[ℝ] (Fin dim → ℝ) where
  toFun x := x - eucDot dim α x • α
  map_add' x y := by simp only [map_add, add_smul]; module
  map_smul' c x := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
@[simp] theorem eucWeylRefl_apply (dim : ℕ) (α x : Fin dim → ℝ) :
    eucWeylRefl dim α x = x - eucDot dim α x • α := by rw [eucWeylRefl]; rfl

/-- Compatibility of `eucWeylRefl` with `weylRefl dim 0`. -/
theorem eucWeylRefl_eq_weylRefl (dim : ℕ) (α : Fin dim → ℝ) :
    eucWeylRefl dim α = weylRefl dim 0 α := by
  refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
  rw [eucWeylRefl_apply, weylRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lorentzDot_apply, eucDot_apply,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  rfl

private lemma eucWeylRefl_a2_zero (y : Fin 3 → ℝ) :
    eucWeylRefl 3 (a2RootDatum.alpha 0) y = ![y 1, y 0, y 2] := by
  rw [eucWeylRefl_apply, eucDot_apply, Fin.sum_univ_three]
  ext k; fin_cases k <;> (dsimp; simp)

private lemma eucWeylRefl_a2_one (y : Fin 3 → ℝ) :
    eucWeylRefl 3 (a2RootDatum.alpha 1) y = ![y 0, y 2, y 1] := by
  rw [eucWeylRefl_apply, eucDot_apply, Fin.sum_univ_three]
  ext k; fin_cases k <;> (dsimp; simp)

/-- Coxeter element `σ = σ₁ ∘ σ₂` for `A₂` acting on `ℝ³`. -/
noncomputable def a2Coxeter : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  eucWeylRefl 3 (a2RootDatum.alpha 0) ∘ₗ eucWeylRefl 3 (a2RootDatum.alpha 1)
theorem a2Coxeter_def :
    a2Coxeter = eucWeylRefl 3 (a2RootDatum.alpha 0) ∘ₗ eucWeylRefl 3 (a2RootDatum.alpha 1) := by
  rw [a2Coxeter]
@[simp] theorem a2Coxeter_apply (x : Fin 3 → ℝ) : a2Coxeter x = ![x 2, x 0, x 1] := by
  rw [a2Coxeter_def, LinearMap.comp_apply, eucWeylRefl_a2_one, eucWeylRefl_a2_zero]
  ext k; fin_cases k <;> rfl

/-- `a2Coxeter` has order dividing `3` on all of `ℝ³`. -/
@[simp] theorem a2Coxeter_iterate_three (x : Fin 3 → ℝ) : a2Coxeter^[3] x = x := by
  ext k; fin_cases k <;> simp [Function.iterate_succ_apply']

/-- `a2Coxeter` acts as the identity on `span{α₁, α₂}` in cubic power. -/
theorem a2Coxeter_cubed_on_span {v : Fin 3 → ℝ}
    (_hv : v ∈ Submodule.span ℝ (Set.range a2RootDatum.alpha)) : a2Coxeter^[3] v = v :=
  a2Coxeter_iterate_three v

/-- Orbit representatives `γ₀ = α₁` and `γ₁ = -α₂` for `A₂`. -/
noncomputable def a2Gamma : Fin 2 → (Fin 3 → ℝ) := ![a2RootDatum.alpha 0, -a2RootDatum.alpha 1]
@[simp] theorem a2Gamma_zero : a2Gamma 0 = a2RootDatum.alpha 0 := by rw [a2Gamma]; rfl
@[simp] theorem a2Gamma_one : a2Gamma 1 = -a2RootDatum.alpha 1 := by rw [a2Gamma]; rfl

/-- The six roots `{±α₁, ±α₂, ±(α₁ + α₂)}` of `A₂` in `ℝ³`. -/
noncomputable def a2Roots : Finset (Fin 3 → ℝ) :=
  { a2RootDatum.alpha 0, a2RootDatum.alpha 1, a2RootDatum.alpha 0 + a2RootDatum.alpha 1,
    -a2RootDatum.alpha 0, -a2RootDatum.alpha 1, -(a2RootDatum.alpha 0 + a2RootDatum.alpha 1) }
theorem a2Roots_def : a2Roots = { a2RootDatum.alpha 0, a2RootDatum.alpha 1,
    a2RootDatum.alpha 0 + a2RootDatum.alpha 1, -a2RootDatum.alpha 0, -a2RootDatum.alpha 1,
    -(a2RootDatum.alpha 0 + a2RootDatum.alpha 1) } := by rw [a2Roots]

private noncomputable def a2OrbitFun (p : Fin 2 × Fin 3) : Fin 3 → ℝ :=
  a2Coxeter^[p.2.1] (a2Gamma p.1)

private lemma a2OrbitFun_vals :
    a2OrbitFun (0, 0) = a2RootDatum.alpha 0 ∧ a2OrbitFun (0, 1) = a2RootDatum.alpha 1 ∧
      a2OrbitFun (0, 2) = -(a2RootDatum.alpha 0 + a2RootDatum.alpha 1) ∧
      a2OrbitFun (1, 0) = -a2RootDatum.alpha 1 ∧
      a2OrbitFun (1, 1) = a2RootDatum.alpha 0 + a2RootDatum.alpha 1 ∧
      a2OrbitFun (1, 2) = -a2RootDatum.alpha 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> (dsimp [a2OrbitFun]; simp))

private lemma a2OrbitFun_injective : Function.Injective a2OrbitFun := by
  rintro ⟨i₁, n₁⟩ ⟨i₂, n₂⟩ h
  fin_cases i₁ <;> fin_cases n₁ <;> fin_cases i₂ <;> fin_cases n₂ <;> first
    | rfl
    | exact False.elim (by
        have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
        dsimp [a2OrbitFun] at h0 h1 h2; simp at h0 h1 h2; first | done | linarith)

private lemma a2Roots_eq_image : a2Roots = Finset.univ.image a2OrbitFun := by
  have hvals := a2OrbitFun_vals
  rw [a2Roots_def, Finset.ext_iff]; intro x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      [exact ⟨(0, 0), hvals.1⟩; exact ⟨(0, 1), hvals.2.1⟩;
       exact ⟨(1, 1), hvals.2.2.2.2.1⟩; exact ⟨(1, 2), hvals.2.2.2.2.2⟩;
       exact ⟨(1, 0), hvals.2.2.2.1⟩; exact ⟨(0, 2), hvals.2.2.1⟩]
  · rintro ⟨⟨i, n⟩, rfl⟩; fin_cases i <;> fin_cases n <;> simp [hvals]

/-- Cardinality of the six-element `A₂` root system. -/
@[simp] theorem a2Roots_card : a2Roots.card = 6 := by
  rw [a2Roots_eq_image, Finset.card_image_of_injective _ a2OrbitFun_injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Explicit bijection `Fin 2 × Fin 3 ≃ a2Roots` partitioning `A₂` into two `a2Coxeter`-orbits
of length `3`. -/
noncomputable def a2OrbitEquiv : Fin 2 × Fin 3 ≃ a2Roots :=
  Equiv.ofBijective
    (fun p ↦ ⟨a2OrbitFun p, by
      rw [a2Roots_eq_image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩)
    ⟨fun _ _ h ↦ a2OrbitFun_injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      rw [a2Roots_eq_image, Finset.mem_image] at hy; rcases hy with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩⟩
@[simp] theorem a2OrbitEquiv_apply (i : Fin 2) (n : Fin 3) :
    (a2OrbitEquiv (i, n) : Fin 3 → ℝ) = a2Coxeter^[n.1] (a2Gamma i) := by rw [a2OrbitEquiv]; rfl

/-- Coxeter-orbit equivalence specialized to the `A₂` root system (`r = 2`, `h = 3`). -/
theorem a2CalogeroHamiltonian_eq_orbitSum (c : (Fin 3 → ℝ) → ℝ)
    (cOrbit : Fin 2 → Fin 3 → ℝ)
    (hc : ∀ (i : Fin 2) (n : Fin 3), cOrbit i n = c (a2Coxeter^[n.1] (a2Gamma i)))
    (p q : Fin 3 → ℝ) :
    calogeroHamiltonian a2Roots c p q =
      (1 / 2 : ℝ) * eucDot 3 p p + calogeroOrbitPotential a2Coxeter a2Gamma cOrbit q :=
  calogeroHamiltonian_eq_orbitSum a2Roots c a2Coxeter a2Gamma cOrbit a2OrbitEquiv
    a2OrbitEquiv_apply hc p q

/-! ### 2. Seven-Dimensional `A₂^{(2)}` Simple Roots and `5 × 5` Cartan Matrix -/

theorem a22Root_finite_zero :
    extRoot a2RootDatum 2 (.finite 0) = ![1, -1, 0, 0, 0, 0, 0] := by
  ext k; fin_cases k <;>
    (dsimp; simp only [extRoot_finite, embedEuc_apply, a2RootDatum_alpha]; simp)
theorem a22Root_finite_one :
    extRoot a2RootDatum 2 (.finite 1) = ![0, 1, -1, 0, 0, 0, 0] := by
  ext k; fin_cases k <;>
    (dsimp; simp only [extRoot_finite, embedEuc_apply, a2RootDatum_alpha]; simp)
theorem a22Root_affine :
    extRoot a2RootDatum 2 .affine = ![-1, 0, 1, 1, 0, 0, 0] := by
  rw [extRoot_affine, ExtendedRootDatum.theta_def, Fin.sum_univ_two]
  simp only [a2RootDatum_kacLabel, a2RootDatum_alpha, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.cast_one, one_smul]
  ext k; fin_cases k <;> (dsimp; rw [nullK_apply, embedEuc_apply]; simp)
theorem a22Root_lorentz_zero :
    extRoot a2RootDatum 2 (.lorentz 0) = ![0, 0, 0, -1, 1, 0, 0] := by
  rw [extRoot_lorentz_zero]; ext k; fin_cases k <;> (dsimp; simp [nullK_apply, nullKBar_apply])
theorem a22Root_lorentz_one :
    extRoot a2RootDatum 2 (.lorentz 1) = ![0, 0, 0, 1, 0, -1, 1] := by
  rw [extRoot_lorentz_of_pos a2RootDatum 2 (by decide)]
  ext k; fin_cases k <;> (dsimp; simp [nullK_apply, nullKBar_apply])

/-- Canonical ordering `[-2, -1, 0, 1, 2]` of `ExtRootIdx 2 2`. -/
def a22IdxOrder : Fin 5 → ExtRootIdx 2 2 :=
  ![.lorentz 1, .lorentz 0, .affine, .finite 0, .finite 1]
theorem a22IdxOrder_def :
    a22IdxOrder = ![.lorentz 1, .lorentz 0, .affine, .finite 0, .finite 1] := by rw [a22IdxOrder]
@[simp] theorem a22IdxOrder_apply (i : Fin 5) :
    a22IdxOrder i = ![.lorentz 1, .lorentz 0, .affine, .finite 0, .finite 1] i := by
  rw [a22IdxOrder_def]

/-- Explicit list equality for `defaultRootOrder 2 2`. -/
theorem defaultRootOrder_two_two :
    defaultRootOrder 2 2 = [.lorentz 1, .lorentz 0, .affine, .finite 0, .finite 1] := by
  rw [defaultRootOrder_def]; simp [List.finRange_succ]

/-- Compatibility of `a22IdxOrder` with `defaultRootOrder 2 2`. -/
theorem a22IdxOrder_eq_defaultRootOrder (i : Fin 5) :
    a22IdxOrder i =
      (defaultRootOrder 2 2).get ⟨i.1, by rw [defaultRootOrder_two_two]; exact i.2⟩ := by
  have h : ∀ l, l = [.lorentz 1, .lorentz 0, .affine, .finite 0, .finite 1] →
      ∀ hlt, l.get ⟨i.1, hlt⟩ = a22IdxOrder i := by rintro l rfl hlt; fin_cases i <;> rfl
  exact (h _ defaultRootOrder_two_two _).symm

/-- Explicit `5 × 5` Cartan matrix of `A₂^{(2)}` in the ordering `[-2, -1, 0, 1, 2]`. -/
def a22CartanExpected : Matrix (Fin 5) (Fin 5) ℝ :=
  !![2, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, -1; 0, 0, -1, 2, -1; 0, 0, -1, -1, 2]
theorem a22CartanExpected_def : a22CartanExpected =
    !![2, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, -1; 0, 0, -1, 2, -1; 0, 0, -1, -1, 2] := by
  rw [a22CartanExpected]

private lemma a22IdxOrder_root (i : Fin 5) :
    extRoot a2RootDatum 2 (a22IdxOrder i) =
      ![ ![0, 0, 0, 1, 0, -1, 1], ![0, 0, 0, -1, 1, 0, 0], ![-1, 0, 1, 1, 0, 0, 0],
         ![1, -1, 0, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 0, 0] ] i := by
  fin_cases i <;> (dsimp [a22IdxOrder]; first
    | exact a22Root_lorentz_one | exact a22Root_lorentz_zero | exact a22Root_affine
    | exact a22Root_finite_zero | exact a22Root_finite_one)

/-- Entrywise verification of the `5 × 5` Cartan matrix of `A₂^{(2)}`. -/
theorem a22CartanMatrix_eq (i j : Fin 5) :
    extCartanMatrix a2RootDatum 2 (a22IdxOrder i) (a22IdxOrder j) = a22CartanExpected i j := by
  rw [extCartanMatrix_apply, a22IdxOrder_root, a22IdxOrder_root]
  fin_cases i <;> fin_cases j <;>
    (dsimp [a22CartanExpected]; rw [lorentzDot_apply, Fin.sum_univ_three, Fin.sum_univ_two];
      dsimp; norm_num)

/-- Normalized Cartan formula `2 (α_i · α_j) / (α_j · α_j)` for `A₂^{(2)}`. -/
theorem a22CartanMatrix_div_eq (i j : Fin 5) :
    2 * lorentzDot 3 2 (extRoot a2RootDatum 2 (a22IdxOrder i))
        (extRoot a2RootDatum 2 (a22IdxOrder j)) /
      lorentzDot 3 2 (extRoot a2RootDatum 2 (a22IdxOrder j))
        (extRoot a2RootDatum 2 (a22IdxOrder j)) = a22CartanExpected i j := by
  have hdiag : lorentzDot 3 2 (extRoot a2RootDatum 2 (a22IdxOrder j))
      (extRoot a2RootDatum 2 (a22IdxOrder j)) = 2 := by
    rw [← extCartanMatrix_apply]; exact extCartanMatrix_diag a2RootDatum 2 (a22IdxOrder j)
  rw [hdiag, ← extCartanMatrix_apply, a22CartanMatrix_eq]; ring

/-! ### 3. Root-Lattice Vectors, Diophantine Equation, and Weyl Reflections -/

/-- General real linear combination `p α_{-2} + q α_{-1} + l α₀ + m α₁ + n α₂` in `ℝ^{3,2}`. -/
noncomputable def a22Vec (p q l m n : ℝ) : Fin 7 → ℝ :=
  p • extRoot a2RootDatum 2 (.lorentz 1) + q • extRoot a2RootDatum 2 (.lorentz 0) +
    l • extRoot a2RootDatum 2 .affine + m • extRoot a2RootDatum 2 (.finite 0) +
    n • extRoot a2RootDatum 2 (.finite 1)
theorem a22Vec_def (p q l m n : ℝ) : a22Vec p q l m n =
    p • extRoot a2RootDatum 2 (.lorentz 1) + q • extRoot a2RootDatum 2 (.lorentz 0) +
      l • extRoot a2RootDatum 2 .affine + m • extRoot a2RootDatum 2 (.finite 0) +
      n • extRoot a2RootDatum 2 (.finite 1) := by rw [a22Vec]
@[simp] theorem a22Vec_eq (p q l m n : ℝ) :
    a22Vec p q l m n = ![m - l, n - m, l - n, l - q + p, q, -p, p] := by
  rw [a22Vec_def, a22Root_lorentz_one, a22Root_lorentz_zero, a22Root_affine,
    a22Root_finite_zero, a22Root_finite_one]
  ext k; fin_cases k <;> (dsimp; ring)

/-- Integer root-lattice vector `p α_{-2} + q α_{-1} + l α₀ + m α₁ + n α₂` of `A₂^{(2)}`. -/
noncomputable def a22RootVec (p q l m n : ℤ) : Fin 7 → ℝ :=
  a22Vec (p : ℝ) (q : ℝ) (l : ℝ) (m : ℝ) (n : ℝ)
@[simp] theorem a22RootVec_apply (p q l m n : ℤ) :
    a22RootVec p q l m n = a22Vec (p : ℝ) (q : ℝ) (l : ℝ) (m : ℝ) (n : ℝ) := by rw [a22RootVec]
theorem a22RootVec_lorentz_one : a22RootVec 1 0 0 0 0 = extRoot a2RootDatum 2 (.lorentz 1) := by
  rw [a22RootVec_apply, a22Vec_eq, a22Root_lorentz_one]
  ext k; fin_cases k <;> (dsimp; norm_num)
theorem a22RootVec_lorentz_zero : a22RootVec 0 1 0 0 0 = extRoot a2RootDatum 2 (.lorentz 0) := by
  rw [a22RootVec_apply, a22Vec_eq, a22Root_lorentz_zero]
  ext k; fin_cases k <;> (dsimp; norm_num)
theorem a22RootVec_affine : a22RootVec 0 0 1 0 0 = extRoot a2RootDatum 2 .affine := by
  rw [a22RootVec_apply, a22Vec_eq, a22Root_affine]
  ext k; fin_cases k <;> (dsimp; norm_num)
theorem a22RootVec_finite_zero : a22RootVec 0 0 0 1 0 = extRoot a2RootDatum 2 (.finite 0) := by
  rw [a22RootVec_apply, a22Vec_eq, a22Root_finite_zero]
  ext k; fin_cases k <;> (dsimp; norm_num)
theorem a22RootVec_finite_one : a22RootVec 0 0 0 0 1 = extRoot a2RootDatum 2 (.finite 1) := by
  rw [a22RootVec_apply, a22Vec_eq, a22Root_finite_one]
  ext k; fin_cases k <;> (dsimp; norm_num)

/-- Explicit Lorentzian pairing `a22Vec p q l m n · Q`. -/
theorem a22Vec_dot_eq (p q l m n : ℝ) (Q : Fin 7 → ℝ) :
    lorentzDot 3 2 (a22Vec p q l m n) Q = p * (Q 6 - Q 5 - Q 4) + q * (Q 4 - Q 3) +
      l * (Q 2 - Q 0 - Q 4) + m * (Q 0 - Q 1) + n * (Q 1 - Q 2) := by
  rw [a22Vec_eq, lorentzDot_apply, Fin.sum_univ_three, Fin.sum_univ_two]; dsimp; ring

/-- Explicit Lorentzian pairing `a22RootVec p q l m n · Q`. -/
theorem a22RootVec_dot_eq (p q l m n : ℤ) (Q : Fin 7 → ℝ) :
    lorentzDot 3 2 (a22RootVec p q l m n) Q = (p : ℝ) * (Q 6 - Q 5 - Q 4) +
      (q : ℝ) * (Q 4 - Q 3) + (l : ℝ) * (Q 2 - Q 0 - Q 4) + (m : ℝ) * (Q 0 - Q 1) +
      (n : ℝ) * (Q 1 - Q 2) := by
  rw [a22RootVec_apply, a22Vec_dot_eq]

/-- Squared Lorentzian norm of `a22Vec p q l m n`. -/
theorem lorentzDot_a22Vec_self (p q l m n : ℝ) :
    lorentzDot 3 2 (a22Vec p q l m n) (a22Vec p q l m n) =
      2 * (l ^ 2 - l * (m + n + q) + m ^ 2 - m * n + n ^ 2 + p ^ 2 - p * q + q ^ 2) := by
  rw [a22Vec_dot_eq, a22Vec_eq]; dsimp; ring

/-- Root-length-2 Diophantine condition for `(p, q, l, m, n) ∈ ℤ⁵`. -/
def a22Diophantine (p q l m n : ℤ) : Prop :=
  l ^ 2 - l * (m + n + q) + m ^ 2 - m * n + n ^ 2 + p ^ 2 - p * q + q ^ 2 = 1
@[simp] theorem a22Diophantine_iff (p q l m n : ℤ) : a22Diophantine p q l m n ↔
    l ^ 2 - l * (m + n + q) + m ^ 2 - m * n + n ^ 2 + p ^ 2 - p * q + q ^ 2 = 1 := by
  rw [a22Diophantine]

/-- Equivalence `α · α = 2 ↔` the `A₂^{(2)}` Diophantine equation. -/
theorem lorentzDot_a22RootVec_self (p q l m n : ℤ) :
    lorentzDot 3 2 (a22RootVec p q l m n) (a22RootVec p q l m n) = 2 ↔
      a22Diophantine p q l m n := by
  rw [a22RootVec_apply, lorentzDot_a22Vec_self, a22Diophantine_iff]
  have hmul : (2 : ℝ) * ((l ^ 2 - l * (m + n + q) + m ^ 2 - m * n + n ^ 2 +
      p ^ 2 - p * q + q ^ 2 : ℤ) : ℝ) =
      2 * ((l : ℝ) ^ 2 - l * (m + n + q) + m ^ 2 - m * n + n ^ 2 + p ^ 2 - p * q + q ^ 2) := by
    push_cast; ring
  rw [← hmul]; nth_rw 2 [show (2 : ℝ) = 2 * ((1 : ℤ) : ℝ) by norm_num]
  exact ⟨fun h ↦ Int.cast_injective (mul_left_cancel₀ (by norm_num) h), fun h ↦ by rw [h]⟩

theorem extWeylRefl_negTwo_a22Vec (p q l m n : ℝ) :
    extWeylRefl a2RootDatum 2 (.lorentz 1) (a22Vec p q l m n) = a22Vec (q - p) q l m n := by
  rw [extWeylRefl_apply, lorentzDot_comm, a22Vec_dot_eq, a22Root_lorentz_one, a22Vec_eq,
    a22Vec_eq]; ext k; fin_cases k <;> (dsimp; ring)
theorem extWeylRefl_negOne_a22Vec (p q l m n : ℝ) :
    extWeylRefl a2RootDatum 2 (.lorentz 0) (a22Vec p q l m n) = a22Vec p (l + p - q) l m n := by
  rw [extWeylRefl_apply, lorentzDot_comm, a22Vec_dot_eq, a22Root_lorentz_zero, a22Vec_eq,
    a22Vec_eq]; ext k; fin_cases k <;> (dsimp; ring)
theorem extWeylRefl_zero_a22Vec (p q l m n : ℝ) :
    extWeylRefl a2RootDatum 2 .affine (a22Vec p q l m n) = a22Vec p q (q + m + n - l) m n := by
  rw [extWeylRefl_apply, lorentzDot_comm, a22Vec_dot_eq, a22Root_affine, a22Vec_eq, a22Vec_eq]
  ext k; fin_cases k <;> (dsimp; ring)
theorem extWeylRefl_one_a22Vec (p q l m n : ℝ) :
    extWeylRefl a2RootDatum 2 (.finite 0) (a22Vec p q l m n) = a22Vec p q l (l + n - m) n := by
  rw [extWeylRefl_apply, lorentzDot_comm, a22Vec_dot_eq, a22Root_finite_zero, a22Vec_eq,
    a22Vec_eq]; ext k; fin_cases k <;> (dsimp; ring)
theorem extWeylRefl_two_a22Vec (p q l m n : ℝ) :
    extWeylRefl a2RootDatum 2 (.finite 1) (a22Vec p q l m n) = a22Vec p q l m (l + m - n) := by
  rw [extWeylRefl_apply, lorentzDot_comm, a22Vec_dot_eq, a22Root_finite_one, a22Vec_eq,
    a22Vec_eq]; ext k; fin_cases k <;> (dsimp; ring)

theorem extWeylRefl_negTwo_a22RootVec (p q l m n : ℤ) :
    extWeylRefl a2RootDatum 2 (.lorentz 1) (a22RootVec p q l m n) =
      a22RootVec (q - p) q l m n := by
  rw [a22RootVec_apply, extWeylRefl_negTwo_a22Vec, a22RootVec_apply]; push_cast; rfl
theorem extWeylRefl_negOne_a22RootVec (p q l m n : ℤ) :
    extWeylRefl a2RootDatum 2 (.lorentz 0) (a22RootVec p q l m n) =
      a22RootVec p (l + p - q) l m n := by
  rw [a22RootVec_apply, extWeylRefl_negOne_a22Vec, a22RootVec_apply]; push_cast; rfl
theorem extWeylRefl_zero_a22RootVec (p q l m n : ℤ) :
    extWeylRefl a2RootDatum 2 .affine (a22RootVec p q l m n) =
      a22RootVec p q (q + m + n - l) m n := by
  rw [a22RootVec_apply, extWeylRefl_zero_a22Vec, a22RootVec_apply]; push_cast; rfl
theorem extWeylRefl_one_a22RootVec (p q l m n : ℤ) :
    extWeylRefl a2RootDatum 2 (.finite 0) (a22RootVec p q l m n) =
      a22RootVec p q l (l + n - m) n := by
  rw [a22RootVec_apply, extWeylRefl_one_a22Vec, a22RootVec_apply]; push_cast; rfl
theorem extWeylRefl_two_a22RootVec (p q l m n : ℤ) :
    extWeylRefl a2RootDatum 2 (.finite 1) (a22RootVec p q l m n) =
      a22RootVec p q l m (l + m - n) := by
  rw [a22RootVec_apply, extWeylRefl_two_a22Vec, a22RootVec_apply]; push_cast; rfl

/-- Simple reflection `σ_{-2}` (`p ↦ q - p`) preserves `a22Diophantine`. -/
theorem a22Diophantine_refl_negTwo (p q l m n : ℤ) :
    a22Diophantine (q - p) q l m n ↔ a22Diophantine p q l m n := by
  rw [← lorentzDot_a22RootVec_self, ← extWeylRefl_negTwo_a22RootVec,
    lorentzDot_extWeylRefl_extWeylRefl, lorentzDot_a22RootVec_self]
/-- Simple reflection `σ_{-1}` (`q ↦ l + p - q`) preserves `a22Diophantine`. -/
theorem a22Diophantine_refl_negOne (p q l m n : ℤ) :
    a22Diophantine p (l + p - q) l m n ↔ a22Diophantine p q l m n := by
  rw [← lorentzDot_a22RootVec_self, ← extWeylRefl_negOne_a22RootVec,
    lorentzDot_extWeylRefl_extWeylRefl, lorentzDot_a22RootVec_self]
/-- Simple reflection `σ₀` (`l ↦ q + m + n - l`) preserves `a22Diophantine`. -/
theorem a22Diophantine_refl_zero (p q l m n : ℤ) :
    a22Diophantine p q (q + m + n - l) m n ↔ a22Diophantine p q l m n := by
  rw [← lorentzDot_a22RootVec_self, ← extWeylRefl_zero_a22RootVec,
    lorentzDot_extWeylRefl_extWeylRefl, lorentzDot_a22RootVec_self]
/-- Simple reflection `σ₁` (`m ↦ l + n - m`) preserves `a22Diophantine`. -/
theorem a22Diophantine_refl_one (p q l m n : ℤ) :
    a22Diophantine p q l (l + n - m) n ↔ a22Diophantine p q l m n := by
  rw [← lorentzDot_a22RootVec_self, ← extWeylRefl_one_a22RootVec,
    lorentzDot_extWeylRefl_extWeylRefl, lorentzDot_a22RootVec_self]
/-- Simple reflection `σ₂` (`n ↦ l + m - n`) preserves `a22Diophantine`. -/
theorem a22Diophantine_refl_two (p q l m n : ℤ) :
    a22Diophantine p q l m (l + m - n) ↔ a22Diophantine p q l m n := by
  rw [← lorentzDot_a22RootVec_self, ← extWeylRefl_two_a22RootVec,
    lorentzDot_extWeylRefl_extWeylRefl, lorentzDot_a22RootVec_self]

/-! ### 4. Affine Coxeter Element, Integer Powers, and Closed Formula -/

/-- Affine Coxeter element `σ_a = σ₀ ∘ σ₁ ∘ σ₂` acting on `ℝ^{3,2}` (`Fin 7 → ℝ`). -/
noncomputable def sigmaAff : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) :=
  extWeylRefl a2RootDatum 2 .affine ∘ₗ extWeylRefl a2RootDatum 2 (.finite 0) ∘ₗ
    extWeylRefl a2RootDatum 2 (.finite 1)
theorem sigmaAff_def : sigmaAff = extWeylRefl a2RootDatum 2 .affine ∘ₗ
    extWeylRefl a2RootDatum 2 (.finite 0) ∘ₗ extWeylRefl a2RootDatum 2 (.finite 1) := by
  rw [sigmaAff]

/-- Inverse affine Coxeter element `σ_a⁻¹ = σ₂ ∘ σ₁ ∘ σ₀` acting on `ℝ^{3,2}`. -/
noncomputable def sigmaAffInv : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) :=
  extWeylRefl a2RootDatum 2 (.finite 1) ∘ₗ extWeylRefl a2RootDatum 2 (.finite 0) ∘ₗ
    extWeylRefl a2RootDatum 2 .affine
theorem sigmaAffInv_def : sigmaAffInv = extWeylRefl a2RootDatum 2 (.finite 1) ∘ₗ
    extWeylRefl a2RootDatum 2 (.finite 0) ∘ₗ extWeylRefl a2RootDatum 2 .affine := by
  rw [sigmaAffInv]

private lemma extWeylRefl_two_vec (x : Fin 7 → ℝ) :
    extWeylRefl a2RootDatum 2 (.finite 1) x = ![x 0, x 2, x 1, x 3, x 4, x 5, x 6] := by
  rw [extWeylRefl_apply, a22Root_finite_one, lorentzDot_apply, Fin.sum_univ_three,
    Fin.sum_univ_two]; ext k; fin_cases k <;> (dsimp; ring)

private lemma extWeylRefl_one_vec (x : Fin 7 → ℝ) :
    extWeylRefl a2RootDatum 2 (.finite 0) x = ![x 1, x 0, x 2, x 3, x 4, x 5, x 6] := by
  rw [extWeylRefl_apply, a22Root_finite_zero, lorentzDot_apply, Fin.sum_univ_three,
    Fin.sum_univ_two]; ext k; fin_cases k <;> (dsimp; ring)

private lemma extWeylRefl_zero_vec (x : Fin 7 → ℝ) :
    extWeylRefl a2RootDatum 2 .affine x =
      ![x 2 - x 4, x 1, x 0 + x 4, x 3 + x 0 - x 2 + x 4, x 4, x 5, x 6] := by
  rw [extWeylRefl_apply, a22Root_affine, lorentzDot_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  ext k; fin_cases k <;> (dsimp; ring)

/-- Explicit coordinate formula for `σ_a` on `Fin 7 → ℝ`. -/
theorem sigmaAff_apply_vec (x : Fin 7 → ℝ) :
    sigmaAff x = ![x 1 - x 4, x 0, x 2 + x 4, x 3 + x 2 - x 1 + x 4, x 4, x 5, x 6] := by
  rw [sigmaAff_def, LinearMap.comp_apply, LinearMap.comp_apply,
    extWeylRefl_two_vec, extWeylRefl_one_vec, extWeylRefl_zero_vec]
  ext k; fin_cases k <;> dsimp

/-- Explicit coordinate formula for `σ_a⁻¹` on `Fin 7 → ℝ`. -/
theorem sigmaAffInv_apply_vec (x : Fin 7 → ℝ) :
    sigmaAffInv x = ![x 1, x 0 + x 4, x 2 - x 4, x 3 + x 0 - x 2 + x 4, x 4, x 5, x 6] := by
  rw [sigmaAffInv_def, LinearMap.comp_apply, LinearMap.comp_apply,
    extWeylRefl_zero_vec, extWeylRefl_one_vec, extWeylRefl_two_vec]
  ext k; fin_cases k <;> dsimp

@[simp] theorem sigmaAff_comp_sigmaAffInv : sigmaAff ∘ₗ sigmaAffInv = LinearMap.id := by
  ext x k; dsimp; rw [sigmaAff_apply_vec, sigmaAffInv_apply_vec]
  fin_cases k <;> (dsimp; first | done | ring)
@[simp] theorem sigmaAffInv_comp_sigmaAff : sigmaAffInv ∘ₗ sigmaAff = LinearMap.id := by
  ext x k; dsimp; rw [sigmaAff_apply_vec, sigmaAffInv_apply_vec]
  fin_cases k <;> (dsimp; first | done | ring)
@[simp] theorem sigmaAff_apply_sigmaAffInv (x : Fin 7 → ℝ) : sigmaAff (sigmaAffInv x) = x :=
  DFunLike.congr_fun sigmaAff_comp_sigmaAffInv x
@[simp] theorem sigmaAffInv_apply_sigmaAff (x : Fin 7 → ℝ) : sigmaAffInv (sigmaAff x) = x :=
  DFunLike.congr_fun sigmaAffInv_comp_sigmaAff x

/-- Linear equivalence associated with `σ_a = σ₀ ∘ σ₁ ∘ σ₂`. -/
noncomputable def sigmaAffEquiv : (Fin 7 → ℝ) ≃ₗ[ℝ] (Fin 7 → ℝ) where
  toLinearMap := sigmaAff
  invFun := sigmaAffInv
  left_inv := sigmaAffInv_apply_sigmaAff
  right_inv := sigmaAff_apply_sigmaAffInv
theorem sigmaAff_eq_equiv (x : Fin 7 → ℝ) :
    sigmaAff x = sigmaAffEquiv x := by rw [sigmaAffEquiv]; rfl
theorem sigmaAffEquiv_toLinearMap : sigmaAffEquiv.toLinearMap = sigmaAff := by rw [sigmaAffEquiv]
@[simp] theorem sigmaAffEquiv_symm_apply (x : Fin 7 → ℝ) :
    sigmaAffEquiv.symm x = sigmaAffInv x := by rw [sigmaAffEquiv]; rfl

theorem sigmaAff_a22Vec (p q l m n : ℝ) :
    sigmaAff (a22Vec p q l m n) = a22Vec p q (q + 2 * l + m - 2 * n) (2 * l - n) (l + m - n) := by
  rw [sigmaAff_apply_vec, a22Vec_eq, a22Vec_eq]; ext k; fin_cases k <;> dsimp <;> ring
theorem sigmaAffInv_a22Vec (p q l m n : ℝ) :
    sigmaAffInv (a22Vec p q l m n) =
      a22Vec p q (q + m + n - l) (q + 2 * n - l) (2 * q - 2 * l + m + 2 * n) := by
  rw [sigmaAffInv_apply_vec, a22Vec_eq, a22Vec_eq]; ext k; fin_cases k <;> dsimp <;> ring

/-- Integer power `σ_a^k` (`k : ℤ`) of the affine Coxeter element. -/
noncomputable def sigmaAffPow : ℤ → (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ)
  | Int.ofNat n => sigmaAff ^ n
  | Int.negSucc n => sigmaAffInv ^ (n + 1)
@[simp] theorem sigmaAffPow_zero : sigmaAffPow 0 = LinearMap.id := by
  change sigmaAff ^ 0 = _; simp; rfl
@[simp] theorem sigmaAffPow_one : sigmaAffPow 1 = sigmaAff := by change sigmaAff ^ 1 = _; simp
@[simp] theorem sigmaAffPow_neg_one : sigmaAffPow (-1) = sigmaAffInv := by
  change sigmaAffInv ^ 1 = _; simp

private lemma end_mul_apply (f g : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ)) (x : Fin 7 → ℝ) :
    (f * g) x = f (g x) := rfl

theorem sigmaAffPow_nat (n : ℕ) (x : Fin 7 → ℝ) : sigmaAffPow (n : ℤ) x = sigmaAff^[n] x := by
  change (sigmaAff ^ n) x = sigmaAff^[n] x
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', end_mul_apply, Function.iterate_succ_apply', ih]

private lemma sigmaAffPow_negSucc_eq (n : ℕ) :
    sigmaAffPow (Int.negSucc n) = sigmaAffInv ^ (n + 1) := by rw [sigmaAffPow]

theorem sigmaAffPow_add_one (k : ℤ) (x : Fin 7 → ℝ) :
    sigmaAffPow (k + 1) x = sigmaAff (sigmaAffPow k x) := by
  cases k with
  | ofNat n =>
    change sigmaAffPow ((n + 1 : ℕ) : ℤ) x = sigmaAff (sigmaAffPow (n : ℤ) x)
    simp only [sigmaAffPow_nat, Function.iterate_succ_apply']
  | negSucc n =>
    cases n with
    | zero => simp
    | succ n =>
      have hneg : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [hneg, sigmaAffPow_negSucc_eq, sigmaAffPow_negSucc_eq]
      nth_rw 2 [pow_succ']; rw [end_mul_apply, sigmaAff_apply_sigmaAffInv]

theorem sigmaAffPow_sub_one (k : ℤ) (x : Fin 7 → ℝ) :
    sigmaAffPow (k - 1) x = sigmaAffInv (sigmaAffPow k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n =>
      change sigmaAffPow (((n + 1 : ℕ) : ℤ) - 1) x =
        sigmaAffInv (sigmaAffPow ((n + 1 : ℕ) : ℤ) x)
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
      simp only [sigmaAffPow_nat, Function.iterate_succ_apply', sigmaAffInv_apply_sigmaAff]
  | negSucc n =>
    have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [hsub, sigmaAffPow_negSucc_eq, sigmaAffPow_negSucc_eq, pow_succ', end_mul_apply]

/-- Multiplicative composition law `σ_a^(j + k) = σ_a^j ∘ σ_a^k` for all `j, k : ℤ`. -/
theorem sigmaAffPow_add (j k : ℤ) (x : Fin 7 → ℝ) :
    sigmaAffPow (j + k) x = sigmaAffPow j (sigmaAffPow k x) := by
  induction j using Int.induction_on generalizing x with
  | zero => simp
  | succ _ ih =>
    rw [add_assoc, add_comm 1 k, ← add_assoc, sigmaAffPow_add_one, ih, sigmaAffPow_add_one]
  | pred _ ih =>
    rw [sub_eq_add_neg, add_assoc, add_comm (-1) k, ← add_assoc, ← sub_eq_add_neg,
      sigmaAffPow_sub_one, ih, ← sub_eq_add_neg, sigmaAffPow_sub_one]

/-- Subtraction law `σ_a^(j - k) = σ_a^j ∘ σ_a^(-k)` for all `j, k : ℤ`. -/
theorem sigmaAffPow_sub (j k : ℤ) (x : Fin 7 → ℝ) :
    sigmaAffPow (j - k) x = sigmaAffPow j (sigmaAffPow (-k) x) := by
  rw [sub_eq_add_neg, sigmaAffPow_add]

/-- Inverse law `σ_a^(-k) (σ_a^k x) = x` for all `k : ℤ`. -/
@[simp] theorem sigmaAffPow_neg (k : ℤ) (x : Fin 7 → ℝ) :
    sigmaAffPow (-k) (sigmaAffPow k x) = x := by
  rw [← sigmaAffPow_add, neg_add_cancel, sigmaAffPow_zero, LinearMap.id_apply]

/-- All integer powers `σ_a^k` preserve `lorentzDot 3 2`. -/
theorem lorentzDot_sigmaAffPow (k : ℤ) (x y : Fin 7 → ℝ) :
    lorentzDot 3 2 (sigmaAffPow k x) (sigmaAffPow k y) = lorentzDot 3 2 x y := by
  have h1 : ∀ v w : Fin 7 → ℝ, lorentzDot 3 2 (sigmaAff v) (sigmaAff w) = lorentzDot 3 2 v w := by
    intro v w
    rw [sigmaAff_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, lorentzDot_extWeylRefl_extWeylRefl,
      lorentzDot_extWeylRefl_extWeylRefl, lorentzDot_extWeylRefl_extWeylRefl]
  have h1inv : ∀ v w : Fin 7 → ℝ,
      lorentzDot 3 2 (sigmaAffInv v) (sigmaAffInv w) = lorentzDot 3 2 v w := fun v w ↦ by
    rw [← h1 (sigmaAffInv v) (sigmaAffInv w), sigmaAff_apply_sigmaAffInv,
      sigmaAff_apply_sigmaAffInv]
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [sigmaAffPow_add_one, sigmaAffPow_add_one, h1, ih]
  | pred _ ih => rw [sigmaAffPow_sub_one, sigmaAffPow_sub_one, h1inv, ih]

/-- Closed-form action of `σ_a^k` on `a22Vec p q l m n` for all `k : ℤ`. -/
theorem sigmaAffPow_a22Vec (p q l m n : ℝ) (k : ℤ) :
    sigmaAffPow k (a22Vec p q l m n) = a22Vec p q
      ((1 / 8 : ℝ) * (6 * (k : ℝ) ^ 2 + 1) * q + (1 / 4 : ℝ) * (6 * (k : ℝ) + 3) * l -
        (1 / 4 : ℝ) * (6 * (k : ℝ) + 1) * n + m / 2 +
        (-1 : ℝ) ^ k * ((2 * l - 4 * m + 2 * n - q) / 8))
      ((1 / 8 : ℝ) * (6 * (k : ℝ) ^ 2 - 4 * (k : ℝ) - 1) * q +
        (1 / 4 : ℝ) * (6 * (k : ℝ) + 1) * l - (1 / 4 : ℝ) * (6 * (k : ℝ) - 1) * n + m / 2 -
        (-1 : ℝ) ^ k * ((2 * l - 4 * m + 2 * n - q) / 8))
      ((1 / 8 : ℝ) * (6 * (k : ℝ) ^ 2 - 8 * (k : ℝ) + 1) * q +
        (1 / 4 : ℝ) * (6 * (k : ℝ) - 1) * l - (1 / 4 : ℝ) * (6 * (k : ℝ) - 3) * n + m / 2 +
        (-1 : ℝ) ^ k * ((2 * l - 4 * m + 2 * n - q) / 8)) := by
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  induction k using Int.induction_on with
  | zero =>
    simp only [sigmaAffPow_zero, LinearMap.id_apply, Int.cast_zero, zpow_zero]; congr 1 <;> ring
  | succ _ ih =>
    rw [sigmaAffPow_add_one, ih, sigmaAff_a22Vec, zpow_add_one₀ hm1]; push_cast; congr 1 <;> ring
  | pred _ ih =>
    rw [sigmaAffPow_sub_one, ih, sigmaAffInv_a22Vec, zpow_sub_one₀ hm1, inv_neg, inv_one]
    push_cast; congr 1 <;> ring

/-- Closed-form expansion of `σ_a^k(α)` for all `k : ℤ` and `α = a22RootVec p q l m n`. -/
theorem sigmaAffPow_apply (p q l m n : ℤ) (k : ℤ) :
    sigmaAffPow k (a22RootVec p q l m n) =
      (p : ℝ) • extRoot a2RootDatum 2 (.lorentz 1) +
        (q : ℝ) • extRoot a2RootDatum 2 (.lorentz 0) +
        ((1 / 8 : ℝ) * (6 * (k : ℝ) ^ 2 + 1) * (q : ℝ) +
          (1 / 4 : ℝ) * (6 * (k : ℝ) + 3) * (l : ℝ) -
          (1 / 4 : ℝ) * (6 * (k : ℝ) + 1) * (n : ℝ) + (m : ℝ) / 2 +
          (-1 : ℝ) ^ k * ((2 * (l : ℝ) - 4 * (m : ℝ) + 2 * (n : ℝ) - (q : ℝ)) / 8)) •
            extRoot a2RootDatum 2 .affine +
        ((1 / 8 : ℝ) * (6 * (k : ℝ) ^ 2 - 4 * (k : ℝ) - 1) * (q : ℝ) +
          (1 / 4 : ℝ) * (6 * (k : ℝ) + 1) * (l : ℝ) -
          (1 / 4 : ℝ) * (6 * (k : ℝ) - 1) * (n : ℝ) + (m : ℝ) / 2 -
          (-1 : ℝ) ^ k * ((2 * (l : ℝ) - 4 * (m : ℝ) + 2 * (n : ℝ) - (q : ℝ)) / 8)) •
            extRoot a2RootDatum 2 (.finite 0) +
        ((1 / 8 : ℝ) * (6 * (k : ℝ) ^ 2 - 8 * (k : ℝ) + 1) * (q : ℝ) +
          (1 / 4 : ℝ) * (6 * (k : ℝ) - 1) * (l : ℝ) -
          (1 / 4 : ℝ) * (6 * (k : ℝ) - 3) * (n : ℝ) + (m : ℝ) / 2 +
          (-1 : ℝ) ^ k * ((2 * (l : ℝ) - 4 * (m : ℝ) + 2 * (n : ℝ) - (q : ℝ)) / 8)) •
            extRoot a2RootDatum 2 (.finite 1) := by
  rw [a22RootVec_apply, sigmaAffPow_a22Vec, a22Vec_def]

private def sigmaAffSignInt (k : ℤ) : ℤ := if Even k then 1 else -1

private lemma sigmaAffSignInt_cast (k : ℤ) : ((sigmaAffSignInt k : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
  rw [sigmaAffSignInt]
  have h2 : ((-1 : ℝ) ^ (2 : ℤ)) = 1 := by norm_num
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩ <;> [
    (have hk : k = 2 * t := by omega
     rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨t, ht⟩)), hk, zpow_mul, h2, one_zpow]);
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((Int.not_even_iff_odd.mpr ⟨t, ht⟩) h)), ht,
      zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul, h2, one_zpow]] <;> norm_num

private def sigmaAffNum0 (q l m n k : ℤ) : ℤ :=
  (6 * k ^ 2 + 1) * q + 2 * (6 * k + 3) * l - 2 * (6 * k + 1) * n + 4 * m +
    sigmaAffSignInt k * (2 * l - 4 * m + 2 * n - q)
private def sigmaAffNum1 (q l m n k : ℤ) : ℤ :=
  (6 * k ^ 2 - 4 * k - 1) * q + 2 * (6 * k + 1) * l - 2 * (6 * k - 1) * n + 4 * m -
    sigmaAffSignInt k * (2 * l - 4 * m + 2 * n - q)
private def sigmaAffNum2 (q l m n k : ℤ) : ℤ :=
  (6 * k ^ 2 - 8 * k + 1) * q + 2 * (6 * k - 1) * l - 2 * (6 * k - 3) * n + 4 * m +
    sigmaAffSignInt k * (2 * l - 4 * m + 2 * n - q)

private lemma eight_dvd_sigmaAffNums (q l m n k : ℤ) :
    8 ∣ sigmaAffNum0 q l m n k ∧ 8 ∣ sigmaAffNum1 q l m n k ∧
      8 ∣ sigmaAffNum2 q l m n k := by
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hs : sigmaAffSignInt k = 1 := by
      rw [sigmaAffSignInt]; exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨t, ht⟩))
    have hk : k = 2 * t := by omega
    rw [sigmaAffNum0, sigmaAffNum1, sigmaAffNum2, hs, hk]
    refine ⟨⟨3 * t ^ 2 * q + 3 * t * l + l - 3 * t * n, ?_⟩,
      ⟨3 * t ^ 2 * q - t * q + 3 * t * l - 3 * t * n + m, ?_⟩,
      ⟨3 * t ^ 2 * q - 2 * t * q + 3 * t * l - 3 * t * n + n, ?_⟩⟩ <;> ring
  · have hs : sigmaAffSignInt k = -1 := by
      rw [sigmaAffSignInt]
      exact ite_eq_right_iff.mpr (fun h ↦ False.elim ((Int.not_even_iff_odd.mpr ⟨t, ht⟩) h))
    rw [sigmaAffNum0, sigmaAffNum1, sigmaAffNum2, hs, ht]
    refine ⟨⟨(3 * t ^ 2 + 3 * t + 1) * q + (3 * t + 2) * l - (3 * t + 2) * n + m, ?_⟩,
      ⟨(3 * t ^ 2 + 2 * t) * q + (3 * t + 2) * l - (3 * t + 1) * n, ?_⟩,
      ⟨(3 * t ^ 2 + t) * q + (3 * t + 1) * l - (3 * t + 1) * n + m, ?_⟩⟩ <;> ring

private lemma int_div_eight_cast (num z : ℤ) (hz : num = 8 * z) :
    ((num / 8 : ℤ) : ℝ) = (num : ℝ) / 8 := by
  rw [hz, Int.mul_ediv_cancel_left _ (by decide)]; push_cast; ring

/-- Integer `α₀`-coefficient of `σ_a^k(a22RootVec p q l m n)`. -/
def sigmaAffInt0 (q l m n k : ℤ) : ℤ := sigmaAffNum0 q l m n k / 8
/-- Integer `α₁`-coefficient of `σ_a^k(a22RootVec p q l m n)`. -/
def sigmaAffInt1 (q l m n k : ℤ) : ℤ := sigmaAffNum1 q l m n k / 8
/-- Integer `α₂`-coefficient of `σ_a^k(a22RootVec p q l m n)`. -/
def sigmaAffInt2 (q l m n k : ℤ) : ℤ := sigmaAffNum2 q l m n k / 8

/-- Integrality of `σ_a^k` coefficients: for `(p, q, l, m, n) ∈ ℤ⁵`, `σ_a^k` maps
`a22RootVec p q l m n` into the integer root lattice `a22RootVec p q l' m' n'`. -/
theorem sigmaAffPow_a22RootVec (p q l m n k : ℤ) :
    sigmaAffPow k (a22RootVec p q l m n) =
      a22RootVec p q (sigmaAffInt0 q l m n k) (sigmaAffInt1 q l m n k)
        (sigmaAffInt2 q l m n k) := by
  rcases eight_dvd_sigmaAffNums q l m n k with ⟨⟨z0, hz0⟩, ⟨z1, hz1⟩, ⟨z2, hz2⟩⟩
  rw [a22RootVec_apply, a22RootVec_apply, sigmaAffPow_a22Vec, sigmaAffInt0, sigmaAffInt1,
    sigmaAffInt2, int_div_eight_cast _ z0 hz0, int_div_eight_cast _ z1 hz1,
    int_div_eight_cast _ z2 hz2, sigmaAffNum0, sigmaAffNum1, sigmaAffNum2]
  push_cast; rw [sigmaAffSignInt_cast]; congr 1 <;> ring

/-- `σ_a^k` preserves the `A₂^{(2)}` Diophantine equation on the integer root lattice. -/
theorem a22Diophantine_sigmaAffPow (p q l m n k : ℤ) :
    a22Diophantine p q (sigmaAffInt0 q l m n k) (sigmaAffInt1 q l m n k)
        (sigmaAffInt2 q l m n k) ↔ a22Diophantine p q l m n := by
  rw [← lorentzDot_a22RootVec_self, ← sigmaAffPow_a22RootVec, lorentzDot_sigmaAffPow,
    lorentzDot_a22RootVec_self]

/-- Closed-form specialization of `σ_a^k` at `α₂ = extRoot a2RootDatum 2 (.finite 1)`. -/
theorem sigmaAffPow_alpha2 (k : ℤ) :
    sigmaAffPow k (extRoot a2RootDatum 2 (.finite 1)) =
      ((-6 * (k : ℝ) - 1 + (-1 : ℝ) ^ k) / 4) • extRoot a2RootDatum 2 .affine +
        ((-6 * (k : ℝ) + 1 - (-1 : ℝ) ^ k) / 4) • extRoot a2RootDatum 2 (.finite 0) +
        ((-6 * (k : ℝ) + 3 + (-1 : ℝ) ^ k) / 4) • extRoot a2RootDatum 2 (.finite 1) := by
  nth_rw 1 [← a22RootVec_finite_one]; rw [sigmaAffPow_apply]
  simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_add, add_zero, zero_div,
    sub_zero, zero_smul]
  congr 3 <;> ring

/-- Coordinate vector of `σ_a^k(α₂)` in `ℝ^{3,2}` (`Fin 7 → ℝ`). -/
theorem sigmaAffPow_alpha2_vec (k : ℤ) :
    sigmaAffPow k (extRoot a2RootDatum 2 (.finite 1)) =
      ![-(((-1 : ℝ) ^ k - 1) / 2), ((-1 : ℝ) ^ k + 1) / 2, -1,
        (-6 * (k : ℝ) + (-1 : ℝ) ^ k - 1) / 4, 0, 0, 0] := by
  rw [sigmaAffPow_alpha2, a22Root_affine, a22Root_finite_zero, a22Root_finite_one]
  ext i; fin_cases i <;> (dsimp; ring)

/-- Exact Lorentzian pairing `σ_a^k(α₂) · Q` matching the `V₂(q)` denominator up to overall `-1`
sign inside the square. -/
theorem lorentzDot_sigmaAffPow_alpha2 (k : ℤ) (Q : Fin 7 → ℝ) :
    lorentzDot 3 2 (sigmaAffPow k (extRoot a2RootDatum 2 (.finite 1))) Q =
      -(2 * ((-1 : ℝ) ^ k - 1) * Q 0 - 2 * ((-1 : ℝ) ^ k + 1) * Q 1 +
        (-6 * (k : ℝ) + (-1 : ℝ) ^ k - 1) * Q 4 + 4 * Q 2) / 4 := by
  rw [sigmaAffPow_alpha2_vec, lorentzDot_apply, Fin.sum_univ_three, Fin.sum_univ_two]; dsimp; ring

/-- Squared pairing `(σ_a^k(α₂) · Q)^2` matching the `16 / {...}^2` integrand of `V₂(q)`. -/
theorem lorentzDot_sigmaAffPow_alpha2_sq (k : ℤ) (Q : Fin 7 → ℝ) :
    (lorentzDot 3 2 (sigmaAffPow k (extRoot a2RootDatum 2 (.finite 1))) Q) ^ 2 =
      (2 * ((-1 : ℝ) ^ k - 1) * Q 0 - 2 * ((-1 : ℝ) ^ k + 1) * Q 1 +
        (-6 * (k : ℝ) + (-1 : ℝ) ^ k - 1) * Q 4 + 4 * Q 2) ^ 2 / 16 := by
  rw [lorentzDot_sigmaAffPow_alpha2]; ring

/-! ### 5. Complete Affine `A₂^{(0)}` Diophantine Classification (`p = q = 0`) -/

/-- Affine `A₂^{(0)}` Diophantine condition (`p = q = 0`). -/
def affineDiophantine (l m n : ℤ) : Prop := l ^ 2 - l * (m + n) + m ^ 2 - m * n + n ^ 2 = 1
@[simp] theorem affineDiophantine_apply (l m n : ℤ) :
    affineDiophantine l m n ↔ l ^ 2 - l * (m + n) + m ^ 2 - m * n + n ^ 2 = 1 := by
  rw [affineDiophantine]
theorem a22Diophantine_zero_zero_iff (l m n : ℤ) :
    a22Diophantine 0 0 l m n ↔ affineDiophantine l m n := by
  simp [a22Diophantine_iff, affineDiophantine_apply]

/-- Sum-of-squares reformulation of `affineDiophantine`. -/
theorem affineDiophantine_iff_sum_sq (l m n : ℤ) :
    affineDiophantine l m n ↔ (l - m) ^ 2 + (l - n) ^ 2 + (m - n) ^ 2 = 2 := by
  rw [affineDiophantine_apply]
  have hid : (l - m) ^ 2 + (l - n) ^ 2 + (m - n) ^ 2 =
      2 * (l ^ 2 - l * (m + n) + m ^ 2 - m * n + n ^ 2) := by ring
  rw [hid]; omega

/-- Complete classification of integer solutions `(l, m, n)` to the affine `A₂^{(0)}`
Diophantine equation. -/
theorem affineDiophantine_iff (l m n : ℤ) :
    affineDiophantine l m n ↔
      (m - l, n - l) ∈
        ({(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)) := by
  rw [affineDiophantine_iff_sum_sq]
  have hid : (l - m) ^ 2 + (l - n) ^ 2 + (m - n) ^ 2 =
      (m - l) ^ 2 + (n - l) ^ 2 + ((m - l) - (n - l)) ^ 2 := by ring
  rw [hid]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have ⟨h1a, h1b⟩ : -1 ≤ m - l ∧ m - l ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (n - l), sq_nonneg ((m - l) - (n - l))],
       by nlinarith [sq_nonneg (n - l), sq_nonneg ((m - l) - (n - l))]⟩
    have ⟨h2a, h2b⟩ : -1 ≤ n - l ∧ n - l ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (m - l), sq_nonneg ((m - l) - (n - l))],
       by nlinarith [sq_nonneg (m - l), sq_nonneg ((m - l) - (n - l))]⟩
    interval_cases m - l <;> interval_cases n - l <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      rw [h1, h2] <;> norm_num

/-- Disjunctive form of `affineDiophantine_iff`. -/
theorem affineDiophantine_iff_cases (l m n : ℤ) :
    affineDiophantine l m n ↔
      (m - l = 1 ∧ n - l = 0) ∨ (m - l = 0 ∧ n - l = 1) ∨
        (m - l = 1 ∧ n - l = 1) ∨ (m - l = -1 ∧ n - l = 0) ∨
        (m - l = 0 ∧ n - l = -1) ∨ (m - l = -1 ∧ n - l = -1) := by
  rw [affineDiophantine_iff]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

/-- Decomposition of an affine `A₂^{(0)}` vector `l α₀ + m α₁ + n α₂` along the null shift
`k₁` and the finite `A₂` roots `α₁, α₂`. -/
theorem a22RootVec_zero_zero_eq (l m n : ℤ) :
    a22RootVec 0 0 l m n =
      (l : ℝ) • nullK 3 2 0 + ((m - l : ℤ) : ℝ) • extRoot a2RootDatum 2 (.finite 0) +
        ((n - l : ℤ) : ℝ) • extRoot a2RootDatum 2 (.finite 1) := by
  rw [a22RootVec_apply, a22Vec_eq, a22Root_finite_zero, a22Root_finite_one]
  ext k; fin_cases k <;> (dsimp; rw [nullK_apply]; simp)

/-- Lorentzian pairing `a22RootVec 0 0 l m n · Q` along the affine null shift and finite `A₂`
roots. -/
theorem lorentzDot_a22RootVec_zero_zero (l m n : ℤ) (Q : Fin 7 → ℝ) :
    lorentzDot 3 2 (a22RootVec 0 0 l m n) Q = -((l : ℝ) * Q 4) +
      ((m - l : ℤ) : ℝ) * (Q 0 - Q 1) + ((n - l : ℤ) : ℝ) * (Q 1 - Q 2) := by
  rw [a22RootVec_dot_eq]; push_cast; ring

end Papers.arxiv_2409_19161
