module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Core Definitions for the Two Down-Spin Sector of the Massive XXZ Spin Chain

This module establishes the canonical mathematical objects of Imoto and Deguchi
(`arXiv:2409.05362v1`), Sections 1–2 and Appendix B:

- The spin-$1/2$ periodic XXZ Hamiltonian `xxzHamiltonian` on `QuantumInformation.QubitSpace N`,
  the $M$-down-spin invariant subspace `downSpinSector`, and its dimension $\binom{N}{M}$.
- The complex multiplicative Bethe ansatz equations (`SatisfiesMultBAE`, eq. `(2)`) and the
  real logarithmic Bethe ansatz equations with Gauss's floor symbol (`SatisfiesLogBAE1`,
  `SatisfiesLogBAE2`, `SatisfiesLogBAE`, eqs. `(5)`–`(6)`), together with the parity condition
  `IsValidBQN` (eq. `(4)`), the bridge `satisfiesMultBAE_of_satisfiesLogBAE`, boundary and
  singular solutions, and the Appendix B sign-flip symmetry `satisfiesLogBAE_neg`.
- Shared Part I and Part II functions: the phase function `phaseA`, the second-rapidity tangent
  `mu2Tan` and rapidity `mu2`, the difference function `diffP`, the height function `heightFn`
  (and general-parity `generalMu2`/`generalHeightFn`), the midpoint `lambdaStar`, the real
  counting function `countingW`, the critical threshold `critThreshold`, and the stable/unstable
  regime predicates `IsStableRegime` and `IsUnstableRegime`.
-/

public section

namespace Papers.arxiv_2409_05362

open QuantumInformation

/-! ## Section 1: XXZ Hamiltonian and the $M$ Down-Spin Sector -/

/-- Periodic successor index $(j + 1) \bmod N$ on a chain of length $N$. -/
def nextSite {N : ℕ} (j : Fin N) : Fin N :=
  ⟨(j.val + 1) % N, Nat.mod_lt _ j.pos⟩

/-- Definitional formula for `nextSite`. -/
lemma nextSite_def {N : ℕ} (j : Fin N) :
    nextSite j = ⟨(j.val + 1) % N, Nat.mod_lt _ j.pos⟩ := by
  rfl

/-- Value of `nextSite j`. -/
@[simp]
lemma nextSite_val {N : ℕ} (j : Fin N) :
    (nextSite j).val = (j.val + 1) % N := by
  rfl

/-- Nearest-neighbor bond interaction on sites $j$ and $j+1 \pmod N$ of the spin-$1/2$ XXZ chain:
$\sigma_j^x \sigma_{j+1}^x + \sigma_j^y \sigma_{j+1}^y + \Delta(\sigma_j^z \sigma_{j+1}^z - 1)$. -/
noncomputable def xxzBondOp {N : ℕ} (Δ : ℝ) (j : Fin N) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  pauliXOp j ∘ₗ pauliXOp (nextSite j) +
  pauliYOp j ∘ₗ pauliYOp (nextSite j) +
  (Δ : ℂ) • (pauliZOp j ∘ₗ pauliZOp (nextSite j) - LinearMap.id)

/-- Definitional expansion of `xxzBondOp`. -/
lemma xxzBondOp_def {N : ℕ} (Δ : ℝ) (j : Fin N) :
    xxzBondOp Δ j =
      pauliXOp j ∘ₗ pauliXOp (nextSite j) +
      pauliYOp j ∘ₗ pauliYOp (nextSite j) +
      (Δ : ℂ) • (pauliZOp j ∘ₗ pauliZOp (nextSite j) - LinearMap.id) := by
  rfl

/-- The periodic spin-$1/2$ XXZ Hamiltonian (Section 1, eq. `(1)`):
$$H_{\mathrm{XXZ}} = \frac{1}{4}\sum_{j=1}^{N}\bigl(\sigma_j^x\sigma_{j+1}^x
  + \sigma_j^y\sigma_{j+1}^y + \Delta(\sigma_j^z\sigma_{j+1}^z - \mathbf{1})\bigr).$$ -/
noncomputable def xxzHamiltonian (N : ℕ) (Δ : ℝ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ((1 / 4 : ℝ) : ℂ) • ∑ j : Fin N, xxzBondOp Δ j

/-- Definitional expansion of `xxzHamiltonian`. -/
lemma xxzHamiltonian_def (N : ℕ) (Δ : ℝ) :
    xxzHamiltonian N Δ = ((1 / 4 : ℝ) : ℂ) • ∑ j : Fin N, xxzBondOp Δ j := by
  rfl

/-- Number of down-spins (`true` bits, spin eigenvalue $-1$) in a computational basis bitstring. -/
def downSpinCount {N : ℕ} (x : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ x i = true).card

/-- Definitional expansion of `downSpinCount`. -/
lemma downSpinCount_def {N : ℕ} (x : Fin N → Bool) :
    downSpinCount x = (Finset.univ.filter fun i : Fin N ↦ x i = true).card := by
  rfl

/-- The $M$-down-spin sector of `QubitSpace N`: states supported on basis configurations with
exactly $M$ down-spins. -/
def downSpinSector (N M : ℕ) : Submodule ℂ (QubitSpace N) where
  carrier := {ψ : QubitSpace N | ∀ x : Fin N → Bool, downSpinCount x ≠ M → ψ.ofLp x = 0}
  add_mem' {ψ φ} hψ hφ x hx := by
    simp [hψ x hx, hφ x hx]
  zero_mem' x _ := by
    simp
  smul_mem' c {ψ} hψ x hx := by
    simp [hψ x hx]

/-- Membership characterization for `downSpinSector`. -/
@[simp]
lemma mem_downSpinSector_iff {N M : ℕ} {ψ : QubitSpace N} :
    ψ ∈ downSpinSector N M ↔ ∀ x : Fin N → Bool, downSpinCount x ≠ M → ψ.ofLp x = 0 := by
  rfl

private lemma downSpinCount_bitFlip_pair {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (x : Fin N → Bool) (hdiff : x i ≠ x j) :
    downSpinCount (bitFlip i (bitFlip j x)) = downSpinCount x := by
  unfold downSpinCount
  let e : Equiv.Perm (Fin N) := Equiv.swap i j
  apply Finset.card_bij (fun k _ ↦ e k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_cases hki : k = i
    · rw [hki] at hk ⊢
      simp only [e, Equiv.swap_apply_left]
      have h1 : bitFlip i (bitFlip j x) i = !x i := by
        rw [bitFlip_same, bitFlip_ne x hij]
      rw [h1] at hk
      cases hxi : x i <;> cases hxj : x j <;> simp_all
    · by_cases hkj : k = j
      · rw [hkj] at hk ⊢
        simp only [e, Equiv.swap_apply_right]
        have h1 : bitFlip i (bitFlip j x) j = !x j := by
          rw [bitFlip_ne _ hij.symm, bitFlip_same]
        rw [h1] at hk
        cases hxi : x i <;> cases hxj : x j <;> simp_all
      · have hek : e k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
        rw [hek]
        have h1 : bitFlip i (bitFlip j x) k = x k := by
          rw [bitFlip_ne _ hki, bitFlip_ne _ hkj]
        rwa [h1] at hk
  · intro k₁ _ k₂ _ h
    exact e.injective h
  · intro k hk
    refine ⟨e k, ?_, e.apply_symm_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_cases hki : k = i
    · rw [hki] at hk ⊢
      simp only [e, Equiv.swap_apply_left]
      have h1 : bitFlip i (bitFlip j x) j = !x j := by
        rw [bitFlip_ne _ hij.symm, bitFlip_same]
      rw [h1]
      cases hxi : x i <;> cases hxj : x j <;> simp_all
    · by_cases hkj : k = j
      · rw [hkj] at hk ⊢
        simp only [e, Equiv.swap_apply_right]
        have h1 : bitFlip i (bitFlip j x) i = !x i := by
          rw [bitFlip_same, bitFlip_ne x hij]
        rw [h1]
        cases hxi : x i <;> cases hxj : x j <;> simp_all
      · have hek : e k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
        rw [hek]
        have h1 : bitFlip i (bitFlip j x) k = x k := by
          rw [bitFlip_ne _ hki, bitFlip_ne _ hkj]
        rwa [h1]

/-- For $N \ge 2$, each XXZ bond operator maps the $M$-down-spin sector into itself. -/
theorem xxzBondOp_mem_downSpinSector {N M : ℕ} (hN : 2 ≤ N) (Δ : ℝ) (j : Fin N)
    {ψ : QubitSpace N} (hψ : ψ ∈ downSpinSector N M) :
    xxzBondOp Δ j ψ ∈ downSpinSector N M := by
  rw [mem_downSpinSector_iff] at hψ ⊢
  intro x hx
  have hjne : j ≠ nextSite j := by
    intro heq
    have hval : j.val = (j.val + 1) % N := congr_arg Fin.val heq
    have hlt : j.val < N := j.isLt
    by_cases hlast : j.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have hEq : j.val + 1 = N := by omega
      rw [hEq, Nat.mod_self] at hval; omega
  have hXY : ((pauliXOp j ∘ₗ pauliXOp (nextSite j) +
      pauliYOp j ∘ₗ pauliYOp (nextSite j)) ψ).ofLp x =
      (1 - (bitSpin (x j) : ℂ) * (bitSpin (x (nextSite j)) : ℂ)) *
      ψ.ofLp (bitFlip (nextSite j) (bitFlip j x)) := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, PiLp.add_apply,
      pauliXOp_apply, pauliYOp_apply]
    have hbf : bitFlip j x (nextSite j) = x (nextSite j) := bitFlip_ne x hjne.symm
    rw [hbf]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hflip_comm : bitFlip (nextSite j) (bitFlip j x) = bitFlip j (bitFlip (nextSite j) x) := by
    funext k
    by_cases hk1 : k = j
    · subst hk1; rw [bitFlip_ne _ hjne, bitFlip_same, bitFlip_same, bitFlip_ne _ hjne]
    · by_cases hk2 : k = nextSite j
      · subst hk2; rw [bitFlip_same, bitFlip_ne _ hjne.symm, bitFlip_ne _ hjne.symm, bitFlip_same]
      · rw [bitFlip_ne _ hk2, bitFlip_ne _ hk1, bitFlip_ne _ hk1, bitFlip_ne _ hk2]
  have hXY_zero : ((pauliXOp j ∘ₗ pauliXOp (nextSite j) +
      pauliYOp j ∘ₗ pauliYOp (nextSite j)) ψ).ofLp x = 0 := by
    rw [hXY]
    by_cases hsame : x j = x (nextSite j)
    · rw [hsame]
      cases x (nextSite j) <;> simp
    · rw [hflip_comm, hψ _ (by rwa [downSpinCount_bitFlip_pair hjne x hsame]), mul_zero]
  rw [xxzBondOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, pauliZOp_apply]
  have h1 : (pauliXOp j (pauliXOp (nextSite j) ψ)).ofLp x +
      (pauliYOp j (pauliYOp (nextSite j) ψ)).ofLp x = 0 := by
    simpa [LinearMap.add_apply, LinearMap.comp_apply, PiLp.add_apply] using hXY_zero
  rw [h1, hψ x hx]
  simp

/-- For $N \ge 2$, the XXZ Hamiltonian preserves the $M$-down-spin sector. -/
theorem xxzHamiltonian_mem_downSpinSector {N M : ℕ} (hN : 2 ≤ N) (Δ : ℝ)
    {ψ : QubitSpace N} (hψ : ψ ∈ downSpinSector N M) :
    xxzHamiltonian N Δ ψ ∈ downSpinSector N M := by
  rw [xxzHamiltonian_def, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ ↦ xxzBondOp_mem_downSpinSector hN Δ j hψ

/-- The number of computational basis bitstrings in the $M$-down-spin sector equals
$\binom{N}{M}$. -/
theorem card_downSpinBitstrings (N M : ℕ) :
    (Finset.univ.filter fun x : Fin N → Bool ↦ downSpinCount x = M).card = N.choose M := by
  let S := Finset.univ.filter fun x : Fin N → Bool ↦ downSpinCount x = M
  let T := (Finset.univ : Finset (Fin N)).powersetCard M
  have hcard : S.card = T.card := by
    apply Finset.card_bij (fun x _ ↦ Finset.univ.filter fun i : Fin N ↦ x i = true)
    · intro x hx
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      funext i
      have hi : i ∈ Finset.univ.filter (fun j ↦ x₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j ↦ x₂ j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro A hA
      simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
      refine ⟨fun i ↦ decide (i ∈ A), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, downSpinCount_def]
        have hfilt : (Finset.univ.filter fun i : Fin N ↦ decide (i ∈ A) = true) = A := by
          ext i
          simp
        rw [hfilt, hA]
      · ext i
        simp
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The complex dimension of the $M$-down-spin sector equals $\binom{N}{M}$. -/
theorem finrank_downSpinSector (N M : ℕ) :
    Module.finrank ℂ (downSpinSector N M) = N.choose M := by
  let S := Finset.univ.filter fun x : Fin N → Bool ↦ downSpinCount x = M
  let e : downSpinSector N M ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun ψ x ↦ ψ.1.ofLp x.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 (fun x ↦ if hx : x ∈ S then f ⟨x, hx⟩ else 0), by
          rw [mem_downSpinSector_iff]
          intro x hx
          have hnot : x ∉ S := by simp [S, hx]
          simp [hnot]⟩
      left_inv := fun ⟨ψ, hψ⟩ ↦ by
        ext x
        by_cases hx : x ∈ S
        · simp [hx]
        · have hne : downSpinCount x ≠ M := by simpa [S] using hx
          simp [hx, (mem_downSpinSector_iff.mp hψ) x hne]
      right_inv := fun f ↦ by
        ext ⟨x, hx⟩
        simp [hx] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe, card_downSpinBitstrings]

/-- The complex dimension of the two down-spin sector equals $\binom{N}{2}$. -/
theorem finrank_twoDownSpinSector (N : ℕ) :
    Module.finrank ℂ (downSpinSector N 2) = N.choose 2 :=
  finrank_downSpinSector N 2

/-! ## Section 1–2: Multiplicative and Logarithmic Bethe Ansatz Equations -/

/-- The complex multiplicative Bethe ansatz equations (eq. `(2)`) in the two down-spin sector
($M = 2$) of the massive XXZ spin chain ($\phi(\lambda) = \sin\lambda$, $\Delta = \cosh\zeta$). -/
def SatisfiesMultBAE (N : ℕ) (ζ : ℝ) (l₁ l₂ : ℂ) : Prop :=
  (Complex.sin (l₁ + Complex.I * (ζ / 2 : ℂ)) /
      Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ))) ^ N =
    Complex.sin (l₁ - l₂ + Complex.I * ζ) / Complex.sin (l₁ - l₂ - Complex.I * ζ) ∧
  (Complex.sin (l₂ + Complex.I * (ζ / 2 : ℂ)) /
      Complex.sin (l₂ - Complex.I * (ζ / 2 : ℂ))) ^ N =
    Complex.sin (l₂ - l₁ + Complex.I * ζ) / Complex.sin (l₂ - l₁ - Complex.I * ζ)

/-- Definitional expansion of `SatisfiesMultBAE`. -/
lemma satisfiesMultBAE_iff (N : ℕ) (ζ : ℝ) (l₁ l₂ : ℂ) :
    SatisfiesMultBAE N ζ l₁ l₂ ↔
      (Complex.sin (l₁ + Complex.I * (ζ / 2 : ℂ)) /
          Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ))) ^ N =
        Complex.sin (l₁ - l₂ + Complex.I * ζ) / Complex.sin (l₁ - l₂ - Complex.I * ζ) ∧
      (Complex.sin (l₂ + Complex.I * (ζ / 2 : ℂ)) /
          Complex.sin (l₂ - Complex.I * (ζ / 2 : ℂ))) ^ N =
        Complex.sin (l₂ - l₁ + Complex.I * ζ) / Complex.sin (l₂ - l₁ - Complex.I * ζ) := by
  rfl

/-- Cleared-denominator polynomial form of the massive XXZ multiplicative BAE for $M = 2$,
valid even at singular rapidities where $\sin(\lambda_j - i\zeta/2) = 0$. -/
def SatisfiesClearedBAE (N : ℕ) (ζ : ℝ) (l₁ l₂ : ℂ) : Prop :=
  Complex.sin (l₁ + Complex.I * (ζ / 2 : ℂ)) ^ N * Complex.sin (l₁ - l₂ - Complex.I * ζ) =
    Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ)) ^ N * Complex.sin (l₁ - l₂ + Complex.I * ζ) ∧
  Complex.sin (l₂ + Complex.I * (ζ / 2 : ℂ)) ^ N * Complex.sin (l₂ - l₁ - Complex.I * ζ) =
    Complex.sin (l₂ - Complex.I * (ζ / 2 : ℂ)) ^ N * Complex.sin (l₂ - l₁ + Complex.I * ζ)

/-- Definitional expansion of `SatisfiesClearedBAE`. -/
lemma satisfiesClearedBAE_iff (N : ℕ) (ζ : ℝ) (l₁ l₂ : ℂ) :
    SatisfiesClearedBAE N ζ l₁ l₂ ↔
      Complex.sin (l₁ + Complex.I * (ζ / 2 : ℂ)) ^ N * Complex.sin (l₁ - l₂ - Complex.I * ζ) =
        Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ)) ^ N * Complex.sin (l₁ - l₂ + Complex.I * ζ) ∧
      Complex.sin (l₂ + Complex.I * (ζ / 2 : ℂ)) ^ N * Complex.sin (l₂ - l₁ - Complex.I * ζ) =
        Complex.sin (l₂ - Complex.I * (ζ / 2 : ℂ)) ^ N * Complex.sin (l₂ - l₁ + Complex.I * ζ) := by
  rfl

/-- Parity condition on a Bethe quantum number $J$ in the two down-spin sector (eq. `(4)`):
$J \equiv \frac{N-1}{2} \pmod{1}$ (half-integer for even $N$, integer for odd $N$). -/
def IsValidBQN (N : ℕ) (J : ℝ) : Prop :=
  ∃ k : ℤ, J = (k : ℝ) + ((N : ℝ) - 1) / 2

/-- Definitional characterization of `IsValidBQN`. -/
@[simp]
lemma isValidBQN_iff (N : ℕ) (J : ℝ) :
    IsValidBQN N J ↔ ∃ k : ℤ, J = (k : ℝ) + ((N : ℝ) - 1) / 2 := by
  rfl

/-- Half-integer characterization of `IsValidBQN` when $N$ is even. -/
lemma isValidBQN_even_iff {N : ℕ} (hN : Even N) (J : ℝ) :
    IsValidBQN N J ↔ ∃ m : ℤ, J = (m : ℝ) + 1 / 2 := by
  rcases hN with ⟨r, rfl⟩
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k + r - 1, ?_⟩
    push_cast
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨m - r + 1, ?_⟩
    push_cast
    ring

/-- Integer characterization of `IsValidBQN` when $N$ is odd. -/
lemma isValidBQN_odd_iff {N : ℕ} (hN : Odd N) (J : ℝ) :
    IsValidBQN N J ↔ ∃ m : ℤ, J = (m : ℝ) := by
  rcases hN with ⟨r, rfl⟩
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k + r, ?_⟩
    push_cast
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨m - r, ?_⟩
    push_cast
    ring

/-- Gauss's floor term $\left\lfloor \frac{2\theta + \pi}{2\pi} \right\rfloor$ appearing in
eqs. `(5)` and `(6)`. -/
noncomputable def gaussFloor (θ : ℝ) : ℤ :=
  ⌊(2 * θ + Real.pi) / (2 * Real.pi)⌋

/-- Definitional expansion of `gaussFloor`. -/
lemma gaussFloor_def (θ : ℝ) :
    gaussFloor θ = ⌊(2 * θ + Real.pi) / (2 * Real.pi)⌋ := by
  rfl

/-- For $\theta \in (-\pi/2, \pi/2)$, `gaussFloor θ = 0`. -/
lemma gaussFloor_eq_zero {θ : ℝ} (hlo : -Real.pi / 2 < θ) (hhi : θ < Real.pi / 2) :
    gaussFloor θ = 0 := by
  rw [gaussFloor_def, Int.floor_eq_zero_iff]
  have hpi : 0 < 2 * Real.pi := by positivity
  constructor
  · exact div_nonneg (by linarith) hpi.le
  · rw [div_lt_one hpi]; linarith

/-- For $\theta \in (\pi/2, 3\pi/2)$, `gaussFloor θ = 1`. -/
lemma gaussFloor_eq_one {θ : ℝ} (hlo : Real.pi / 2 < θ) (hhi : θ < 3 * Real.pi / 2) :
    gaussFloor θ = 1 := by
  rw [gaussFloor_def, Int.floor_eq_iff]
  have hpi : 0 < 2 * Real.pi := by positivity
  constructor
  · rw [Int.cast_one, le_div_iff₀ hpi]; linarith
  · rw [Int.cast_one, div_lt_iff₀ hpi]; linarith

/-- For $\theta \in (-3\pi/2, -\pi/2)$, `gaussFloor θ = -1`. -/
lemma gaussFloor_eq_neg_one {θ : ℝ} (hlo : -3 * Real.pi / 2 < θ) (hhi : θ < -Real.pi / 2) :
    gaussFloor θ = -1 := by
  rw [gaussFloor_def, Int.floor_eq_iff]
  have hpi : 0 < 2 * Real.pi := by positivity
  constructor
  · rw [Int.cast_neg, Int.cast_one, le_div_iff₀ hpi]; linarith
  · rw [Int.cast_neg, Int.cast_one, div_lt_iff₀ hpi]; linarith

/-- Away from odd half-multiples of $\pi$, `gaussFloor` is odd:
`gaussFloor (-θ) = -gaussFloor θ`. -/
lemma gaussFloor_neg {θ : ℝ}
    (hθ : ∀ k : ℤ, (2 * θ + Real.pi) / (2 * Real.pi) ≠ (k : ℝ)) :
    gaussFloor (-θ) = -gaussFloor θ := by
  rw [gaussFloor_def, gaussFloor_def]
  set u : ℝ := (2 * θ + Real.pi) / (2 * Real.pi)
  have hu : (2 * (-θ) + Real.pi) / (2 * Real.pi) = 1 - u := by
    dsimp [u]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hu, Int.floor_eq_iff]
  have hne : u ≠ (⌊u⌋ : ℝ) := hθ ⌊u⌋
  have hlt : (⌊u⌋ : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) hne.symm
  have hhi : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
  push_cast
  constructor <;> linarith

/-- The first logarithmic Bethe ansatz equation (eq. `(5)`, `eq:BAE11`). -/
def SatisfiesLogBAE1 (N : ℕ) (ζ J₁ l₁ l₂ : ℝ) : Prop :=
  2 * Real.arctan (Real.tan l₁ / Real.tanh (ζ / 2)) =
    2 * Real.pi / N * J₁ +
    2 / (N : ℝ) * Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ) +
    2 * Real.pi / N * (gaussFloor (l₁ - l₂) : ℝ)

/-- The second logarithmic Bethe ansatz equation (eq. `(6)`, `eq:BAE22`). -/
def SatisfiesLogBAE2 (N : ℕ) (ζ J₂ l₁ l₂ : ℝ) : Prop :=
  2 * Real.arctan (Real.tan l₂ / Real.tanh (ζ / 2)) =
    2 * Real.pi / N * J₂ +
    2 / (N : ℝ) * Real.arctan (Real.tan (l₂ - l₁) / Real.tanh ζ) +
    2 * Real.pi / N * (gaussFloor (l₂ - l₁) : ℝ)

/-- Combined real logarithmic Bethe ansatz equations (eqs. `(5)` and `(6)`). -/
def SatisfiesLogBAE (N : ℕ) (ζ J₁ J₂ l₁ l₂ : ℝ) : Prop :=
  SatisfiesLogBAE1 N ζ J₁ l₁ l₂ ∧ SatisfiesLogBAE2 N ζ J₂ l₁ l₂

/-- Definitional expansion of `SatisfiesLogBAE1`. -/
lemma satisfiesLogBAE1_iff (N : ℕ) (ζ J₁ l₁ l₂ : ℝ) :
    SatisfiesLogBAE1 N ζ J₁ l₁ l₂ ↔
      2 * Real.arctan (Real.tan l₁ / Real.tanh (ζ / 2)) =
        2 * Real.pi / N * J₁ +
        2 / (N : ℝ) * Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ) +
        2 * Real.pi / N * (gaussFloor (l₁ - l₂) : ℝ) := by
  rfl

/-- Definitional expansion of `SatisfiesLogBAE2`. -/
lemma satisfiesLogBAE2_iff (N : ℕ) (ζ J₂ l₁ l₂ : ℝ) :
    SatisfiesLogBAE2 N ζ J₂ l₁ l₂ ↔
      2 * Real.arctan (Real.tan l₂ / Real.tanh (ζ / 2)) =
        2 * Real.pi / N * J₂ +
        2 / (N : ℝ) * Real.arctan (Real.tan (l₂ - l₁) / Real.tanh ζ) +
        2 * Real.pi / N * (gaussFloor (l₂ - l₁) : ℝ) := by
  rfl

/-- Definitional expansion of `SatisfiesLogBAE`. -/
lemma satisfiesLogBAE_iff (N : ℕ) (ζ J₁ J₂ l₁ l₂ : ℝ) :
    SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂ ↔
      SatisfiesLogBAE1 N ζ J₁ l₁ l₂ ∧ SatisfiesLogBAE2 N ζ J₂ l₁ l₂ := by
  rfl

/-- Swapping $(\lambda_1, \lambda_2)$ and $(J_1, J_2)$ preserves `SatisfiesLogBAE`. -/
theorem satisfiesLogBAE_swap {N : ℕ} {ζ J₁ J₂ l₁ l₂ : ℝ}
    (h : SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂) :
    SatisfiesLogBAE N ζ J₂ J₁ l₂ l₁ :=
  ⟨h.2, h.1⟩

/-- Appendix B (`sec:negative_lambda1`): negating rapidities negates both Bethe quantum numbers
away from half-integer $\pi$ differences. -/
theorem satisfiesLogBAE_neg {N : ℕ} {ζ J₁ J₂ l₁ l₂ : ℝ}
    (hdiff : ∀ k : ℤ, (2 * (l₁ - l₂) + Real.pi) / (2 * Real.pi) ≠ (k : ℝ))
    (h : SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂) :
    SatisfiesLogBAE N ζ (-J₁) (-J₂) (-l₁) (-l₂) := by
  have hdiff' : ∀ k : ℤ, (2 * (l₂ - l₁) + Real.pi) / (2 * Real.pi) ≠ (k : ℝ) := by
    intro k hk
    apply hdiff (1 - k)
    have hsum : (2 * (l₁ - l₂) + Real.pi) / (2 * Real.pi) +
        (2 * (l₂ - l₁) + Real.pi) / (2 * Real.pi) = 1 := by
      field_simp [Real.pi_ne_zero]; ring
    push_cast
    linarith
  rcases h with ⟨h1, h2⟩
  rw [satisfiesLogBAE_iff, satisfiesLogBAE1_iff, satisfiesLogBAE2_iff]
  rw [satisfiesLogBAE1_iff] at h1
  rw [satisfiesLogBAE2_iff] at h2
  have hg1 : gaussFloor (-(l₁ - l₂)) = -gaussFloor (l₁ - l₂) := gaussFloor_neg hdiff
  have hg2 : gaussFloor (-(l₂ - l₁)) = -gaussFloor (l₂ - l₁) := gaussFloor_neg hdiff'
  constructor
  · rw [show -l₁ - -l₂ = -(l₁ - l₂) by ring, hg1]
    simp only [Real.tan_neg, neg_div, Real.arctan_neg, Int.cast_neg]
    linarith
  · rw [show -l₂ - -l₁ = -(l₂ - l₁) by ring, hg2]
    simp only [Real.tan_neg, neg_div, Real.arctan_neg, Int.cast_neg]
    linarith

private lemma sinh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.sinh y := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
  have h2 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
  linarith

private lemma complex_sin_shift_ratio_eq_neg_exp (x y : ℝ) (hy : 0 < y)
    (hcos : Real.cos x ≠ 0) :
    Complex.sin ((x : ℂ) + Complex.I * (y : ℂ)) /
      Complex.sin ((x : ℂ) - Complex.I * (y : ℂ)) =
      -Complex.exp (-2 * Complex.I * (Real.arctan (Real.tan x / Real.tanh y) : ℂ)) := by
  have hch : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have hsh : Real.sinh y ≠ 0 := (sinh_pos_of_pos hy).ne'
  have hcosC : Complex.cos (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos
  have hchC : Complex.cosh (y : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr hch
  have hshC : Complex.sinh (y : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr hsh
  set u : ℝ := Real.tan x / Real.tanh y
  have hnum : Complex.sin ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((Real.cos x * Real.sinh y : ℝ) : ℂ) * ((u : ℂ) + Complex.I) := by
    rw [Complex.sin_add, mul_comm Complex.I (y : ℂ), Complex.sin_mul_I, Complex.cos_mul_I]
    simp only [u, Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh]
    push_cast
    field_simp [hcosC, hchC, hshC]
  have hden : Complex.sin ((x : ℂ) - Complex.I * (y : ℂ)) =
      ((Real.cos x * Real.sinh y : ℝ) : ℂ) * ((u : ℂ) - Complex.I) := by
    rw [Complex.sin_sub, mul_comm Complex.I (y : ℂ), Complex.sin_mul_I, Complex.cos_mul_I]
    simp only [u, Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh]
    push_cast
    field_simp [hcosC, hchC, hshC]
  have hfac_ne : ((Real.cos x * Real.sinh y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hcos hsh)
  rw [hnum, hden, mul_div_mul_left _ _ hfac_ne]
  have hden_ne : (u : ℂ) - Complex.I ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp at him
  set θ : ℝ := Real.arctan u
  have hcosθ : 0 < Real.cos θ := Real.cos_arctan_pos u
  have htanθ : Real.sin θ / Real.cos θ = u := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hpos_exp : Complex.cos θ + Complex.I * Complex.sin θ = Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I]; ring
  have hneg_exp : Complex.cos θ - Complex.I * Complex.sin θ = Complex.exp (-(θ * Complex.I)) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hexp : Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      (Complex.cos θ - Complex.I * Complex.sin θ) /
      (Complex.cos θ + Complex.I * Complex.sin θ) := by
    rw [hpos_exp, hneg_exp, ← Complex.exp_sub]
    congr 1
    ring
  rw [hexp]
  have hden2_ne : (Complex.cos θ + Complex.I * Complex.sin θ) ≠ 0 := by
    rw [hpos_exp]
    exact Complex.exp_ne_zero _
  have hu_eq : (u : ℂ) = Complex.sin θ / Complex.cos θ := by
    rw [← htanθ]; push_cast; rfl
  have hc_ne : (Complex.cos θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcosθ.ne'
  rw [div_eq_iff hden_ne, ← neg_div, div_mul_eq_mul_div, eq_comm, div_eq_iff hden2_ne, hu_eq]
  field_simp [hc_ne]
  ring_nf
  simp [Complex.I_sq]

/-- Every real solution of the logarithmic BAE (eqs. `(5)`–`(6)`) with valid quantum numbers
(eq. `(4)`) satisfies the complex multiplicative Bethe ansatz equations (eq. `(2)`). -/
theorem satisfiesMultBAE_of_satisfiesLogBAE {N : ℕ} (hN : 0 < N) {ζ J₁ J₂ l₁ l₂ : ℝ}
    (hζ : 0 < ζ) (hJ₁ : IsValidBQN N J₁) (hJ₂ : IsValidBQN N J₂)
    (hc1 : Real.cos l₁ ≠ 0) (hc2 : Real.cos l₂ ≠ 0) (hcd : Real.cos (l₁ - l₂) ≠ 0)
    (h : SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂) :
    SatisfiesMultBAE N ζ (l₁ : ℂ) (l₂ : ℂ) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have haux : ∀ {a b J : ℝ}, Real.cos a ≠ 0 → Real.cos (a - b) ≠ 0 → IsValidBQN N J →
      SatisfiesLogBAE1 N ζ J a b →
      (Complex.sin ((a : ℂ) + Complex.I * (ζ / 2 : ℂ)) /
        Complex.sin ((a : ℂ) - Complex.I * (ζ / 2 : ℂ))) ^ N =
        Complex.sin ((a : ℂ) - (b : ℂ) + Complex.I * (ζ : ℂ)) /
          Complex.sin ((a : ℂ) - (b : ℂ) - Complex.I * (ζ : ℂ)) := by
    intro a b J hca hcab hJ hEq
    have hL := complex_sin_shift_ratio_eq_neg_exp a (ζ / 2) (half_pos hζ) hca
    have hR := complex_sin_shift_ratio_eq_neg_exp (a - b) ζ hζ hcab
    push_cast at hL hR ⊢
    rw [hL, hR, neg_pow, ← Complex.exp_nat_mul]
    rw [satisfiesLogBAE1_iff] at hEq
    rcases hJ with ⟨k, rfl⟩
    have hmul : (N : ℝ) * (2 * Real.arctan (Real.tan a / Real.tanh (ζ / 2))) =
        2 * Real.pi * ((k : ℝ) + ((N : ℝ) - 1) / 2) +
        2 * Real.arctan (Real.tan (a - b) / Real.tanh ζ) +
        2 * Real.pi * (gaussFloor (a - b) : ℝ) := by
      have := congr_arg (fun t ↦ (N : ℝ) * t) hEq
      rw [this]
      field_simp [hNne]
    have hpow : (-1 : ℂ) ^ N = -Complex.exp (Complex.I * ((N : ℝ) - 1) * Real.pi) := by
      have h1 : Complex.exp (Complex.I * ((N : ℝ) - 1) * Real.pi) = (-1 : ℂ) ^ (N - 1) := by
        have : Complex.I * ((N : ℝ) - 1) * Real.pi =
            ((N - 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
          rw [Nat.cast_sub hN, Nat.cast_one]
          push_cast
          ring
        rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      rw [h1]
      cases N with
      | zero => omega
      | succ m =>
        simp [pow_succ]
    have hexp_eq :
        Complex.exp ((N : ℂ) * (-2 * Complex.I *
          (Real.arctan (Real.tan a / Real.tanh (ζ / 2)) : ℂ))) =
        Complex.exp (-Complex.I * ((N : ℝ) - 1) * Real.pi) *
          Complex.exp (-2 * Complex.I * (Real.arctan (Real.tan (a - b) / Real.tanh ζ) : ℂ)) := by
      rw [← Complex.exp_add]
      have hdiff_exp :
          (N : ℂ) * (-2 * Complex.I * (Real.arctan (Real.tan a / Real.tanh (ζ / 2)) : ℂ)) -
          (-Complex.I * ((N : ℝ) - 1) * Real.pi +
            -2 * Complex.I * (Real.arctan (Real.tan (a - b) / Real.tanh ζ) : ℂ)) =
          ((-(k + gaussFloor (a - b)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hmulC : ((N : ℝ) * (2 * Real.arctan (Real.tan a / Real.tanh (ζ / 2))) : ℂ) =
            ((2 * Real.pi * ((k : ℝ) + ((N : ℝ) - 1) / 2) +
              2 * Real.arctan (Real.tan (a - b) / Real.tanh ζ) +
              2 * Real.pi * (gaussFloor (a - b) : ℝ) : ℝ) : ℂ) := by
          exact_mod_cast hmul
        push_cast at hmulC ⊢
        linear_combination -Complex.I * hmulC
      exact Complex.exp_eq_exp_iff_exists_int.mpr
        ⟨-(k + gaussFloor (a - b)), by linear_combination hdiff_exp⟩
    rw [hpow, hexp_eq, neg_mul, ← mul_assoc, ← Complex.exp_add]
    have hzero : Complex.I * ((N : ℝ) - 1) * Real.pi +
        -Complex.I * ((N : ℝ) - 1) * Real.pi = 0 := by ring
    rw [hzero, Complex.exp_zero, one_mul]
  refine ⟨haux hc1 hcd hJ₁ h.1, ?_⟩
  have hcd' : Real.cos (l₂ - l₁) ≠ 0 := by
    rw [show l₂ - l₁ = -(l₁ - l₂) by ring, Real.cos_neg]
    exact hcd
  exact haux hc2 hcd' hJ₂ h.2

/-- For even $N$ and $\zeta \ne 0$, the boundary rapidity pair $(\pi/2, 0)$ satisfies the
multiplicative BAE. -/
theorem boundarySol_satisfiesMultBAE {N : ℕ} (hN : Even N) {ζ : ℝ} (hζ : ζ ≠ 0) :
    SatisfiesMultBAE N ζ ((Real.pi / 2 : ℝ) : ℂ) (0 : ℂ) := by
  have hsin_pi2 : ∀ z : ℂ, Complex.sin ((Real.pi / 2 : ℝ) + z) = Complex.cos z := by
    intro z
    rw [add_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.sin_add_pi_div_two]
  have hsin_pi2_sub : ∀ z : ℂ, Complex.sin ((Real.pi / 2 : ℝ) - z) = Complex.cos z := by
    intro z
    rw [sub_eq_add_neg, add_comm, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.sin_add_pi_div_two, Complex.cos_neg]
  have hcos_ne : ∀ r : ℝ, Complex.cos (Complex.I * (r : ℂ)) ≠ 0 := by
    intro r
    rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos r).ne'
  rw [satisfiesMultBAE_iff]
  constructor
  · simp only [sub_zero]
    rw [show ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (ζ / 2 : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * ((ζ / 2 : ℝ) : ℂ) by push_cast; rfl,
        show ((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (ζ / 2 : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) - Complex.I * ((ζ / 2 : ℝ) : ℂ) by push_cast; rfl,
        hsin_pi2, hsin_pi2_sub, div_self (hcos_ne (ζ / 2)), one_pow,
        hsin_pi2, hsin_pi2_sub, div_self (hcos_ne ζ)]
  · simp only [zero_add, zero_sub]
    have h1 : Complex.sin (-(Complex.I * (ζ / 2 : ℂ))) = -Complex.sin (Complex.I * (ζ / 2 : ℂ)) :=
      Complex.sin_neg _
    have hsin_ne : Complex.sin (Complex.I * (ζ / 2 : ℂ)) ≠ 0 := by
      rw [show Complex.I * (ζ / 2 : ℂ) = ((ζ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.sin_mul_I]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      rw [← Complex.ofReal_sinh]
      have hsinh_ne : Real.sinh (ζ / 2) ≠ 0 := by
        rcases lt_or_gt_of_ne (div_ne_zero hζ two_ne_zero) with hlt | hgt
        · have hneg : 0 < Real.sinh (-(ζ / 2)) := sinh_pos_of_pos (neg_pos.mpr hlt)
          rw [Real.sinh_neg] at hneg
          linarith
        · exact (sinh_pos_of_pos hgt).ne'
      exact Complex.ofReal_ne_zero.mpr hsinh_ne
    have h2 : Complex.sin (-((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (ζ : ℂ)) =
        -Complex.cos (Complex.I * (ζ : ℂ)) := by
      rw [show -((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (ζ : ℂ) =
          -((Real.pi / 2 : ℝ) - Complex.I * (ζ : ℂ)) by ring, Complex.sin_neg, hsin_pi2_sub]
    have h3 : Complex.sin (-((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (ζ : ℂ)) =
        -Complex.cos (Complex.I * (ζ : ℂ)) := by
      rw [show -((Real.pi / 2 : ℝ) : ℂ) - Complex.I * (ζ : ℂ) =
          -((Real.pi / 2 : ℝ) + Complex.I * (ζ : ℂ)) by ring, Complex.sin_neg, hsin_pi2]
    rw [h2, h3, neg_div_neg_eq, div_self (hcos_ne ζ), h1, div_neg, div_self hsin_ne]
    exact hN.neg_one_pow

/-- The singular rapidity pair $(\lambda_1, \lambda_2) = (i\zeta/2, -i\zeta/2)$ (Section 10.1,
eq. `(1940)`) satisfies the cleared-denominator Bethe ansatz equations for all $N \ge 1$. -/
theorem singularSol_satisfiesClearedBAE {N : ℕ} (hN : 0 < N) (ζ : ℝ) :
    SatisfiesClearedBAE N ζ (Complex.I * (ζ / 2 : ℂ)) (-Complex.I * (ζ / 2 : ℂ)) := by
  rw [satisfiesClearedBAE_iff]
  constructor
  · have h1 : Complex.I * (ζ / 2 : ℂ) - Complex.I * (ζ / 2 : ℂ) = 0 := by ring
    have h2 : Complex.I * (ζ / 2 : ℂ) - (-Complex.I * (ζ / 2 : ℂ)) - Complex.I * (ζ : ℂ) = 0 := by
      ring
    rw [h1, h2, Complex.sin_zero, zero_pow hN.ne', mul_zero, zero_mul]
  · have h1 : -Complex.I * (ζ / 2 : ℂ) + Complex.I * (ζ / 2 : ℂ) = 0 := by ring
    have h2 : -Complex.I * (ζ / 2 : ℂ) - Complex.I * (ζ / 2 : ℂ) + Complex.I * (ζ : ℂ) = 0 := by
      ring
    rw [h1, h2, Complex.sin_zero, zero_pow hN.ne', zero_mul, mul_zero]

/-! ## Shared Analytic Functions (Part I & Part II) -/

/-- The scaled single-particle phase $A(N, \zeta, \mu) := N \arctan(\tan\mu / \tanh(\zeta/2))$. -/
noncomputable def phaseA (N : ℕ) (ζ μ : ℝ) : ℝ :=
  (N : ℝ) * Real.arctan (Real.tan μ / Real.tanh (ζ / 2))

/-- Definitional expansion of `phaseA`. -/
lemma phaseA_def (N : ℕ) (ζ μ : ℝ) :
    phaseA N ζ μ = (N : ℝ) * Real.arctan (Real.tan μ / Real.tanh (ζ / 2)) := by
  rfl

/-- `phaseA` vanishes at $0$. -/
@[simp]
lemma phaseA_zero (N : ℕ) (ζ : ℝ) : phaseA N ζ 0 = 0 := by
  simp [phaseA_def]

/-- `phaseA` is an odd function of $\mu$. -/
lemma phaseA_neg (N : ℕ) (ζ μ : ℝ) : phaseA N ζ (-μ) = -phaseA N ζ μ := by
  simp [phaseA_def, Real.tan_neg, neg_div, Real.arctan_neg]

/-- Double-angle identity $\tanh \zeta = \frac{2\tanh(\zeta/2)}{1 + \tanh^2(\zeta/2)}$. -/
theorem tanh_eq_two_tanh_half (ζ : ℝ) :
    Real.tanh ζ = 2 * Real.tanh (ζ / 2) / (1 + (Real.tanh (ζ / 2)) ^ 2) := by
  have h1 : Real.cosh (ζ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h2 : Real.cosh ζ = Real.cosh (ζ / 2) ^ 2 + Real.sinh (ζ / 2) ^ 2 := by
    have := Real.cosh_add (ζ / 2) (ζ / 2)
    rw [add_halves] at this
    linarith [sq (Real.cosh (ζ / 2)), sq (Real.sinh (ζ / 2))]
  have h3 : Real.sinh ζ = 2 * Real.sinh (ζ / 2) * Real.cosh (ζ / 2) := by
    have := Real.sinh_add (ζ / 2) (ζ / 2)
    rw [add_halves] at this
    linarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, h2, h3]
  have hden : Real.cosh (ζ / 2) ^ 2 + Real.sinh (ζ / 2) ^ 2 ≠ 0 := by positivity
  field_simp [h1, hden]

/-- For $\zeta > 0$, $0 < \tanh(\zeta/2) < 1$. -/
lemma tanh_half_mem_Ioo {ζ : ℝ} (hζ : 0 < ζ) :
    Real.tanh (ζ / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_of_pos (half_pos hζ)) (Real.cosh_pos _)
  · rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    exact Real.sinh_lt_cosh _

/-- For $\zeta > 0$, $0 < \tanh\zeta < 1$. -/
lemma tanh_mem_Ioo {ζ : ℝ} (hζ : 0 < ζ) :
    Real.tanh ζ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := tanh_half_mem_Ioo (show 0 < 2 * ζ by linarith)
  simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h

/-- Derivative of `phaseA N ζ` at $\mu \in (-\pi/2, \pi/2)$. -/
theorem hasDerivAt_phaseA {N : ℕ} {ζ μ : ℝ} (hζ : 0 < ζ) (hcos : Real.cos μ ≠ 0) :
    HasDerivAt (phaseA N ζ)
      ((N : ℝ) * (Real.tanh (ζ / 2) * (1 + Real.tan μ ^ 2) /
        (Real.tanh (ζ / 2) ^ 2 + Real.tan μ ^ 2))) μ := by
  have ht : 0 < Real.tanh (ζ / 2) := (tanh_half_mem_Ioo hζ).1
  have h1 : HasDerivAt (fun x ↦ Real.tan x / Real.tanh (ζ / 2))
      ((1 / Real.cos μ ^ 2) / Real.tanh (ζ / 2)) μ :=
    (Real.hasDerivAt_tan hcos).div_const _
  have h2 : HasDerivAt (fun x ↦ Real.arctan (Real.tan x / Real.tanh (ζ / 2)))
      (1 / (1 + (Real.tan μ / Real.tanh (ζ / 2)) ^ 2) *
        ((1 / Real.cos μ ^ 2) / Real.tanh (ζ / 2))) μ :=
    (Real.hasDerivAt_arctan _).comp μ h1
  have h3 := h2.const_mul (N : ℝ)
  have hfun : (fun x ↦ (N : ℝ) * Real.arctan (Real.tan x / Real.tanh (ζ / 2))) = phaseA N ζ := by
    funext x
    exact (phaseA_def N ζ x).symm
  rw [hfun] at h3
  convert h3 using 1
  have hsec : 1 / Real.cos μ ^ 2 = 1 + Real.tan μ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    linarith [Real.sin_sq_add_cos_sq μ]
  have hden : Real.tanh (ζ / 2) ^ 2 + Real.tan μ ^ 2 ≠ 0 := by positivity
  rw [hsec]
  field_simp [ht.ne', hden]

/-- For $N \ge 1$ and $\zeta > 0$, `phaseA N ζ` is strictly increasing on $(-\pi/2, \pi/2)$. -/
theorem strictMonoOn_phaseA {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ) :
    StrictMonoOn (phaseA N ζ) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  intro x hx y hy hxy
  rw [phaseA_def, phaseA_def]
  have ht : 0 < Real.tanh (ζ / 2) := (tanh_half_mem_Ioo hζ).1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx' : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by simpa [neg_div] using hx
  have hy' : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by simpa [neg_div] using hy
  exact mul_lt_mul_of_pos_left
    (Real.arctan_strictMono (div_lt_div_of_pos_right (Real.strictMonoOn_tan hx' hy' hxy) ht))
    hNpos

/-- Smooth tangent formula for $\mu_2(\mu_1)$ in the even-$N$ case (Section 3,
`eq:lambda2_with_lambda1`):
$\tan\mu_2(\mu_1) = (\tan\mu_1 \sin A + \tanh\zeta \cos A)/(\sin A - \tan\mu_1 \tanh\zeta \cos A)$.
When $\tan A \ne 0$, this equals
$-(\tanh\zeta / \tan A + \tan\mu_1)/(\tan\mu_1 \tanh\zeta / \tan A - 1)$. -/
noncomputable def mu2Tan (N : ℕ) (ζ μ₁ : ℝ) : ℝ :=
  let A := phaseA N ζ μ₁
  (Real.tan μ₁ * Real.sin A + Real.tanh ζ * Real.cos A) /
    (Real.sin A - Real.tan μ₁ * Real.tanh ζ * Real.cos A)

/-- Definitional expansion of `mu2Tan`. -/
lemma mu2Tan_def (N : ℕ) (ζ μ₁ : ℝ) :
    mu2Tan N ζ μ₁ =
      (Real.tan μ₁ * Real.sin (phaseA N ζ μ₁) + Real.tanh ζ * Real.cos (phaseA N ζ μ₁)) /
      (Real.sin (phaseA N ζ μ₁) - Real.tan μ₁ * Real.tanh ζ * Real.cos (phaseA N ζ μ₁)) := by
  rfl

/-- Equivalence of `mu2Tan` with the paper's `eq:lambda2_with_lambda1` (eq. `(13)`) wherever
$\sin A \ne 0$ and $\cos A \ne 0$. -/
theorem mu2Tan_eq_paperForm {N : ℕ} {ζ μ₁ : ℝ}
    (hsin : Real.sin (phaseA N ζ μ₁) ≠ 0) (hcos : Real.cos (phaseA N ζ μ₁) ≠ 0) :
    mu2Tan N ζ μ₁ =
      -((Real.tanh ζ / Real.tan (phaseA N ζ μ₁) + Real.tan μ₁) /
        (Real.tan μ₁ * (Real.tanh ζ / Real.tan (phaseA N ζ μ₁)) - 1)) := by
  rw [mu2Tan_def]
  set s := Real.sin (phaseA N ζ μ₁)
  set c := Real.cos (phaseA N ζ μ₁)
  set a := Real.tan μ₁
  set tz := Real.tanh ζ
  have htanA : Real.tan (phaseA N ζ μ₁) = s / c := Real.tan_eq_sin_div_cos _
  rw [htanA]
  have h1 : tz / (s / c) = tz * c / s := by field_simp [hsin, hcos]
  rw [h1]
  have hnum : tz * c / s + a = (a * s + tz * c) / s := by field_simp [hsin]; ring
  have hden : a * (tz * c / s) - 1 = -(s - a * tz * c) / s := by field_simp [hsin]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hsin, div_neg, neg_neg]

/-- The second rapidity $\mu_2(\mu_1) = \arctan(\mathrm{mu2Tan}(N, \zeta, \mu_1))$ for even $N$
(Section 3, eq. `(13)`, `eq:lambda2_with_lambda1`). -/
noncomputable def mu2 (N : ℕ) (ζ μ₁ : ℝ) : ℝ :=
  Real.arctan (mu2Tan N ζ μ₁)

/-- Definitional expansion of `mu2`. -/
lemma mu2_def (N : ℕ) (ζ μ₁ : ℝ) :
    mu2 N ζ μ₁ = Real.arctan (mu2Tan N ζ μ₁) := by
  rfl

/-- `mu2` always takes values in $(-\pi/2, \pi/2)$. -/
lemma mu2_mem_Ioo (N : ℕ) (ζ μ₁ : ℝ) :
    mu2 N ζ μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  rw [mu2_def, Set.mem_Ioo, neg_div]
  exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- The rapidity difference function $P(\mu_1) = \mu_2(\mu_1) - \mu_1$ (Section 4.1, eq. `(16)`). -/
noncomputable def diffP (N : ℕ) (ζ μ₁ : ℝ) : ℝ :=
  mu2 N ζ μ₁ - μ₁

/-- Definitional expansion of `diffP`. -/
lemma diffP_def (N : ℕ) (ζ μ₁ : ℝ) :
    diffP N ζ μ₁ = mu2 N ζ μ₁ - μ₁ := by
  rfl

/-- The height function $h(\zeta, \mu_1)$ for even $N$ (Section 1, eq. `(10)`). -/
noncomputable def heightFn (N : ℕ) (ζ μ₁ : ℝ) : ℝ :=
  (N : ℝ) / Real.pi * Real.arctan (Real.tan (mu2 N ζ μ₁) / Real.tanh (ζ / 2)) -
  1 / Real.pi * Real.arctan (Real.tan (mu2 N ζ μ₁ - μ₁) / Real.tanh ζ) -
  (gaussFloor (mu2 N ζ μ₁ - μ₁) : ℝ)

/-- Definitional expansion of `heightFn`. -/
lemma heightFn_def (N : ℕ) (ζ μ₁ : ℝ) :
    heightFn N ζ μ₁ =
      (N : ℝ) / Real.pi * Real.arctan (Real.tan (mu2 N ζ μ₁) / Real.tanh (ζ / 2)) -
      1 / Real.pi * Real.arctan (Real.tan (mu2 N ζ μ₁ - μ₁) / Real.tanh ζ) -
      (gaussFloor (mu2 N ζ μ₁ - μ₁) : ℝ) := by
  rfl

/-- General-parity second-rapidity function $\mu_2(J_1; \mu_1)$ valid for both even and odd $N$
(using $\tan(\mu_1 - \mu_2) = \tanh\zeta \tan(A(\mu_1) - \pi J_1)$). -/
noncomputable def generalMu2 (N : ℕ) (ζ J₁ μ₁ : ℝ) : ℝ :=
  let θ := phaseA N ζ μ₁ - Real.pi * J₁
  Real.arctan ((Real.tan μ₁ * Real.cos θ - Real.tanh ζ * Real.sin θ) /
    (Real.cos θ + Real.tan μ₁ * Real.tanh ζ * Real.sin θ))

/-- Definitional expansion of `generalMu2`. -/
lemma generalMu2_def (N : ℕ) (ζ J₁ μ₁ : ℝ) :
    generalMu2 N ζ J₁ μ₁ =
      Real.arctan
        ((Real.tan μ₁ * Real.cos (phaseA N ζ μ₁ - Real.pi * J₁) -
            Real.tanh ζ * Real.sin (phaseA N ζ μ₁ - Real.pi * J₁)) /
         (Real.cos (phaseA N ζ μ₁ - Real.pi * J₁) +
            Real.tan μ₁ * Real.tanh ζ * Real.sin (phaseA N ζ μ₁ - Real.pi * J₁))) := by
  rfl

/-- For even $N$ and any valid half-integer $J_1$, `generalMu2` agrees identically with `mu2`. -/
theorem generalMu2_eq_mu2 {N : ℕ} (hN : Even N) {ζ J₁ μ₁ : ℝ} (hJ₁ : IsValidBQN N J₁) :
    generalMu2 N ζ J₁ μ₁ = mu2 N ζ μ₁ := by
  rcases (isValidBQN_even_iff hN J₁).mp hJ₁ with ⟨m, rfl⟩
  rw [generalMu2_def, mu2_def, mu2Tan_def]
  congr 1
  set A := phaseA N ζ μ₁
  have hθ : A - Real.pi * ((m : ℝ) + 1 / 2) = (A - Real.pi / 2) - (m : ℝ) * Real.pi := by ring
  rw [hθ, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  have hsign : ((-1 : ℝ) ^ m) ≠ 0 := by
    rcases Int.even_or_odd m with hm | hm
    · rw [hm.neg_one_zpow]; norm_num
    · rw [hm.neg_one_zpow]; norm_num
  have hnum :
      Real.tan μ₁ * ((-1 : ℝ) ^ m * Real.sin A) - Real.tanh ζ * ((-1 : ℝ) ^ m * -Real.cos A) =
      (-1 : ℝ) ^ m * (Real.tan μ₁ * Real.sin A + Real.tanh ζ * Real.cos A) := by ring
  have hden :
      (-1 : ℝ) ^ m * Real.sin A + Real.tan μ₁ * Real.tanh ζ * ((-1 : ℝ) ^ m * -Real.cos A) =
      (-1 : ℝ) ^ m * (Real.sin A - Real.tan μ₁ * Real.tanh ζ * Real.cos A) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hsign]

/-- General-parity height function $h(J_1; \zeta, \mu_1)$ valid for both even and odd $N$. -/
noncomputable def generalHeightFn (N : ℕ) (ζ J₁ μ₁ : ℝ) : ℝ :=
  let m₂ := generalMu2 N ζ J₁ μ₁
  (N : ℝ) / Real.pi * Real.arctan (Real.tan m₂ / Real.tanh (ζ / 2)) -
  1 / Real.pi * Real.arctan (Real.tan (m₂ - μ₁) / Real.tanh ζ) -
  (gaussFloor (m₂ - μ₁) : ℝ)

/-- Definitional expansion of `generalHeightFn`. -/
lemma generalHeightFn_def (N : ℕ) (ζ J₁ μ₁ : ℝ) :
    generalHeightFn N ζ J₁ μ₁ =
      (N : ℝ) / Real.pi * Real.arctan (Real.tan (generalMu2 N ζ J₁ μ₁) / Real.tanh (ζ / 2)) -
      1 / Real.pi * Real.arctan (Real.tan (generalMu2 N ζ J₁ μ₁ - μ₁) / Real.tanh ζ) -
      (gaussFloor (generalMu2 N ζ J₁ μ₁ - μ₁) : ℝ) := by
  rfl

/-- For even $N$ and valid half-integer $J_1$, `generalHeightFn` agrees with `heightFn`. -/
theorem generalHeightFn_eq_heightFn {N : ℕ} (hN : Even N) {ζ J₁ μ₁ : ℝ}
    (hJ₁ : IsValidBQN N J₁) :
    generalHeightFn N ζ J₁ μ₁ = heightFn N ζ μ₁ := by
  rw [generalHeightFn_def, heightFn_def, generalMu2_eq_mu2 hN hJ₁]

/-- The midpoint
$\lambda_1^{*J_1} := \arctan\bigl(\tanh(\zeta/2)\tan(\frac{\pi}{N}(J_1 + \frac{1}{2}))\bigr)$
(Section 4.2, eq. `(28)`). -/
noncomputable def lambdaStar (N : ℕ) (ζ J₁ : ℝ) : ℝ :=
  Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi / N * (J₁ + 1 / 2)))

/-- Definitional expansion of `lambdaStar`. -/
lemma lambdaStar_def (N : ℕ) (ζ J₁ : ℝ) :
    lambdaStar N ζ J₁ =
      Real.arctan (Real.tanh (ζ / 2) * Real.tan (Real.pi / N * (J₁ + 1 / 2))) := by
  rfl

/-- The real counting function $W(x, \gamma, \zeta)$ (Section 1 eq. `(11)`, Section 6.1 eq. `(42)`):
$2\pi W(x,\gamma,\zeta) = \arctan\frac{\tan(x - \gamma\zeta/2)}{\tanh(\zeta/2)}
  + \arctan\frac{\tan(x + \gamma\zeta/2)}{\tanh(\zeta/2)}
  - \frac{2\pi}{N}\left\lfloor \frac{-2\gamma\zeta + \pi}{2\pi} \right\rfloor$. -/
noncomputable def countingW (N : ℕ) (x γ ζ : ℝ) : ℝ :=
  (Real.arctan (Real.tan (x - γ * ζ / 2) / Real.tanh (ζ / 2)) +
    Real.arctan (Real.tan (x + γ * ζ / 2) / Real.tanh (ζ / 2)) -
    2 * Real.pi / N * (gaussFloor (-(γ * ζ)) : ℝ)) / (2 * Real.pi)

/-- Definitional expansion of `countingW`. -/
lemma countingW_def (N : ℕ) (x γ ζ : ℝ) :
    countingW N x γ ζ =
      (Real.arctan (Real.tan (x - γ * ζ / 2) / Real.tanh (ζ / 2)) +
        Real.arctan (Real.tan (x + γ * ζ / 2) / Real.tanh (ζ / 2)) -
        2 * Real.pi / N * (gaussFloor (-(γ * ζ)) : ℝ)) / (2 * Real.pi) := by
  rfl

/-- Equivalent $2\pi W$ identity matching eq. `(11)` / `(42)`. -/
lemma two_pi_mul_countingW (N : ℕ) (x γ ζ : ℝ) :
    2 * Real.pi * countingW N x γ ζ =
      Real.arctan (Real.tan (x - γ * ζ / 2) / Real.tanh (ζ / 2)) +
      Real.arctan (Real.tan (x + γ * ζ / 2) / Real.tanh (ζ / 2)) -
      2 * Real.pi / N * (gaussFloor (-(γ * ζ)) : ℝ) := by
  rw [countingW_def]
  field_simp [Real.pi_ne_zero]

/-- The critical threshold quantum number
$J_{\mathrm{crit}}(N, \zeta) := \frac{N}{\pi}\arctan\sqrt{\frac{N - (1 + t^2)}{1 - (N - 1)t^2}}$
with $t = \tanh(\zeta/2)$ (Sections 7 and 9). -/
noncomputable def critThreshold (N : ℕ) (ζ : ℝ) : ℝ :=
  let t := Real.tanh (ζ / 2)
  (N : ℝ) / Real.pi *
    Real.arctan (Real.sqrt (((N : ℝ) - (1 + t ^ 2)) / (1 - ((N : ℝ) - 1) * t ^ 2)))

/-- Definitional expansion of `critThreshold`. -/
lemma critThreshold_def (N : ℕ) (ζ : ℝ) :
    critThreshold N ζ =
      (N : ℝ) / Real.pi *
        Real.arctan (Real.sqrt (((N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2)) /
          (1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2))) := by
  rfl

/-- Stable regime predicate (Section 9.2): $\tanh^2(\zeta/2) \ge \frac{1}{N-1}$. -/
def IsStableRegime (N : ℕ) (ζ : ℝ) : Prop :=
  1 / ((N : ℝ) - 1) ≤ Real.tanh (ζ / 2) ^ 2

/-- Unstable regime predicate (Section 9.2): $\tanh^2(\zeta/2) < \frac{1}{N-1}$. -/
def IsUnstableRegime (N : ℕ) (ζ : ℝ) : Prop :=
  Real.tanh (ζ / 2) ^ 2 < 1 / ((N : ℝ) - 1)

/-- Definitional characterization of `IsStableRegime`. -/
@[simp]
lemma isStableRegime_iff (N : ℕ) (ζ : ℝ) :
    IsStableRegime N ζ ↔ 1 / ((N : ℝ) - 1) ≤ Real.tanh (ζ / 2) ^ 2 := by
  rfl

/-- Definitional characterization of `IsUnstableRegime`. -/
@[simp]
lemma isUnstableRegime_iff (N : ℕ) (ζ : ℝ) :
    IsUnstableRegime N ζ ↔ Real.tanh (ζ / 2) ^ 2 < 1 / ((N : ℝ) - 1) := by
  rfl

/-- Stable and unstable regimes are complementary. -/
lemma not_isStableRegime_iff (N : ℕ) (ζ : ℝ) :
    ¬ IsStableRegime N ζ ↔ IsUnstableRegime N ζ := by
  simp [IsStableRegime, IsUnstableRegime]

/-- In the unstable regime with $N \ge 2$, the denominator $1 - (N - 1)\tanh^2(\zeta/2)$ is
positive. -/
lemma one_sub_mul_tanh_sq_pos {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hu : IsUnstableRegime N ζ) :
    0 < 1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2 := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  rw [isUnstableRegime_iff, lt_div_iff₀ hN1] at hu
  linarith

/-- For $N \ge 2$ and $\zeta > 0$ in the unstable regime, the radicand of `critThreshold` is
positive. -/
lemma critThreshold_radicand_pos {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hu : IsUnstableRegime N ζ) :
    0 < ((N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2)) /
      (1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2) := by
  have ht := tanh_half_mem_Ioo hζ
  have hnum : 0 < (N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2) := by
    have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    have ht2 : Real.tanh (ζ / 2) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    linarith
  exact div_pos hnum (one_sub_mul_tanh_sq_pos hN hu)

/-- For $N \ge 3$ and $\zeta > 0$ in the unstable regime,
$\frac{N}{4} < J_{\mathrm{crit}}(N, \zeta) < \frac{N}{2}$. -/
theorem critThreshold_mem_Ioo {N : ℕ} (hN : 3 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    (hu : IsUnstableRegime N ζ) :
    critThreshold N ζ ∈ Set.Ioo ((N : ℝ) / 4) ((N : ℝ) / 2) := by
  rw [critThreshold_def]
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by positivity
  have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hden := one_sub_mul_tanh_sq_pos hN2 hu
  have ht := tanh_half_mem_Ioo hζ
  constructor
  · have hgt1 : 1 < ((N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2)) /
        (1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2) := by
      rw [one_lt_div hden]
      have ht2 : 0 < Real.tanh (ζ / 2) ^ 2 := sq_pos_of_pos ht.1
      nlinarith
    have hsqrt : 1 < Real.sqrt (((N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2)) /
        (1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2)) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < _ := Real.sqrt_lt_sqrt zero_le_one hgt1
    have harctan : Real.pi / 4 < Real.arctan (Real.sqrt (((N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2)) /
        (1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2))) := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono hsqrt
    have hpi : 0 < Real.pi := Real.pi_pos
    calc (N : ℝ) / 4 = (N : ℝ) / Real.pi * (Real.pi / 4) := by field_simp [hpi.ne']
      _ < _ := mul_lt_mul_of_pos_left harctan (div_pos hNpos hpi)
  · set r := Real.sqrt (((N : ℝ) - (1 + Real.tanh (ζ / 2) ^ 2)) /
        (1 - ((N : ℝ) - 1) * Real.tanh (ζ / 2) ^ 2))
    have harctan : Real.arctan r < Real.pi / 2 := Real.arctan_lt_pi_div_two r
    have hpi : 0 < Real.pi := Real.pi_pos
    calc (N : ℝ) / Real.pi * Real.arctan r
        < (N : ℝ) / Real.pi * (Real.pi / 2) := mul_lt_mul_of_pos_left harctan (div_pos hNpos hpi)
      _ = (N : ℝ) / 2 := by field_simp [hpi.ne']

end Papers.arxiv_2409_05362
