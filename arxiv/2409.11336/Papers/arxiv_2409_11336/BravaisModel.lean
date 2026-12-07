module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mallick, Alexei Andreanov, "Flat
   bands in tight-binding lattices with anisotropic potentials", arXiv:2409.11336 (v2),
   https://arxiv.org/abs/2409.11336, DOI: https://doi.org/10.1103/PhysRevB.111.014201. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight-Binding Bravais Lattices with Anisotropic Potentials

Formalizes the lattice geometry, unimodular coordinate transformations, tight-binding
Hamiltonians, discrete symmetries ($\mathcal{P}$, $\mathcal{T}$, and
$\mathcal{R} = \mathcal{T}\mathcal{P}$), and momentum-space Bloch block Hamiltonians on
$d$-dimensional Bravais lattices with anisotropic potentials varying along a commensurate lattice
direction.

## Main declarations

* `Papers.arxiv_2409_11336.zCoord`: Longitudinal integer coordinate $z = \sum_j \alpha_j n_j$.
* `Papers.arxiv_2409_11336.UnimodularFrame`: Unimodular coordinate change
  $\vec{n} \mapsto (z, \vec{\eta})$ splitting the lattice along the potential direction and
  transverse equipotential directions.
* `Papers.arxiv_2409_11336.unimodularFrameTwo`: Existence of a unimodular coordinate frame in
  dimension $2$ via Bézout's identity for coprime $(\alpha_1, \alpha_2)$.
* `Papers.arxiv_2409_11336.frameSquare11`, `Papers.arxiv_2409_11336.frameSquare31`: Explicit
  coordinate transformations for the $(1, 1)$ diagonal and $(3, 1)$ tilted square lattices.
* `Papers.arxiv_2409_11336.bravaisHamiltonianOp`: Real-space tight-binding Hamiltonian on
  $\mathbb{Z}^d$ with anisotropic on-site potential $V(z)$.
* `Papers.arxiv_2409_11336.parityOp`, `Papers.arxiv_2409_11336.timeReversalOp`,
  `Papers.arxiv_2409_11336.antiPTOp`: Parity, time-reversal, and joint anti-$\mathcal{PT}$
  operators on the Bravais lattice.
* `Papers.arxiv_2409_11336.blochMatrix`: Momentum-space Bloch Hamiltonian matrix on a symmetric
  odd slab $z \in [-M, M]$ of size $L = 2M + 1$.
* `Papers.arxiv_2409_11336.bravaisHamiltonianOp_planeWave`: Exact plane-wave intertwiner
  relating the real-space Hamiltonian to the momentum-space Bloch kernel.

## Source correspondence

* Section II (`sec:model`), Eqs. `(1)`–`(3)` (`eq:main_hamil`, `eq:main_hamil_k`), and
  Section III (`sec:anti_symmtry`), Eq. `(4)` (`eq:parity`) in
  `aa_fb_2_Jan_2025.tex` (`arXiv:2409.11336v2`).
* Section III.A (`sec:tilted_square`), Eqs. `(10)` and `(13)` (`eq:coordinate_def_11`,
  `eq:coordinate_def_31`).
* Appendix A (`app:general_lattice`), Eqs. `(A1)`–`(A5)` (`eq:gen_ham_app`,
  `eq:gen_ham_app_rotated`).
-/

namespace Papers.arxiv_2409_11336

open Complex Finset

public section

/-- Longitudinal integer coordinate $z(\vec{n}) = \sum_{j} \alpha_j n_j$ along the commensurate
anisotropic potential direction $\alpha \in \mathbb{Z}^d$. -/
@[expose] def zCoord {d : ℕ} (α n : Fin d → ℤ) : ℤ :=
  ∑ j : Fin d, α j * n j

lemma zCoord_def {d : ℕ} (α n : Fin d → ℤ) :
    zCoord α n = ∑ j : Fin d, α j * n j := rfl

@[simp]
lemma zCoord_zero {d : ℕ} (α : Fin d → ℤ) : zCoord α 0 = 0 := by
  simp [zCoord]

@[simp]
lemma zCoord_add {d : ℕ} (α n l : Fin d → ℤ) :
    zCoord α (n + l) = zCoord α n + zCoord α l := by
  simp [zCoord, mul_add, Finset.sum_add_distrib]

@[simp]
lemma zCoord_neg {d : ℕ} (α n : Fin d → ℤ) :
    zCoord α (-n) = -zCoord α n := by
  simp [zCoord, Finset.sum_neg_distrib]

@[simp]
lemma zCoord_sub {d : ℕ} (α n l : Fin d → ℤ) :
    zCoord α (n - l) = zCoord α n - zCoord α l := by
  simp [sub_eq_add_neg]

/-- An additive unimodular coordinate frame splitting a $d$-dimensional Bravais lattice
$\mathbb{Z}^d$ into the longitudinal potential coordinate $z \in \mathbb{Z}$ and transverse
equipotential coordinates $\vec{\eta} \in \mathbb{Z}^{d-1}$. -/
structure UnimodularFrame (d : ℕ) (α : Fin d → ℤ) where
  /-- Additive equivalence $\vec{n} \mapsto (z, \vec{\eta})$. -/
  toEquiv : (Fin d → ℤ) ≃+ ℤ × (Fin (d - 1) → ℤ)
  /-- The first coordinate equals $z(\vec{n}) = \sum_j \alpha_j n_j$. -/
  fst_apply : ∀ n : Fin d → ℤ, (toEquiv n).1 = zCoord α n

/-- Transverse coordinate vector $\vec{\eta}(\vec{n}) \in \mathbb{Z}^{d-1}$ associated with a
unimodular frame. -/
@[expose] def UnimodularFrame.eta {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (n : Fin d → ℤ) : Fin (d - 1) → ℤ :=
  (F.toEquiv n).2

lemma UnimodularFrame.eta_def {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (n : Fin d → ℤ) : F.eta n = (F.toEquiv n).2 := rfl

@[simp]
lemma UnimodularFrame.eta_zero {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α) :
    F.eta 0 = 0 := by
  simp [UnimodularFrame.eta]

@[simp]
lemma UnimodularFrame.eta_add {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (n l : Fin d → ℤ) : F.eta (n + l) = F.eta n + F.eta l := by
  simp [UnimodularFrame.eta]

@[simp]
lemma UnimodularFrame.eta_neg {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (n : Fin d → ℤ) : F.eta (-n) = -F.eta n := by
  simp [UnimodularFrame.eta]

@[simp]
lemma UnimodularFrame.zCoord_symm {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (z : ℤ) (η : Fin (d - 1) → ℤ) :
    zCoord α (F.toEquiv.symm (z, η)) = z := by
  rw [← F.fst_apply, F.toEquiv.apply_symm_apply]

@[simp]
lemma UnimodularFrame.eta_symm {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (z : ℤ) (η : Fin (d - 1) → ℤ) :
    F.eta (F.toEquiv.symm (z, η)) = η := by
  simp [UnimodularFrame.eta]

/-- In dimension $d = 2$, any coprime direction $(\alpha_1, \alpha_2) \in \mathbb{Z}^2$ admits
an additive unimodular coordinate frame $(n_1, n_2) \mapsto (z, \eta)$ by Bézout's identity. -/
noncomputable def unimodularFrameTwo (α₁ α₂ : ℤ) (hcop : Int.gcd α₁ α₂ = 1) :
    UnimodularFrame 2 ![α₁, α₂] where
  toEquiv :=
    let u₁ := Int.gcdA α₁ α₂
    let u₂ := Int.gcdB α₁ α₂
    { toFun := fun n => (α₁ * n 0 + α₂ * n 1, fun _ => -u₂ * n 0 + u₁ * n 1)
      invFun := fun p => ![u₁ * p.1 - α₂ * p.2 0, u₂ * p.1 + α₁ * p.2 0]
      left_inv := fun n => by
        have hbez : α₁ * u₁ + α₂ * u₂ = 1 := by
          have h := Int.gcd_eq_gcd_ab α₁ α₂
          rw [hcop] at h
          norm_cast at h
          linarith
        ext i
        fin_cases i
        · dsimp
          calc
            u₁ * (α₁ * n 0 + α₂ * n 1) - α₂ * (-u₂ * n 0 + u₁ * n 1)
                = (α₁ * u₁ + α₂ * u₂) * n 0 := by ring
            _ = n 0 := by rw [hbez, one_mul]
        · dsimp
          calc
            u₂ * (α₁ * n 0 + α₂ * n 1) + α₁ * (-u₂ * n 0 + u₁ * n 1)
                = (α₁ * u₁ + α₂ * u₂) * n 1 := by ring
            _ = n 1 := by rw [hbez, one_mul]
      right_inv := fun p => by
        have hbez : α₁ * u₁ + α₂ * u₂ = 1 := by
          have h := Int.gcd_eq_gcd_ab α₁ α₂
          rw [hcop] at h
          norm_cast at h
          linarith
        ext i
        · dsimp
          calc
            α₁ * (u₁ * p.1 - α₂ * p.2 0) + α₂ * (u₂ * p.1 + α₁ * p.2 0)
                = (α₁ * u₁ + α₂ * u₂) * p.1 := by ring
            _ = p.1 := by rw [hbez, one_mul]
        · dsimp
          fin_cases i
          calc
            -u₂ * (u₁ * p.1 - α₂ * p.2 0) + u₁ * (u₂ * p.1 + α₁ * p.2 0)
                = (α₁ * u₁ + α₂ * u₂) * p.2 0 := by ring
            _ = p.2 0 := by rw [hbez, one_mul]
      map_add' := fun n m => by
        ext <;> simp [mul_add] <;> ring }
  fst_apply := fun n => by
    simp [zCoord, Fin.sum_univ_two]

/-- Explicit unimodular frame for the $(1, 1)$ diagonal square lattice:
$z = n_1 + n_2$ and $\eta = n_2$, with inverse $n_1 = z - \eta$, $n_2 = \eta$. -/
@[expose] def frameSquare11 : UnimodularFrame 2 ![1, 1] where
  toEquiv :=
    { toFun := fun n => (n 0 + n 1, fun _ => n 1)
      invFun := fun p => ![p.1 - p.2 0, p.2 0]
      left_inv := fun n => by
        ext i
        fin_cases i <;> simp
      right_inv := fun p => by
        ext i
        · simp
        · fin_cases i; simp
      map_add' := fun n m => by
        ext <;> simp; ring }
  fst_apply := fun n => by
    simp [zCoord, Fin.sum_univ_two]

/-- Transverse coordinate relation $w = n_1 - n_2 = z - 2\eta$ for the $(1, 1)$ square lattice. -/
lemma square11_transverse_rel (n : Fin 2 → ℤ) :
    n 0 - n 1 = zCoord ![1, 1] n - 2 * frameSquare11.eta n 0 := by
  simp [zCoord, Fin.sum_univ_two, frameSquare11, UnimodularFrame.eta]
  ring

/-- Explicit unimodular frame for the $(3, 1)$ tilted square lattice:
$z = 3 n_1 + n_2$ and $\eta = n_1$, with inverse $n_1 = \eta$, $n_2 = z - 3\eta$. -/
@[expose] def frameSquare31 : UnimodularFrame 2 ![3, 1] where
  toEquiv :=
    { toFun := fun n => (3 * n 0 + n 1, fun _ => n 0)
      invFun := fun p => ![p.2 0, p.1 - 3 * p.2 0]
      left_inv := fun n => by
        ext i
        fin_cases i <;> simp
      right_inv := fun p => by
        ext i
        · simp
        · fin_cases i; simp
      map_add' := fun n m => by
        ext <;> simp [mul_add]; ring }
  fst_apply := fun n => by
    simp [zCoord, Fin.sum_univ_two]

/-- Transverse coordinate relation $w = n_1 - 3n_2 = -3z + 10\eta$ for the $(3, 1)$ square
lattice. -/
lemma square31_transverse_rel (n : Fin 2 → ℤ) :
    n 0 - 3 * n 1 = -3 * zCoord ![3, 1] n + 10 * frameSquare31.eta n 0 := by
  simp [zCoord, Fin.sum_univ_two, frameSquare31, UnimodularFrame.eta]
  ring

/-- Hermiticity condition $[t(-\vec{l})]^* = t(\vec{l})$ for tight-binding hoppings on
$\mathbb{Z}^d$. -/
@[expose] def IsHermitianHopping {d : ℕ} (t : (Fin d → ℤ) →₀ ℂ) : Prop :=
  ∀ l : Fin d → ℤ, star (t (-l)) = t l

/-- Real-space tight-binding Hamiltonian on $\mathbb{Z}^d$ with anisotropic potential
$V(z(\vec{n}))$ and finitely supported hopping amplitudes $t(\vec{l})$:
$$(\mathcal{H}\psi)_{\vec{n}} = V(z(\vec{n})) \psi_{\vec{n}}
  - \sum_{\vec{l}} t(\vec{l}) \psi_{\vec{n} + \vec{l}}.$$ -/
@[expose] def bravaisHamiltonianOp {d : ℕ} (α : Fin d → ℤ) (V : ℤ → ℝ)
    (t : (Fin d → ℤ) →₀ ℂ) (ψ : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  (V (zCoord α n) : ℂ) * ψ n - ∑ l ∈ t.support, t l * ψ (n + l)

lemma bravaisHamiltonianOp_apply {d : ℕ} (α : Fin d → ℤ) (V : ℤ → ℝ)
    (t : (Fin d → ℤ) →₀ ℂ) (ψ : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    bravaisHamiltonianOp α V t ψ n =
      (V (zCoord α n) : ℂ) * ψ n - ∑ l ∈ t.support, t l * ψ (n + l) := rfl

/-- Lattice parity operator $(\mathcal{P}\psi)_{\vec{n}} = (-1)^{z(\vec{n})} \psi_{-\vec{n}}$. -/
@[expose] noncomputable def parityOp {d : ℕ} (α : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ)
    (n : Fin d → ℤ) : ℂ :=
  ((-1 : ℂ) ^ zCoord α n) * ψ (-n)

/-- Time-reversal operator $(\mathcal{T}\psi)_{\vec{n}} = (\psi_{\vec{n}})^*$. -/
@[expose] def timeReversalOp {d : ℕ} (ψ : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  star (ψ n)

/-- Joint anti-$\mathcal{PT}$ symmetry operator $\mathcal{R} = \mathcal{T} \cdot \mathcal{P}$:
$$(\mathcal{R}\psi)_{\vec{n}} = (-1)^{z(\vec{n})} (\psi_{-\vec{n}})^*.$$ -/
@[expose] noncomputable def antiPTOp {d : ℕ} (α : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ)
    (n : Fin d → ℤ) : ℂ :=
  timeReversalOp (parityOp α ψ) n

lemma antiPTOp_apply {d : ℕ} (α : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    antiPTOp α ψ n = ((-1 : ℂ) ^ zCoord α n) * star (ψ (-n)) := by
  have hsign : star ((-1 : ℂ) ^ zCoord α n) = (-1 : ℂ) ^ zCoord α n := by
    rw [star_zpow₀, star_neg, star_one]
  simp [antiPTOp, timeReversalOp, parityOp, hsign]

@[simp]
lemma parityOp_involutive {d : ℕ} (α : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) :
    parityOp α (parityOp α ψ) = ψ := by
  ext n
  have hneg : ((-1 : ℂ) ^ (-zCoord α n)) = ((-1 : ℂ) ^ zCoord α n)⁻¹ := zpow_neg _ _
  have hne : ((-1 : ℂ) ^ zCoord α n) ≠ 0 := zpow_ne_zero _ (by norm_num)
  simp only [parityOp, zCoord_neg, neg_neg, hneg]
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

@[simp]
lemma timeReversalOp_involutive {d : ℕ} (ψ : (Fin d → ℤ) → ℂ) :
    timeReversalOp (timeReversalOp ψ) = ψ := by
  ext n
  simp [timeReversalOp]

@[simp]
lemma antiPTOp_involutive {d : ℕ} (α : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) :
    antiPTOp α (antiPTOp α ψ) = ψ := by
  ext n
  have hneg : ((-1 : ℂ) ^ (-zCoord α n)) = ((-1 : ℂ) ^ zCoord α n)⁻¹ := zpow_neg _ _
  have hne : ((-1 : ℂ) ^ zCoord α n) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hstar : star ((-1 : ℂ) ^ (-zCoord α n)) = ((-1 : ℂ) ^ (-zCoord α n)) := by
    rw [star_zpow₀, star_neg, star_one]
  simp only [antiPTOp_apply, zCoord_neg, neg_neg, star_mul, hstar, star_star]
  rw [hneg, mul_comm (ψ n), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Symmetric odd slab $z \in [-M, M]$ of size $L = 2M + 1$ along the potential direction. -/
abbrev SlabIndex (M : ℕ) := Finset.Icc (-(M : ℤ)) (M : ℤ)

/-- Momentum-space Bloch Hamiltonian matrix $\mathcal{H}(\vec{k})$ on the symmetric odd slab
$z \in [-M, M]$ at transverse momentum $\vec{k} \in \mathbb{R}^{d-1}$:
$$\mathcal{H}(\vec{k})_{z, z'} = V(z)\delta_{z, z'}
  - \sum_{\substack{\vec{l} \in \mathrm{supp}(t) \\ z(\vec{l}) = z' - z}}
    t(\vec{l}) e^{i \vec{k} \cdot \vec{\eta}(\vec{l})}.$$ -/
@[expose] noncomputable def blochMatrix {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (V : ℤ → ℝ) (t : (Fin d → ℤ) →₀ ℂ) (M : ℕ) (k : Fin (d - 1) → ℝ) :
    Matrix (SlabIndex M) (SlabIndex M) ℂ :=
  Matrix.of fun z z' =>
    (if z = z' then (V z.1 : ℂ) else 0) -
      ∑ l ∈ t.support with zCoord α l = z'.1 - z.1,
        t l * Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ))

lemma blochMatrix_apply {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (V : ℤ → ℝ) (t : (Fin d → ℤ) →₀ ℂ) (M : ℕ) (k : Fin (d - 1) → ℝ)
    (z z' : SlabIndex M) :
    blochMatrix F V t M k z z' =
      (if z = z' then (V z.1 : ℂ) else 0) -
        ∑ l ∈ t.support with zCoord α l = z'.1 - z.1,
          t l * Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ)) :=
  rfl

/-- Plane-wave ansatz $\psi_{\vec{n}} = e^{i \vec{k} \cdot \vec{\eta}(\vec{n})} \phi_{z(\vec{n})}$
separating the transverse momentum $\vec{k}$ from the longitudinal profile $\phi_z$. -/
@[expose] noncomputable def planeWaveAnsatz {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (k : Fin (d - 1) → ℝ) (φ : ℤ → ℂ) (n : Fin d → ℤ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta n j : ℂ)) * φ (zCoord α n)

/-- Applying the real-space tight-binding Hamiltonian to a transverse plane wave reduces
dimensionally to the 1D Bloch kernel in $z$ at momentum $\vec{k}$. -/
theorem bravaisHamiltonianOp_planeWave {d : ℕ} {α : Fin d → ℤ} (F : UnimodularFrame d α)
    (V : ℤ → ℝ) (t : (Fin d → ℤ) →₀ ℂ) (k : Fin (d - 1) → ℝ) (φ : ℤ → ℂ)
    (n : Fin d → ℤ) :
    bravaisHamiltonianOp α V t (planeWaveAnsatz F k φ) n =
      Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta n j : ℂ)) *
        ((V (zCoord α n) : ℂ) * φ (zCoord α n) -
          ∑ l ∈ t.support,
            t l * Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ)) *
              φ (zCoord α n + zCoord α l)) := by
  simp only [bravaisHamiltonianOp_apply, planeWaveAnsatz, zCoord_add, UnimodularFrame.eta_add]
  have hexp : ∀ l : Fin d → ℤ,
      Complex.exp (Complex.I *
        ∑ j : Fin (d - 1), (k j : ℂ) * (((F.eta n + F.eta l) j : ℤ) : ℂ)) =
        Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta n j : ℂ)) *
          Complex.exp (Complex.I * ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ)) := by
    intro l
    rw [← Complex.exp_add]
    congr 1
    have hsum : (∑ j : Fin (d - 1), (k j : ℂ) * (((F.eta n + F.eta l) j : ℤ) : ℂ)) =
        (∑ j : Fin (d - 1), (k j : ℂ) * (F.eta n j : ℂ)) +
          ∑ j : Fin (d - 1), (k j : ℂ) * (F.eta l j : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.add_apply, mul_add]
    rw [hsum, mul_add]
  simp_rw [hexp]
  rw [mul_sub, Finset.mul_sum t.support _ _]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun l _ => ?_
    ring

end

end Papers.arxiv_2409_11336
