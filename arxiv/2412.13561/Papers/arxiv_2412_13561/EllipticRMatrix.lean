module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticGamma.ThetaSpace
public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.DYBEScalar
public import Papers.arxiv_2412_13561.TransferMatrix
public import Papers.arxiv_2412_13561.TrainSymmetry
import all Papers.arxiv_2412_13561.TrainSymmetry
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Elliptic Theta Functions, Felder--Schorr Uniqueness, and the Dynamical $R$-Matrix

Formalizes Section 3.1 of Gerrard--Motegi--Sakai (`arXiv:2412.13561v1`):
* `ellipticTheta` (`[z]` in eq. (14)), oddness, quasi-periodicity (`ellipticTheta_add_tau` with
  the corrected leading minus sign), zero-lattice characterization, continuity for all $\tau$, and
  `EllipticDynamicalRMatrix.IsOddRiemannTheta`.
* `felder_schorr_uniqueness` (Proposition 3.1), specializing
  `EllipticGamma.eq_of_mem_thetaSpace_of_eval_eq` with `cexp (2 * π * I * α)`.
* `IsGenericDynParam` and its closure under coordinate shifts, `Fin.init`, and `shiftedLambda`.
* `ellipticAlpha`, `ellipticBeta`, and `ellipticR` (eq. (17)), Kronecker expansion, ice rule,
  `restrictR` stability, continuity, and the dynamical Yang--Baxter equation `ellipticR_dybe`
  (eq. (18)) via `jmoCheckR_braid_dybe` and continuity extension.
-/

public section

open Complex Filter Topology
open scoped BigOperators Kronecker Matrix Real
open EllipticDynamicalRMatrix

namespace Papers.arxiv_2412_13561

/-! ### 1. Classical odd theta function and Felder--Schorr uniqueness -/

section EllipticTheta

/-- Classical half-integer odd Jacobi theta function $[z] = \theta_1(z \mid \tau)$ (eq. (14)). -/
noncomputable def ellipticTheta (τ z : ℂ) : ℂ := EllipticGamma.jacobiOddSeries τ z

theorem ellipticTheta_def (τ z : ℂ) :
    ellipticTheta τ z = EllipticGamma.jacobiOddSeries τ z := by rfl

/-- Outside the upper half-plane, the defining series diverges and returns `0` by totalization. -/
theorem ellipticTheta_eq_zero_of_not_im_pos {τ : ℂ} (hτ : ¬ 0 < τ.im) (z : ℂ) :
    ellipticTheta τ z = 0 := by
  rw [ellipticTheta_def, EllipticGamma.jacobiOddSeries_def]
  have hns : ¬ Summable fun n : ℤ ↦
      cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) := by
    intro hs
    set c : ℂ := cexp (π * I * τ / 4 + π * I * (z + 1 / 2))
    have hfac : (fun n : ℤ ↦ jacobiTheta₂_term n (z + 1 / 2 + τ / 2) τ) = fun n : ℤ ↦
        c⁻¹ * cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) := by
      ext n; dsimp only [c]
      rw [jacobiTheta₂_term, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    exact hτ ((summable_jacobiTheta₂_term_iff (z + 1 / 2 + τ / 2) τ).mp
      (hfac ▸ hs.mul_left c⁻¹))
  rw [tsum_eq_zero_of_not_summable hns, neg_zero]

@[simp, grind =]
theorem ellipticTheta_neg (τ z : ℂ) : ellipticTheta τ (-z) = -ellipticTheta τ z := by
  by_cases hτ : 0 < τ.im
  · exact EllipticGamma.jacobiOddSeries_neg hτ z
  · simp [ellipticTheta_eq_zero_of_not_im_pos hτ]

@[simp, grind =]
theorem ellipticTheta_zero (τ : ℂ) : ellipticTheta τ 0 = 0 := by
  by_cases hτ : 0 < τ.im
  · exact EllipticGamma.jacobiOddSeries_zero hτ
  · exact ellipticTheta_eq_zero_of_not_im_pos hτ 0

/-- First quasi-periodicity $[z + 1] = -[z]$. -/
theorem ellipticTheta_add_one (τ z : ℂ) : ellipticTheta τ (z + 1) = -ellipticTheta τ z := by
  by_cases hτ : 0 < τ.im
  · exact EllipticGamma.jacobiOddSeries_add_one hτ z
  · simp [ellipticTheta_eq_zero_of_not_im_pos hτ]

/-- Second quasi-periodicity $[z + \tau] = -e^{-2\pi i z - \pi i \tau}[z]$ (note the leading
minus sign missing in eq. (16) of the paper). -/
theorem ellipticTheta_add_tau (τ z : ℂ) :
    ellipticTheta τ (z + τ) = -cexp (-2 * π * I * z - π * I * τ) * ellipticTheta τ z := by
  by_cases hτ : 0 < τ.im
  · exact EllipticGamma.jacobiOddSeries_add_tau hτ z
  · simp [ellipticTheta_eq_zero_of_not_im_pos hτ]

theorem ellipticTheta_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ellipticTheta τ z = 0 ↔ z ∈ EllipticGamma.periodLattice τ :=
  EllipticGamma.jacobiOddSeries_eq_zero_iff hτ z

theorem ellipticTheta_ne_zero_of_notMem {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : z ∉ EllipticGamma.periodLattice τ) : ellipticTheta τ z ≠ 0 :=
  fun h0 ↦ hz ((ellipticTheta_eq_zero_iff hτ z).mp h0)

theorem ellipticTheta_differentiable (τ : ℂ) : Differentiable ℂ (ellipticTheta τ) := by
  by_cases hτ : 0 < τ.im
  · exact EllipticGamma.differentiable_jacobiOddSeries hτ
  · have h0 : ellipticTheta τ = fun _ ↦ 0 := funext (ellipticTheta_eq_zero_of_not_im_pos hτ)
    rw [h0]; exact differentiable_const 0

theorem ellipticTheta_continuous (τ : ℂ) : Continuous (ellipticTheta τ) :=
  (ellipticTheta_differentiable τ).continuous

theorem ellipticTheta_isOddRiemannTheta (τ : ℂ) : IsOddRiemannTheta (ellipticTheta τ) := by
  by_cases hτ : 0 < τ.im
  · exact EllipticGamma.isOddRiemannTheta_jacobiOddSeries hτ
  · refine ⟨ellipticTheta_neg τ, ellipticTheta_zero τ, fun _ _ _ _ ↦ ?_⟩
    simp [ellipticTheta_eq_zero_of_not_im_pos hτ]

theorem countable_periodLattice {τ : ℂ} (hτ : 0 < τ.im) :
    (EllipticGamma.periodLattice τ : Set ℂ).Countable := by
  have hset : (EllipticGamma.periodLattice τ : Set ℂ) =
      ((UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice : Set ℂ) :=
    Set.ext (EllipticGamma.mem_periodLattice_iff_mem_periodPair_lattice hτ)
  rw [hset]; exact (UpperHalfPlane.periodPair ⟨τ, hτ⟩).countable_lattice

/-- **Proposition 3.1 (Felder--Schorr uniqueness)**: elements of $\Theta_n(\chi)$ with
$\chi(1) = (-1)^n$ and $\chi(\tau) = (-1)^n e^{2\pi i \alpha}$ are uniquely determined by their
values at $n$ pairwise $\Gamma_\tau$-inequivalent nodes whose sum is not congruent to $\alpha$
modulo $\Gamma_\tau$. (The exponent uses `cexp (2 * π * I * α)` rather than `cexp α`.) -/
theorem felder_schorr_uniqueness {τ α : ℂ} (hτ : 0 < τ.im) {n : ℕ}
    {χ : AddChar (EllipticGamma.periodLattice τ) ℂˣ}
    (hχ₁ : (χ ⟨1, EllipticGamma.one_mem_periodLattice τ⟩ : ℂ) = (-1 : ℂ) ^ n)
    (hχτ : (χ ⟨τ, EllipticGamma.tau_mem_periodLattice τ⟩ : ℂ) =
      (-1 : ℂ) ^ n * cexp (2 * π * I * α))
    {P Q : ℂ → ℂ} (hP : P ∈ EllipticGamma.thetaSpace τ n χ)
    (hQ : Q ∈ EllipticGamma.thetaSpace τ n χ) {y : Fin n → ℂ}
    (hy_sep : ∀ j k : Fin n, j ≠ k → y j - y k ∉ EllipticGamma.periodLattice τ)
    (hy_sum : (∑ k : Fin n, y k) - α ∉ EllipticGamma.periodLattice τ)
    (heval : ∀ j : Fin n, P (y j) = Q (y j)) : P = Q :=
  EllipticGamma.eq_of_mem_thetaSpace_of_eval_eq hτ hχ₁ hχτ hP hQ hy_sep hy_sum heval

theorem felder_schorr_uniqueness_apply {τ α : ℂ} (hτ : 0 < τ.im) {n : ℕ}
    {χ : AddChar (EllipticGamma.periodLattice τ) ℂˣ}
    (hχ₁ : (χ ⟨1, EllipticGamma.one_mem_periodLattice τ⟩ : ℂ) = (-1 : ℂ) ^ n)
    (hχτ : (χ ⟨τ, EllipticGamma.tau_mem_periodLattice τ⟩ : ℂ) =
      (-1 : ℂ) ^ n * cexp (2 * π * I * α))
    {P Q : ℂ → ℂ} (hP : P ∈ EllipticGamma.thetaSpace τ n χ)
    (hQ : Q ∈ EllipticGamma.thetaSpace τ n χ) {y : Fin n → ℂ}
    (hy_sep : ∀ j k : Fin n, j ≠ k → y j - y k ∉ EllipticGamma.periodLattice τ)
    (hy_sum : (∑ k : Fin n, y k) - α ∉ EllipticGamma.periodLattice τ)
    (heval : ∀ j : Fin n, P (y j) = Q (y j)) (z : ℂ) : P z = Q z :=
  congrFun (felder_schorr_uniqueness hτ hχ₁ hχτ hP hQ hy_sep hy_sum heval) z

end EllipticTheta

/-! ### 2. Generic dynamical parameters -/

section GenericDynParam

/-- Generic dynamical parameter locus: no difference $\lambda_a - \lambda_b + k \gamma$
($a \neq b$, $k \in \mathbb{Z}$) lies in the period lattice $\Gamma_\tau$. -/
def IsGenericDynParam (τ γ : ℂ) {N : ℕ} (lam : Fin N → ℂ) : Prop :=
  ∀ a b : Fin N, a ≠ b → ∀ k : ℤ, lam a - lam b + (k : ℂ) * γ ∉ EllipticGamma.periodLattice τ

@[simp, grind =]
theorem isGenericDynParam_iff (τ γ : ℂ) {N : ℕ} (lam : Fin N → ℂ) :
    IsGenericDynParam τ γ lam ↔
      ∀ a b : Fin N, a ≠ b → ∀ k : ℤ,
        lam a - lam b + (k : ℂ) * γ ∉ EllipticGamma.periodLattice τ := Iff.rfl

theorem IsGenericDynParam.sub_notMem_periodLattice {τ γ : ℂ} {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) {a b : Fin N} (hab : a ≠ b) :
    lam a - lam b ∉ EllipticGamma.periodLattice τ := by simpa using hlam a b hab 0

theorem IsGenericDynParam.theta_sub_add_int_mul_ne_zero {τ γ : ℂ} (hτ : 0 < τ.im) {N : ℕ}
    {lam : Fin N → ℂ} (hlam : IsGenericDynParam τ γ lam) {a b : Fin N} (hab : a ≠ b) (k : ℤ) :
    ellipticTheta τ (lam a - lam b + (k : ℂ) * γ) ≠ 0 :=
  ellipticTheta_ne_zero_of_notMem hτ (hlam a b hab k)

theorem IsGenericDynParam.theta_sub_ne_zero {τ γ : ℂ} (hτ : 0 < τ.im) {N : ℕ}
    {lam : Fin N → ℂ} (hlam : IsGenericDynParam τ γ lam) {a b : Fin N} (hab : a ≠ b) :
    ellipticTheta τ (lam a - lam b) ≠ 0 :=
  ellipticTheta_ne_zero_of_notMem hτ (hlam.sub_notMem_periodLattice hab)

theorem IsGenericDynParam.add_zsmul_single {τ γ : ℂ} {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (c : ℤ) (μ : Fin N) :
    IsGenericDynParam τ γ (lam + c • (Pi.single μ γ : Fin N → ℂ)) := by
  intro a b hab k
  have hpt : ∀ x : Fin N,
      (lam + c • (Pi.single μ γ : Fin N → ℂ)) x =
        lam x + (c : ℂ) * (Pi.single μ γ : Fin N → ℂ) x :=
    fun x ↦ by rw [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]
  by_cases ha : a = μ <;> by_cases hb : b = μ
  · exact absurd (ha.trans hb.symm) hab
  · have heq : (lam + c • (Pi.single μ γ : Fin N → ℂ)) a -
        (lam + c • (Pi.single μ γ : Fin N → ℂ)) b + (k : ℂ) * γ =
        lam a - lam b + ((k + c : ℤ) : ℂ) * γ := by
      rw [hpt a, hpt b, ha, Pi.single_eq_same, Pi.single_eq_of_ne hb]; push_cast; ring
    rw [heq]; exact hlam a b hab _
  · have heq : (lam + c • (Pi.single μ γ : Fin N → ℂ)) a -
        (lam + c • (Pi.single μ γ : Fin N → ℂ)) b + (k : ℂ) * γ =
        lam a - lam b + ((k - c : ℤ) : ℂ) * γ := by
      rw [hpt a, hpt b, hb, Pi.single_eq_same, Pi.single_eq_of_ne ha]; push_cast; ring
    rw [heq]; exact hlam a b hab _
  · have heq : (lam + c • (Pi.single μ γ : Fin N → ℂ)) a -
        (lam + c • (Pi.single μ γ : Fin N → ℂ)) b + (k : ℂ) * γ =
        lam a - lam b + (k : ℂ) * γ := by
      rw [hpt a, hpt b, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb]; ring
    rw [heq]; exact hlam a b hab k

theorem IsGenericDynParam.sub_zsmul_single {τ γ : ℂ} {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (c : ℤ) (μ : Fin N) :
    IsGenericDynParam τ γ (lam - c • (Pi.single μ γ : Fin N → ℂ)) := by
  simpa [neg_smul, sub_eq_add_neg] using hlam.add_zsmul_single (-c) μ

theorem IsGenericDynParam.add_single {τ γ : ℂ} {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (μ : Fin N) :
    IsGenericDynParam τ γ (lam + (Pi.single μ γ : Fin N → ℂ)) := by
  simpa using hlam.add_zsmul_single 1 μ

theorem IsGenericDynParam.sub_single {τ γ : ℂ} {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (μ : Fin N) :
    IsGenericDynParam τ γ (lam - (Pi.single μ γ : Fin N → ℂ)) := by
  simpa using hlam.sub_zsmul_single 1 μ

theorem IsGenericDynParam.sub_sum_single {τ γ : ℂ} {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) {ι : Type*} (s : Finset ι) (f : ι → Fin N) :
    IsGenericDynParam τ γ (lam - ∑ i ∈ s, (Pi.single (f i) γ : Fin N → ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hlam
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_comm (Pi.single (f a) γ : Fin N → ℂ), sub_add_eq_sub_sub]
    exact ih.sub_single (f a)

theorem IsGenericDynParam.add_sum_single {τ γ : ℂ} {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) {ι : Type*} (s : Finset ι) (f : ι → Fin N) :
    IsGenericDynParam τ γ (lam + ∑ i ∈ s, (Pi.single (f i) γ : Fin N → ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hlam
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_comm (Pi.single (f a) γ : Fin N → ℂ), ← add_assoc]
    exact ih.add_single (f a)

theorem IsGenericDynParam.sub_nsmul_single {τ γ : ℂ} {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (n : ℕ) (μ : Fin N) :
    IsGenericDynParam τ γ (lam - n • (Pi.single μ γ : Fin N → ℂ)) := by
  simpa using hlam.sub_zsmul_single n μ

theorem IsGenericDynParam.add_nsmul_single {τ γ : ℂ} {N : ℕ} {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (n : ℕ) (μ : Fin N) :
    IsGenericDynParam τ γ (lam + n • (Pi.single μ γ : Fin N → ℂ)) := by
  simpa using hlam.add_zsmul_single n μ

theorem IsGenericDynParam.init {τ γ : ℂ} {N : ℕ} {lam : Fin (N + 1) → ℂ}
    (hlam : IsGenericDynParam τ γ lam) : IsGenericDynParam τ γ (Fin.init lam) :=
  fun a b hab k ↦ hlam a.castSucc b.castSucc (fun h ↦ hab (Fin.castSucc_injective N h)) k

theorem IsGenericDynParam.shiftedLambda {τ γ : ℂ} {m : ℕ} (L_I : Fin m → ℕ)
    (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2)) {lam : Fin (m + 2) → ℂ}
    (hlam : IsGenericDynParam τ γ lam) (p : Fin (m + 1)) :
    IsGenericDynParam τ γ (shiftedLambda γ L_I col_I lam p) := by
  rw [shiftedLambda_def]
  have hind : ∀ t : Finset (Fin m), IsGenericDynParam τ γ
      (lam + ∑ q ∈ t, if p ≤ q.castSucc then
        ∑ j : Fin (L_I q), (Pi.single (col_I q j) γ : Fin (m + 2) → ℂ) else 0) :=
    fun t ↦ by
      classical
      induction t using Finset.induction with
      | empty => simpa using hlam
      | @insert q t hq ih =>
        rw [Finset.sum_insert hq]
        by_cases hqp : p ≤ q.castSucc
        · rw [ite_eq_left hqp,
            add_comm (∑ j : Fin (L_I q), (Pi.single (col_I q j) γ : Fin (m + 2) → ℂ)),
            ← add_assoc]
          exact ih.add_sum_single Finset.univ (col_I q)
        · rw [ite_eq_right hqp, zero_add]; exact ih
  exact hind Finset.univ

theorem IsGenericDynParam.shiftedLambdaOfColor {τ γ : ℂ} {m : ℕ} (L_I : Fin m → ℕ)
    (col : ℕ → Fin (m + 2)) {lam : Fin (m + 2) → ℂ} (hlam : IsGenericDynParam τ γ lam)
    (p : Fin (m + 1)) : IsGenericDynParam τ γ (shiftedLambdaOfColor γ L_I col lam p) := by
  rw [shiftedLambdaOfColor_def]; exact hlam.shiftedLambda L_I _ p

end GenericDynParam

/-! ### 3. Elliptic dynamical $R$-matrix and core properties -/

section EllipticRMatrix

/-- Boltzmann weight $\alpha(z, t) = [z][t + \gamma] / [t]$ (eq. (17)). -/
noncomputable def ellipticAlpha (τ γ z t : ℂ) : ℂ :=
  ellipticTheta τ z * ellipticTheta τ (t + γ) / ellipticTheta τ t

/-- Boltzmann weight $\beta(z, t) = -[z + t][\gamma] / [t]$ (eq. (17)). -/
noncomputable def ellipticBeta (τ γ z t : ℂ) : ℂ :=
  -(ellipticTheta τ (z + t) * ellipticTheta τ γ / ellipticTheta τ t)

theorem ellipticAlpha_def (τ γ z t : ℂ) :
    ellipticAlpha τ γ z t =
      ellipticTheta τ z * ellipticTheta τ (t + γ) / ellipticTheta τ t := by rfl

theorem ellipticBeta_def (τ γ z t : ℂ) :
    ellipticBeta τ γ z t =
      -(ellipticTheta τ (z + t) * ellipticTheta τ γ / ellipticTheta τ t) := by rfl

/-- Elliptic dynamical $R$-matrix $R(z, w, \lambda)$ for $E_{\tau, \gamma}(\mathfrak{gl}_N)$
(eq. (17) and Figures `ell-r_matrix-{1,2,3}`). -/
noncomputable def ellipticR (τ γ : ℂ) {N : ℕ} (z w : ℂ) (lam : Fin N → ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun p q ↦
    if p = q then
      if p.1 = p.2 then ellipticTheta τ (z - w - γ)
      else ellipticAlpha τ γ (z - w) (lam p.1 - lam p.2)
    else if p = q.swap then
      ellipticBeta τ γ (z - w) (lam p.1 - lam p.2)
    else 0

theorem ellipticR_def (τ γ : ℂ) {N : ℕ} (z w : ℂ) (lam : Fin N → ℂ) :
    ellipticR τ γ z w lam =
      Matrix.of fun p q ↦
        if p = q then
          if p.1 = p.2 then ellipticTheta τ (z - w - γ)
          else ellipticAlpha τ γ (z - w) (lam p.1 - lam p.2)
        else if p = q.swap then
          ellipticBeta τ γ (z - w) (lam p.1 - lam p.2)
        else 0 := by rfl

@[simp, grind =]
theorem ellipticR_apply_diag_same (τ γ : ℂ) {N : ℕ} (z w : ℂ) (lam : Fin N → ℂ) (i : Fin N) :
    ellipticR τ γ z w lam (i, i) (i, i) = ellipticTheta τ (z - w - γ) := by
  simp [ellipticR_def]

@[simp, grind =]
theorem ellipticR_apply_diag_ne (τ γ : ℂ) {N : ℕ} (z w : ℂ) (lam : Fin N → ℂ) {i j : Fin N}
    (hij : i ≠ j) :
    ellipticR τ γ z w lam (i, j) (i, j) = ellipticAlpha τ γ (z - w) (lam i - lam j) := by
  simp [ellipticR_def, hij]

@[simp, grind =]
theorem ellipticR_apply_swap (τ γ : ℂ) {N : ℕ} (z w : ℂ) (lam : Fin N → ℂ) {i j : Fin N}
    (hij : i ≠ j) :
    ellipticR τ γ z w lam (i, j) (j, i) = ellipticBeta τ γ (z - w) (lam i - lam j) := by
  have hne : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
  simp [ellipticR_def, hne]

theorem ellipticR_apply_eq_zero (τ γ : ℂ) {N : ℕ} (z w : ℂ) (lam : Fin N → ℂ)
    {p q : Fin N × Fin N} (h1 : p ≠ q) (h2 : p ≠ q.swap) :
    ellipticR τ γ z w lam p q = 0 := by
  simp [ellipticR_def, h1, h2]

/-- Matrix-unit Kronecker decomposition of `ellipticR` matching eq. (17). -/
theorem ellipticR_eq_sum_kronecker (τ γ : ℂ) (N : ℕ) (z w : ℂ) (lam : Fin N → ℂ) :
    ellipticR τ γ z w lam =
      (∑ i : Fin N, ellipticTheta τ (z - w - γ) •
          (Matrix.single i i (1 : ℂ) ⊗ₖ Matrix.single i i (1 : ℂ))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
          ellipticAlpha τ γ (z - w) (lam p.1 - lam p.2) •
            (Matrix.single p.1 p.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 p.2 (1 : ℂ))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
          ellipticBeta τ γ (z - w) (lam p.1 - lam p.2) •
            (Matrix.single p.1 p.2 (1 : ℂ) ⊗ₖ Matrix.single p.2 p.1 (1 : ℂ))) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul]
  have h1 : (∑ i : Fin N, ellipticTheta τ (z - w - γ) *
      ((if i = a ∧ i = c then (1 : ℂ) else 0) * (if i = b ∧ i = d then 1 else 0))) =
      if a = b ∧ a = c ∧ b = d then ellipticTheta τ (z - w - γ) else 0 := by
    by_cases h : a = b ∧ a = c ∧ b = d
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi])
        (by simp)]; simp
    · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with ha hb
      · exact (h ⟨ha.1.symm.trans hb.1, ha.1.symm.trans ha.2, hb.1.symm.trans hb.2⟩).elim
      all_goals simp
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
      ellipticAlpha τ γ (z - w) (lam p.1 - lam p.2) *
        ((if p.1 = a ∧ p.1 = c then (1 : ℂ) else 0) * (if p.2 = b ∧ p.2 = d then 1 else 0))) =
      if a ≠ b ∧ a = c ∧ b = d then ellipticAlpha τ γ (z - w) (lam a - lam b) else 0 := by
    by_cases h : a ≠ b ∧ a = c ∧ b = d
    · rcases h with ⟨hab, rfl, rfl⟩
      rw [ite_eq_left ⟨hab, rfl, rfl⟩, Finset.sum_eq_single (a, b) (fun p _ hp ↦ by
        split_ifs with h1 h2
        · exact (hp (Prod.ext h1.1 h2.1)).elim
        all_goals simp) (by simp [hab])]; simp
    · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      split_ifs with h1 h2
      · exact (h ⟨fun hab ↦ hne (by rw [h1.1, h2.1, hab]),
          h1.1.symm.trans h1.2, h2.1.symm.trans h2.2⟩).elim
      all_goals simp
  have h3 : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
      ellipticBeta τ γ (z - w) (lam p.1 - lam p.2) *
        ((if p.1 = a ∧ p.2 = c then (1 : ℂ) else 0) * (if p.2 = b ∧ p.1 = d then 1 else 0))) =
      if a ≠ b ∧ a = d ∧ b = c then ellipticBeta τ γ (z - w) (lam a - lam b) else 0 := by
    by_cases h : a ≠ b ∧ a = d ∧ b = c
    · rcases h with ⟨hab, rfl, rfl⟩
      rw [ite_eq_left ⟨hab, rfl, rfl⟩, Finset.sum_eq_single (a, b) (fun p _ hp ↦ by
        split_ifs with h1 h2
        · exact (hp (Prod.ext h1.1 h2.1)).elim
        all_goals simp) (by simp [hab])]; simp
    · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      split_ifs with h1 h2
      · exact (h ⟨fun hab ↦ hne (by rw [h1.1, h2.1, hab]),
          h1.1.symm.trans h2.2, h2.1.symm.trans h1.2⟩).elim
      all_goals simp
  rw [h1, h2, h3]
  by_cases hdiag : (a, b) = (c, d)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    by_cases hab : a = b <;> simp [hab]
  · have hne_diag : ¬(a = c ∧ b = d) := fun ⟨h1, h2⟩ ↦ hdiag (Prod.ext h1 h2)
    by_cases hsw : (a, b) = (d, c)
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h ↦ hdiag (Prod.ext h h.symm)
      simp [hab]
    · have hne_sw : ¬(a = d ∧ b = c) := fun ⟨h1, h2⟩ ↦ hsw (Prod.ext h1 h2)
      rw [ellipticR_apply_eq_zero _ _ _ _ _ hdiag hsw]
      simp [hne_diag, hne_sw]

theorem isIceVertex_ellipticR (τ γ : ℂ) (N : ℕ) : IsIceVertex (@ellipticR τ γ N) := by
  rw [isIceVertex_iff]; exact fun z w lam _ _ h1 h2 ↦ ellipticR_apply_eq_zero τ γ z w lam h1 h2

@[simp]
theorem restrictR_ellipticR (τ γ : ℂ) {N : ℕ} (lamTop : ℂ) :
    restrictR lamTop (@ellipticR τ γ (N + 1)) = @ellipticR τ γ N := by
  funext z w lam; ext ⟨a, b⟩ ⟨c, d⟩
  rw [restrictR_apply]
  by_cases hdiag : (a, b) = (c, d)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    by_cases hab : a = b <;> simp [hab, Fin.castSucc_inj]
  · have hne_diag : ¬(a = c ∧ b = d) := fun ⟨h1, h2⟩ ↦ hdiag (Prod.ext h1 h2)
    by_cases hsw : (a, b) = (d, c)
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h ↦ hdiag (Prod.ext h h.symm)
      simp [hab, Fin.castSucc_inj]
    · have hne_sw : ¬(a = d ∧ b = c) := fun ⟨h1, h2⟩ ↦ hsw (Prod.ext h1 h2)
      rw [ellipticR_apply_eq_zero _ _ _ _ _ hdiag hsw,
        ellipticR_apply_eq_zero _ _ _ _ _
          (fun h ↦ hne_diag ⟨Fin.castSucc_inj.mp (Prod.mk.inj h).1,
            Fin.castSucc_inj.mp (Prod.mk.inj h).2⟩)
          (fun h ↦ hne_sw ⟨Fin.castSucc_inj.mp (Prod.mk.inj h).1,
            Fin.castSucc_inj.mp (Prod.mk.inj h).2⟩)]

theorem ellipticR_continuous (τ γ : ℂ) {N : ℕ} (lam : Fin N → ℂ) (p q : Fin N × Fin N) :
    Continuous (fun zw : ℂ × ℂ ↦ ellipticR τ γ zw.1 zw.2 lam p q) := by
  have hdiff : Continuous (fun zw : ℂ × ℂ ↦ zw.1 - zw.2) := continuous_fst.sub continuous_snd
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  by_cases hdiag : (a, b) = (c, d)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    by_cases hab : a = b
    · subst hab; simp only [ellipticR_apply_diag_same]
      exact (ellipticTheta_continuous τ).comp (hdiff.sub continuous_const)
    · simp only [ellipticR_apply_diag_ne _ _ _ _ _ hab, ellipticAlpha_def]
      exact (((ellipticTheta_continuous τ).comp hdiff).mul continuous_const).div_const _
  · by_cases hsw : (a, b) = (d, c)
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h ↦ hdiag (by rw [h])
      simp only [ellipticR_apply_swap _ _ _ _ _ hab, ellipticBeta_def]
      exact ((((ellipticTheta_continuous τ).comp
        (hdiff.add continuous_const)).mul continuous_const).div_const _).neg
    · simp only [ellipticR_apply_eq_zero _ _ _ _ _ hdiag hsw]; exact continuous_const

theorem ellipticR_continuous_entry (τ γ : ℂ) {N : ℕ} (lam : Fin N → ℂ) (p q : Fin N × Fin N)
    {X : Type*} [TopologicalSpace X] {fz fw : X → ℂ} (hfz : Continuous fz)
    (hfw : Continuous fw) :
    Continuous (fun x ↦ ellipticR τ γ (fz x) (fw x) lam p q) :=
  (ellipticR_continuous τ γ lam p q).comp (hfz.prodMk hfw)

theorem ellipticR_zero_gamma (τ : ℂ) {N : ℕ} (z w : ℂ) {lam : Fin N → ℂ}
    (hlam : IsGenericDynParam τ 0 lam) :
    ellipticR τ 0 z w lam =
      ellipticTheta τ (z - w) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases hdiag : (a, b) = (c, d)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [ellipticR_apply_diag_ne _ _ _ _ _ hab, ellipticAlpha_def, add_zero,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      by_cases hτ : 0 < τ.im
      · exact mul_div_cancel_right₀ _ (hlam.theta_sub_ne_zero hτ hab)
      · simp [ellipticTheta_eq_zero_of_not_im_pos hτ]
  · by_cases hsw : (a, b) = (d, c)
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h ↦ hdiag (by rw [h])
      simp [ellipticR_apply_swap _ _ _ _ _ hab, ellipticBeta_def, hdiag]
    · simp [ellipticR_apply_eq_zero _ _ _ _ _ hdiag hsw, hdiag]

end EllipticRMatrix

/-! ### 4. Bridge to `jmoCheckR` and the dynamical Yang--Baxter equation -/

section DYBEBridge

private theorem perm12_mul_apply {K : Type*} [Semiring K] {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed12 (flipMatrix N : Matrix _ _ K) * M) (a, b, c) q = M (b, a, c) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a, c)
    (fun ⟨r1, r2, r3⟩ _ hr ↦ by
      have h0 : embed12 (flipMatrix N : Matrix _ _ K) (a, b, c) (r1, r2, r3) = 0 := by
        simp only [embed12_apply, flipMatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq]
        split_ifs with h1 h2
        · exact absurd (Prod.ext h2.2.symm (Prod.ext h2.1.symm h1.symm)) hr
        all_goals rfl
      rw [h0, zero_mul]) (by simp)]
  simp [embed12_apply, flipMatrix_apply]

private theorem perm23_mul_apply {K : Type*} [Semiring K] {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed23 (flipMatrix N : Matrix _ _ K) * M) (a, b, c) q = M (a, c, b) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, c, b)
    (fun ⟨r1, r2, r3⟩ _ hr ↦ by
      have h0 : embed23 (flipMatrix N : Matrix _ _ K) (a, b, c) (r1, r2, r3) = 0 := by
        simp only [embed23_apply, flipMatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq]
        split_ifs with h1 h2
        · exact absurd (Prod.ext h1.symm (Prod.ext h2.2.symm h2.1.symm)) hr
        all_goals rfl
      rw [h0, zero_mul]) (by simp)]
  simp [embed23_apply, flipMatrix_apply]

private theorem perm13_mul_apply {K : Type*} [Semiring K] {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed13 (flipMatrix N : Matrix _ _ K) * M) (a, b, c) q = M (c, b, a) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c, b, a)
    (fun ⟨r1, r2, r3⟩ _ hr ↦ by
      have h0 : embed13 (flipMatrix N : Matrix _ _ K) (a, b, c) (r1, r2, r3) = 0 := by
        simp only [embed13_apply, flipMatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq]
        split_ifs with h1 h2
        · exact absurd (Prod.ext h2.2.symm (Prod.ext h1.symm h2.1.symm)) hr
        all_goals rfl
      rw [h0, zero_mul]) (by simp)]
  simp [embed13_apply, flipMatrix_apply]

private theorem mul_perm12_apply {K : Type*} [Semiring K] {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (p : Fin N × Fin N × Fin N) (a b c : Fin N) :
    (M * embed12 (flipMatrix N : Matrix _ _ K)) p (a, b, c) = M p (b, a, c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a, c)
    (fun ⟨r1, r2, r3⟩ _ hr ↦ by
      have h0 : embed12 (flipMatrix N : Matrix _ _ K) (r1, r2, r3) (a, b, c) = 0 := by
        simp only [embed12_apply, flipMatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq]
        split_ifs with h1 h2
        · exact absurd (Prod.ext h2.1 (Prod.ext h2.2 h1)) hr
        all_goals rfl
      rw [h0, mul_zero]) (by simp)]
  simp [embed12_apply, flipMatrix_apply]

private theorem mul_perm23_apply {K : Type*} [Semiring K] {N : ℕ}
    (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (p : Fin N × Fin N × Fin N) (a b c : Fin N) :
    (M * embed23 (flipMatrix N : Matrix _ _ K)) p (a, b, c) = M p (a, c, b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, c, b)
    (fun ⟨r1, r2, r3⟩ _ hr ↦ by
      have h0 : embed23 (flipMatrix N : Matrix _ _ K) (r1, r2, r3) (a, b, c) = 0 := by
        simp only [embed23_apply, flipMatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq]
        split_ifs with h1 h2
        · exact absurd (Prod.ext h1 (Prod.ext h2.1 h2.2)) hr
        all_goals rfl
      rw [h0, mul_zero]) (by simp)]
  simp [embed23_apply, flipMatrix_apply]

private theorem perm13_mul_self {K : Type*} [Semiring K] (N : ℕ) :
    embed13 (flipMatrix N : Matrix _ _ K) * embed13 (flipMatrix N : Matrix _ _ K) = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [perm13_mul_apply, embed13_apply, flipMatrix_apply, Matrix.one_apply]
  by_cases ha : a = d <;> by_cases hb : b = e <;> by_cases hc : c = f <;> simp [ha, hb, hc]

private theorem perm13_eq_23_12_23 {K : Type*} [Semiring K] (N : ℕ) :
    embed13 (flipMatrix N : Matrix _ _ K) =
      embed23 (flipMatrix N) * embed12 (flipMatrix N) * embed23 (flipMatrix N) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.mul_assoc, perm23_mul_apply, perm12_mul_apply, embed23_apply, embed13_apply,
    flipMatrix_apply, flipMatrix_apply]
  by_cases hb : b = e <;> by_cases ha : a = f <;> by_cases hc : c = d <;> simp [hb, ha, hc]

private theorem perm13_eq_12_23_12 {K : Type*} [Semiring K] (N : ℕ) :
    embed13 (flipMatrix N : Matrix _ _ K) =
      embed12 (flipMatrix N) * embed23 (flipMatrix N) * embed12 (flipMatrix N) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.mul_assoc, perm12_mul_apply, perm23_mul_apply, embed12_apply, embed13_apply,
    flipMatrix_apply, flipMatrix_apply]
  by_cases hb : b = e <;> by_cases ha : a = f <;> by_cases hc : c = d <;> simp [hb, ha, hc]

private theorem perm13_mul_lhs_eq_braid {K : Type*} [Semiring K] {N : ℕ}
    (F12 F23 : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (M13 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed13 (flipMatrix N) * (embed12Shifted F12 * embed13 M13 * embed23Shifted F23) =
      embed23Shifted (fun μ ↦ flipMatrix N * F12 μ) * embed12 (flipMatrix N * M13) *
        embed23Shifted (fun μ ↦ flipMatrix N * F23 μ) := by
  have h1 : embed12 (flipMatrix N) * embed23 (flipMatrix N) * embed12Shifted F12 =
      embed23Shifted F12 * (embed12 (flipMatrix N) * embed23 (flipMatrix N)) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [Matrix.mul_assoc, perm12_mul_apply, perm23_mul_apply, ← Matrix.mul_assoc,
      mul_perm23_apply, mul_perm12_apply]
    simp [embed12Shifted_apply, embed23Shifted_apply]
  have h2 : embed12 (flipMatrix N) * embed23 (flipMatrix N) * embed13 M13 =
      embed12 (flipMatrix N * M13) * embed23 (flipMatrix N) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [Matrix.mul_assoc, perm12_mul_apply, perm23_mul_apply, mul_perm23_apply]
    simp [embed13_apply, embed12_apply]
  have h3 : ∀ F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      embed23 (flipMatrix N) * embed23Shifted F =
        embed23Shifted (fun μ ↦ flipMatrix N * F μ) := fun F ↦ by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩; rw [perm23_mul_apply]; simp [embed23Shifted_apply]
  calc embed13 (flipMatrix N) * (embed12Shifted F12 * embed13 M13 * embed23Shifted F23)
      = embed23 (flipMatrix N) * ((embed12 (flipMatrix N) * embed23 (flipMatrix N)) *
          embed12Shifted F12) * embed13 M13 * embed23Shifted F23 := by
        rw [perm13_eq_23_12_23]; simp only [Matrix.mul_assoc]
    _ = (embed23 (flipMatrix N) * embed23Shifted F12) *
          ((embed12 (flipMatrix N) * embed23 (flipMatrix N)) * embed13 M13) *
          embed23Shifted F23 := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = embed23Shifted (fun μ ↦ flipMatrix N * F12 μ) * embed12 (flipMatrix N * M13) *
          (embed23 (flipMatrix N) * embed23Shifted F23) := by
        rw [h2, h3 F12]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h3 F23]

private theorem perm13_mul_rhs_eq_braid {K : Type*} [Semiring K] {N : ℕ}
    (M23 M12 : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (F13 : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed13 (flipMatrix N) * (embed23 M23 * embed13Shifted F13 * embed12 M12) =
      embed12 (flipMatrix N * M23) * embed23Shifted (fun μ ↦ flipMatrix N * F13 μ) *
        embed12 (flipMatrix N * M12) := by
  have h1 : embed23 (flipMatrix N) * embed12 (flipMatrix N) * embed23 M23 =
      embed12 M23 * (embed23 (flipMatrix N) * embed12 (flipMatrix N)) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [Matrix.mul_assoc, perm23_mul_apply, perm12_mul_apply, ← Matrix.mul_assoc,
      mul_perm12_apply, mul_perm23_apply]
    simp [embed23_apply, embed12_apply]
  have h2 : embed23 (flipMatrix N) * embed12 (flipMatrix N) * embed13Shifted F13 =
      embed23Shifted (fun μ ↦ flipMatrix N * F13 μ) * embed12 (flipMatrix N) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [Matrix.mul_assoc, perm23_mul_apply, perm12_mul_apply, mul_perm12_apply]
    simp [embed13Shifted_apply, embed23Shifted_apply]
  have h3 : ∀ M : Matrix (Fin N × Fin N) (Fin N × Fin N) K,
      embed12 (flipMatrix N) * embed12 M = embed12 (flipMatrix N * M) := fun M ↦ by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩; rw [perm12_mul_apply]; simp [embed12_apply]
  calc embed13 (flipMatrix N) * (embed23 M23 * embed13Shifted F13 * embed12 M12)
      = embed12 (flipMatrix N) * ((embed23 (flipMatrix N) * embed12 (flipMatrix N)) *
          embed23 M23) * embed13Shifted F13 * embed12 M12 := by
        rw [perm13_eq_12_23_12]; simp only [Matrix.mul_assoc]
    _ = (embed12 (flipMatrix N) * embed12 M23) *
          ((embed23 (flipMatrix N) * embed12 (flipMatrix N)) * embed13Shifted F13) *
          embed12 M12 := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = embed12 (flipMatrix N * M23) * embed23Shifted (fun μ ↦ flipMatrix N * F13 μ) *
          (embed12 (flipMatrix N) * embed12 M12) := by
        rw [h2, h3 M23]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h3 M12]

/-- Exact relation between `ellipticR` and the symmetric JMO braid matrix `jmoCheckR (-1)`. -/
theorem ellipticR_eq_smul_flipMatrix_mul_jmoCheckR {τ γ : ℂ} (hτ : 0 < τ.im) (hγ : γ ≠ 0)
    {N : ℕ} {z w : ℂ} {lam : Fin N → ℂ}
    (hzw : z - w - γ ∉ EllipticGamma.periodLattice τ) (hlam : IsGenericDynParam τ γ lam) :
    ellipticR τ γ z w lam =
      ellipticTheta τ (z - w - γ) •
        (flipMatrix N *
          jmoCheckR (-1) (fun t ↦ ellipticTheta τ ((-γ) * t)) N
            ((z - w) / (-γ)) ((-γ)⁻¹ • lam)) := by
  let θ : ℂ → ℂ := fun t ↦ ellipticTheta τ ((-γ) * t)
  let u : ℂ := (z - w) / (-γ)
  let s : Fin N → ℂ := (-γ)⁻¹ • lam
  have hmg : (-γ) ≠ 0 := neg_ne_zero.mpr hγ
  have hu1 : (-γ) * (u + 1) = z - w - γ := by dsimp [u]; field_simp [hmg]; ring
  have hu : (-γ) * u = z - w := by dsimp [u]; field_simp [hmg]
  have ht : ∀ x y : Fin N, (-γ) * (s x - s y) = lam x - lam y := fun x y ↦ by
    simp only [s, Pi.smul_apply, smul_eq_mul]; field_simp [hmg]; ring
  have ht1 : ∀ x y : Fin N, (-γ) * (s x - s y + (-1 : ℂ)) = lam x - lam y + γ := fun x y ↦ by
    simp only [s, Pi.smul_apply, smul_eq_mul]; field_simp [hmg]; ring
  have htu : ∀ x y : Fin N, (-γ) * (s x - s y + u) = z - w + (lam x - lam y) := fun x y ↦ by
    simp only [s, u, Pi.smul_apply, smul_eq_mul]; field_simp [hmg]; ring
  have h1 : ellipticTheta τ (z - w - γ) ≠ 0 := ellipticTheta_ne_zero_of_notMem hτ hzw
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.smul_apply, smul_eq_mul, flipMatrix_mul_apply, Prod.swap_prod_mk]
  by_cases hdiag : (a, b) = (c, d)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    by_cases hab : a = b
    · subst hab; simp [jmoCheckR_apply_same]
    · rw [ellipticR_apply_diag_ne _ _ _ _ _ hab, jmoCheckR_apply_swap _ _ _ _ _ (Ne.symm hab),
        jmoB_def, ellipticAlpha_def]
      rw [hu1, hu, ht a b, ht1 a b]
      have h2 := hlam.theta_sub_ne_zero hτ hab
      field_simp [h1, h2]
  · by_cases hsw : (a, b) = (d, c)
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      have hab : a ≠ b := fun h ↦ hdiag (by rw [h])
      rw [ellipticR_apply_swap _ _ _ _ _ hab, jmoCheckR_apply_diag _ _ _ _ _ (Ne.symm hab),
        jmoC_def, ellipticBeta_def]
      rw [mul_one, ellipticTheta_neg, hu1, ht a b, htu a b]
      have h2 := hlam.theta_sub_ne_zero hτ hab
      field_simp [h1, h2]
    · rw [ellipticR_apply_eq_zero _ _ _ _ _ hdiag hsw, jmoCheckR_apply_eq_zero _ _ _ _ _
        (fun h ↦ hsw (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
        (fun h ↦ hdiag (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))),
        mul_zero]

private theorem flipMatrix_mul_ellipticR {τ γ : ℂ} (hτ : 0 < τ.im) (hγ : γ ≠ 0) {N : ℕ}
    {z w : ℂ} {lam : Fin N → ℂ} (hzw : z - w - γ ∉ EllipticGamma.periodLattice τ)
    (hlam : IsGenericDynParam τ γ lam) :
    flipMatrix N * ellipticR τ γ z w lam =
      ellipticTheta τ (z - w - γ) •
        jmoCheckR (-1) (fun t ↦ ellipticTheta τ ((-γ) * t)) N
          ((z - w) / (-γ)) ((-γ)⁻¹ • lam) := by
  rw [ellipticR_eq_smul_flipMatrix_mul_jmoCheckR hτ hγ hzw hlam, Matrix.mul_smul,
    ← Matrix.mul_assoc, flipMatrix_mul_self, Matrix.one_mul]

private theorem neg_inv_smul_sub_single {γ : ℂ} (hγ : γ ≠ 0) {N : ℕ} (lam : Fin N → ℂ)
    (μ : Fin N) : (-γ)⁻¹ • (lam - Pi.single μ γ) = dynShift ((-γ)⁻¹ • lam) μ := by
  ext j; simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, dynShift_apply]
  split_ifs <;> field_simp [hγ] <;> ring

private theorem ellipticR_dybe_open {τ γ : ℂ} (hτ : 0 < τ.im) (hγ : γ ≠ 0) {N : ℕ}
    {z₁ z₂ z₃ : ℂ} {lam : Fin N → ℂ} (hlam : IsGenericDynParam τ γ lam)
    (h12 : z₁ - z₂ - γ ∉ EllipticGamma.periodLattice τ)
    (h23 : z₂ - z₃ - γ ∉ EllipticGamma.periodLattice τ)
    (h13 : z₁ - z₃ - γ ∉ EllipticGamma.periodLattice τ) :
    embed12Shifted (fun μ ↦ ellipticR τ γ z₁ z₂ (lam - Pi.single μ γ)) *
        embed13 (ellipticR τ γ z₁ z₃ lam) *
        embed23Shifted (fun μ ↦ ellipticR τ γ z₂ z₃ (lam - Pi.single μ γ)) =
      embed23 (ellipticR τ γ z₂ z₃ lam) *
        embed13Shifted (fun μ ↦ ellipticR τ γ z₁ z₃ (lam - Pi.single μ γ)) *
        embed12 (ellipticR τ γ z₁ z₂ lam) := by
  have : IsOddRiemannTheta (fun t ↦ ellipticTheta τ ((-γ) * t)) := by
    simpa only [one_mul] using (ellipticTheta_isOddRiemannTheta τ).const_mul_comp_mul 1 (-γ)
  let θ : ℂ → ℂ := fun t ↦ ellipticTheta τ ((-γ) * t)
  let u : ℂ := (z₁ - z₂) / (-γ)
  let v : ℂ := (z₂ - z₃) / (-γ)
  let s : Fin N → ℂ := (-γ)⁻¹ • lam
  have hmg : (-γ) ≠ 0 := neg_ne_zero.mpr hγ
  have huv_eq : u + v = (z₁ - z₃) / (-γ) := by dsimp [u, v]; field_simp [hmg]; ring
  have hu : θ (u + 1) ≠ 0 := by
    dsimp [θ, u]; rw [show (-γ) * ((z₁ - z₂) / (-γ) + 1) = z₁ - z₂ - γ by field_simp [hmg]; ring]
    exact ellipticTheta_ne_zero_of_notMem hτ h12
  have hv : θ (v + 1) ≠ 0 := by
    dsimp [θ, v]; rw [show (-γ) * ((z₂ - z₃) / (-γ) + 1) = z₂ - z₃ - γ by field_simp [hmg]; ring]
    exact ellipticTheta_ne_zero_of_notMem hτ h23
  have huv : θ (u + v + 1) ≠ 0 := by
    dsimp [θ]; rw [huv_eq, show (-γ) * ((z₁ - z₃) / (-γ) + 1) = z₁ - z₃ - γ by
      field_simp [hmg]; ring]
    exact ellipticTheta_ne_zero_of_notMem hτ h13
  have hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0 := fun a b hab ↦ by
    dsimp only [θ, s]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (-γ) * ((-γ)⁻¹ * lam a - (-γ)⁻¹ * lam b) = lam a - lam b by field_simp [hmg]; ring]
    exact hlam.theta_sub_ne_zero hτ hab
  have hs1 : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0 := fun a b hab ↦ by
    dsimp only [θ, s]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (-γ) * ((-γ)⁻¹ * lam a - (-γ)⁻¹ * lam b + 1) =
        lam a - lam b + ((-1 : ℤ) : ℂ) * γ by field_simp [hmg]; ring]
    exact hlam.theta_sub_add_int_mul_ne_zero hτ hab (-1)
  have hbraid := jmoCheckR_braid_dybe (θ := θ) (u := u) (v := v) (s := s) (Or.inr rfl)
    hu hv huv hs hs1
  have hmul : embed13 (flipMatrix N : Matrix _ _ ℂ) *
        (embed12Shifted (fun μ ↦ ellipticR τ γ z₁ z₂ (lam - Pi.single μ γ)) *
          embed13 (ellipticR τ γ z₁ z₃ lam) *
          embed23Shifted (fun μ ↦ ellipticR τ γ z₂ z₃ (lam - Pi.single μ γ))) =
      embed13 (flipMatrix N : Matrix _ _ ℂ) *
        (embed23 (ellipticR τ γ z₂ z₃ lam) *
          embed13Shifted (fun μ ↦ ellipticR τ γ z₁ z₃ (lam - Pi.single μ γ)) *
          embed12 (ellipticR τ γ z₁ z₂ lam)) := by
    rw [perm13_mul_lhs_eq_braid, perm13_mul_rhs_eq_braid]
    simp_rw [flipMatrix_mul_ellipticR hτ hγ h12 (hlam.sub_single _),
      flipMatrix_mul_ellipticR hτ hγ h23 (hlam.sub_single _),
      flipMatrix_mul_ellipticR hτ hγ h13 (hlam.sub_single _),
      flipMatrix_mul_ellipticR hτ hγ h12 hlam,
      flipMatrix_mul_ellipticR hτ hγ h23 hlam,
      flipMatrix_mul_ellipticR hτ hγ h13 hlam,
      neg_inv_smul_sub_single hγ lam]
    simp only [embed23Shifted_smul, embed12_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_smul]
    rw [show ellipticTheta τ (z₁ - z₂ - γ) * (ellipticTheta τ (z₁ - z₃ - γ) *
        ellipticTheta τ (z₂ - z₃ - γ)) = ellipticTheta τ (z₂ - z₃ - γ) *
        (ellipticTheta τ (z₁ - z₃ - γ) * ellipticTheta τ (z₁ - z₂ - γ)) by ring, ← huv_eq]
    exact congrArg (_ • ·) hbraid
  have hfin := congrArg (embed13 (flipMatrix N : Matrix _ _ ℂ) * ·) hmul
  simpa only [← Matrix.mul_assoc, perm13_mul_self, Matrix.one_mul] using hfin

private theorem continuous_sum_univ {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (f : ι → X → ℂ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hfin : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hfin Finset.univ

private theorem continuous_triple_mul_entry {N : ℕ} {X : Type*} [TopologicalSpace X]
    (A B C : X → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ)
    (hA : ∀ p q, Continuous fun x ↦ A x p q) (hB : ∀ p q, Continuous fun x ↦ B x p q)
    (hC : ∀ p q, Continuous fun x ↦ C x p q) (p q : Fin N × Fin N × Fin N) :
    Continuous fun x ↦ (A x * B x * C x) p q := by
  simp_rw [Matrix.mul_apply]
  exact continuous_sum_univ _ fun r ↦
    (continuous_sum_univ _ fun s ↦ (hA p s).mul (hB s r)).mul (hC r q)

private theorem continuous_embed12_ellipticR {τ γ : ℂ} {N : ℕ} {X : Type*}
    [TopologicalSpace X] (lam : Fin N → ℂ) {fz fw : X → ℂ} (hfz : Continuous fz)
    (hfw : Continuous fw) (p q : Fin N × Fin N × Fin N) :
    Continuous fun x ↦ embed12 (ellipticR τ γ (fz x) (fw x) lam) p q := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩; simp only [embed12_apply]
  split_ifs
  · exact ellipticR_continuous_entry τ γ _ _ _ hfz hfw
  · exact continuous_const

private theorem continuous_embed12Shifted_ellipticR {τ γ : ℂ} {N : ℕ} {X : Type*}
    [TopologicalSpace X] (lam : Fin N → ℂ) {fz fw : X → ℂ} (hfz : Continuous fz)
    (hfw : Continuous fw) (p q : Fin N × Fin N × Fin N) :
    Continuous fun x ↦
      embed12Shifted (fun μ ↦ ellipticR τ γ (fz x) (fw x) (lam - Pi.single μ γ)) p q := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩; simp only [embed12Shifted_apply]
  split_ifs
  · exact ellipticR_continuous_entry τ γ _ _ _ hfz hfw
  · exact continuous_const

private theorem continuous_embed13_ellipticR {τ γ : ℂ} {N : ℕ} {X : Type*}
    [TopologicalSpace X] (lam : Fin N → ℂ) {fz fw : X → ℂ} (hfz : Continuous fz)
    (hfw : Continuous fw) (p q : Fin N × Fin N × Fin N) :
    Continuous fun x ↦ embed13 (ellipticR τ γ (fz x) (fw x) lam) p q := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩; simp only [embed13_apply]
  split_ifs
  · exact ellipticR_continuous_entry τ γ _ _ _ hfz hfw
  · exact continuous_const

private theorem continuous_embed13Shifted_ellipticR {τ γ : ℂ} {N : ℕ} {X : Type*}
    [TopologicalSpace X] (lam : Fin N → ℂ) {fz fw : X → ℂ} (hfz : Continuous fz)
    (hfw : Continuous fw) (p q : Fin N × Fin N × Fin N) :
    Continuous fun x ↦
      embed13Shifted (fun μ ↦ ellipticR τ γ (fz x) (fw x) (lam - Pi.single μ γ)) p q := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩; simp only [embed13Shifted_apply]
  split_ifs
  · exact ellipticR_continuous_entry τ γ _ _ _ hfz hfw
  · exact continuous_const

private theorem continuous_embed23_ellipticR {τ γ : ℂ} {N : ℕ} {X : Type*}
    [TopologicalSpace X] (lam : Fin N → ℂ) {fz fw : X → ℂ} (hfz : Continuous fz)
    (hfw : Continuous fw) (p q : Fin N × Fin N × Fin N) :
    Continuous fun x ↦ embed23 (ellipticR τ γ (fz x) (fw x) lam) p q := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩; simp only [embed23_apply]
  split_ifs
  · exact ellipticR_continuous_entry τ γ _ _ _ hfz hfw
  · exact continuous_const

private theorem continuous_embed23Shifted_ellipticR {τ γ : ℂ} {N : ℕ} {X : Type*}
    [TopologicalSpace X] (lam : Fin N → ℂ) {fz fw : X → ℂ} (hfz : Continuous fz)
    (hfw : Continuous fw) (p q : Fin N × Fin N × Fin N) :
    Continuous fun x ↦
      embed23Shifted (fun μ ↦ ellipticR τ γ (fz x) (fw x) (lam - Pi.single μ γ)) p q := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩; simp only [embed23Shifted_apply]
  split_ifs
  · exact ellipticR_continuous_entry τ γ _ _ _ hfz hfw
  · exact continuous_const

private theorem countable_sub_periodLattice {τ : ℂ} (hτ : 0 < τ.im) (c : ℂ) :
    {w : ℂ | w - c ∈ EllipticGamma.periodLattice τ}.Countable := by
  have heq : {w : ℂ | w - c ∈ EllipticGamma.periodLattice τ} =
      (fun x ↦ x + c) '' (EllipticGamma.periodLattice τ : Set ℂ) := by
    ext w; simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun hw ↦ ⟨w - c, hw, sub_add_cancel w c⟩, fun ⟨x, hx, hxw⟩ ↦ by simpa [← hxw] using hx⟩
  rw [heq]; exact (countable_periodLattice hτ).image _

private theorem ellipticR_dybe_step1 {τ γ : ℂ} (hτ : 0 < τ.im) (hγ : γ ≠ 0) {N : ℕ}
    {lam : Fin N → ℂ} (hlam : IsGenericDynParam τ γ lam)
    {w₂ w₃ : ℂ} (hw23 : w₂ - w₃ - γ ∉ EllipticGamma.periodLattice τ) (w₁ : ℂ) :
    embed12Shifted (fun μ ↦ ellipticR τ γ w₁ w₂ (lam - Pi.single μ γ)) *
        embed13 (ellipticR τ γ w₁ w₃ lam) *
        embed23Shifted (fun μ ↦ ellipticR τ γ w₂ w₃ (lam - Pi.single μ γ)) =
      embed23 (ellipticR τ γ w₂ w₃ lam) *
        embed13Shifted (fun μ ↦ ellipticR τ γ w₁ w₃ (lam - Pi.single μ γ)) *
        embed12 (ellipticR τ γ w₁ w₂ lam) := by
  have hdense : Dense ({w : ℂ | w - (w₂ + γ) ∈ EllipticGamma.periodLattice τ} ∪
      {w | w - (w₃ + γ) ∈ EllipticGamma.periodLattice τ})ᶜ :=
    ((countable_sub_periodLattice hτ _).union
      (countable_sub_periodLattice hτ _)).dense_compl ℂ
  let L₁ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun w ↦ embed12Shifted (fun μ ↦ ellipticR τ γ w w₂ (lam - Pi.single μ γ))
  let L₂ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun w ↦ embed13 (ellipticR τ γ w w₃ lam)
  let L₃ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun _ ↦ embed23Shifted (fun μ ↦ ellipticR τ γ w₂ w₃ (lam - Pi.single μ γ))
  let R₁ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun _ ↦ embed23 (ellipticR τ γ w₂ w₃ lam)
  let R₂ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun w ↦ embed13Shifted (fun μ ↦ ellipticR τ γ w w₃ (lam - Pi.single μ γ))
  let R₃ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun w ↦ embed12 (ellipticR τ γ w w₂ lam)
  change L₁ w₁ * L₂ w₁ * L₃ w₁ = R₁ w₁ * R₂ w₁ * R₃ w₁
  ext p q
  have hL : Continuous fun w : ℂ ↦ (L₁ w * L₂ w * L₃ w) p q :=
    continuous_triple_mul_entry L₁ L₂ L₃
      (continuous_embed12Shifted_ellipticR lam continuous_id continuous_const)
      (continuous_embed13_ellipticR lam continuous_id continuous_const)
      (fun _ _ ↦ continuous_const) p q
  have hR : Continuous fun w : ℂ ↦ (R₁ w * R₂ w * R₃ w) p q :=
    continuous_triple_mul_entry R₁ R₂ R₃
      (fun _ _ ↦ continuous_const)
      (continuous_embed13Shifted_ellipticR lam continuous_id continuous_const)
      (continuous_embed12_ellipticR lam continuous_id continuous_const) p q
  refine congrFun (Continuous.ext_on hdense hL hR fun w₁' hw₁' ↦ ?_) w₁
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, sub_add_eq_sub_sub] at hw₁'
  exact congrArg (fun M ↦ M p q) (ellipticR_dybe_open hτ hγ hlam hw₁'.1 hw23 hw₁'.2)

private theorem ellipticR_dybe_aux {τ γ : ℂ} (hτ : 0 < τ.im) (hγ : γ ≠ 0) {N : ℕ}
    (z₁ z₂ z₃ : ℂ) {lam : Fin N → ℂ} (hlam : IsGenericDynParam τ γ lam) :
    embed12Shifted (fun μ ↦ ellipticR τ γ z₁ z₂ (lam - Pi.single μ γ)) *
        embed13 (ellipticR τ γ z₁ z₃ lam) *
        embed23Shifted (fun μ ↦ ellipticR τ γ z₂ z₃ (lam - Pi.single μ γ)) =
      embed23 (ellipticR τ γ z₂ z₃ lam) *
        embed13Shifted (fun μ ↦ ellipticR τ γ z₁ z₃ (lam - Pi.single μ γ)) *
        embed12 (ellipticR τ γ z₁ z₂ lam) := by
  have hdense2 : Dense {w : ℂ | w - (z₃ + γ) ∈ EllipticGamma.periodLattice τ}ᶜ :=
    (countable_sub_periodLattice hτ _).dense_compl ℂ
  let L₁ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun w ↦ embed12Shifted (fun μ ↦ ellipticR τ γ z₁ w (lam - Pi.single μ γ))
  let L₂ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun _ ↦ embed13 (ellipticR τ γ z₁ z₃ lam)
  let L₃ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun w ↦ embed23Shifted (fun μ ↦ ellipticR τ γ w z₃ (lam - Pi.single μ γ))
  let R₁ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun w ↦ embed23 (ellipticR τ γ w z₃ lam)
  let R₂ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun _ ↦ embed13Shifted (fun μ ↦ ellipticR τ γ z₁ z₃ (lam - Pi.single μ γ))
  let R₃ : ℂ → Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℂ :=
    fun w ↦ embed12 (ellipticR τ γ z₁ w lam)
  change L₁ z₂ * L₂ z₂ * L₃ z₂ = R₁ z₂ * R₂ z₂ * R₃ z₂
  ext p q
  have hL : Continuous fun w : ℂ ↦ (L₁ w * L₂ w * L₃ w) p q :=
    continuous_triple_mul_entry L₁ L₂ L₃
      (continuous_embed12Shifted_ellipticR lam continuous_const continuous_id)
      (fun _ _ ↦ continuous_const)
      (continuous_embed23Shifted_ellipticR lam continuous_id continuous_const) p q
  have hR : Continuous fun w : ℂ ↦ (R₁ w * R₂ w * R₃ w) p q :=
    continuous_triple_mul_entry R₁ R₂ R₃
      (continuous_embed23_ellipticR lam continuous_id continuous_const)
      (fun _ _ ↦ continuous_const)
      (continuous_embed12_ellipticR lam continuous_const continuous_id) p q
  refine congrFun (Continuous.ext_on hdense2 hL hR fun z₂' hz₂' ↦ ?_) z₂
  simp only [Set.mem_compl_iff, sub_add_eq_sub_sub] at hz₂'
  exact congrArg (fun M ↦ M p q) (ellipticR_dybe_step1 hτ hγ hlam hz₂' z₁)

/-- Dynamical Yang--Baxter equation (eq. (18)) for `ellipticR τ γ` on `IsGenericDynParam τ γ`. -/
theorem ellipticR_dybe (τ γ : ℂ) (N : ℕ) :
    SatisfiesDYBEAt (IsGenericDynParam τ γ) (@ellipticR τ γ N) γ := by
  intro z₁ z₂ z₃ lam hlam
  by_cases hγ : γ = 0
  · subst hγ
    have hs0 : ∀ μ : Fin N, lam - (Pi.single μ (0 : ℂ) : Fin N → ℂ) = lam := fun μ ↦ by simp
    simp_rw [hs0, ellipticR_zero_gamma τ _ _ hlam]
    have h12 : embed12 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) = 1 := by
      ext ⟨a, b, c⟩ ⟨d, e, f⟩
      by_cases ha : a = d <;> by_cases hb : b = e <;> by_cases hc : c = f <;>
        simp [embed12_apply, Matrix.one_apply, ha, hb, hc]
    have h13 : embed13 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) = 1 := by
      ext ⟨a, b, c⟩ ⟨d, e, f⟩
      by_cases ha : a = d <;> by_cases hb : b = e <;> by_cases hc : c = f <;>
        simp [embed13_apply, Matrix.one_apply, ha, hb, hc]
    have h23 : embed23 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) = 1 := by
      ext ⟨a, b, c⟩ ⟨d, e, f⟩
      by_cases ha : a = d <;> by_cases hb : b = e <;> by_cases hc : c = f <;>
        simp [embed23_apply, Matrix.one_apply, ha, hb, hc]
    have hs12 : ∀ c : ℂ, embed12Shifted (fun _ : Fin N ↦ c • 1) = c • 1 := fun c ↦ by
      rw [show embed12Shifted (fun _ : Fin N ↦ c • (1 : Matrix (Fin N × Fin N) _ ℂ)) =
        embed12 (c • 1) from rfl, embed12_smul, h12]
    have hs23 : ∀ c : ℂ, embed23Shifted (fun _ : Fin N ↦ c • 1) = c • 1 := fun c ↦ by
      rw [show embed23Shifted (fun _ : Fin N ↦ c • (1 : Matrix (Fin N × Fin N) _ ℂ)) =
        embed23 (c • 1) from rfl, embed23_smul, h23]
    have hs13 : ∀ c : ℂ, embed13Shifted (fun _ : Fin N ↦ c • 1) = c • 1 := fun c ↦ by
      rw [show embed13Shifted (fun _ : Fin N ↦ c • (1 : Matrix (Fin N × Fin N) _ ℂ)) =
        embed13 (c • 1) from rfl, embed13_smul, h13]
    rw [hs12, hs23, hs13, embed13_smul, h13, embed23_smul, h23, embed12_smul, h12]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, smul_smul]
    congr 1; ring
  · by_cases hτ : 0 < τ.im
    · exact ellipticR_dybe_aux hτ hγ z₁ z₂ z₃ hlam
    · have h0 : ∀ a b (Λ : Fin N → ℂ), ellipticR τ γ a b Λ = 0 := fun a b Λ ↦ by
        ext ⟨i, j⟩ ⟨k, l⟩; simp only [ellipticR_def, Matrix.of_apply, Matrix.zero_apply]
        split_ifs <;> simp [ellipticAlpha_def, ellipticBeta_def,
          ellipticTheta_eq_zero_of_not_im_pos hτ]
      have hz12 : embed12Shifted (fun μ ↦ ellipticR τ γ z₁ z₂ (lam - Pi.single μ γ)) = 0 := by
        ext p q; simp [embed12Shifted_apply, h0]
      have hz23 : embed23 (ellipticR τ γ z₂ z₃ lam) = 0 := by
        ext p q; simp [embed23_apply, h0]
      rw [hz12, hz23]; simp

end DYBEBridge

end Papers.arxiv_2412_13561
