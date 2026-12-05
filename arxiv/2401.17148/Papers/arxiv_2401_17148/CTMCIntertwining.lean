module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Caputo, Florentin Münch, Justin
   Salez, "Entropy and curvature: Beyond the Peres-Tetali conjecture", arXiv:2401.17148,
   https://arxiv.org/abs/2401.17148, DOI: https://doi.org/10.1090/tran/9395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17148.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Continuous-Time Markov Chain Intertwining and Hitting-Time Helpers

Auxiliary infrastructure supporting the applications in Sections 3.1–3.5 of Caputo, Münch, and
Salez, *Entropy and curvature: beyond the Peres-Tetali conjecture* (`arXiv:2401.17148`):

* **CTMC closed-set invariance and intertwining**: `exp_smul_apply_eq_zero_of_closed`,
  `exp_smul_mul_eq_on_closed`, `detKernel_eq_of_offDiag`, `exp_smul_detKernel_eq`,
  `sum_exp_smul_fiber_eq`, `pushforwardCoupling`, `exp_smul_coupling_of_intertwine`,
  `gronwall_exp_smul_le`, and absorbed-generator hitting-time tails `absorbGenerator` /
  `hittingTimeTail`.

## Main declarations

* `Papers.arxiv_2401_17148.exp_smul_apply_eq_zero_of_closed`,
  `Papers.arxiv_2401_17148.exp_smul_mul_eq_on_closed`,
  `Papers.arxiv_2401_17148.detKernel_eq_of_offDiag`,
  `Papers.arxiv_2401_17148.exp_smul_detKernel_eq`,
  `Papers.arxiv_2401_17148.sum_exp_smul_fiber_eq`,
  `Papers.arxiv_2401_17148.pushforwardCoupling`,
  `Papers.arxiv_2401_17148.exp_smul_coupling_of_intertwine`,
  `Papers.arxiv_2401_17148.gronwall_exp_smul_le`,
  `Papers.arxiv_2401_17148.absorbGenerator`,
  `Papers.arxiv_2401_17148.hittingTimeTail`.

## Source correspondence

* Shared coupling, Grönwall, and absorbed-hitting-time helpers used across Section 3
  (`Applications`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

/-! ### 1. CTMC closed-set invariance, intertwining, Grönwall, and absorbed hitting times -/

section CTMCHelpers

variable {Z W X : Type*}

private lemma pow_apply_eq_zero_of_closed [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    {S : Set Z} (hS : ∀ z ∈ S, ∀ z' ∉ S, Q z z' = 0) :
    ∀ (k : ℕ) {z z' : Z}, z ∈ S → z' ∉ S → (Q ^ k) z z' = 0
  | 0, z, z', hz, hz' => by
    have hne : z ≠ z' := fun h ↦ hz' (h ▸ hz)
    simp [Matrix.one_apply_ne hne]
  | k + 1, z, z', hz, hz' => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ S
    · rw [hS u hu z' hz', mul_zero]
    · rw [pow_apply_eq_zero_of_closed hS k hz hu, zero_mul]

private lemma hasSum_exp_series [Fintype Z] [DecidableEq Z] (A : Matrix Z Z ℝ) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A

/-- If a subset $S \subseteq Z$ is closed under transitions of $Q$, then $e^{t Q}(z, z') = 0$
for every $z \in S$ and $z' \notin S$. -/
theorem exp_smul_apply_eq_zero_of_closed [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    {S : Set Z} (hS : ∀ z ∈ S, ∀ z' ∉ S, Q z z' = 0) {z z' : Z} (hz : z ∈ S) (hz' : z' ∉ S)
    (t : ℝ) :
    NormedSpace.exp (t • Q) z z' = 0 := by
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (t ^ k * (Q ^ k) z z'))
      (NormedSpace.exp (t • Q) z z') := by
    let eval : Matrix Z Z ℝ →+ ℝ := ⟨⟨fun A ↦ A z z', rfl⟩, fun _ _ ↦ rfl⟩
    have h0 := (hasSum_exp_series (t • Q)).map eval (continuous_id.matrix_elem z z')
    refine h0.congr_fun fun k ↦ ?_
    change ((k.factorial : ℝ)⁻¹) * (t ^ k * (Q ^ k) z z') =
      (((k.factorial : ℝ)⁻¹) • ((t • Q) ^ k)) z z'
    rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hzero : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (t ^ k * (Q ^ k) z z')) = fun _ ↦ 0 := by
    funext k
    rw [pow_apply_eq_zero_of_closed hS k hz hz', mul_zero, mul_zero]
  rw [hzero] at hsum
  exact hsum.unique hasSum_zero

private lemma pow_mul_eq_on_closed [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    {Q : Matrix Z Z ℝ} {S : Set Z} (hS : ∀ z ∈ S, ∀ z' ∉ S, Q z z' = 0)
    (M : Matrix Z W ℝ) (K : Matrix W W ℝ)
    (hInt : ∀ z ∈ S, ∀ w : W, (Q * M) z w = (M * K) z w) :
    ∀ (k : ℕ) {z : Z} (w : W), z ∈ S → ((Q ^ k) * M) z w = (M * (K ^ k)) z w
  | 0, z, w, _ => by simp
  | k + 1, z, w, hz => by
    rw [pow_succ, Matrix.mul_assoc]
    have hstep1 : (Q ^ k * (Q * M)) z w = (Q ^ k * (M * K)) z w := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ S
      · rw [hInt u hu w]
      · rw [pow_apply_eq_zero_of_closed hS k hz hu, zero_mul, zero_mul]
    rw [hstep1, ← Matrix.mul_assoc, Matrix.mul_apply, pow_succ, ← Matrix.mul_assoc,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [pow_mul_eq_on_closed hS M K hInt k v hz]

/-- Restricted intertwining for matrix exponentials: if $S \subseteq Z$ is $Q$-closed and
$(Q M)(z, w) = (M K)(z, w)$ for all $z \in S$, then $(e^{t Q} M)(z, w) = (M e^{t K})(z, w)$
for all $z \in S$. -/
theorem exp_smul_mul_eq_on_closed [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    {Q : Matrix Z Z ℝ} {S : Set Z} (hS : ∀ z ∈ S, ∀ z' ∉ S, Q z z' = 0)
    (M : Matrix Z W ℝ) (K : Matrix W W ℝ)
    (hInt : ∀ z ∈ S, ∀ w : W, (Q * M) z w = (M * K) z w)
    {z : Z} (hz : z ∈ S) (w : W) (t : ℝ) :
    (NormedSpace.exp (t • Q) * M) z w = (M * NormedSpace.exp (t • K)) z w := by
  let leftAct : Matrix Z Z ℝ →+ ℝ := ⟨⟨fun A ↦ (A * M) z w, by simp⟩,
    fun A B ↦ by simp [Matrix.add_mul]⟩
  have hcontL : Continuous leftAct :=
    continuous_finsetSum Finset.univ fun u _ ↦
      (continuous_id.matrix_elem z u).mul continuous_const
  let rightAct : Matrix W W ℝ →+ ℝ := ⟨⟨fun B ↦ (M * B) z w, by simp⟩,
    fun A B ↦ by simp [Matrix.mul_add]⟩
  have hcontR : Continuous rightAct :=
    continuous_finsetSum Finset.univ fun v _ ↦
      continuous_const.mul (continuous_id.matrix_elem v w)
  have hL : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) * ((Q ^ k * M) z w))
      ((NormedSpace.exp (t • Q) * M) z w) := by
    refine ((hasSum_exp_series (t • Q)).map leftAct hcontL).congr_fun fun k ↦ ?_
    change _ = (((k.factorial : ℝ)⁻¹ • ((t • Q) ^ k)) * M) z w
    rw [smul_pow, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  have hR : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * t ^ k) * ((M * K ^ k) z w))
      ((M * NormedSpace.exp (t • K)) z w) := by
    refine ((hasSum_exp_series (t • K)).map rightAct hcontR).congr_fun fun k ↦ ?_
    change _ = (M * ((k.factorial : ℝ)⁻¹ • ((t • K) ^ k))) z w
    rw [smul_pow, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  refine hL.unique (hR.congr_fun fun k ↦ ?_)
  rw [pow_mul_eq_on_closed hS M K hInt k w hz]

/-- Verify `Q * detKernel ϕ = detKernel ϕ * L` from off-diagonal fiber sums when both `Q` and `L`
have zero row sums. -/
theorem detKernel_eq_of_offDiag [Fintype Z] [Fintype X] [DecidableEq X]
    {Q : Matrix Z Z ℝ} {L : Matrix X X ℝ} (ϕ : Z → X)
    (hQrow : ∀ z, ∑ z', Q z z' = 0) (hLrow : ∀ x, ∑ x', L x x' = 0)
    (hoff : ∀ z : Z, ∀ x' : X, x' ≠ ϕ z →
      (∑ z' : Z, if ϕ z' = x' then Q z z' else 0) = L (ϕ z) x') :
    Q * detKernel (R := ℝ) ϕ = detKernel (R := ℝ) ϕ * L := by
  ext z x'
  have hL : (Q * detKernel (R := ℝ) ϕ) z x' = ∑ z' : Z, if ϕ z' = x' then Q z z' else 0 := by
    simp [Matrix.mul_apply, detKernel_apply]
  have hR : (detKernel (R := ℝ) ϕ * L) z x' = L (ϕ z) x' := by
    simp [Matrix.mul_apply, detKernel_apply]
  rw [hL, hR]
  by_cases hx : x' = ϕ z
  · subst hx
    have hsum1 : ∑ a : X, (∑ z' : Z, if ϕ z' = a then Q z z' else 0) = 0 := by
      rw [Finset.sum_comm]
      simpa using hQrow z
    have hsum2 : ∑ a : X, L (ϕ z) a = 0 := hLrow (ϕ z)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (ϕ z))] at hsum1 hsum2
    have hrest : ∑ a ∈ Finset.univ.erase (ϕ z), (∑ z' : Z, if ϕ z' = a then Q z z' else 0) =
        ∑ a ∈ Finset.univ.erase (ϕ z), L (ϕ z) a :=
      Finset.sum_congr rfl fun a ha ↦ hoff z a (Finset.ne_of_mem_erase ha)
    linarith
  · exact hoff z x' hx

/-- Global deterministic intertwining for continuous-time exponentials: if
$Q \, \mathrm{detKernel}\,\phi = \mathrm{detKernel}\,\phi \, L$, then
$e^{t Q} \, \mathrm{detKernel}\,\phi = \mathrm{detKernel}\,\phi \, e^{t L}$. -/
theorem exp_smul_detKernel_eq [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    {Q : Matrix Z Z ℝ} {L : Matrix X X ℝ} (ϕ : Z → X)
    (hInt : Q * detKernel (R := ℝ) ϕ = detKernel (R := ℝ) ϕ * L) (t : ℝ) :
    NormedSpace.exp (t • Q) * detKernel (R := ℝ) ϕ =
      detKernel (R := ℝ) ϕ * NormedSpace.exp (t • L) := by
  ext z x
  exact exp_smul_mul_eq_on_closed (S := Set.univ) (fun _ _ _ h ↦ absurd (Set.mem_univ _) h)
    (detKernel (R := ℝ) ϕ) L (fun z' _ x' ↦ congr_fun (congr_fun hInt z') x')
    (Set.mem_univ z) x t

/-- Fiber-sum identity extracted from `exp_smul_detKernel_eq`. -/
theorem sum_exp_smul_fiber_eq [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    {Q : Matrix Z Z ℝ} {L : Matrix X X ℝ} (ϕ : Z → X)
    (hInt : Q * detKernel (R := ℝ) ϕ = detKernel (R := ℝ) ϕ * L) (z : Z) (x' : X) (t : ℝ) :
    (∑ z' : Z, if ϕ z' = x' then NormedSpace.exp (t • Q) z z' else 0) =
      NormedSpace.exp (t • L) (ϕ z) x' := by
  have h := congr_fun (congr_fun (exp_smul_detKernel_eq ϕ hInt t) z) x'
  simp only [Matrix.mul_apply, detKernel_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Pushforward coupling matrix obtained from an intertwining CTMC coupling `Q`. -/
noncomputable def pushforwardCoupling [Fintype Z] [DecidableEq Z] [DecidableEq X]
    (Q : Matrix Z Z ℝ) (ϕ₁ ϕ₂ : Z → X) (z : Z) (t : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x' y' ↦
    ∑ z' : Z, if ϕ₁ z' = x' ∧ ϕ₂ z' = y' then NormedSpace.exp (t • Q) z z' else 0

/-- Definitional unfolding of `pushforwardCoupling`. -/
lemma pushforwardCoupling_def [Fintype Z] [DecidableEq Z] [DecidableEq X]
    (Q : Matrix Z Z ℝ) (ϕ₁ ϕ₂ : Z → X) (z : Z) (t : ℝ) :
    pushforwardCoupling Q ϕ₁ ϕ₂ z t = Matrix.of fun x' y' ↦
      ∑ z' : Z, if ϕ₁ z' = x' ∧ ϕ₂ z' = y' then NormedSpace.exp (t • Q) z z' else 0 := rfl

@[simp]
lemma pushforwardCoupling_apply [Fintype Z] [DecidableEq Z] [DecidableEq X]
    (Q : Matrix Z Z ℝ) (ϕ₁ ϕ₂ : Z → X) (z : Z) (t : ℝ) (x' y' : X) :
    pushforwardCoupling Q ϕ₁ ϕ₂ z t x' y' =
      ∑ z' : Z, if ϕ₁ z' = x' ∧ ϕ₂ z' = y' then NormedSpace.exp (t • Q) z z' else 0 := rfl

/-- The pushforward matrix of `exp (t • Q)` along intertwining projections `ϕ₁, ϕ₂` is a coupling
of `exp (t • L₁) (ϕ₁ z)` and `exp (t • L₂) (ϕ₂ z)`. -/
theorem exp_smul_coupling_of_intertwine [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    {Q : Matrix Z Z ℝ} (hQ : Q.IsMarkovGenerator) {L₁ L₂ : Matrix X X ℝ} (ϕ₁ ϕ₂ : Z → X)
    (h1 : Q * detKernel (R := ℝ) ϕ₁ = detKernel (R := ℝ) ϕ₁ * L₁)
    (h2 : Q * detKernel (R := ℝ) ϕ₂ = detKernel (R := ℝ) ϕ₂ * L₂)
    (z : Z) {t : ℝ} (ht : 0 ≤ t) :
    IsCouplingMatrix (pushforwardCoupling Q ϕ₁ ϕ₂ z t)
      (NormedSpace.exp (t • L₁) (ϕ₁ z)) (NormedSpace.exp (t • L₂) (ϕ₂ z)) := by
  have hPt := Matrix.isStochasticMatrix_exp_smul hQ ht
  refine ⟨fun x' y' ↦ Finset.sum_nonneg fun z' _ ↦ ?_, fun x' ↦ ?_, fun y' ↦ ?_⟩
  · split_ifs
    · exact hPt.nonneg z z'
    · exact le_rfl
  · simp only [pushforwardCoupling_apply]
    rw [Finset.sum_comm, ← sum_exp_smul_fiber_eq ϕ₁ h1 z x' t]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [Finset.sum_eq_single (ϕ₂ z')]
    · by_cases h : ϕ₁ z' = x' <;> simp [h]
    · intro y' _ hy'
      simp [Ne.symm hy']
    · intro h; exact absurd (Finset.mem_univ (ϕ₂ z')) h
  · simp only [pushforwardCoupling_apply]
    rw [Finset.sum_comm, ← sum_exp_smul_fiber_eq ϕ₂ h2 z y' t]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [Finset.sum_eq_single (ϕ₁ z')]
    · by_cases h : ϕ₂ z' = y' <;> simp [h]
    · intro x' _ hx'
      simp [Ne.symm hx']
    · intro h; exact absurd (Finset.mem_univ (ϕ₁ z')) h

/-- Expectation identity for `pushforwardCoupling`: summing against `f x' y'` pulls back directly
to `NormedSpace.exp (t • Q) z`. -/
lemma sum_pushforwardCoupling_mul [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    (Q : Matrix Z Z ℝ) (ϕ₁ ϕ₂ : Z → X) (z : Z) (t : ℝ) (f : X → X → ℝ) :
    ∑ x' : X, ∑ y' : X, pushforwardCoupling Q ϕ₁ ϕ₂ z t x' y' * f x' y' =
      ∑ z' : Z, NormedSpace.exp (t • Q) z z' * f (ϕ₁ z') (ϕ₂ z') := by
  simp only [pushforwardCoupling_apply, Finset.sum_mul]
  have hinner (x' : X) :
      (∑ y' : X, ∑ z' : Z,
        (if ϕ₁ z' = x' ∧ ϕ₂ z' = y' then NormedSpace.exp (t • Q) z z' else 0) * f x' y') =
      ∑ z' : Z, if ϕ₁ z' = x' then NormedSpace.exp (t • Q) z z' * f x' (ϕ₂ z') else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [Finset.sum_eq_single (ϕ₂ z')]
    · by_cases h1 : ϕ₁ z' = x' <;> simp [h1]
    · intro y' _ hy'; simp [Ne.symm hy']
    · intro h; exact absurd (Finset.mem_univ (ϕ₂ z')) h
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [Finset.sum_eq_single (ϕ₁ z')]
  · simp
  · intro x' _ hx'; simp [Ne.symm hx']
  · intro h; exact absurd (Finset.mem_univ (ϕ₁ z')) h

/-- Exponential Grönwall decay along a closed subset: if `Q` is Metzler, `S` is `Q`-closed, and
`(Q *ᵥ f) z ≤ -c * f z` on `S`, then `(exp (t • Q) *ᵥ f) z ≤ exp (-c * t) * f z` for `t ≥ 0`
and `z ∈ S`. -/
theorem gronwall_exp_smul_le [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ} (hQ : Q.IsMetzler)
    {S : Set Z} (hS : ∀ z ∈ S, ∀ z' ∉ S, Q z z' = 0) {f : Z → ℝ} {c : ℝ}
    (hf : ∀ z ∈ S, (Q *ᵥ f) z ≤ -c * f z) {z : Z} (hz : z ∈ S) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • Q) *ᵥ f) z ≤ Real.exp (-c * t) * f z := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) * (NormedSpace.exp (s • Q) *ᵥ f) z
  have hderiv : ∀ s : ℝ, HasDerivAt g
      (Real.exp (c * s) * (c * (NormedSpace.exp (s • Q) *ᵥ f) z +
        (NormedSpace.exp (s • Q) *ᵥ (Q *ᵥ f)) z)) s := by
    intro s
    have hExp : HasDerivAt (fun u ↦ NormedSpace.exp (u • Q)) (NormedSpace.exp (s • Q) * Q) s :=
      Matrix.hasDerivAt_exp_smul Q s
    have hentry (x : Z) :
        HasDerivAt (fun u ↦ NormedSpace.exp (u • Q) z x) ((NormedSpace.exp (s • Q) * Q) z x) s :=
      HasFDerivAtFilter.of_isLittleOTVS ((hExp.isLittleOTVS.proj z).proj x)
    have hvec : HasDerivAt (fun u ↦ (NormedSpace.exp (u • Q) *ᵥ f) z)
        ((NormedSpace.exp (s • Q) *ᵥ (Q *ᵥ f)) z) s := by
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ (hentry x).mul_const (f x)
      rw [Matrix.mulVec_mulVec]
      simpa only [Matrix.mulVec, dotProduct] using hs
    have hexp_s : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * s)) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id' s).const_mul c)
    exact (hexp_s.mul hvec).congr_deriv (by ring)
  have hnonpos : ∀ s ∈ Set.Icc 0 t,
      Real.exp (c * s) * (c * (NormedSpace.exp (s • Q) *ᵥ f) z +
        (NormedSpace.exp (s • Q) *ᵥ (Q *ᵥ f)) z) ≤ 0 := by
    intro s hs
    have hnn := (Matrix.isMetzler_iff_forall_exp_nonneg Q).mp hQ s hs.1
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hsum : c * (NormedSpace.exp (s • Q) *ᵥ f) z + (NormedSpace.exp (s • Q) *ᵥ (Q *ᵥ f)) z =
        ∑ z' : Z, NormedSpace.exp (s • Q) z z' * ((Q *ᵥ f) z' + c * f z') := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z' _ ↦ by
        rw [mul_add, ← Finset.mul_sum]
        ring
    rw [hsum]
    refine Finset.sum_nonpos fun z' _ ↦ ?_
    by_cases hz' : z' ∈ S
    · exact mul_nonpos_of_nonneg_of_nonpos (hnn z z') (by linarith [hf z' hz'])
    · rw [exp_smul_apply_eq_zero_of_closed hS hz hz' s, zero_mul]
  have hanti : AntitoneOn g (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hderiv s).deriv ▸ hnonpos s (interior_subset hs))
  have hle : g t ≤ g 0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : g 0 = f z := by simp [g]
  rw [hg0] at hle
  have hpos : 0 < Real.exp (c * t) := Real.exp_pos _
  have hmul : (NormedSpace.exp (t • Q) *ᵥ f) z ≤ (Real.exp (c * t))⁻¹ * f z := by
    rw [le_inv_mul_iff₀ hpos]
    simpa [g, mul_comm (Real.exp (c * t))] using hle
  rwa [← Real.exp_neg, ← neg_mul] at hmul

/-- Absorbed Markov generator at target state `z₀`: zero out row `z₀`. -/
def absorbGenerator [DecidableEq Z] (Q : Matrix Z Z ℝ) (z₀ : Z) : Matrix Z Z ℝ :=
  Matrix.of fun z z' ↦ if z = z₀ then 0 else Q z z'

/-- Entrywise evaluation of `absorbGenerator`. -/
@[simp, grind =]
lemma absorbGenerator_apply [DecidableEq Z] (Q : Matrix Z Z ℝ) (z₀ z z' : Z) :
    absorbGenerator Q z₀ z z' = if z = z₀ then 0 else Q z z' := rfl

/-- Zeroing row `z₀` of a Markov generator produces a Markov generator. -/
lemma isMarkovGenerator_absorbGenerator [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    (hQ : Q.IsMarkovGenerator) (z₀ : Z) :
    (absorbGenerator Q z₀).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun z z' hne ↦ ?_, fun z ↦ ?_⟩
  · rw [absorbGenerator_apply]
    split_ifs
    · exact le_rfl
    · exact hQ.offDiag hne
  · by_cases hz : z = z₀
    · simp [absorbGenerator_apply, hz]
    · simp [absorbGenerator_apply, hz, hQ.row_sum z]

/-- Tail probability $\mathbb{P}_x(T_{z_0} > t)$ of the hitting time of $z_0$ for a finite-state
CTMC with generator `Q`, defined as the non-absorption mass
$\sum_{y \ne z_0} e^{t Q^{(z_0)}}(x, y)$. -/
noncomputable def hittingTimeTail [Fintype Z] [DecidableEq Z] (Q : Matrix Z Z ℝ) (z₀ x : Z)
    (t : ℝ) : ℝ :=
  ∑ y : Z, if y = z₀ then 0 else NormedSpace.exp (t • absorbGenerator Q z₀) x y

/-- Definitional unfolding of `hittingTimeTail`. -/
lemma hittingTimeTail_def [Fintype Z] [DecidableEq Z] (Q : Matrix Z Z ℝ) (z₀ x : Z) (t : ℝ) :
    hittingTimeTail Q z₀ x t =
      ∑ y : Z, if y = z₀ then 0 else NormedSpace.exp (t • absorbGenerator Q z₀) x y := rfl

/-- Complementary formula `hittingTimeTail Q z₀ x t = 1 - exp (t • absorbGenerator Q z₀) x z₀`. -/
lemma hittingTimeTail_eq_one_sub [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    (hQ : Q.IsMarkovGenerator) (z₀ x : Z) (t : ℝ) :
    hittingTimeTail Q z₀ x t = 1 - NormedSpace.exp (t • absorbGenerator Q z₀) x z₀ := by
  have hrow : ∑ y : Z, NormedSpace.exp (t • absorbGenerator Q z₀) x y = 1 :=
    Matrix.sum_exp_smul_row_eq_one (isMarkovGenerator_absorbGenerator hQ z₀).row_sum t x
  rw [hittingTimeTail_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), zero_add]
  have hsum : ∑ y ∈ Finset.univ.erase z₀, (if y = z₀ then 0 else
      NormedSpace.exp (t • absorbGenerator Q z₀) x y) =
      ∑ y ∈ Finset.univ.erase z₀, NormedSpace.exp (t • absorbGenerator Q z₀) x y :=
    Finset.sum_congr rfl fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hy)
  rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)] at *
  linarith

/-- Nonnegativity of `hittingTimeTail` for `t ≥ 0`. -/
lemma hittingTimeTail_nonneg [Fintype Z] [DecidableEq Z] {Q : Matrix Z Z ℝ}
    (hQ : Q.IsMarkovGenerator) (z₀ x : Z) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ hittingTimeTail Q z₀ x t := by
  have hPt := Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_absorbGenerator hQ z₀) ht
  exact Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact le_rfl; exact hPt.nonneg x y]

/-- Starting at the target state `z₀`, the hitting-time tail vanishes identically. -/
@[simp]
lemma hittingTimeTail_self [Fintype Z] [DecidableEq Z] (Q : Matrix Z Z ℝ) (z₀ : Z) (t : ℝ) :
    hittingTimeTail Q z₀ z₀ t = 0 := by
  have hcl : ∀ z ∈ ({z₀} : Set Z), ∀ z' ∉ ({z₀} : Set Z), absorbGenerator Q z₀ z z' = 0 := by
    intro z hz z' _
    rw [Set.mem_singleton_iff] at hz
    simp [absorbGenerator_apply, hz]
  rw [hittingTimeTail_def]
  exact Finset.sum_eq_zero fun y _ ↦ by
    by_cases hy : y = z₀
    · simp [hy]
    · simp [hy, exp_smul_apply_eq_zero_of_closed hcl (Set.mem_singleton z₀) hy t]

end CTMCHelpers

end Papers.arxiv_2401_17148
