module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.MagnusBase
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Magnus Expansion: Simplex Integrals and Formal Logarithm of the Dyson Series

This module defines the iterated time-ordered simplex integral `simplexInt`, permutation descent
count `permDescents`, right-iterated commutator `rightIterComm`, and Strichartz /
Arnal–Casas–Chiralt permutation integral `magnusPermTerm` from Appendix A of `arXiv:2404.02966`
(main.tex:L500–519), proves the explicit second-order formula `magnusTerm_two_eq`
(main.tex:L518), and establishes the formal logarithm identity `magnusTerm_eq_log_dyson`
expressing `Ω_q(t)` as the degree-`q` coefficient of `log(Dpoly A q t)` in the truncated
polynomial ring `TruncPoly (QubitOp n) q`.

## Main definitions

* `Papers.arxiv_2404_02966.simplexInt`: iterated time-ordered simplex integral.
* `permDescents`: descent count `d_b(σ)` of a permutation `σ : Equiv.Perm (Fin q)`.
* `rightIterComm`: right-associated nested commutator `[X_0, [X_1, …, [X_{q-2}, X_{q-1}]…]]`.
* `magnusPermTerm`: explicit permutation-integral formula for `Ω_j(t)`.
* `TruncPoly`, `dysonTermLeft`, `Dpoly`: truncated polynomial ring and left Dyson series polynomial.

## Main results

* `magnusTerm_two_eq`: explicit second-order Magnus formula (Appendix A, main.tex:L518).
* `magnusTerm_eq_log_dyson`: unconditional algebraic logarithm identity for `magnusTerm A q t`.
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section Definitions

/-- Iterated time-ordered simplex integral:
`simplexInt q F t = ∫₀ᵗ dτ₀ ∫₀^{τ₀} dτ₁ ⋯ ∫₀^{τ_{q-2}} dτ_{q-1} F(τ₀, …, τ_{q-1})`. -/
def simplexInt {n : ℕ} : (q : ℕ) → ((Fin q → ℝ) → QubitOp n) → ℝ → QubitOp n
  | 0, F, _ => F Fin.elim0
  | q + 1, F, t => ∫ τ in (0 : ℝ)..t, simplexInt q (fun xs => F (Fin.cons τ xs)) τ

@[simp]
lemma simplexInt_zero {n : ℕ} (F : (Fin 0 → ℝ) → QubitOp n) (t : ℝ) :
    simplexInt 0 F t = F Fin.elim0 := by rfl

lemma simplexInt_succ {n : ℕ} (q : ℕ) (F : (Fin (q + 1) → ℝ) → QubitOp n) (t : ℝ) :
    simplexInt (q + 1) F t = ∫ τ in (0 : ℝ)..t, simplexInt q (fun xs => F (Fin.cons τ xs)) τ := by
  rfl

/-- Number of descents `d_b(σ)` of a permutation `σ : Equiv.Perm (Fin q)`:
the count of indices `k ∈ {0, …, q - 2}` with `σ(k) > σ(k + 1)`. -/
def permDescents {q : ℕ} (σ : Equiv.Perm (Fin q)) : ℕ :=
  (Finset.univ.filter fun k : Fin (q - 1) =>
    (σ ⟨k.1 + 1, by omega⟩ : ℕ) < (σ ⟨k.1, by omega⟩ : ℕ)).card

lemma permDescents_eq {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    permDescents σ =
      (Finset.univ.filter fun k : Fin (q - 1) =>
        (σ ⟨k.1 + 1, by omega⟩ : ℕ) < (σ ⟨k.1, by omega⟩ : ℕ)).card := by rfl

/-- Right-associated nested commutator `[X₀, [X₁, …, [X_{q-2}, X_{q-1}]…]]` (`0` for `q = 0`). -/
def rightIterComm {n : ℕ} : (q : ℕ) → (Fin q → QubitOp n) → QubitOp n
  | 0, _ => 0
  | 1, X => X 0
  | q + 2, X => ⁅X 0, rightIterComm (q + 1) (fun i => X i.succ)⁆

@[simp]
lemma rightIterComm_zero {n : ℕ} (X : Fin 0 → QubitOp n) : rightIterComm 0 X = 0 := by rfl

@[simp]
lemma rightIterComm_one {n : ℕ} (X : Fin 1 → QubitOp n) : rightIterComm 1 X = X 0 := by rfl

lemma rightIterComm_succ_succ {n : ℕ} (q : ℕ) (X : Fin (q + 2) → QubitOp n) :
    rightIterComm (q + 2) X = ⁅X 0, rightIterComm (q + 1) (fun i => X i.succ)⁆ := by rfl

/-- Explicit Strichartz / Arnal–Casas–Chiralt permutation integral formula for the `j`-th
Magnus term `Ω_j(t)` (Appendix A, Lemma 1, main.tex:L506–512). -/
def magnusPermTerm {n : ℕ} (A : ℝ → QubitOp n) (j : ℕ) (t : ℝ) : QubitOp n :=
  if j = 0 then 0 else
    ((1 : ℝ) / ((j : ℝ) ^ 2)) •
      ∑ σ : Equiv.Perm (Fin j),
        (((-1 : ℝ) ^ permDescents σ) / (((j - 1).choose (permDescents σ) : ℕ) : ℝ)) •
          simplexInt j (fun τs => rightIterComm j (fun k => A (τs (σ k)))) t

lemma magnusPermTerm_zero {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) : magnusPermTerm A 0 t = 0 := by
  unfold magnusPermTerm; simp

lemma magnusPermTerm_pos {n : ℕ} (A : ℝ → QubitOp n) {j : ℕ} (hj : j ≠ 0) (t : ℝ) :
    magnusPermTerm A j t =
      ((1 : ℝ) / ((j : ℝ) ^ 2)) •
        ∑ σ : Equiv.Perm (Fin j),
          (((-1 : ℝ) ^ permDescents σ) / (((j - 1).choose (permDescents σ) : ℕ) : ℝ)) •
            simplexInt j (fun τs => rightIterComm j (fun k => A (τs (σ k)))) t := by
  unfold magnusPermTerm; simp [hj]

end Definitions

section SimplexAPI

/-- Continuity of `Fin.cons` as a map `ℝ × (Fin q → ℝ) → (Fin (q + 1) → ℝ)`. -/
lemma continuous_fin_cons (q : ℕ) :
    Continuous (fun p : ℝ × (Fin q → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ ?_ i
  · simpa using continuous_fst
  · intro j; exact (continuous_apply j).comp continuous_snd

/-- Parametric continuity of `simplexInt` for jointly continuous integrands. -/
private lemma continuous_simplexInt_param {n : ℕ} :
    ∀ (q : ℕ) {α : Type*} [TopologicalSpace α] {F : α → (Fin q → ℝ) → QubitOp n},
      Continuous (Function.uncurry F) →
      Continuous (fun p : α × ℝ => simplexInt q (F p.1) p.2) := by
  intro q
  induction q with
  | zero =>
    intro α _ F hF
    have hfun : (fun p : α × ℝ => simplexInt 0 (F p.1) p.2) =
        fun p => Function.uncurry F (p.1, Fin.elim0) := rfl
    rw [hfun]
    exact hF.comp (continuous_fst.prodMk continuous_const)
  | succ q ih =>
    intro α _ F hF
    let G : (α × ℝ) → (Fin q → ℝ) → QubitOp n := fun p xs =>
      F p.1 (Fin.cons (α := fun _ => ℝ) p.2 xs)
    have hG_cont : Continuous (Function.uncurry G) := by
      have hfun : Function.uncurry G =
          fun z : (α × ℝ) × (Fin q → ℝ) =>
            Function.uncurry F (z.1.1, Fin.cons (α := fun _ => ℝ) z.1.2 z.2) := rfl
      rw [hfun]
      exact hF.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fin_cons q).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    have hinner : Continuous (fun p : α × ℝ => simplexInt q (G p) p.2) := by
      have hcomp := ih (α := α × ℝ) hG_cont
      exact hcomp.comp (continuous_id.prodMk continuous_snd)
    have hpar := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) (a₀ := (0 : ℝ))
      (f := fun (p : α × ℝ) (τ : ℝ) => simplexInt q (G (p.1, τ)) τ)
      (s := fun p : α × ℝ => p.2)
      (by
        have hfun : Function.uncurry (fun (p : α × ℝ) (τ : ℝ) => simplexInt q (G (p.1, τ)) τ) =
            fun z : (α × ℝ) × ℝ => simplexInt q (G (z.1.1, z.2)) z.2 := rfl
        rw [hfun]
        exact hinner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      continuous_snd
    exact hpar

/-- Continuity of `t ↦ simplexInt q F t` for continuous `F : (Fin q → ℝ) → QubitOp n`. -/
lemma continuous_simplexInt {n : ℕ} {q : ℕ} {F : (Fin q → ℝ) → QubitOp n} (hF : Continuous F) :
    Continuous (simplexInt q F) := by
  have h := continuous_simplexInt_param q (α := Unit)
    (F := fun _ xs => F xs) (hF.comp continuous_snd)
  exact h.comp ((continuous_const (y := ())).prodMk continuous_id)

/-- Derivative of `simplexInt (q + 1) F` with respect to `t`. -/
lemma hasDerivAt_simplexInt_succ {n : ℕ} {q : ℕ} {F : (Fin (q + 1) → ℝ) → QubitOp n}
    (hF : Continuous F) (t : ℝ) :
    HasDerivAt (simplexInt (q + 1) F)
      (simplexInt q (fun xs => F (Fin.cons t xs)) t) t := by
  have hcont : Continuous (fun τ : ℝ => simplexInt q (fun xs => F (Fin.cons τ xs)) τ) := by
    have hG : Continuous (Function.uncurry (fun (τ : ℝ) (xs : Fin q → ℝ) => F (Fin.cons τ xs))) :=
      hF.comp (continuous_fin_cons q)
    exact (continuous_simplexInt_param q hG).comp (continuous_id.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

lemma simplexInt_at_zero {n : ℕ} (q : ℕ) (F : (Fin (q + 1) → ℝ) → QubitOp n) :
    simplexInt (q + 1) F 0 = 0 := by
  rw [simplexInt_succ, intervalIntegral.integral_same]

lemma simplexInt_add {n : ℕ} :
    ∀ (q : ℕ) {F G : (Fin q → ℝ) → QubitOp n}, Continuous F → Continuous G →
      ∀ t, simplexInt q (fun xs => F xs + G xs) t = simplexInt q F t + simplexInt q G t := by
  intro q
  induction q with
  | zero => intro F G _ _ t; simp
  | succ q ih =>
    intro F G hF hG t
    rw [simplexInt_succ, simplexInt_succ, simplexInt_succ]
    have hF_param : Continuous (fun τ => simplexInt q (fun xs => F (Fin.cons τ xs)) τ) :=
      (continuous_simplexInt_param q (F := fun τ xs => F (Fin.cons (α := fun _ => ℝ) τ xs))
        (hF.comp (continuous_fin_cons q))).comp (continuous_id.prodMk continuous_id)
    have hG_param : Continuous (fun τ => simplexInt q (fun xs => G (Fin.cons τ xs)) τ) :=
      (continuous_simplexInt_param q (F := fun τ xs => G (Fin.cons (α := fun _ => ℝ) τ xs))
        (hG.comp (continuous_fin_cons q))).comp (continuous_id.prodMk continuous_id)
    have hcongr : ∀ τ, simplexInt q (fun xs => F (Fin.cons τ xs) + G (Fin.cons τ xs)) τ =
        simplexInt q (fun xs => F (Fin.cons τ xs)) τ +
          simplexInt q (fun xs => G (Fin.cons τ xs)) τ := fun τ =>
      ih (hF.comp ((continuous_fin_cons q).comp (continuous_const.prodMk continuous_id)))
        (hG.comp ((continuous_fin_cons q).comp (continuous_const.prodMk continuous_id))) τ
    simp_rw [hcongr]
    exact intervalIntegral.integral_add (hF_param.intervalIntegrable 0 t)
      (hG_param.intervalIntegrable 0 t)

lemma simplexInt_zero_fun {n : ℕ} :
    ∀ (q : ℕ) (t : ℝ), simplexInt q (fun _ => (0 : QubitOp n)) t = 0 := by
  intro q
  induction q with
  | zero => intro t; simp
  | succ q ih => intro t; simp [simplexInt_succ, ih]

lemma simplexInt_real_smul {n : ℕ} :
    ∀ (q : ℕ) (c : ℝ) (F : (Fin q → ℝ) → QubitOp n) (t : ℝ),
      simplexInt q (fun xs => c • F xs) t = c • simplexInt q F t := by
  intro q
  induction q with
  | zero => intro c F t; simp
  | succ q ih =>
    intro c F t
    rw [simplexInt_succ, simplexInt_succ]
    simp_rw [ih]
    exact intervalIntegral.integral_smul c _

lemma simplexInt_sum {n : ℕ} {ι : Type*} (s : Finset ι) {q : ℕ}
    {F : ι → (Fin q → ℝ) → QubitOp n} (hF : ∀ i ∈ s, Continuous (F i)) (t : ℝ) :
    simplexInt q (fun xs => ∑ i ∈ s, F i xs) t = ∑ i ∈ s, simplexInt q (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [simplexInt_zero_fun]
  | insert a s ha ih =>
    have hcongr : (fun xs => ∑ i ∈ insert a s, F i xs) =
        fun xs => F a xs + ∑ i ∈ s, F i xs := funext fun xs => Finset.sum_insert ha
    rw [hcongr, Finset.sum_insert ha]
    have hcont_s : Continuous (fun xs => ∑ i ∈ s, F i xs) :=
      continuous_finset_sum_fun s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [simplexInt_add q (hF a (Finset.mem_insert_self a s)) hcont_s,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

lemma simplexInt_mul_left {n : ℕ} :
    ∀ (q : ℕ) (C : QubitOp n) {F : (Fin q → ℝ) → QubitOp n}, Continuous F →
      ∀ t, simplexInt q (fun xs => C * F xs) t = C * simplexInt q F t := by
  intro q
  induction q with
  | zero => intro C F _ t; simp
  | succ q ih =>
    intro C F hF t
    rw [simplexInt_succ, simplexInt_succ]
    have hcongr : ∀ τ, simplexInt q (fun xs => C * F (Fin.cons τ xs)) τ =
        C * simplexInt q (fun xs => F (Fin.cons τ xs)) τ := fun τ =>
      ih C (hF.comp ((continuous_fin_cons q).comp (continuous_const.prodMk continuous_id))) τ
    simp_rw [hcongr]
    let L : QubitOp n →L[ℝ] QubitOp n := ContinuousLinearMap.mul ℝ (QubitOp n) C
    have hcont : Continuous (fun τ => simplexInt q (fun xs => F (Fin.cons τ xs)) τ) :=
      (continuous_simplexInt_param q (F := fun τ xs => F (Fin.cons (α := fun _ => ℝ) τ xs))
        (hF.comp (continuous_fin_cons q))).comp (continuous_id.prodMk continuous_id)
    exact ContinuousLinearMap.intervalIntegral_comp_comm
      (μ := MeasureTheory.volume) L (hcont.intervalIntegrable 0 t)

lemma simplexInt_mul_right {n : ℕ} :
    ∀ (q : ℕ) {F : (Fin q → ℝ) → QubitOp n}, Continuous F →
      ∀ (C : QubitOp n) (t : ℝ), simplexInt q (fun xs => F xs * C) t = simplexInt q F t * C := by
  intro q
  induction q with
  | zero => intro F _ C t; simp
  | succ q ih =>
    intro F hF C t
    rw [simplexInt_succ, simplexInt_succ]
    have hcongr : ∀ τ, simplexInt q (fun xs => F (Fin.cons τ xs) * C) τ =
        simplexInt q (fun xs => F (Fin.cons τ xs)) τ * C := fun τ =>
      ih (hF.comp ((continuous_fin_cons q).comp (continuous_const.prodMk continuous_id))) C τ
    simp_rw [hcongr]
    let R : QubitOp n →L[ℝ] QubitOp n := (ContinuousLinearMap.mul ℝ (QubitOp n)).flip C
    have hcont : Continuous (fun τ => simplexInt q (fun xs => F (Fin.cons τ xs)) τ) :=
      (continuous_simplexInt_param q (F := fun τ xs => F (Fin.cons (α := fun _ => ℝ) τ xs))
        (hF.comp (continuous_fin_cons q))).comp (continuous_id.prodMk continuous_id)
    exact ContinuousLinearMap.intervalIntegral_comp_comm
      (μ := MeasureTheory.volume) R (hcont.intervalIntegrable 0 t)

/-- Explicit second-order Magnus formula (Appendix A, main.tex:L518):
`Ω_2(t) = (1/2) ∫₀ᵗ dτ₁ ∫₀^{τ₁} dτ₂ [A(τ₁), A(τ₂)]`. -/
theorem magnusTerm_two_eq {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A) (t : ℝ) :
    magnusTerm A 2 t =
      (1 / 2 : ℝ) • ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, ⁅A τ₁, A τ₂⁆ := by
  rw [magnusTerm_eq_integral_magnusDeriv]
  simp_rw [magnusDeriv_two, magnusTerm_one]
  rw [intervalIntegral.integral_smul]
  have hstep : ∀ τ₁ : ℝ, ⁅∫ s in (0 : ℝ)..τ₁, A s, A τ₁⁆ =
      -(∫ τ₂ in (0 : ℝ)..τ₁, ⁅A τ₁, A τ₂⁆) := by
    intro τ₁
    let L : QubitOp n →L[ℝ] QubitOp n :=
      ContinuousLinearMap.mul ℝ (QubitOp n) (A τ₁) -
        (ContinuousLinearMap.mul ℝ (QubitOp n)).flip (A τ₁)
    have hL : ∀ X, L X = ⁅A τ₁, X⁆ := fun X => by
      change A τ₁ * X - X * A τ₁ = ⁅A τ₁, X⁆
      rw [Ring.lie_def]
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
      (μ := MeasureTheory.volume) L (hA.intervalIntegrable 0 τ₁)
    simp_rw [hL] at hcomm
    rw [hcomm, ← lie_skew_op]
  simp_rw [hstep, intervalIntegral.integral_neg, smul_neg, ← neg_smul]
  congr 1
  norm_num

end SimplexAPI

section TruncatedPolynomials

/-- Truncated polynomial ring `B[X] / (X^(q + 1))` represented as `Fin (q + 1) → B`. -/
@[ext]
structure TruncPoly (B : Type*) (q : ℕ) where
  /-- Degree-`k` coefficient of the truncated polynomial. -/
  coeff : Fin (q + 1) → B

instance instRingTruncPoly {B : Type*} [Ring B] {q : ℕ} : Ring (TruncPoly B q) where
  zero := ⟨fun _ => 0⟩
  one := ⟨fun k => if k.1 = 0 then 1 else 0⟩
  add f g := ⟨fun k => f.coeff k + g.coeff k⟩
  neg f := ⟨fun k => -f.coeff k⟩
  sub f g := ⟨fun k => f.coeff k - g.coeff k⟩
  mul f g := ⟨fun k => ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
    if i.1 + j.1 = k.1 then f.coeff i * g.coeff j else 0⟩
  add_assoc a b c := TruncPoly.ext (funext fun k => add_assoc _ _ _)
  zero_add a := TruncPoly.ext (funext fun k => zero_add _)
  add_zero a := TruncPoly.ext (funext fun k => add_zero _)
  nsmul n a := ⟨fun k => n • a.coeff k⟩
  nsmul_zero a := TruncPoly.ext (funext fun k => zero_nsmul _)
  nsmul_succ n a := TruncPoly.ext (funext fun k => succ_nsmul _ _)
  zsmul n a := ⟨fun k => n • a.coeff k⟩
  zsmul_zero' a := TruncPoly.ext (funext fun k => zero_zsmul _)
  zsmul_succ' n a := TruncPoly.ext (funext fun k => by
    change ((n + 1 : ℕ) : ℤ) • a.coeff k = (n : ℤ) • a.coeff k + a.coeff k
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := TruncPoly.ext (funext fun k => SubNegMonoid.zsmul_neg' n (a.coeff k))
  neg_add_cancel a := TruncPoly.ext (funext fun k => neg_add_cancel _)
  add_comm a b := TruncPoly.ext (funext fun k => add_comm _ _)
  sub_eq_add_neg a b := TruncPoly.ext (funext fun k => sub_eq_add_neg _ _)
  mul_assoc f g h := by
    refine TruncPoly.ext (funext fun k => ?_)
    have hL : (∑ ij : Fin (q + 1), ∑ c : Fin (q + 1),
        if ij.1 + c.1 = k.1 then
          (∑ a : Fin (q + 1), ∑ b : Fin (q + 1),
            if a.1 + b.1 = ij.1 then f.coeff a * g.coeff b else 0) * h.coeff c
        else 0) =
        ∑ a : Fin (q + 1), ∑ b : Fin (q + 1), ∑ c : Fin (q + 1),
          if a.1 + b.1 + c.1 = k.1 then f.coeff a * g.coeff b * h.coeff c else 0 := by
      have h1 : ∀ ij c : Fin (q + 1),
          (if ij.1 + c.1 = k.1 then
            (∑ a : Fin (q + 1), ∑ b : Fin (q + 1),
              if a.1 + b.1 = ij.1 then f.coeff a * g.coeff b else 0) * h.coeff c else 0) =
          ∑ a : Fin (q + 1), ∑ b : Fin (q + 1),
            if ij.1 + c.1 = k.1 ∧ a.1 + b.1 = ij.1 then f.coeff a * g.coeff b * h.coeff c
            else 0 := by
        intro ij c
        split_ifs with h_eq
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by
            by_cases hab : a.1 + b.1 = ij.1 <;> simp [h_eq, hab]
        · symm
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          simp [h_eq]
      simp_rw [h1]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hsum : a.1 + b.1 + c.1 = k.1
      · have hab : a.1 + b.1 < q + 1 := by omega
        rw [Finset.sum_eq_single ⟨a.1 + b.1, hab⟩]
        · simp [hsum]
        · intro ij _ hne; split_ifs with hcond
          · exact (hne (Fin.ext hcond.2.symm)).elim
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hsum, ↓reduceIte]
        refine Finset.sum_eq_zero fun ij _ => ?_
        split_ifs with hcond
        · exact (hsum (by omega)).elim
        · rfl
    have hR : (∑ a : Fin (q + 1), ∑ bc : Fin (q + 1),
        if a.1 + bc.1 = k.1 then
          f.coeff a * (∑ b : Fin (q + 1), ∑ c : Fin (q + 1),
            if b.1 + c.1 = bc.1 then g.coeff b * h.coeff c else 0)
        else 0) =
        ∑ a : Fin (q + 1), ∑ b : Fin (q + 1), ∑ c : Fin (q + 1),
          if a.1 + b.1 + c.1 = k.1 then f.coeff a * g.coeff b * h.coeff c else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2 : ∀ bc : Fin (q + 1),
          (if a.1 + bc.1 = k.1 then
            f.coeff a * (∑ b : Fin (q + 1), ∑ c : Fin (q + 1),
              if b.1 + c.1 = bc.1 then g.coeff b * h.coeff c else 0) else 0) =
          ∑ b : Fin (q + 1), ∑ c : Fin (q + 1),
            if a.1 + bc.1 = k.1 ∧ b.1 + c.1 = bc.1 then f.coeff a * g.coeff b * h.coeff c
            else 0 := by
        intro bc
        split_ifs with h_eq
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by
            by_cases hbc : b.1 + c.1 = bc.1 <;> simp [h_eq, hbc, mul_assoc]
        · symm
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
          simp [h_eq]
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hsum : a.1 + b.1 + c.1 = k.1
      · have hbc : b.1 + c.1 < q + 1 := by omega
        rw [Finset.sum_eq_single ⟨b.1 + c.1, hbc⟩]
        · simp [hsum, show a.1 + (b.1 + c.1) = k.1 by omega]
        · intro bc _ hne; split_ifs with hcond
          · exact (hne (Fin.ext hcond.2.symm)).elim
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hsum, ↓reduceIte]
        refine Finset.sum_eq_zero fun bc _ => ?_
        split_ifs with hcond
        · exact (hsum (by omega)).elim
        · rfl
    exact hL.trans hR.symm
  one_mul a := by
    refine TruncPoly.ext (funext fun k => ?_)
    change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then (if i.1 = 0 then (1 : B) else 0) * a.coeff j else 0) = a.coeff k
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos q⟩]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne
        simp only [↓reduceIte]
        split_ifs with h
        · exact (hne (Fin.ext (by omega))).elim
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [hi0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  mul_one a := by
    refine TruncPoly.ext (funext fun k => ?_)
    change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then a.coeff i * (if j.1 = 0 then (1 : B) else 0) else 0) = a.coeff k
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single ⟨0, Nat.succ_pos q⟩]
      · simp
      · intro j _ hne
        split_ifs with h1 h2
        · exact (hne (Fin.ext (by omega))).elim
        · simp
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h1 h2
      · exact (hne (Fin.ext (by omega))).elim
      · simp
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  left_distrib a b c := by
    refine TruncPoly.ext (funext fun k => ?_)
    change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then a.coeff i * (b.coeff j + c.coeff j) else 0) =
      (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then a.coeff i * b.coeff j else 0) +
      (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then a.coeff i * c.coeff j else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [mul_add]
  right_distrib a b c := by
    refine TruncPoly.ext (funext fun k => ?_)
    change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then (a.coeff i + b.coeff i) * c.coeff j else 0) =
      (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then a.coeff i * c.coeff j else 0) +
      (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then b.coeff i * c.coeff j else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [add_mul]
  zero_mul a := TruncPoly.ext (funext fun k => by
    change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then (0 : B) * a.coeff j else 0) = 0
    simp)
  mul_zero a := TruncPoly.ext (funext fun k => by
    change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then a.coeff i * (0 : B) else 0) = 0
    simp)

private instance instAlgebraRatTruncPoly {B : Type*} [Ring B] [Algebra ℚ B] {q : ℕ} :
    Algebra ℚ (TruncPoly B q) where
  smul r f := ⟨fun k => r • f.coeff k⟩
  algebraMap :=
    { toFun := fun r => ⟨fun k => if k.1 = 0 then algebraMap ℚ B r else 0⟩
      map_one' := TruncPoly.ext (funext fun k => by
        change (if k.1 = 0 then algebraMap ℚ B 1 else 0) = if k.1 = 0 then 1 else 0
        split_ifs <;> simp)
      map_mul' := fun r s => by
        refine TruncPoly.ext (funext fun k => ?_)
        change (if k.1 = 0 then algebraMap ℚ B (r * s) else 0) =
          ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
            if i.1 + j.1 = k.1 then
              (if i.1 = 0 then algebraMap ℚ B r else 0) *
                (if j.1 = 0 then algebraMap ℚ B s else 0)
            else 0
        rw [Finset.sum_eq_single ⟨0, Nat.succ_pos q⟩]
        · rw [Finset.sum_eq_single ⟨0, Nat.succ_pos q⟩]
          · simp [map_mul, eq_comm]
          · intro j _ hne
            have hj0 : j.1 ≠ 0 := fun h => hne (Fin.ext h)
            simp [hj0]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro i _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
          simp [hi0]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      map_zero' := TruncPoly.ext (funext fun k => by
        change (if k.1 = 0 then algebraMap ℚ B 0 else 0) = 0
        simp)
      map_add' := fun r s => by
        refine TruncPoly.ext (funext fun k => ?_)
        change (if k.1 = 0 then algebraMap ℚ B (r + s) else 0) =
          (if k.1 = 0 then algebraMap ℚ B r else 0) + (if k.1 = 0 then algebraMap ℚ B s else 0)
        split_ifs <;> simp [map_add] }
  commutes' r f := by
    refine TruncPoly.ext (funext fun k => ?_)
    change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then (if i.1 = 0 then algebraMap ℚ B r else 0) * f.coeff j else 0) =
      ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then f.coeff i * (if j.1 = 0 then algebraMap ℚ B r else 0) else 0
    have hL : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then (if i.1 = 0 then algebraMap ℚ B r else 0) * f.coeff j else 0) =
        algebraMap ℚ B r * f.coeff k := by
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos q⟩]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hne
          simp only [↓reduceIte]
          split_ifs with h
          · exact (hne (Fin.ext (by omega))).elim
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [hi0]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hR : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then f.coeff i * (if j.1 = 0 then algebraMap ℚ B r else 0) else 0) =
        f.coeff k * algebraMap ℚ B r := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single ⟨0, Nat.succ_pos q⟩]
        · simp
        · intro j _ hne
          split_ifs with h1 h2
          · exact (hne (Fin.ext (by omega))).elim
          · simp
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h1 h2
        · exact (hne (Fin.ext (by omega))).elim
        · simp
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hL, hR, Algebra.commutes]
  smul_def' r f := by
    refine TruncPoly.ext (funext fun k => ?_)
    change r • f.coeff k = ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then (if i.1 = 0 then algebraMap ℚ B r else 0) * f.coeff j else 0
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos q⟩]
    · rw [Finset.sum_eq_single k]
      · simp [Algebra.smul_def]
      · intro j _ hne
        simp only [↓reduceIte]
        split_ifs with h
        · exact (hne (Fin.ext (by omega))).elim
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [hi0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma truncPoly_coeff_zero {B : Type*} [Ring B] {q : ℕ} (k : Fin (q + 1)) :
    (0 : TruncPoly B q).coeff k = 0 := by rfl

lemma truncPoly_coeff_one {B : Type*} [Ring B] {q : ℕ} (k : Fin (q + 1)) :
    (1 : TruncPoly B q).coeff k = if k.1 = 0 then 1 else 0 := by rfl

lemma truncPoly_coeff_sub {B : Type*} [Ring B] {q : ℕ} (f g : TruncPoly B q) (k : Fin (q + 1)) :
    (f - g).coeff k = f.coeff k - g.coeff k := by rfl

lemma truncPoly_coeff_mul {B : Type*} [Ring B] {q : ℕ} (f g : TruncPoly B q) (k : Fin (q + 1)) :
    (f * g).coeff k =
      ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then f.coeff i * g.coeff j else 0 := by rfl

private lemma truncPoly_coeff_sum {B : Type*} [Ring B] {q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → TruncPoly B q) (k : Fin (q + 1)) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).coeff k + ·) ih

lemma truncPoly_pow_coeff_zero_of_lt {B : Type*} [Ring B] {q : ℕ}
    {f : TruncPoly B q} (hf0 : f.coeff ⟨0, Nat.succ_pos q⟩ = 0) :
    ∀ r (k : Fin (q + 1)), k.1 < r → (f ^ r).coeff k = 0 := by
  intro r
  induction r with
  | zero => intro k hk; omega
  | succ r ih =>
    intro k hk
    rw [pow_succ', truncPoly_coeff_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, Nat.succ_pos q⟩ := Fin.ext hi0
        rw [hi_eq, hf0, zero_mul]
      · rw [ih j (by omega), mul_zero]
    · rfl

private lemma truncPoly_pow_eq_zero {B : Type*} [Ring B] {q : ℕ}
    {f : TruncPoly B q} (hf0 : f.coeff ⟨0, Nat.succ_pos q⟩ = 0) :
    f ^ (q + 1) = 0 :=
  TruncPoly.ext (funext fun k => truncPoly_pow_coeff_zero_of_lt hf0 (q + 1) k k.2)

private lemma truncPoly_isNilpotent {B : Type*} [Ring B] {q : ℕ}
    {f : TruncPoly B q} (hf0 : f.coeff ⟨0, Nat.succ_pos q⟩ = 0) :
    IsNilpotent f :=
  ⟨q + 1, truncPoly_pow_eq_zero hf0⟩

/-- Iterated ring commutator `algAdPow X k Y = [X, […, [X, Y]…]]`. -/
private def algAdPow {A : Type*} [Ring A] (X : A) : ℕ → A → A
  | 0, Y => Y
  | k + 1, Y => X * algAdPow X k Y - algAdPow X k Y * X

/-- Left-multiplication binomial identity:
`X^a * Y = ∑_{k=0}^a C(a, k) • (algAdPow X k Y * X^(a - k))`. -/
private lemma pow_mul_eq_sum_choose_algAdPow {A : Type*} [Ring A] (X Y : A) :
    ∀ a : ℕ, X ^ a * Y =
      ∑ k ∈ Finset.range (a + 1), (a.choose k) • (algAdPow X k Y * X ^ (a - k)) := by
  intro a
  induction a with
  | zero => simp [algAdPow]
  | succ a ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hsplit : ∀ k ∈ Finset.range (a + 1),
        X * ((a.choose k) • (algAdPow X k Y * X ^ (a - k))) =
          (a.choose k) • (algAdPow X (k + 1) Y * X ^ (a - k)) +
          (a.choose k) • (algAdPow X k Y * X ^ (a + 1 - k)) := by
      intro k hk
      have hka : k ≤ a := by rw [Finset.mem_range] at hk; omega
      rw [mul_smul_comm, ← smul_add]
      congr 1
      have hsub : a + 1 - k = (a - k) + 1 := by omega
      rw [algAdPow, hsub, pow_succ', sub_mul]
      simp only [mul_assoc, sub_add_cancel]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun k => ((a + 1).choose k) • (algAdPow X k Y * X ^ (a + 1 - k)))]
    rw [Finset.sum_range_succ' (fun k => (a.choose k) • (algAdPow X k Y * X ^ (a + 1 - k)))]
    simp only [Nat.choose_zero_right, Nat.sub_zero, one_nsmul]
    rw [← add_assoc]
    congr 1
    rw [Finset.sum_range_succ (fun k => (a.choose k) • (algAdPow X (k + 1) Y * X ^ (a - k)))]
    rw [Finset.sum_range_succ (fun k => ((a + 1).choose (k + 1)) •
      (algAdPow X (k + 1) Y * X ^ (a + 1 - (k + 1))))]
    simp only [Nat.choose_self, Nat.sub_self, one_nsmul, show a + 1 - (a + 1) = 0 by omega]
    rw [add_right_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, add_nsmul, show a + 1 - (k + 1) = a - k by omega]

/-- Hockey-stick commutator identity for differentiating powers:
`∑_{a=0}^{r-1} X^a * Y * X^(r-1-a) = ∑_{k=0}^{r-1} C(r, k + 1) • (algAdPow X k Y * X^(r-1-k))`. -/
private lemma sum_pow_mul_pow_eq_sum_choose_algAdPow {A : Type*} [Ring A] (X Y : A) (r : ℕ) :
    ∑ a ∈ Finset.range r, X ^ a * Y * X ^ (r - 1 - a) =
      ∑ k ∈ Finset.range r, (r.choose (k + 1)) • (algAdPow X k Y * X ^ (r - 1 - k)) := by
  have h1 : ∀ a ∈ Finset.range r,
      X ^ a * Y * X ^ (r - 1 - a) =
        ∑ k ∈ Finset.range r,
          if k ≤ a then (a.choose k) • (algAdPow X k Y * X ^ (r - 1 - k)) else 0 := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [pow_mul_eq_sum_choose_algAdPow, Finset.sum_mul]
    rw [← Finset.sum_filter]
    have hset : (Finset.range r).filter (· ≤ a) = Finset.range (a + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hset]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [smul_mul_assoc, mul_assoc, ← pow_add, show a - k + (r - 1 - a) = r - 1 - k by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [← Finset.sum_filter, ← Finset.sum_smul]
  congr 1
  have hbij : ∑ a ∈ (Finset.range r).filter (k ≤ ·), a.choose k =
      ∑ i ∈ Finset.range (r - 1 - k + 1), (i + k).choose k := by
    refine Finset.sum_bij (fun a _ => a - k) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂; omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨i + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro a ha
      have hka : k ≤ a := (Finset.mem_filter.mp ha).2
      rw [Nat.sub_add_cancel hka]
  rw [hbij, Nat.sum_range_add_choose, show r - 1 - k + k + 1 = r by omega]

/-- Derivative of a product of `TruncPoly (QubitOp n) q`-valued functions. -/
private lemma hasDerivAt_truncPoly_mul {n q : ℕ} {f g f' g' : ℝ → TruncPoly (QubitOp n) q} {t : ℝ}
    (hf : ∀ k, HasDerivAt (fun s => (f s).coeff k) ((f' t).coeff k) t)
    (hg : ∀ k, HasDerivAt (fun s => (g s).coeff k) ((g' t).coeff k) t)
    (k : Fin (q + 1)) :
    HasDerivAt (fun s => (f s * g s).coeff k) ((f' t * g t + f t * g' t).coeff k) t := by
  have hfun : (fun s => (f s * g s).coeff k) =
      fun s => ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then (f s).coeff i * (g s).coeff j else 0 := rfl
  rw [hfun]
  have hderiv : HasDerivAt (fun s => ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then (f s).coeff i * (g s).coeff j else 0)
      (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then
          (f' t).coeff i * (g t).coeff j + (f t).coeff i * (g' t).coeff j
        else 0) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    split_ifs
    · exact (hf i).mul (hg j)
    · exact hasDerivAt_const t 0
  refine hderiv.congr_deriv ?_
  change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then
        (f' t).coeff i * (g t).coeff j + (f t).coeff i * (g' t).coeff j
      else 0) =
    (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then (f' t).coeff i * (g t).coeff j else 0) +
    (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
      if i.1 + j.1 = k.1 then (f t).coeff i * (g' t).coeff j else 0)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- Derivative of `s ↦ (P s)^r` in `TruncPoly (QubitOp n) q`. -/
private lemma hasDerivAt_truncPoly_pow {n q : ℕ} {P P' : ℝ → TruncPoly (QubitOp n) q} {t : ℝ}
    (hP : ∀ k, HasDerivAt (fun s => (P s).coeff k) ((P' t).coeff k) t) :
    ∀ r (k : Fin (q + 1)),
      HasDerivAt (fun s => ((P s) ^ r).coeff k)
        ((∑ a ∈ Finset.range r, (P t) ^ a * P' t * (P t) ^ (r - 1 - a)).coeff k) t := by
  intro r
  induction r with
  | zero =>
    intro k
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, truncPoly_coeff_zero]
    exact hasDerivAt_const t ((1 : TruncPoly (QubitOp n) q).coeff k)
  | succ r ih =>
    intro k
    have hfun : (fun s => ((P s) ^ (r + 1)).coeff k) =
        fun s => (P s * (P s) ^ r).coeff k := funext fun s => by rw [pow_succ']
    rw [hfun]
    have hmul := hasDerivAt_truncPoly_mul
      (g := fun s => (P s) ^ r)
      (g' := fun s => ∑ a ∈ Finset.range r, (P s) ^ a * P' s * (P s) ^ (r - 1 - a))
      hP ih k
    refine hmul.congr_deriv ?_
    congr 1
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pow_succ', mul_assoc, mul_assoc, ← mul_assoc (P t) (P t ^ a),
      show r - 1 - a = r - (a + 1) by omega]

/-- Left Dyson terms `D_0(t) = 1`, `D_{m+1}(t) = ∫₀ᵗ A(s) D_m(s) ds`. -/
def dysonTermLeft {n : ℕ} (A : ℝ → QubitOp n) : ℕ → ℝ → QubitOp n
  | 0, _ => 1
  | m + 1, t => ∫ s in (0 : ℝ)..t, A s * dysonTermLeft A m s

lemma dysonTermLeft_zero {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) :
    dysonTermLeft A 0 t = 1 := by rfl

private lemma continuous_dysonTermLeft {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A) :
    ∀ m, Continuous (dysonTermLeft A m) ∧
      ∀ t, HasDerivAt (dysonTermLeft A (m + 1)) (A t * dysonTermLeft A m t) t := by
  intro m
  induction m with
  | zero =>
    refine ⟨continuous_const, fun t => ?_⟩
    have hfun : dysonTermLeft A 1 = fun s => ∫ u in (0 : ℝ)..s, A u * 1 := rfl
    rw [hfun, dysonTermLeft]
    exact intervalIntegral.integral_hasDerivAt_right ((hA.mul_const 1).intervalIntegrable 0 t)
      ((hA.mul_const 1).stronglyMeasurableAtFilter _ _) (hA.mul_const 1).continuousAt
  | succ m ih =>
    have hcont : Continuous (dysonTermLeft A (m + 1)) :=
      continuous_iff_continuousAt.mpr fun t => (ih.2 t).continuousAt
    refine ⟨hcont, fun t => ?_⟩
    have hprod : Continuous (fun s => A s * dysonTermLeft A (m + 1) s) := hA.mul hcont
    exact intervalIntegral.integral_hasDerivAt_right (hprod.intervalIntegrable 0 t)
      (hprod.stronglyMeasurableAtFilter _ _) hprod.continuousAt

lemma dysonTermLeft_eq_simplexInt {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A) :
    ∀ m t, dysonTermLeft A m t =
      simplexInt m (fun τs => (List.ofFn fun k : Fin m => A (τs k)).prod) t := by
  intro m
  induction m with
  | zero => intro t; simp [dysonTermLeft]
  | succ m ih =>
    intro t
    rw [dysonTermLeft, simplexInt_succ]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [ih τ]
    have hcont : Continuous (fun xs : Fin m → ℝ => (List.ofFn fun k : Fin m => A (xs k)).prod) := by
      clear ih
      induction m with
      | zero => simpa using continuous_const
      | succ m ih' =>
        have hfun : (fun xs : Fin (m + 1) → ℝ => (List.ofFn fun k : Fin (m + 1) => A (xs k)).prod) =
            fun xs => A (xs 0) * (List.ofFn fun k : Fin m => A (xs k.succ)).prod := by
          funext xs; simp [List.ofFn_succ]
        rw [hfun]
        exact (hA.comp (continuous_apply 0)).mul
          (ih'.comp (continuous_pi fun k => continuous_apply k.succ))
    have hcons : (fun xs : Fin m → ℝ =>
        (List.ofFn fun k : Fin (m + 1) => A (Fin.cons (α := fun _ => ℝ) τ xs k)).prod) =
        fun xs => A τ * (List.ofFn fun k : Fin m => A (xs k)).prod := by
      funext xs; simp [List.ofFn_succ]
    rw [hcons, simplexInt_mul_left m (A τ) hcont τ]

/-- Magnus polynomial `Ωpoly A q t` in `TruncPoly (QubitOp n) q`. -/
private def Ωpoly {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) (t : ℝ) : TruncPoly (QubitOp n) q :=
  ⟨fun k => magnusTerm A k.1 t⟩

private def Ω'poly {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) (t : ℝ) : TruncPoly (QubitOp n) q :=
  ⟨fun k => magnusDeriv A k.1 t⟩

/-- Truncated polynomial of Dyson series terms `∑_{k ≤ q} dysonTermLeft A k t * X^k`. -/
def Dpoly {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) (t : ℝ) : TruncPoly (QubitOp n) q :=
  ⟨fun k => dysonTermLeft A k.1 t⟩

lemma Dpoly_coeff {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) (t : ℝ) (k : Fin (q + 1)) :
    (Dpoly A q t).coeff k = dysonTermLeft A k.1 t := by rfl

/-- Coefficient of `algAdPow (Ωpoly A q t) r (Ω'poly A q t)` at degree `D + 1 ≤ q`. -/
private lemma algAdPow_Ωpoly_coeff {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) (t : ℝ) :
    ∀ r (k : Fin (q + 1)),
      (algAdPow (Ωpoly A q t) r (Ω'poly A q t)).coeff k =
        if k.1 = 0 then 0 else
          ∑ p ∈ Finset.antidiagonal (k.1 - 1),
            nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (p.2 + 1) t) r p.1 := by
  intro r
  induction r with
  | zero =>
    intro k
    dsimp [algAdPow, Ω'poly]
    split_ifs with hk
    · rw [hk]; exact magnusDeriv_zero_idx A t
    · rw [Finset.sum_eq_single (0, k.1 - 1)]
      · simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]
      · intro p hp hne
        have hp_sum : p.1 + p.2 = k.1 - 1 := Finset.mem_antidiagonal.mp hp
        have hp1 : p.1 ≠ 0 := fun h => hne (Prod.ext h (by omega))
        simp [hp1]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add _)) hnot
  | succ r ih =>
    intro k
    dsimp [algAdPow]
    change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then
          (Ωpoly A q t).coeff i * (algAdPow (Ωpoly A q t) r (Ω'poly A q t)).coeff j else 0) -
      (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
        if i.1 + j.1 = k.1 then
          (algAdPow (Ωpoly A q t) r (Ω'poly A q t)).coeff i * (Ωpoly A q t).coeff j else 0) = _
    have hcomm_sum :
        (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
          if i.1 + j.1 = k.1 then
            (Ωpoly A q t).coeff i * (algAdPow (Ωpoly A q t) r (Ω'poly A q t)).coeff j else 0) -
        (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
          if i.1 + j.1 = k.1 then
            (algAdPow (Ωpoly A q t) r (Ω'poly A q t)).coeff i * (Ωpoly A q t).coeff j else 0) =
        ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
          if i.1 + j.1 = k.1 then
            ⁅(Ωpoly A q t).coeff i, (algAdPow (Ωpoly A q t) r (Ω'poly A q t)).coeff j⁆
          else 0 := by
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i.1 + j.1 = k.1
      · have h' : j.1 + i.1 = k.1 := by omega
        simp [h, h', Ring.lie_def]
      · have h' : ¬ j.1 + i.1 = k.1 := by omega
        simp [h, h']
    rw [hcomm_sum]
    split_ifs with hk
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · have hi0 : i.1 = 0 := by omega
        simp [Ωpoly, hi0, Ring.lie_def]
      · rfl
    · have hk1 : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk
      set D := k.1 - 1
      have hDk : D + 1 = k.1 := Nat.sub_add_cancel hk1
      have hstep : ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
            (if i.1 + j.1 = k.1 then
              ⁅(Ωpoly A q t).coeff i, (algAdPow (Ωpoly A q t) r (Ω'poly A q t)).coeff j⁆
            else 0) =
          ∑ i ∈ Finset.Icc 1 D, ∑ p ∈ Finset.antidiagonal (D - i),
            ⁅magnusTerm A i t,
              nestedCommSum (fun l => magnusTerm A l t) (magnusDeriv A (p.2 + 1) t) r p.1⁆ := by
        have hdrop : ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
              (if i.1 + j.1 = k.1 then
                ⁅(Ωpoly A q t).coeff i, (algAdPow (Ωpoly A q t) r (Ω'poly A q t)).coeff j⁆
              else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => 1 ≤ i.1 ∧ i.1 ≤ D),
              ⁅magnusTerm A i.1 t,
                ∑ p ∈ Finset.antidiagonal (D - i.1),
                  nestedCommSum (fun l => magnusTerm A l t) (magnusDeriv A (p.2 + 1) t) r p.1⁆ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ D
          · simp only [hi, and_self, ↓reduceIte]
            have hj_lt : k.1 - i.1 < q + 1 := by omega
            rw [Finset.sum_eq_single ⟨k.1 - i.1, hj_lt⟩]
            · simp only [show i.1 + (k.1 - i.1) = k.1 by omega, ↓reduceIte]
              rw [ih ⟨k.1 - i.1, hj_lt⟩]
              have hjne : k.1 - i.1 ≠ 0 := by omega
              simp only [Ωpoly, hjne, ↓reduceIte, show k.1 - i.1 - 1 = D - i.1 by omega]
            · intro j _ hne
              split_ifs with h
              · exact (hne (Fin.ext (by dsimp only; omega))).elim
              · rfl
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hij
            · by_cases hi0 : i.1 = 0
              · simp [Ωpoly, hi0, Ring.lie_def]
              · have hj0 : j.1 = 0 := by omega
                rw [ih j]
                simp [hj0, Ring.lie_def]
            · rfl
        rw [hdrop]
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) => 1 ≤ i.1 ∧ i.1 ≤ D),
              ⁅magnusTerm A i.1 t,
                ∑ p ∈ Finset.antidiagonal (D - i.1),
                  nestedCommSum (fun l => magnusTerm A l t) (magnusDeriv A (p.2 + 1) t) r p.1⁆ =
            ∑ i ∈ Finset.Icc 1 D,
              ⁅magnusTerm A i t,
                ∑ p ∈ Finset.antidiagonal (D - i),
                  nestedCommSum (fun l => magnusTerm A l t) (magnusDeriv A (p.2 + 1) t) r p.1⁆ := by
          refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_Icc.mpr hi.2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro i hi
            rw [Finset.mem_Icc] at hi
            exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          · intro _ _; rfl
        rw [hbij]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => (Ring.lie_def _ _).symm
      rw [hstep]
      have hRHS : ∑ p ∈ Finset.antidiagonal D,
            nestedCommSum (fun l => magnusTerm A l t) (magnusDeriv A (p.2 + 1) t) (r + 1) p.1 =
          ∑ p ∈ Finset.antidiagonal D, ∑ i ∈ Finset.Icc 1 p.1,
            ⁅magnusTerm A i t,
              nestedCommSum (fun l => magnusTerm A l t) (magnusDeriv A (p.2 + 1) t) r (p.1 - i)⁆ :=
        Finset.sum_congr rfl fun p _ => nestedCommSum_succ _ _ _ _
      rw [hRHS]
      rw [Finset.sum_sigma' (Finset.Icc 1 D) (fun i => Finset.antidiagonal (D - i))
          (fun i p => ⁅magnusTerm A i t,
            nestedCommSum (fun l => magnusTerm A l t) (magnusDeriv A (p.2 + 1) t) r p.1⁆),
        Finset.sum_sigma' (Finset.antidiagonal D) (fun p => Finset.Icc 1 p.1)
          (fun p i => ⁅magnusTerm A i t,
            nestedCommSum (fun l => magnusTerm A l t) (magnusDeriv A (p.2 + 1) t) r (p.1 - i)⁆)]
      refine Finset.sum_bij (fun x _ => ⟨(x.2.1 + x.1, x.2.2), x.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨i, ⟨a, b⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_antidiagonal] at hx ⊢
        exact ⟨by omega, by omega, by omega⟩
      · rintro ⟨i₁, ⟨a₁, b₁⟩⟩ _ ⟨i₂, ⟨a₂, b₂⟩⟩ _ h
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
        have hi : i₁ = i₂ := h.2
        have ha : a₁ = a₂ := by omega
        have hb : b₁ = b₂ := h.1.2
        subst hi; subst ha; subst hb; rfl
      · rintro ⟨⟨m, j⟩, i⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_Icc] at hy
        refine ⟨⟨i, (m - i, j)⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_antidiagonal]
          exact ⟨⟨hy.2.1, by omega⟩, by omega⟩
        · simp [Nat.sub_add_cancel hy.2.2]
      · rintro ⟨i, ⟨a, b⟩⟩ _; simp

/-- Algebraic logarithm formula for the `q`-th Magnus term:
`Ω_q(t) = ∑_{r=1}^q ((-1)^(r-1) / r) ((Dpoly A q t - 1)^r).coeff q`, valid unconditionally
for all continuous `A : ℝ → QubitOp n`, all `q ≥ 1`, and all `t : ℝ`. -/
lemma magnusTerm_eq_log_dyson {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    magnusTerm A q t =
      ∑ r ∈ Finset.Icc 1 q,
        (((-1 : ℝ) ^ (r - 1)) / (r : ℝ)) •
          ((Dpoly A q t - 1) ^ r).coeff ⟨q, Nat.lt_succ_self q⟩ := by
  have hΩ0 : ∀ s, (Ωpoly A q s).coeff ⟨0, Nat.succ_pos q⟩ = 0 := fun s => magnusTerm_zero_idx A s
  have hnil : ∀ s, IsNilpotent (Ωpoly A q s) := fun s => truncPoly_isNilpotent (hΩ0 s)
  -- Step 1: `IsNilpotent.exp (Ωpoly A q s) = Dpoly A q s` via coefficient-wise ODE induction
  have hexp_eq : ∀ s, IsNilpotent.exp (Ωpoly A q s) = Dpoly A q s := by
    let E : ℝ → TruncPoly (QubitOp n) q := fun s => IsNilpotent.exp (Ωpoly A q s)
    let gen : ℝ → TruncPoly (QubitOp n) q := fun s =>
      ⟨fun k => if k.1 = 1 then A s else 0⟩
    have hgen_eq : ∀ s,
        ∑ r ∈ Finset.range (q + 1),
          (((r + 1).factorial : ℚ)⁻¹ • algAdPow (Ωpoly A q s) r (Ω'poly A q s)) = gen s := by
      intro s
      refine TruncPoly.ext (funext fun k => ?_)
      rw [truncPoly_coeff_sum]
      change (∑ r ∈ Finset.range (q + 1),
        (((r + 1).factorial : ℚ)⁻¹ : ℚ) •
          (algAdPow (Ωpoly A q s) r (Ω'poly A q s)).coeff k) =
        if k.1 = 1 then A s else 0
      by_cases hk0 : k.1 = 0
      · simp only [hk0, zero_ne_one, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [algAdPow_Ωpoly_coeff A q s r k]
        simp [hk0]
      · have hk1 : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk0
        set D := k.1 - 1
        have hDk : D + 1 = k.1 := Nat.sub_add_cancel hk1
        have hconv : (∑ r ∈ Finset.range (q + 1),
            (((r + 1).factorial : ℚ)⁻¹ : ℚ) •
              (algAdPow (Ωpoly A q s) r (Ω'poly A q s)).coeff k) =
            ∑ p ∈ Finset.antidiagonal D, ∑ r ∈ Finset.range (p.1 + 1),
              ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
                nestedCommSum (fun i => magnusTerm A i s) (magnusDeriv A (p.2 + 1) s) r p.1 := by
          have h1 : ∀ r, (((r + 1).factorial : ℚ)⁻¹ : ℚ) •
              (algAdPow (Ωpoly A q s) r (Ω'poly A q s)).coeff k =
              ∑ p ∈ Finset.antidiagonal D,
                ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
                  nestedCommSum (fun i => magnusTerm A i s) (magnusDeriv A (p.2 + 1) s) r p.1 := by
            intro r
            rw [algAdPow_Ωpoly_coeff A q s r k]
            simp only [hk0, ↓reduceIte, Finset.smul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Rat.cast_smul_eq_qsmul ℝ, show ((((r + 1).factorial : ℚ)⁻¹ : ℚ) : ℝ) =
              (1 : ℝ) / ((r + 1).factorial : ℝ) by push_cast; rw [one_div]]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_le : p.1 ≤ D := by have := Finset.mem_antidiagonal.mp hp; omega
          refine (Finset.sum_subset (Finset.range_mono (by omega : p.1 + 1 ≤ q + 1))
            fun r _ hr => ?_).symm
          rw [Finset.mem_range] at hr
          rw [nestedCommSum_eq_zero_of_lt _ _ (by omega), smul_zero]
        rw [hconv, magnus_degree_slice_eq A s D]
        have hiff : D = 0 ↔ k.1 = 1 := by omega
        by_cases hD0 : D = 0 <;> simp [hD0, hiff.mp, hiff.not.mp]
    have hE_deriv : ∀ (s : ℝ) (k : Fin (q + 1)),
        HasDerivAt (fun u => (E u).coeff k) ((gen s * E s).coeff k) s := by
      intro s k
      have hE_eq : ∀ u, E u = ∑ r ∈ Finset.range (q + 1), (r.factorial : ℚ)⁻¹ • (Ωpoly A q u) ^ r :=
        fun u => IsNilpotent.exp_eq_sum (truncPoly_pow_eq_zero (hΩ0 u))
      have hfun : (fun u => (E u).coeff k) =
          fun u => ∑ r ∈ Finset.range (q + 1),
            ((1 : ℝ) / (r.factorial : ℝ)) • ((Ωpoly A q u) ^ r).coeff k := by
        funext u
        rw [hE_eq u, truncPoly_coeff_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        change (((r.factorial : ℚ)⁻¹ : ℚ) • ((Ωpoly A q u) ^ r).coeff k) = _
        rw [← Rat.cast_smul_eq_qsmul ℝ, show (((r.factorial : ℚ)⁻¹ : ℚ) : ℝ) =
          (1 : ℝ) / (r.factorial : ℝ) by push_cast; rw [one_div]]
      rw [hfun]
      have hP : ∀ j : Fin (q + 1), HasDerivAt (fun u => (Ωpoly A q u).coeff j)
          ((Ω'poly A q s).coeff j) s := fun j => hasDerivAt_magnusTerm hA j.1 s
      have hder : HasDerivAt (fun u => ∑ r ∈ Finset.range (q + 1),
            ((1 : ℝ) / (r.factorial : ℝ)) • ((Ωpoly A q u) ^ r).coeff k)
          (∑ r ∈ Finset.range (q + 1),
            ((1 : ℝ) / (r.factorial : ℝ)) •
              (∑ a ∈ Finset.range r,
                (Ωpoly A q s) ^ a * Ω'poly A q s * (Ωpoly A q s) ^ (r - 1 - a)).coeff k) s :=
        HasDerivAt.fun_sum fun r _ =>
          ((hasDerivAt_const s ((1 : ℝ) / (r.factorial : ℝ))).smul
            (hasDerivAt_truncPoly_pow hP r k)).congr_deriv (by simp)
      refine hder.congr_deriv ?_
      -- Show the derivative sum equals `(gen s * E s).coeff k` using hockey-stick
      have hpoly_eq : (∑ r ∈ Finset.range (q + 1),
          (r.factorial : ℚ)⁻¹ • ∑ a ∈ Finset.range r,
            (Ωpoly A q s) ^ a * Ω'poly A q s * (Ωpoly A q s) ^ (r - 1 - a)) = gen s * E s := by
        simp_rw [sum_pow_mul_pow_eq_sum_choose_algAdPow]
        rw [← hgen_eq s, hE_eq s, Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [Finset.sum_range_succ']
        simp only [Finset.range_zero, Finset.sum_empty, smul_zero, add_zero]
        have hLHS : (∑ r ∈ Finset.range q,
            ((r + 1).factorial : ℚ)⁻¹ •
              ∑ j ∈ Finset.range (r + 1),
                ((r + 1).choose (j + 1)) •
                  (algAdPow (Ωpoly A q s) j (Ω'poly A q s) * (Ωpoly A q s) ^ (r - j))) =
            ∑ r ∈ Finset.range q, ∑ j ∈ Finset.range (r + 1),
              ((((j + 1).factorial : ℚ)⁻¹ * ((r - j).factorial : ℚ)⁻¹) : ℚ) •
                (algAdPow (Ωpoly A q s) j (Ω'poly A q s) * (Ωpoly A q s) ^ (r - j)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          congr 1
          have hch : (r + 1).choose (j + 1) * (j + 1).factorial * (r - j).factorial =
              (r + 1).factorial := by
            have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ r + 1)
            simpa [show r + 1 - (j + 1) = r - j by omega] using h1
          have hchq : (((r + 1).choose (j + 1) : ℚ) * ((j + 1).factorial : ℚ) *
              ((r - j).factorial : ℚ)) = ((r + 1).factorial : ℚ) := by exact_mod_cast hch
          have hf1 : ((r + 1).factorial : ℚ) ≠ 0 := by positivity
          have hf2 : ((j + 1).factorial : ℚ) ≠ 0 := by positivity
          have hf3 : ((r - j).factorial : ℚ) ≠ 0 := by positivity
          field_simp [hf1, hf2, hf3]
          linarith
        simp only [Nat.add_sub_cancel]
        rw [hLHS]
        have hRHS_filt : (∑ j ∈ Finset.range (q + 1), ∑ m ∈ Finset.range (q + 1),
            ((((j + 1).factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) : ℚ) •
              (algAdPow (Ωpoly A q s) j (Ω'poly A q s) * (Ωpoly A q s) ^ m)) =
            ∑ jm ∈ (Finset.range (q + 1) ×ˢ Finset.range (q + 1)).filter
                (fun p => p.1 + p.2 < q),
              ((((jm.1 + 1).factorial : ℚ)⁻¹ * (jm.2.factorial : ℚ)⁻¹) : ℚ) •
                (algAdPow (Ωpoly A q s) jm.1 (Ω'poly A q s) * (Ωpoly A q s) ^ jm.2) := by
          rw [← Finset.sum_product (Finset.range (q + 1)) (Finset.range (q + 1))
            (fun jm : ℕ × ℕ => ((((jm.1 + 1).factorial : ℚ)⁻¹ * (jm.2.factorial : ℚ)⁻¹) : ℚ) •
              (algAdPow (Ωpoly A q s) jm.1 (Ω'poly A q s) * (Ωpoly A q s) ^ jm.2))]
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun jm hjm hnot => ?_).symm
          have hge : q ≤ jm.1 + jm.2 := by
            by_contra hlt; push Not at hlt; exact hnot (Finset.mem_filter.mpr ⟨hjm, hlt⟩)
          have hzero : algAdPow (Ωpoly A q s) jm.1 (Ω'poly A q s) * (Ωpoly A q s) ^ jm.2 = 0 := by
            refine TruncPoly.ext (funext fun l => ?_)
            rw [truncPoly_coeff_mul, truncPoly_coeff_zero]
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            split_ifs with hab
            · by_cases ha_lt : a.1 < jm.1 + 1
              · rw [algAdPow_Ωpoly_coeff A q s jm.1 a]
                split_ifs with ha0
                · simp
                · have h0 : ∑ p ∈ Finset.antidiagonal (a.1 - 1),
                    nestedCommSum (fun i => magnusTerm A i s) (magnusDeriv A (p.2 + 1) s)
                      jm.1 p.1 = 0 := Finset.sum_eq_zero fun p hp => by
                    have := Finset.mem_antidiagonal.mp hp
                    exact nestedCommSum_eq_zero_of_lt _ _ (by omega)
                  rw [h0, zero_mul]
              · rw [truncPoly_pow_coeff_zero_of_lt (hΩ0 s) jm.2 b (by omega), mul_zero]
            · rfl
          rw [hzero, smul_zero]
        rw [hRHS_filt]
        rw [Finset.sum_sigma' (Finset.range q) (fun r => Finset.range (r + 1))
          (fun r j => ((((j + 1).factorial : ℚ)⁻¹ * ((r - j).factorial : ℚ)⁻¹) : ℚ) •
            (algAdPow (Ωpoly A q s) j (Ω'poly A q s) * (Ωpoly A q s) ^ (r - j)))]
        refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
        · rintro ⟨r, j⟩ hxj
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
            Finset.mem_product] at hxj ⊢
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨r₁, j₁⟩ h₁ ⟨r₂, j₂⟩ h₂ h
          simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext (show r₁ = r₂ by omega) (heq_of_eq h.1)
        · rintro ⟨j, m⟩ hjm
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjm
          refine ⟨⟨j + m, j⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · simp
        · rintro ⟨r, j⟩ _; rfl
      rw [← hpoly_eq, truncPoly_coeff_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      change ((1 : ℝ) / (r.factorial : ℝ)) • _ = ((r.factorial : ℚ)⁻¹ : ℚ) • _
      rw [← Rat.cast_smul_eq_qsmul ℝ, show (((r.factorial : ℚ)⁻¹ : ℚ) : ℝ) =
        (1 : ℝ) / (r.factorial : ℝ) by push_cast; rw [one_div]]
    have hcoeff_eq : ∀ m (hm : m < q + 1), ∀ s, (E s).coeff ⟨m, hm⟩ = dysonTermLeft A m s := by
      intro m
      induction m with
      | zero =>
        intro hm s
        have hE_eq : E s = ∑ r ∈ Finset.range (q + 1), (r.factorial : ℚ)⁻¹ • (Ωpoly A q s) ^ r :=
          IsNilpotent.exp_eq_sum (truncPoly_pow_eq_zero (hΩ0 s))
        rw [hE_eq, truncPoly_coeff_sum, Finset.sum_eq_single 0]
        · simp [dysonTermLeft, truncPoly_coeff_one]
        · intro r _ hr
          change (((r.factorial : ℚ)⁻¹ : ℚ) • ((Ωpoly A q s) ^ r).coeff ⟨0, hm⟩) = 0
          rw [truncPoly_pow_coeff_zero_of_lt (hΩ0 s) r ⟨0, hm⟩ (Nat.pos_of_ne_zero hr), smul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos q)) hnot
      | succ m ih =>
        intro hm s
        have hm_lt : m < q + 1 := by omega
        have hderiv_diff : ∀ u, HasDerivAt
            (fun v => (E v).coeff ⟨m + 1, hm⟩ - dysonTermLeft A (m + 1) v) 0 u := by
          intro u
          have h1 := hE_deriv u ⟨m + 1, hm⟩
          have hgen_mul : (gen u * E u).coeff ⟨m + 1, hm⟩ = A u * dysonTermLeft A m u := by
            change (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
              if i.1 + j.1 = m + 1 then
                (if i.1 = 1 then A u else 0) * (E u).coeff j
              else 0) = A u * dysonTermLeft A m u
            have h1_lt : 1 < q + 1 := by omega
            rw [Finset.sum_eq_single ⟨1, h1_lt⟩]
            · rw [Finset.sum_eq_single ⟨m, hm_lt⟩]
              · simp [ih hm_lt u, add_comm]
              · intro j _ hne
                simp only [↓reduceIte]
                split_ifs with h
                · exact (hne (Fin.ext (by dsimp only at h ⊢; omega))).elim
                · rfl
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · intro i _ hne
              refine Finset.sum_eq_zero fun j _ => ?_
              have hi1 : i.1 ≠ 1 := fun h => hne (Fin.ext h)
              simp [hi1]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hgen_mul] at h1
          have h2 := (continuous_dysonTermLeft hA m).2 u
          exact (h1.sub h2).congr_deriv (sub_self _)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
          (fun u _ => hderiv_diff u) (intervalIntegrable_const)
        rw [intervalIntegral.integral_zero] at hftc
        have hE0 : (E 0).coeff ⟨m + 1, hm⟩ = 0 := by
          have hΩz : Ωpoly A q 0 = 0 :=
            TruncPoly.ext (funext fun k => magnusTerm_at_zero A k.1)
          change (IsNilpotent.exp (Ωpoly A q 0)).coeff ⟨m + 1, hm⟩ = 0
          rw [hΩz, IsNilpotent.exp_zero, truncPoly_coeff_one]
          simp
        have hD0 : dysonTermLeft A (m + 1) 0 = 0 := by
          rw [dysonTermLeft, intervalIntegral.integral_same]
        rw [hE0, hD0, sub_zero, sub_zero] at hftc
        exact sub_eq_zero.mp hftc.symm
    intro s
    exact TruncPoly.ext (funext fun k => hcoeff_eq k.1 k.2 s)
  -- Step 2: apply `IsNilpotent.log_exp` to `Ωpoly A q t`!
  have hlog := IsNilpotent.log_exp (hnil t)
  rw [hexp_eq t] at hlog
  have hDsub0 : (Dpoly A q t - 1).coeff ⟨0, Nat.succ_pos q⟩ = 0 := by
    change dysonTermLeft A 0 t - (if 0 = 0 then (1 : QubitOp n) else 0) = 0
    simp [dysonTermLeft]
  have hlog_sum := IsNilpotent.log_eq_sum (truncPoly_pow_eq_zero hDsub0)
  have hcoeff := congrArg (fun p : TruncPoly (QubitOp n) q => p.coeff ⟨q, Nat.lt_succ_self q⟩)
    (hlog.symm.trans hlog_sum)
  rw [truncPoly_coeff_sum] at hcoeff
  change magnusTerm A q t = ∑ r ∈ Finset.range (q + 1),
    ((((-1 : ℚ) ^ (r + 1) / (r : ℚ)) : ℚ) • ((Dpoly A q t - 1) ^ r).coeff ⟨q, Nat.lt_succ_self q⟩)
    at hcoeff
  rw [hcoeff, Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, zero_smul, add_zero]
  refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
  · intro r₁ _ r₂ _ h; omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    congr 1
    push_cast
    have hpow : (-1 : ℝ) ^ (r + 1 + 1) = (-1 : ℝ) ^ r := by
      rw [pow_succ, pow_succ]; ring
    rw [hpow]

end TruncatedPolynomials

end Papers.arxiv_2404_02966
