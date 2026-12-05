module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Sommer, Robert Gruhlke, Max Kirstein,
   Martin Eigel, Claudia Schillings, "Generative Modelling with Tensor Train approximations of
   Hamilton--Jacobi--Bellman equations", arXiv:2402.15285 (v1),
   https://arxiv.org/abs/2402.15285v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2402_15285/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2402_15285.Defs
public import Papers.arxiv_2402_15285.LinearOperators
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Papers.arxiv_2402_15285.NonlinearOperators
import Papers.arxiv_2402_15285.ProjectionRetraction

/-!
# Functional Tensor-Train Rank Bounds, Separability, and Mixed Nonlinear Potentials

FTT bond-rank bounds, group-separable HJB splittings, benchmark potentials, and Bayesian PCE
posterior decompositions for `arXiv:2402.15285v1` (Sommer et al.), under standard Lean axioms:
1. **Quadratic bounds & $2\times 2$ dichotomy** (`08_Appendix.tex`):
   `gaussianRankBound`, `admitsFTTRep_quadraticForm`, `admitsFTTRep_quadraticForm_hypercube`,
   `errataQuadMat2D`, and `admitsFTTRep_bivariate_quadratic_rank_two_iff` ($M_{0,1} = 0$, vs.
   lines 218–221; `README.md#formalization-notes`).
2. **Coordinate-additive & group-separable HJB** (`\label{lem:rank_independent}`, Sec. 6):
   `admitsFTTRep_sum_coord`, `admitsFTTRep_hjbShifted_sum_coord`, `stdNormalPotential`,
   `admitsFTTRep_add`, `admitsFTTRep_groupSeparable_univ`, `admitsFTTRep_groupSeparable_hypercube`,
   `exists_rankTwo_cut_groupSeparable`.
3. **Covariance error, polynomial product closure & 20D potential** (`05_Numerics.tex`,
   `\eqref{eq:cov_error}`): `covarianceError`,
   `mul_mem_polySpace_add`, `mixedNonlinearPotential20D_mem_polySpace`,
   `admitsFTTRep_mixedNonlinearPotential20D`.
4. **Bayesian PCE posterior decomposition** (`08_Appendix.tex`,
   lines 147–200): `two_mul_sqrt_le`, `bayesianPCEPotential`, `bayesianPCEPotential_mem_polySpace`,
   `bayesianPCEPotential_eq_add_parts`, `nonGaussianPart_mem_polySpace`,
   `gaussianUninformedPart_mem_polySpace`, `admitsFTTRep_cut_bayesianPCEPotential`. -/

@[expose] public section

namespace Papers.arxiv_2402_15285

open Finset Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Polynomial

private lemma sum_fin_eq_sum_range {n : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin n, f i.1) = ∑ k ∈ range n, f k := Fin.sum_univ_eq_sum_range f n
private lemma sum_range_two_add (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ range (2 + N), f b = f 0 + f 1 + ∑ j ∈ range N, f (2 + j) := by
  rw [sum_range_add, sum_range_succ, sum_range_one]
private lemma admitsFTTRep_univ_of_state {d : ℕ} {r : Fin (d + 1) → ℕ} (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (rnk : ℕ → ℕ)
    (hrnk : ∀ k (hk : k ≤ d), r ⟨k, Nat.lt_succ_of_le hk⟩ = rnk k) (cf : ℕ → ℝ → ℕ → ℕ → ℝ)
    (st : (Fin d → ℝ) → ℕ → ℕ → ℝ) (hinit : ∀ x, st x 0 0 = 1)
    (hstep : ∀ x (k : ℕ) (hk : k < d) (β : ℕ), β < rnk (k + 1) →
      (∑ α ∈ range (rnk k), st x k α * cf k (x ⟨k, hk⟩) α β) = st x (k + 1) β)
    {f : (Fin d → ℝ) → ℝ} (hfinal : ∀ x, st x d 0 = f x) : AdmitsFTTRep Set.univ r f := by
  rw [admitsFTTRep_def]; let F : FTTRep d r := { cores := fun i s ↦ of fun α β ↦ cf i.1 s α.1 β.1 }
  have h0pos : 0 < r ⟨0, Nat.zero_lt_succ d⟩ := hr0.symm ▸ Nat.zero_lt_one
  have hpref (k) (hk : k ≤ d) (x) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
      F.prefixMat k hk x ⟨0, h0pos⟩ β = st x k β.1 := by
    induction k with
    | zero =>
      have h0' : r ⟨0, Nat.lt_succ_of_le hk⟩ = 1 := hr0
      rcases (Fin.ext (by have := β.2; omega) : β = ⟨0, h0pos⟩) with rfl
      rw [FTTRep.prefixMat_zero, Matrix.one_apply_eq, hinit x]
    | succ k ih =>
      rw [F.prefixMat_succ, Matrix.mul_apply, ← hstep x k hk β.1 (hrnk (k + 1) hk ▸ β.2),
        ← hrnk k (Nat.le_of_succ_le hk), ← sum_fin_eq_sum_range]
      exact sum_congr rfl fun α _ ↦ by rw [ih (Nat.le_of_succ_le hk) α]; rfl
  exact ⟨hr0, hrd, F, fun x _ ↦
    (hpref d le_rfl x ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩).trans (hfinal x)⟩

/-! ### 1. Gaussian Quadratic FTT Rank Bounds and Bivariate Dichotomy -/
/-- Bond-rank bound $\overline{r}_k = 2 + \min(k, d - k)$ ($0 < k < d$) with unit boundary. -/
def gaussianRankBound (d : ℕ) (k : Fin (d + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = d then 1 else 2 + min k.1 (d - k.1)
theorem gaussianRankBound_def (d : ℕ) (k : Fin (d + 1)) :
    gaussianRankBound d k = if k.1 = 0 ∨ k.1 = d then 1 else 2 + min k.1 (d - k.1) := rfl
@[simp] theorem gaussianRankBound_zero (d : ℕ) : gaussianRankBound d 0 = 1 := rfl
@[simp] theorem gaussianRankBound_last (d : ℕ) : gaussianRankBound d (Fin.last d) = 1 := by
  simp [gaussianRankBound]
theorem gaussianRankBound_interior {d : ℕ} {k : Fin (d + 1)} (hk0 : 0 < k.1) (hkd : k.1 < d) :
    gaussianRankBound d k = 2 + min k.1 (d - k.1) := by
  simp [gaussianRankBound, show k.1 ≠ 0 by omega, show k.1 ≠ d by omega]
/-- For even $d$, every interior bond of `gaussianRankBound d` is at most $2 + d / 2$. -/
theorem gaussianRankBound_le_even_peak {d : ℕ} (heven : Even d) {k : Fin (d + 1)}
    (hk0 : 0 < k.1) (hkd : k.1 < d) : gaussianRankBound d k ≤ 2 + d / 2 := by
  obtain ⟨m, rfl⟩ := heven; rw [gaussianRankBound_interior hk0 hkd]; omega
/-- For even $d \ge 3$, `gaussianRankBound d` attains its peak $2 + d / 2$ at $k = d / 2$. -/
theorem gaussianRankBound_even_peak {d : ℕ} (hd : 3 ≤ d) (heven : Even d) :
    gaussianRankBound d ⟨d / 2, by omega⟩ = 2 + d / 2 := by
  obtain ⟨m, rfl⟩ := heven
  rw [gaussianRankBound_interior (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
/-- For odd $d$, every interior bond of `gaussianRankBound d` is at most $2 + (d - 1) / 2$. -/
theorem gaussianRankBound_le_odd_peak {d : ℕ} (hodd : Odd d) {k : Fin (d + 1)}
    (hk0 : 0 < k.1) (hkd : k.1 < d) : gaussianRankBound d k ≤ 2 + (d - 1) / 2 := by
  obtain ⟨m, rfl⟩ := hodd; rw [gaussianRankBound_interior hk0 hkd]; omega
/-- For odd $d \ge 3$, `gaussianRankBound d` attains twin peaks $2 + (d - 1) / 2$. -/
theorem gaussianRankBound_odd_peaks {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    gaussianRankBound d ⟨(d - 1) / 2, by omega⟩ = 2 + (d - 1) / 2 ∧
      gaussianRankBound d ⟨(d + 1) / 2, by omega⟩ = 2 + (d - 1) / 2 := by
  obtain ⟨m, rfl⟩ := hodd; refine ⟨?_, ?_⟩ <;>
    rw [gaussianRankBound_interior (by dsimp; omega) (by dsimp; omega)] <;> (dsimp; omega)
/-- Explicit $d = 10$ bond-rank profile `![1, 3, 4, 5, 6, 7, 6, 5, 4, 3, 1]`. -/
theorem gaussianRankBound_ten : gaussianRankBound 10 = ![1, 3, 4, 5, 6, 7, 6, 5, 4, 3, 1] := by
  funext k; fin_cases k <;> rfl
private abbrev SqMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private def mAt {d} (M : SqMat d) (p q : ℕ) : ℝ :=
  if h : p < d ∧ q < d then M ⟨p, h.1⟩ ⟨q, h.2⟩ else 0
private def vAt {d} (x : Fin d → ℝ) (p : ℕ) : ℝ := if h : p < d then x ⟨p, h⟩ else 0
private def qPref {d} (M : SqMat d) (x : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ range k, ∑ q ∈ range k, mAt M p q * vAt x p * vAt x q
private def qCross {d} (M : SqMat d) (x : Fin d → ℝ) (k q : ℕ) : ℝ :=
  ∑ p ∈ range k, (mAt M p q + mAt M q p) * vAt x p
private def qLSt {d} (M : SqMat d) (x : Fin d → ℝ) (k β : ℕ) : ℝ :=
  if β = 0 then 1 else if β = 1 then qPref M x k else vAt x (β - 2)
private def qFSt {d} (M : SqMat d) (x : Fin d → ℝ) (k γ : ℕ) : ℝ :=
  if γ = 0 then 1 else if γ = 1 then qPref M x k else qCross M x k (k + (γ - 2))
private def qLEnt {d} (M : SqMat d) (k : ℕ) (s : ℝ) (α β : ℕ) : ℝ :=
  if β = 0 then if α = 0 then 1 else 0 else if β = 1 then
    if α = 0 then mAt M k k * s ^ 2 else if α = 1 then 1
    else (mAt M (α - 2) k + mAt M k (α - 2)) * s
  else if β = 2 + k then if α = 0 then s else 0 else if α = β then 1 else 0
private def qBr {d} (M : SqMat d) (m α γ : ℕ) : ℝ :=
  if γ = 0 then if α = 0 then 1 else 0 else if γ = 1 then if α = 1 then 1 else 0
  else if 2 ≤ α then mAt M (α - 2) (m + (γ - 2)) + mAt M (m + (γ - 2)) (α - 2) else 0
private def qFEnt {d} (M : SqMat d) (k : ℕ) (s : ℝ) (γ β : ℕ) : ℝ := if k + 1 = d ∨ β = 1 then
    if γ = 0 then mAt M k k * s ^ 2 else if γ = 1 then 1 else if γ = 2 then s else 0
  else if β = 0 then if γ = 0 then 1 else 0
  else if γ = 0 then (mAt M k (k + 1 + (β - 2)) + mAt M (k + 1 + (β - 2)) k) * s
  else if γ = β + 1 then 1 else 0
private lemma qPref_succ {d} (M : SqMat d) (x : Fin d → ℝ) (k : ℕ) :
    qPref M x (k + 1) = qPref M x k + mAt M k k * vAt x k ^ 2 + qCross M x k k * vAt x k := by
  simp_rw [qPref, sum_range_succ]; rw [sum_add_distrib, qCross, sum_mul]
  have hc : (∑ p ∈ range k, mAt M p k * vAt x p * vAt x k) +
      ∑ q ∈ range k, mAt M k q * vAt x k * vAt x q =
      ∑ p ∈ range k, (mAt M p k + mAt M k p) * vAt x p * vAt x k := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  linarith [hc, show mAt M k k * vAt x k * vAt x k = mAt M k k * vAt x k ^ 2 by ring]
/-- Every quadratic form $f(x) = x^\intercal M x$ ($d \ge 1$) admits `gaussianRankBound d` FTT. -/
theorem admitsFTTRep_quadraticForm {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) :
    AdmitsFTTRep Set.univ (gaussianRankBound d) (fun x ↦ x ⬝ᵥ (M *ᵥ x)) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨rfl, gaussianRankBound_last 1, { cores := fun _ s ↦ of fun _ _ ↦ M 0 0 * s ^ 2 },
      fun x _ ↦ ?_⟩
    rw [FTTRep.prefixMat_succ, FTTRep.prefixMat_zero, Matrix.one_mul]
    simp only [of_apply, dotProduct, mulVec, Fin.sum_univ_one, Fin.zero_eta]; ring
  · let m : ℕ := d / 2; have hm1 : 1 ≤ m := by omega
    have hmd : m < d := Nat.div_lt_self hd (by decide)
    let rnk (k : ℕ) : ℕ := if k = 0 then 1 else if k = d then 1 else 2 + min k (d - k)
    let coreFn (k : ℕ) (s : ℝ) (α β : ℕ) : ℝ := if k < m then qLEnt M k s α β else if k = m then
      ∑ γ ∈ range (2 + (d - m)), qBr M m α γ * qFEnt M k s γ β else qFEnt M k s α β
    let state (x : Fin d → ℝ) (k β : ℕ) : ℝ :=
      if k ≤ m then qLSt M x k β else if k < d then qFSt M x k β else qPref M x d
    have hbr (x) (γ) : (∑ α ∈ range (2 + m), qLSt M x m α * qBr M m α γ) = qFSt M x m γ := by
      rw [sum_range_two_add]; by_cases hγ0 : γ = 0
      · subst hγ0; rw [sum_eq_zero fun _ _ ↦ by simp [qBr]]; simp [qLSt, qBr, qFSt]
      by_cases hγ1 : γ = 1
      · subst hγ1; rw [sum_eq_zero fun j _ ↦ by simp [qBr, show 2 + j ≠ 1 by omega]]
        simp [qLSt, qBr, qFSt]
      simp only [qLSt, qBr, qFSt, hγ0, hγ1, ↓reduceIte, not_le.mpr (by omega : 0 < 2),
        not_le.mpr (by omega : 1 < 2), mul_zero, add_zero, zero_add, Nat.le_add_right,
        Nat.add_sub_cancel_left, qCross]
      exact sum_congr rfl fun j _ ↦ by simp [show 2 + j ≠ 1 by omega]; ring
    have hfut (x) {k} (hk : k < d) {β} (hβ : if k + 1 = d then β = 0 else β < 2 + (d - (k + 1))) :
        (∑ γ ∈ range (2 + (d - k)), qFSt M x k γ * qFEnt M k (x ⟨k, hk⟩) γ β) =
          if k + 1 = d then qPref M x d else qFSt M x (k + 1) β := by
      have hx : vAt x k = x ⟨k, hk⟩ := dite_eq_left hk; by_cases hkd : k + 1 = d
      · rcases (by simpa [hkd] using hβ : β = 0) with rfl
        rw [show 2 + (d - k) = 3 by omega, congrArg (qPref M x) hkd.symm, qPref_succ, hx]
        simp [sum_range_succ, qFSt, qFEnt, hkd]; ring
      simp only [hkd, ↓reduceIte] at hβ ⊢; by_cases hβ0 : β = 0
      · subst hβ0; rw [sum_eq_single 0 (fun γ _ hγ ↦ by simp [qFEnt, hkd, hγ])
          (fun h ↦ absurd (mem_range.mpr (by omega)) h)]; simp [qFSt, qFEnt, hkd]
      by_cases hβ1 : β = 1
      · subst hβ1
        have hico : (∑ γ ∈ Ico 3 (2 + (d - k)), qFSt M x k γ * qFEnt M k (x ⟨k, hk⟩) γ 1) = 0 :=
          sum_eq_zero fun γ hγ ↦ by
            have := (mem_Ico.mp hγ).1
            simp [qFEnt, show γ ≠ 0 by omega, show γ ≠ 1 by omega, show γ ≠ 2 by omega]
        rw [← sum_range_add_sum_Ico _ (by omega : 3 ≤ 2 + (d - k)), hico, add_zero]
        simp [sum_range_succ, qFSt, qFEnt, qPref_succ, hx]; ring
      rw [← add_sum_erase _ _ (mem_range.mpr (by omega) : 0 ∈ range (2 + (d - k))),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩ : β + 1 ∈ _),
        sum_eq_zero fun γ hγ ↦ by obtain ⟨hγb, hγ0⟩ := mem_erase.mp hγ; simp [qFEnt, hkd, hβ0,
          hβ1, (mem_erase.mp hγ0).1, hγb]]
      simp only [qFSt, qFEnt, hkd, hβ0, hβ1, or_self, ↓reduceIte, show β + 1 ≠ 0 by omega,
        show β + 1 ≠ 1 by omega, add_zero, one_mul, mul_one,
        show k + (β + 1 - 2) = k + 1 + (β - 2) by omega, qCross, sum_range_succ, hx]; ring
    refine admitsFTTRep_univ_of_state rfl (gaussianRankBound_last d) rnk (fun k _ ↦ by
        by_cases h0 : k = 0 <;> by_cases hd' : k = d <;> simp [gaussianRankBound, rnk, *])
      coreFn state (fun _ ↦ by simp [state, qLSt]) (fun x k hk β hβ ↦ ?_) (fun x ↦ ?_)
    · by_cases hkm : k < m
      · have hrk : rnk k = if k = 0 then 1 else 2 + k := by dsimp [rnk]; split_ifs <;> omega
        have hrk1 : rnk (k + 1) = 2 + (k + 1) := by dsimp [rnk]; split_ifs <;> omega
        simp only [hrk, state, coreFn, show k ≤ m by omega, hkm, show k + 1 ≤ m by omega,
          ↓reduceIte]; have hx : vAt x k = x ⟨k, hk⟩ := dite_eq_left hk
        have h0m : 0 ∈ range (if k = 0 then 1 else 2 + k) := by split_ifs <;> simp
        rw [hrk1] at hβ; by_cases hβ0 : β = 0
        · subst hβ0; rw [sum_eq_single 0 (fun a _ ha ↦ by simp [qLEnt, ha]) (absurd h0m)]
          simp [qLSt, qLEnt]
        by_cases hβ1 : β = 1
        · subst hβ1; by_cases hk0 : k = 0; · subst hk0; simp [qLSt, qLEnt, qPref, hx]; ring
          rw [ite_eq_right hk0, sum_range_two_add]
          simp only [qLSt, qLEnt, ↓reduceIte, Nat.one_ne_zero, Nat.add_sub_cancel_left]
          rw [qPref_succ, hx, qCross, sum_mul, one_mul, mul_one, add_comm (mAt M k k * _)]
          exact congrArg _ (sum_congr rfl fun j _ ↦ by simp [show 2 + j ≠ 1 by omega]; ring)
        by_cases hβk : β = 2 + k; · subst hβk; have h2 : 2 + k ≠ 1 := by omega
                                    rw [sum_eq_single 0 (fun a _ ha ↦ by simp [qLEnt, h2, ha])
                                      (absurd h0m)]; simp [qLSt, qLEnt, h2, hx]
        rw [ite_eq_right (by omega : k ≠ 0), sum_eq_single β
          (fun a _ ha ↦ by simp [qLEnt, hβ0, hβ1, hβk, ha])
          (fun h ↦ absurd (mem_range.mpr (by omega)) h)]; simp [qLSt, qLEnt, hβ0, hβ1, hβk]
      · have hβc : if k + 1 = d then β = 0 else β < 2 + (d - (k + 1)) := by
          by_cases hkd1 : k + 1 = d <;> simp [hkd1] <;> dsimp [rnk] at hβ <;>
            split_ifs at hβ <;> omega
        have hst1 : state x (k + 1) β = if k + 1 = d then qPref M x d else qFSt M x (k + 1) β := by
          by_cases hkd1 : k + 1 = d; · simp [state, hkd1, show ¬ d ≤ m by omega]
          simp [state, hkd1, show ¬ k + 1 ≤ m by omega, show k + 1 < d by omega]
        rw [hst1]; rcases eq_or_lt_of_le (show m ≤ k by omega) with rfl | hmk
        · have hrm : rnk m = 2 + m := by dsimp [rnk]; split_ifs <;> omega
          simp only [hrm, state, coreFn, le_rfl, lt_irrefl, ↓reduceIte, mul_sum, ← mul_assoc]
          rw [sum_comm, ← hfut x hk hβc]; exact sum_congr rfl fun γ _ ↦ by rw [← sum_mul, hbr]
        · have hrk : rnk k = 2 + (d - k) := by dsimp [rnk]; split_ifs <;> omega
          simp only [hrk, state, coreFn, show ¬ k ≤ m by omega, hk, hkm, show k ≠ m by omega,
            ↓reduceIte]; exact hfut x hk hβc
    · simp only [state, show ¬ d ≤ m by omega, lt_irrefl, ↓reduceIte, qPref, dotProduct, mulVec,
        mul_sum, ← sum_fin_eq_sum_range]; exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by
          simp only [mAt, vAt, p.2, q.2, and_self, ↓reduceDIte]; ring
/-- Specialization of `admitsFTTRep_quadraticForm` to `hypercube a b`. -/
theorem admitsFTTRep_quadraticForm_hypercube {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    AdmitsFTTRep (hypercube a b) (gaussianRankBound d) (fun x ↦ x ⬝ᵥ (M *ᵥ x)) :=
  (admitsFTTRep_quadraticForm hd M).anti_set (Set.subset_univ _)
private lemma det_mul_fin3_fin2_eq_zero (A : Matrix (Fin 3) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 3) ℝ) : (A * B).det = 0 := by
  rw [Matrix.det_fin_three]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
private lemma det_bivariate_quad_grid (c₀ c₁ c₂ : ℝ) (u v : Fin 3 → ℝ) :
    (Matrix.of fun p q : Fin 3 ↦ c₀ * u p ^ 2 + c₁ * u p * v q + c₂ * v q ^ 2).det =
      -c₀ * c₁ * c₂ * ((u 1 - u 0) * (u 2 - u 0) * (u 2 - u 1)) *
        ((v 1 - v 0) * (v 2 - v 0) * (v 2 - v 1)) := by
  rw [Matrix.det_fin_three]; simp only [of_apply]; ring
/-- Exact $d = 2$ rank-$2$ dichotomy for positive-definite $M \in \mathbb{R}^{2,2}$. -/
theorem admitsFTTRep_bivariate_quadratic_rank_two_iff {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    AdmitsFTTRep (hypercube a b) ![1, 2, 1] (fun x ↦ x ⬝ᵥ (M *ᵥ x)) ↔ M 0 1 = 0 := by
  have hsymm : M 1 0 = M 0 1 := by simpa using (congr_fun (congr_fun hM.isHermitian.eq 1) 0).symm
  refine ⟨fun ⟨_, _, F, hF⟩ ↦ ?_, fun h01 ↦ ?_⟩
  · let u : Fin 3 → ℝ := ![a 0, (a 0 + b 0) / 2, b 0]; let v := ![a 1, (a 1 + b 1) / 2, b 1]
    have hmem (p q : Fin 3) : ![u p, v q] ∈ hypercube a b := mem_hypercube_iff.mpr fun i ↦ by
      fin_cases i; · fin_cases p <;> simp [u, (hab 0).le]; constructor <;> linarith [hab 0]
      fin_cases q <;> simp [v, (hab 1).le]; constructor <;> linarith [hab 1]
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun p α ↦ F.cores 0 (u p) ⟨0, by decide⟩ α
    let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun α q ↦ F.cores 1 (v q) α ⟨0, by decide⟩
    have hAB : A * B = Matrix.of fun p q : Fin 3 ↦
        M 0 0 * u p ^ 2 + (2 * M 0 1) * u p * v q + M 1 1 * v q ^ 2 := by
      ext p q; have heval := hF ![u p, v q] (hmem p q)
      rw [FTTRep.prefixMat_succ, FTTRep.prefixMat_succ, FTTRep.prefixMat_zero, Matrix.one_mul,
        Matrix.mul_apply] at heval; simp only [A, B, Matrix.mul_apply, of_apply]
      exact heval.trans (by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, cons_val_zero, cons_val_one, hsymm]; ring)
    have hdet0 := congrArg Matrix.det hAB.symm |>.trans (det_mul_fin3_fin2_eq_zero A B)
    rw [det_bivariate_quad_grid, show (u 1 - u 0) * (u 2 - u 0) * (u 2 - u 1) = (b 0 - a 0) ^ 3 / 4
      by dsimp [u]; ring, show (v 1 - v 0) * (v 2 - v 0) * (v 2 - v 1) = (b 1 - a 1) ^ 3 / 4
      by dsimp [v]; ring] at hdet0
    have hm (w : Fin 2 → ℝ) (hw : w ≠ 0) := hM.dotProduct_mulVec_pos hw
    have hm00 : 0 < M 0 0 := by
      simpa [dotProduct, mulVec, Fin.sum_univ_two] using hm ![1, 0] (by simp)
    have hm11 : 0 < M 1 1 := by
      simpa [dotProduct, mulVec, Fin.sum_univ_two] using hm ![0, 1] (by simp)
    have hb0 := sub_pos.mpr (hab 0); have hb1 := sub_pos.mpr (hab 1)
    exact (mul_eq_zero.mp (by linarith : M 0 1 * (M 0 0 * M 1 1 * ((b 0 - a 0) ^ 3 / 4) *
      ((b 1 - a 1) ^ 3 / 4)) = 0)).resolve_right (by positivity)
  · refine ⟨rfl, rfl, { cores := fun i s ↦ Matrix.of fun α β ↦
      if i.1 = 0 then (if β.1 = 0 then M 0 0 * s ^ 2 else 1)
      else if α.1 = 0 then 1 else M 1 1 * s ^ 2 }, fun x _ ↦ ?_⟩
    rw [FTTRep.prefixMat_succ, FTTRep.prefixMat_succ, FTTRep.prefixMat_zero, Matrix.one_mul,
      Matrix.mul_apply]
    simp only [of_apply]; change ∑ j : Fin 2, _ = _
    simp [Fin.sum_univ_two, dotProduct, mulVec, h01, hsymm]; ring
/-- Positive-definite $2 \times 2$ matrix with entries $2$ on the diagonal and $1$ off-diagonal. -/
def errataQuadMat2D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
/-- `errataQuadMat2D` is symmetric positive definite. -/
theorem posDef_errataQuadMat2D : errataQuadMat2D.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [errataQuadMat2D]) fun x hx ↦ by
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  rw [show star x ⬝ᵥ (errataQuadMat2D *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by
    simp [errataQuadMat2D, dotProduct, mulVec, Fin.sum_univ_two]; ring]
  rcases hne with h | h <;> have := sq_pos_of_ne_zero h <;> positivity
/-- On $[-5, 5]^2$, `errataQuadMat2D` does not admit FTT bond rank `![1, 2, 1]`. -/
theorem not_admitsFTTRep_rank_two_errataQuadMat2D :
    ¬ AdmitsFTTRep (hypercube (fun _ ↦ -5) (fun _ ↦ 5)) ![1, 2, 1]
      (fun x ↦ x ⬝ᵥ (errataQuadMat2D *ᵥ x)) := by
  rw [admitsFTTRep_bivariate_quadratic_rank_two_iff (fun _ ↦ by norm_num) posDef_errataQuadMat2D]
  simp [errataQuadMat2D]
/-- Globally on $\mathbb{R}^2$, `errataQuadMat2D` admits FTT bond rank `![1, 3, 1]`. -/
theorem admitsFTTRep_rank_three_errataQuadMat2D :
    AdmitsFTTRep Set.univ ![1, 3, 1] (fun x ↦ x ⬝ᵥ (errataQuadMat2D *ᵥ x)) :=
  (show gaussianRankBound 2 = ![1, 3, 1] by funext k; fin_cases k <;> rfl) ▸
    admitsFTTRep_quadraticForm (by decide) errataQuadMat2D

/-! ### 2. Coordinate-Additive Potentials, Standard Normal Potential, and Group Separability -/
/-- Coordinate-additive $f(x) = \sum_i g_i(x_i)$ ($d \ge 1$) admits interior FTT bond rank $2$. -/
theorem admitsFTTRep_sum_coord {d : ℕ} (hd : 0 < d) (g : Fin d → ℝ → ℝ) :
    AdmitsFTTRep Set.univ (scaleBondRank 2 (fun _ ↦ 1)) (fun x ↦ ∑ i : Fin d, g i (x i)) := by
  let rk (k : ℕ) : ℕ := if k = 0 then 1 else if k = d then 1 else 2
  let gAt (k : ℕ) (s : ℝ) : ℝ := if h : k < d then g ⟨k, h⟩ s else 0
  let coreFn (k : ℕ) (s : ℝ) (α β : ℕ) : ℝ := if k + 1 < d then
    if α = 0 ∧ β = 0 then 1 else if α = 0 ∧ β = 1 then gAt k s else if α = 1 ∧ β = 1 then 1 else 0
    else if α = 0 then gAt k s else 1
  let state (x : Fin d → ℝ) (k β : ℕ) : ℝ :=
    if k < d ∧ β = 0 then 1 else ∑ j ∈ range k, if h : j < d then g ⟨j, h⟩ (x ⟨j, h⟩) else 0
  refine admitsFTTRep_univ_of_state (scaleBondRank_zero 2 _) (scaleBondRank_last 2 _) rk
    (fun k _ ↦ by by_cases h0 : k = 0 <;> by_cases hd' : k = d <;> simp [scaleBondRank_def, rk, *])
    coreFn state (fun _ ↦ by simp [state, hd]) (fun x k hk β hβ ↦ ?_) (fun x ↦ ?_)
  · by_cases hk0 : k = 0 <;> by_cases hkd1 : k + 1 < d
    · subst hk0; rcases (by dsimp [rk] at hβ; split_ifs at hβ <;> omega : β = 0 ∨ β = 1) with
        rfl | rfl <;> simp [rk, state, coreFn, gAt, hkd1, hd]
    · rcases (by omega : d = 1) with rfl; subst hk0
      rcases (by dsimp [rk] at hβ; omega : β = 0) with rfl; simp [rk, state, coreFn, gAt]
    · rcases (by dsimp [rk] at hβ; split_ifs at hβ <;> omega : β = 0 ∨ β = 1) with rfl | rfl <;>
        simp [rk, state, coreFn, gAt, hk0, show k ≠ d by omega, hk, hkd1, sum_range_succ, add_comm]
    · have hkd_eq : k + 1 = d := by omega
      rcases (by dsimp [rk] at hβ; split_ifs at hβ; omega : β = 0) with rfl
      simp [rk, state, coreFn, gAt, hk0, ← hkd_eq, sum_range_succ, add_comm]
  · simp only [state, lt_irrefl, false_and, ↓reduceIte,
      ← sum_fin_eq_sum_range (fun j ↦ if h : j < d then g ⟨j, h⟩ (x ⟨j, h⟩) else 0)]
    exact sum_congr rfl fun i _ ↦ dite_eq_left i.2
private lemma sum_coord_update {d : ℕ} (g : Fin d → ℝ → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    (fun s : ℝ ↦ ∑ j : Fin d, g j (Function.update x i s j)) =
      fun s ↦ g i s + ∑ j ∈ univ.erase i, g j (x j) := by
  ext s; rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]; congr 1
  exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
/-- Coordinate partial derivative of a coordinate-additive function $f(x) = \sum_j g_j(x_j)$. -/
theorem partialDeriv_sum_coord {d : ℕ} (g : Fin d → ℝ → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun y ↦ ∑ j : Fin d, g j (y j)) x = deriv (g i) (x i) := by
  rw [partialDeriv_def, sum_coord_update, deriv_add_const]
/-- Shifted HJB identity for a coordinate-additive function $\sum_i g_i(x_i)$. -/
theorem hjbLin_add_hjbNonLin_sum_coord {d : ℕ} (g : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    hjbLin (fun y ↦ ∑ i : Fin d, g i (y i)) x + hjbNonLin (fun y ↦ ∑ i : Fin d, g i (y i)) x =
      ∑ i : Fin d, (univarDiffOp (g i) (x i) - deriv (g i) (x i) ^ 2) := by
  rw [hjbLin_eq_sum_univarDiffOp, hjbNonLin_eq_neg_sum_sq, ← sub_eq_add_neg, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by
    simp_rw [partialDeriv_sum_coord, univarDiffOp_def, sum_coord_update, deriv_add_const']
/-- For $d \ge 1$, $(\mathrm{Lin} + \mathrm{NonLin})(\sum_i g_i)$ admits interior bond rank $2$. -/
theorem admitsFTTRep_hjbShifted_sum_coord {d : ℕ} (hd : 0 < d) (g : Fin d → ℝ → ℝ) :
    AdmitsFTTRep Set.univ (scaleBondRank 2 (fun _ ↦ 1))
      (fun x ↦ hjbLin (fun y ↦ ∑ i, g i (y i)) x + hjbNonLin (fun y ↦ ∑ i, g i (y i)) x) := by
  simp_rw [hjbLin_add_hjbNonLin_sum_coord]
  exact admitsFTTRep_sum_coord hd fun i s ↦ univarDiffOp (g i) s - deriv (g i) s ^ 2
/-- Standard normal potential $v_\infty(x) = \frac{1}{2} \sum_{i=0}^{d-1} x_i^2$. -/
noncomputable def stdNormalPotential (d : ℕ) (x : Fin d → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ i, x i ^ 2
theorem stdNormalPotential_def (d : ℕ) (x : Fin d → ℝ) :
    stdNormalPotential d x = (1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2 := rfl
/-- For $d \ge 1$, `stdNormalPotential d` admits global interior FTT bond rank $2$. -/
theorem admitsFTTRep_stdNormalPotential {d : ℕ} (hd : 0 < d) :
    AdmitsFTTRep Set.univ (scaleBondRank 2 (fun _ ↦ 1)) (stdNormalPotential d) := by
  have h : stdNormalPotential d = fun x ↦ ∑ i, 1 / 2 * x i ^ 2 := funext fun _ ↦ mul_sum ..
  exact h ▸ admitsFTTRep_sum_coord hd fun _ s ↦ 1 / 2 * s ^ 2
private lemma exists_mem_Icc_sq_ne {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, s ^ 2 ≠ t ^ 2 := by
  have hm : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  by_cases ham : a ^ 2 ≠ ((a + b) / 2) ^ 2; · exact ⟨a, ⟨le_rfl, hab.le⟩, (a + b) / 2, hm, ham⟩
  push Not at ham; refine ⟨b, ⟨hab.le, le_rfl⟩, (a + b) / 2, hm, fun _ ↦ ?_⟩
  have : ((b - a) / 2) ^ 2 = (a ^ 2 + b ^ 2 - 2 * ((a + b) / 2) ^ 2) / 2 := by ring
  linarith [sq_pos_of_pos (by linarith : 0 < (b - a) / 2)]
/-- Any FTT representation of `stdNormalPotential d` on `hypercube a b` has $2 \le r_k$. -/
theorem two_le_bondRank_stdNormalPotential {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {r : Fin (d + 1) → ℕ} {i₀' : Fin (r ⟨0, Nat.zero_lt_succ d⟩)}
    {i_d' : Fin (r ⟨d, Nat.lt_succ_self d⟩)} (F : FTTRep d r)
    (hF : ∀ x ∈ hypercube a b, F.prefixMat d le_rfl x i₀' i_d' = stdNormalPotential d x)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) : 2 ≤ r ⟨k, by omega⟩ := by
  by_contra hlt; let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨k, hkd⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have := Fin.mk.inj h; omega
  obtain ⟨s₀, hs₀, t₀, ht₀, hsq₀⟩ := exists_mem_Icc_sq_ne (hab i₀)
  obtain ⟨s₁, hs₁, t₁, ht₁, hsq₁⟩ := exists_mem_Icc_sq_ne (hab i₁)
  let pt (u v : ℝ) : Fin d → ℝ := Function.update (Function.update a i₀ u) i₁ v
  have hmem {u v} (hu : u ∈ Set.Icc (a i₀) (b i₀)) (hv : v ∈ Set.Icc (a i₁) (b i₁)) :
      pt u v ∈ hypercube a b := mem_hypercube_iff.mpr fun j ↦ by
    by_cases hj1 : j = i₁ <;> by_cases hj0 : j = i₀ <;> simp [pt, *, (hab _).le]
  let c : ℝ := ∑ j ∈ (univ.erase i₀).erase i₁, a j ^ 2
  have hval (u v) : stdNormalPotential d (pt u v) = (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + c) := by
    rw [stdNormalPotential_def, ← add_sum_erase _ _ (mem_univ i₀),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ i₁⟩),
      show (∑ j ∈ (univ.erase i₀).erase i₁, pt u v j ^ 2) = c from sum_congr rfl fun j hj ↦ by
        obtain ⟨hj1, hj0⟩ := mem_erase.mp hj; simp [pt, hj1, ne_of_mem_erase hj0]]
    simp only [pt, Function.update_of_ne hne, Function.update_self]; ring
  have h1 (f g : Fin (r ⟨k, by omega⟩) → ℝ) : (∑ α, f α * g α) = (∑ α, f α) * ∑ α, g α := by
    rw [sum_mul]; exact sum_congr rfl fun α _ ↦ congrArg (f α * ·)
      (sum_eq_single α (fun β _ hβ ↦ absurd (Fin.ext (by have := α.2; have := β.2; omega)) hβ)
        (absurd (mem_univ _))).symm
  let φ (u : ℝ) : ℝ := ∑ α, F.prefixMat k hkd.le (pt u s₁) i₀' α
  let ψ (v : ℝ) : ℝ := ∑ α, F.suffixMat k hkd.le (pt s₀ v) α i_d'
  have hφψ {u v} (hu : u ∈ Set.Icc (a i₀) (b i₀)) (hv : v ∈ Set.Icc (a i₁) (b i₁)) :
      stdNormalPotential d (pt u v) = φ u * ψ v := by
    have hp := F.prefixMat_eq_of_eq_lt k hkd.le (x := pt u v) (y := pt u s₁) fun q hq ↦ by
      simp [pt, show q ≠ i₁ from fun h ↦ by have : q.1 = k := congrArg Fin.val h; omega]
    have hs := F.suffixMat_eq_of_eq_ge k hkd.le (x := pt u v) (y := pt s₀ v) fun q hq ↦ by
      have hq0 : q ≠ i₀ := fun h ↦ by have : q.1 = 0 := congrArg Fin.val h; omega
      by_cases hq1 : q = i₁ <;> simp [pt, hq1, hq0]
    rw [← hF _ (hmem hu hv), ← F.prefixMat_mul_suffixMat k hkd.le, Matrix.mul_apply, hp, hs, h1]
  have hdet : (1 / 4 : ℝ) * (t₀ ^ 2 - s₀ ^ 2) * (t₁ ^ 2 - s₁ ^ 2) =
      (1 / 2 * (s₀ ^ 2 + t₁ ^ 2 + c)) * (1 / 2 * (t₀ ^ 2 + s₁ ^ 2 + c)) -
        (1 / 2 * (s₀ ^ 2 + s₁ ^ 2 + c)) * (1 / 2 * (t₀ ^ 2 + t₁ ^ 2 + c)) := by ring
  rw [(hval s₀ t₁).symm.trans (hφψ hs₀ ht₁), (hval t₀ s₁).symm.trans (hφψ ht₀ hs₁),
    (hval s₀ s₁).symm.trans (hφψ hs₀ hs₁), (hval t₀ t₁).symm.trans (hφψ ht₀ ht₁),
    show φ s₀ * ψ t₁ * (φ t₀ * ψ s₁) - φ s₀ * ψ s₁ * (φ t₀ * ψ t₁) = 0 by ring] at hdet
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hsq₀.symm))
    (sub_ne_zero.mpr hsq₁.symm) hdet
/-- For $d \ge 2$ and $a_i < b_i$, `stdNormalPotential d` does not admit FTT bond rank $1$. -/
theorem not_admitsFTTRep_one_stdNormalPotential {d : ℕ} (hd : 2 ≤ d) {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) : ¬ AdmitsFTTRep (hypercube a b) (fun _ ↦ 1) (stdNormalPotential d) :=
  fun ⟨_, _, F, hF⟩ ↦ absurd (two_le_bondRank_stdNormalPotential hab F hF (k := 1)
    (by omega) (by omega)) (by omega)
/-- First $m$ coordinates $(x_0, \ldots, x_{m-1}) \in \mathbb{R}^m$ of $x \in \mathbb{R}^d$. -/
def prefixCoords {d : ℕ} (m : ℕ) (hm : m ≤ d) (x : Fin d → ℝ) : Fin m → ℝ :=
  fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
/-- Remaining $d - m$ coordinates $(x_m, \ldots, x_{d-1}) \in \mathbb{R}^{d-m}$ of $x$. -/
def suffixCoords {d : ℕ} (m : ℕ) (hm : m ≤ d) (x : Fin d → ℝ) : Fin (d - m) → ℝ :=
  fun j ↦ x ⟨m + j.1, by omega⟩
/-- Shifted HJB group-separability identity across cut $m \le d$. -/
theorem hjbShifted_add_groupSeparable {d : ℕ} (m : ℕ) (hm : m ≤ d)
    (f₁ : (Fin m → ℝ) → ℝ) (f₂ : (Fin (d - m) → ℝ) → ℝ) (x : Fin d → ℝ) :
    let f : (Fin d → ℝ) → ℝ := fun y ↦ f₁ (prefixCoords m hm y) + f₂ (suffixCoords m hm y)
    hjbLin f x + hjbNonLin f x =
      (hjbLin f₁ (prefixCoords m hm x) + hjbNonLin f₁ (prefixCoords m hm x)) +
        (hjbLin f₂ (suffixCoords m hm x) + hjbNonLin f₂ (suffixCoords m hm x)) := by
  intro f; have hform {n : ℕ} (h : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
      hjbLin h z + hjbNonLin h z = ∑ k ∈ range n, if hk : k < n then
        univarDiffOp (fun s ↦ h (Function.update z ⟨k, hk⟩ s)) (z ⟨k, hk⟩) -
          partialDeriv ⟨k, hk⟩ h z ^ 2 else 0 := by
    rw [hjbLin_eq_sum_univarDiffOp, hjbNonLin_eq_neg_sum_sq, ← sub_eq_add_neg, ← sum_sub_distrib,
      ← sum_fin_eq_sum_range]; exact sum_congr rfl fun i _ ↦ by simp [i.2]
  rw [hform f x, hform f₁, hform f₂, ← sum_range_add_sum_Ico _ hm, sum_Ico_eq_sum_range]
  refine congrArg₂ _ (sum_congr rfl fun k hk ↦ ?_) (sum_congr rfl fun j hj ↦ ?_)
  · have hkm : k < m := mem_range.mp hk; have hkd : k < d := Nat.lt_of_lt_of_le hkm hm
    have hupd : (fun s : ℝ ↦ f (Function.update x ⟨k, hkd⟩ s)) = fun s ↦
        f₁ (Function.update (prefixCoords m hm x) ⟨k, hkm⟩ s) + f₂ (suffixCoords m hm x) := by
      ext s; refine congrArg₂ _ (congrArg f₁ <| funext fun q ↦ ?_)
        (congrArg f₂ <| funext fun q ↦ ?_) <;>
        simp [prefixCoords, suffixCoords, Function.update_apply, Fin.ext_iff]; omega
    simp [hkd, hkm, partialDeriv_def, univarDiffOp_def, hupd, deriv_add_const']; rfl
  · have hjm : j < d - m := mem_range.mp hj; have hkd : m + j < d := by omega
    have hupd : (fun s : ℝ ↦ f (Function.update x ⟨m + j, hkd⟩ s)) = fun s ↦
        f₁ (prefixCoords m hm x) + f₂ (Function.update (suffixCoords m hm x) ⟨j, hjm⟩ s) := by
      ext s; refine congrArg₂ _ (congrArg f₁ <| funext fun q ↦ ?_)
        (congrArg f₂ <| funext fun q ↦ ?_) <;>
        simp [prefixCoords, suffixCoords, Function.update_apply, Fin.ext_iff]; omega
    simp [hkd, hjm, partialDeriv_def, univarDiffOp_def, hupd, deriv_const_add']; rfl
/-- Group-separable $2$-term cut decomposition across any split $m \le d$. -/
theorem exists_rankTwo_cut_groupSeparable {d m : ℕ} (hm : m ≤ d)
    (f₁ : (Fin m → ℝ) → ℝ) (f₂ : (Fin (d - m) → ℝ) → ℝ) :
    let f : (Fin d → ℝ) → ℝ := fun x ↦ f₁ (prefixCoords m hm x) + f₂ (suffixCoords m hm x)
    (∃ (u : Fin 2 → (Fin m → ℝ) → ℝ) (v : Fin 2 → (Fin (d - m) → ℝ) → ℝ), ∀ x : Fin d → ℝ,
      f x = ∑ r : Fin 2, u r (prefixCoords m hm x) * v r (suffixCoords m hm x)) ∧
    (∃ (u' : Fin 2 → (Fin m → ℝ) → ℝ) (v' : Fin 2 → (Fin (d - m) → ℝ) → ℝ), ∀ x : Fin d → ℝ,
      hjbLin f x + hjbNonLin f x =
        ∑ r : Fin 2, u' r (prefixCoords m hm x) * v' r (suffixCoords m hm x)) := by
  intro f; refine ⟨⟨![f₁, fun _ ↦ 1], ![fun _ ↦ 1, f₂], fun x ↦ by simp [f, Fin.sum_univ_two]⟩,
    ⟨![fun y ↦ hjbLin f₁ y + hjbNonLin f₁ y, fun _ ↦ 1],
      ![fun _ ↦ 1, fun z ↦ hjbLin f₂ z + hjbNonLin f₂ z], fun x ↦ ?_⟩⟩
  rw [hjbShifted_add_groupSeparable m hm f₁ f₂ x]; simp [Fin.sum_univ_two]

/-- Pointwise sum of two functions admitting FTT representations on `K` ($0 < d$) admits an FTT
representation with interior bond ranks `TensorTrain.sumRank r₁ r₂`. -/
theorem admitsFTTRep_add {d : ℕ} (hd : 0 < d) {K : Set (Fin d → ℝ)}
    {r₁ r₂ : Fin (d + 1) → ℕ} {f₁ f₂ : (Fin d → ℝ) → ℝ}
    (hf₁ : AdmitsFTTRep K r₁ f₁) (hf₂ : AdmitsFTTRep K r₂ f₂) :
    AdmitsFTTRep K (TensorTrain.sumRank r₁ r₂) (fun x ↦ f₁ x + f₂ x) := by
  obtain ⟨hr₁0, hr₁d, F₁, hF₁⟩ := hf₁; obtain ⟨hr₂0, hr₂d, F₂, hF₂⟩ := hf₂
  let z₁0 : Fin (r₁ ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, hr₁0.symm ▸ Nat.zero_lt_one⟩
  let z₁d : Fin (r₁ ⟨d, Nat.lt_succ_self d⟩) := ⟨0, hr₁d.symm ▸ Nat.zero_lt_one⟩
  let z₂0 : Fin (r₂ ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, hr₂0.symm ▸ Nat.zero_lt_one⟩
  let z₂d : Fin (r₂ ⟨d, Nat.lt_succ_self d⟩) := ⟨0, hr₂d.symm ▸ Nat.zero_lt_one⟩
  let r₁k (k : ℕ) : ℕ := if hk : k ≤ d then r₁ ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  let r₂k (k : ℕ) : ℕ := if hk : k ≤ d then r₂ ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  let rnk (k : ℕ) : ℕ := if k = 0 ∨ k = d then 1 else r₁k k + r₂k k
  let st (x : Fin d → ℝ) (k β : ℕ) : ℝ :=
    if k = 0 then 1
    else if hk : k < d then
      if hβ : β < r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ then F₁.prefixMat k hk.le x z₁0 ⟨β, hβ⟩
      else if hβ2 : β - r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ < r₂ ⟨k, Nat.lt_succ_of_lt hk⟩ then
        F₂.prefixMat k hk.le x z₂0 ⟨β - r₁ ⟨k, Nat.lt_succ_of_lt hk⟩, hβ2⟩
      else 0
    else F₁.prefixMat d le_rfl x z₁0 z₁d + F₂.prefixMat d le_rfl x z₂0 z₂d
  let cf (k : ℕ) (s : ℝ) (α β : ℕ) : ℝ :=
    if hk : k < d then
      if hk0 : k = 0 then
        if hkd1 : 1 < d then
          if hβ : β < r₁ ⟨1, Nat.lt_succ_of_lt hkd1⟩ then F₁.cores ⟨0, hd⟩ s z₁0 ⟨β, hβ⟩
          else if hβ2 : β - r₁ ⟨1, Nat.lt_succ_of_lt hkd1⟩ < r₂ ⟨1, Nat.lt_succ_of_lt hkd1⟩ then
            F₂.cores ⟨0, hd⟩ s z₂0 ⟨β - r₁ ⟨1, Nat.lt_succ_of_lt hkd1⟩, hβ2⟩
          else 0
        else
          F₁.cores ⟨0, hd⟩ s z₁0
            (Fin.cast (congrArg r₁ (Fin.ext (by change d = 0 + 1; omega))) z₁d) +
          F₂.cores ⟨0, hd⟩ s z₂0
            (Fin.cast (congrArg r₂ (Fin.ext (by change d = 0 + 1; omega))) z₂d)
      else if hkd1 : k + 1 < d then
        if hα : α < r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ then
          if hβ : β < r₁ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩ then
            F₁.cores ⟨k, hk⟩ s ⟨α, hα⟩ ⟨β, hβ⟩
          else 0
        else if hα2 : α - r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ < r₂ ⟨k, Nat.lt_succ_of_lt hk⟩ then
          if hβ : β < r₁ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩ then 0
          else if hβ2 : β - r₁ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩ <
              r₂ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩ then
            F₂.cores ⟨k, hk⟩ s ⟨α - r₁ ⟨k, Nat.lt_succ_of_lt hk⟩, hα2⟩
              ⟨β - r₁ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩, hβ2⟩
          else 0
        else 0
      else
        if hα : α < r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ then
          F₁.cores ⟨k, hk⟩ s ⟨α, hα⟩
            (Fin.cast (congrArg r₁ (Fin.ext (by change d = k + 1; omega))) z₁d)
        else if hα2 : α - r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ < r₂ ⟨k, Nat.lt_succ_of_lt hk⟩ then
          F₂.cores ⟨k, hk⟩ s ⟨α - r₁ ⟨k, Nat.lt_succ_of_lt hk⟩, hα2⟩
            (Fin.cast (congrArg r₂ (Fin.ext (by change d = k + 1; omega))) z₂d)
        else 0
    else 0
  have huniv : AdmitsFTTRep Set.univ (TensorTrain.sumRank r₁ r₂)
      (fun x ↦ F₁.prefixMat d le_rfl x z₁0 z₁d + F₂.prefixMat d le_rfl x z₂0 z₂d) := by
    refine admitsFTTRep_univ_of_state (TensorTrain.sumRank_zero r₁ r₂)
      (TensorTrain.sumRank_last r₁ r₂) rnk
      (fun k hk ↦ by simp [TensorTrain.sumRank_def, rnk, r₁k, r₂k, hk]) cf st
      (fun x ↦ by simp [st]) (fun x k hk β hβ ↦ ?_) (fun x ↦ by simp [st, hd.ne'])
    by_cases hk0 : k = 0
    · subst hk0
      have hrnk0 : rnk 0 = 1 := by simp [rnk]
      rw [hrnk0, sum_range_one]
      by_cases h1d : 1 < d
      · have h1ne : ¬ (1 = 0 ∨ 1 = d) := by omega
        have hrnk1 : rnk 1 = r₁ ⟨1, Nat.lt_succ_of_lt h1d⟩ + r₂ ⟨1, Nat.lt_succ_of_lt h1d⟩ := by
          simp only [rnk, h1ne, ↓reduceIte, r₁k, r₂k, h1d.le, ↓reduceDIte]
        rw [hrnk1] at hβ
        by_cases hβ1 : β < r₁ ⟨1, Nat.lt_succ_of_lt h1d⟩
        · simp only [st, cf, hd, h1d, hβ1, ↓reduceDIte, ↓reduceIte, one_mul, Nat.succ_ne_zero,
            FTTRep.prefixMat_succ, FTTRep.prefixMat_zero]
          rw [Matrix.one_mul]
        · have hβ2 : β - r₁ ⟨1, Nat.lt_succ_of_lt h1d⟩ < r₂ ⟨1, Nat.lt_succ_of_lt h1d⟩ := by omega
          simp only [st, cf, hd, h1d, hβ1, hβ2, ↓reduceDIte, ↓reduceIte, one_mul, Nat.succ_ne_zero,
            FTTRep.prefixMat_succ, FTTRep.prefixMat_zero]
          rw [Matrix.one_mul]
      · have hd1 : d = 1 := by omega
        subst hd1; have hβ0 : β = 0 := by simp [rnk] at hβ; omega
        subst hβ0
        simp only [st, cf, lt_irrefl, ↓reduceDIte, ↓reduceIte, one_mul, Nat.succ_ne_zero,
          FTTRep.prefixMat_succ, FTTRep.prefixMat_zero]
        rw [Matrix.one_mul, Matrix.one_mul]; rfl
    · have hkne : ¬ (k = 0 ∨ k = d) := by omega
      have hrnkk : rnk k = r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ + r₂ ⟨k, Nat.lt_succ_of_lt hk⟩ := by
        simp only [rnk, hkne, ↓reduceIte, r₁k, r₂k, hk.le, ↓reduceDIte]
      rw [hrnkk, sum_range_add]
      by_cases hkd1 : k + 1 < d
      · have hk1ne : ¬ (k + 1 = 0 ∨ k + 1 = d) := by omega
        have hrnk1 : rnk (k + 1) =
            r₁ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩ + r₂ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩ := by
          simp only [rnk, hk1ne, ↓reduceIte, r₁k, r₂k, hkd1.le, ↓reduceDIte]
        rw [hrnk1] at hβ
        by_cases hβ1 : β < r₁ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩
        · have hs2 : ∑ a ∈ range (r₂ ⟨k, Nat.lt_succ_of_lt hk⟩),
              st x k (r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ + a) * cf k (x ⟨k, hk⟩)
                (r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ + a) β = 0 :=
            sum_eq_zero fun a ha ↦ by
              simp [cf, hk, hk0, hkd1, show ¬ (r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ + a <
                r₁ ⟨k, Nat.lt_succ_of_lt hk⟩) by omega, mem_range.mp ha, hβ1]
          rw [hs2, add_zero, ← Fin.sum_univ_eq_sum_range]
          simp only [st, Nat.succ_ne_zero, hkd1, hβ1, ↓reduceIte, ↓reduceDIte,
            FTTRep.prefixMat_succ, Matrix.mul_apply]
          exact sum_congr rfl fun j _ ↦ by simp [cf, hk, hk0, hkd1, j.2, hβ1]
        · have hβ2 : β - r₁ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩ <
              r₂ ⟨k + 1, Nat.lt_succ_of_lt hkd1⟩ := by omega
          have hs1 : ∑ a ∈ range (r₁ ⟨k, Nat.lt_succ_of_lt hk⟩),
              st x k a * cf k (x ⟨k, hk⟩) a β = 0 :=
            sum_eq_zero fun a ha ↦ by simp [cf, hk, hk0, hkd1, mem_range.mp ha, hβ1]
          rw [hs1, zero_add, ← Fin.sum_univ_eq_sum_range]
          simp only [st, Nat.succ_ne_zero, hkd1, hβ1, hβ2, ↓reduceIte, ↓reduceDIte,
            FTTRep.prefixMat_succ, Matrix.mul_apply]
          exact sum_congr rfl fun j _ ↦ by
            have hnlt : ¬ (r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ + j.1 < r₁ ⟨k, Nat.lt_succ_of_lt hk⟩) := by
              omega
            simp [cf, hk, hk0, hkd1, hnlt, j.2, hβ1, hβ2]
      · have hkeq : k + 1 = d := by omega
        subst hkeq; have hβ0 : β = 0 := by simp [rnk] at hβ; omega
        subst hβ0
        rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        simp only [st, Nat.succ_ne_zero, lt_irrefl, ↓reduceIte, ↓reduceDIte,
          FTTRep.prefixMat_succ, Matrix.mul_apply]
        refine congrArg₂ _ (sum_congr rfl fun j _ ↦ ?_) (sum_congr rfl fun j _ ↦ ?_)
        · simp [cf, hk, hk0, j.2]
        · have hnlt : ¬ (r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ + j.1 < r₁ ⟨k, Nat.lt_succ_of_lt hk⟩) := by
            omega
          simp [cf, hk, hk0, hnlt, j.2]
  obtain ⟨h0, hd', F, hF⟩ := huniv
  exact ⟨h0, hd', F, fun x hx ↦ (hF x trivial).trans (by dsimp; rw [hF₁ x hx, hF₂ x hx])⟩

/-- Extension of a prefix bond-rank profile `r₁ : Fin (m + 1) → ℕ` to $d$ modes by unit bond ranks
on modes $\ge m$. -/
def extendPrefixRank (d m : ℕ) (r₁ : Fin (m + 1) → ℕ) (k : Fin (d + 1)) : ℕ :=
  if hk : k.1 ≤ m then r₁ ⟨k.1, Nat.lt_succ_of_le hk⟩ else 1

/-- Pulling an FTT representation on `Fin m → ℝ` ($m \le d$) back along `prefixCoords m hm`
preserves `r₁` on modes $\le m$ and pads modes $> m$ with unit bond rank $1$. -/
theorem admitsFTTRep_comp_prefixCoords {d m : ℕ} (hm : m ≤ d) {K₁ : Set (Fin m → ℝ)}
    {r₁ : Fin (m + 1) → ℕ} {f₁ : (Fin m → ℝ) → ℝ} (hf₁ : AdmitsFTTRep K₁ r₁ f₁) :
    AdmitsFTTRep {x : Fin d → ℝ | prefixCoords m hm x ∈ K₁} (extendPrefixRank d m r₁)
      (fun x ↦ f₁ (prefixCoords m hm x)) := by
  obtain ⟨hr₁0, hr₁m, F₁, hF₁⟩ := hf₁
  let z₁0 : Fin (r₁ ⟨0, Nat.zero_lt_succ m⟩) := ⟨0, hr₁0.symm ▸ Nat.zero_lt_one⟩
  let z₁m : Fin (r₁ ⟨m, Nat.lt_succ_self m⟩) := ⟨0, hr₁m.symm ▸ Nat.zero_lt_one⟩
  let rnk (k : ℕ) : ℕ := if hk : k ≤ m then r₁ ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  let st (x : Fin d → ℝ) (k β : ℕ) : ℝ :=
    if hk : k ≤ m then
      if hβ : β < r₁ ⟨k, Nat.lt_succ_of_le hk⟩ then
        F₁.prefixMat k hk (prefixCoords m hm x) z₁0 ⟨β, hβ⟩
      else 0
    else F₁.prefixMat m le_rfl (prefixCoords m hm x) z₁0 z₁m
  let cf (k : ℕ) (s : ℝ) (α β : ℕ) : ℝ :=
    if hk : k < m then
      if hα : α < r₁ ⟨k, Nat.lt_succ_of_lt hk⟩ then
        if hβ : β < r₁ ⟨k + 1, Nat.lt_succ_of_le hk⟩ then F₁.cores ⟨k, hk⟩ s ⟨α, hα⟩ ⟨β, hβ⟩
        else 0
      else 0
    else 1
  have hr0 : extendPrefixRank d m r₁ 0 = 1 := by simp [extendPrefixRank, hr₁0]
  have hrd : extendPrefixRank d m r₁ (Fin.last d) = 1 := by
    simp only [extendPrefixRank, Fin.val_last]
    split_ifs with hdm
    · have hmeq : d = m := le_antisymm hdm hm; subst hmeq; exact hr₁m
    · rfl
  have huniv : AdmitsFTTRep Set.univ (extendPrefixRank d m r₁)
      (fun x ↦ F₁.prefixMat m le_rfl (prefixCoords m hm x) z₁0 z₁m) := by
    refine admitsFTTRep_univ_of_state hr0 hrd rnk (fun k _ ↦ rfl) cf st
      (fun x ↦ ?_) (fun x k hk β hβ ↦ ?_) (fun x ↦ ?_)
    · have h0pos : 0 < r₁ ⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩ := z₁0.2
      simp only [st, Nat.zero_le m, h0pos, ↓reduceDIte, FTTRep.prefixMat_zero]
      exact Matrix.one_apply_eq z₁0
    · by_cases hkm : k < m
      · have hkm1 : k + 1 ≤ m := hkm
        simp only [rnk, hkm1, ↓reduceDIte] at hβ
        simp only [rnk, hkm.le, ↓reduceDIte]
        rw [← Fin.sum_univ_eq_sum_range]
        simp only [st, hkm1, hβ, ↓reduceDIte, FTTRep.prefixMat_succ, Matrix.mul_apply,
          prefixCoords]
        exact sum_congr rfl fun j _ ↦ by simp [cf, hkm, hkm.le, j.2, hβ]
      · have hn1 : ¬ (k + 1 ≤ m) := by omega
        by_cases hkeqm : k = m
        · subst hkeqm
          have hrm : rnk k = 1 := by simp only [rnk, le_rfl, ↓reduceDIte]; exact hr₁m
          have hβ0 : β = 0 := by simp [rnk, hn1] at hβ; omega
          subst hβ0
          rw [hrm, sum_range_one]
          simp [st, cf, hn1, z₁m, show 0 < r₁ ⟨k, Nat.lt_succ_self k⟩ from z₁m.2]
        · have hn0 : ¬ (k ≤ m) := by omega
          have hrk : rnk k = 1 := by simp [rnk, hn0]
          rw [hrk, sum_range_one]; simp [st, cf, hn0, hn1, hkm]
    · by_cases hdm : d ≤ m
      · have hmeq : d = m := le_antisymm hdm hm; subst hmeq
        simp [st, z₁m, show 0 < r₁ ⟨d, Nat.lt_succ_self d⟩ from z₁m.2]
      · simp [st, hdm]
  obtain ⟨h0, hd', F, hF⟩ := huniv
  exact ⟨h0, hd', F, fun x hx ↦ (hF x trivial).trans (hF₁ _ hx)⟩

/-- Extension of a suffix bond-rank profile `r₂ : Fin (d - m + 1) → ℕ` ($m \le d$) to $d$ modes
by unit bond ranks on modes $\le m$. -/
def extendSuffixRank {d : ℕ} (m : ℕ) (_ : m ≤ d) (r₂ : Fin (d - m + 1) → ℕ)
    (k : Fin (d + 1)) : ℕ :=
  if m ≤ k.1 then
    r₂ ⟨k.1 - m, Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.le_of_lt_succ k.2) m)⟩
  else 1

/-- Pulling an FTT representation on `Fin (d - m) → ℝ` ($m \le d$) back along `suffixCoords m hm`
pads modes $< m$ with unit bond rank $1$ and preserves `r₂` on modes $\ge m$. -/
theorem admitsFTTRep_comp_suffixCoords {d m : ℕ} (hm : m ≤ d) {K₂ : Set (Fin (d - m) → ℝ)}
    {r₂ : Fin (d - m + 1) → ℕ} {f₂ : (Fin (d - m) → ℝ) → ℝ} (hf₂ : AdmitsFTTRep K₂ r₂ f₂) :
    AdmitsFTTRep {x : Fin d → ℝ | suffixCoords m hm x ∈ K₂} (extendSuffixRank m hm r₂)
      (fun x ↦ f₂ (suffixCoords m hm x)) := by
  obtain ⟨hr₂0, hr₂d, F₂, hF₂⟩ := hf₂
  let z₂0 : Fin (r₂ ⟨0, Nat.zero_lt_succ (d - m)⟩) := ⟨0, hr₂0.symm ▸ Nat.zero_lt_one⟩
  let z₂d : Fin (r₂ ⟨d - m, Nat.lt_succ_self (d - m)⟩) := ⟨0, hr₂d.symm ▸ Nat.zero_lt_one⟩
  let evalR (q : ℕ) : ℕ := if hq : q ≤ d - m then r₂ ⟨q, Nat.lt_succ_of_le hq⟩ else 1
  let evalP (x : Fin d → ℝ) (q β : ℕ) : ℝ :=
    if hq : q ≤ d - m then
      if hβ : β < r₂ ⟨q, Nat.lt_succ_of_le hq⟩ then
        F₂.prefixMat q hq (suffixCoords m hm x) z₂0 ⟨β, hβ⟩
      else 0
    else 0
  let evalC (q : ℕ) (s : ℝ) (α β : ℕ) : ℝ :=
    if hq : q < d - m then
      if hα : α < r₂ ⟨q, Nat.lt_succ_of_lt hq⟩ then
        if hβ : β < r₂ ⟨q + 1, Nat.lt_succ_of_le hq⟩ then F₂.cores ⟨q, hq⟩ s ⟨α, hα⟩ ⟨β, hβ⟩
        else 0
      else 0
    else 0
  let rnk (k : ℕ) : ℕ := if m ≤ k then evalR (k - m) else 1
  let st (x : Fin d → ℝ) (k β : ℕ) : ℝ := if m ≤ k then evalP x (k - m) β else 1
  let cf (k : ℕ) (s : ℝ) (α β : ℕ) : ℝ := if m ≤ k then evalC (k - m) s α β else 1
  have hr0 : extendSuffixRank m hm r₂ 0 = 1 := by
    by_cases hm0 : m ≤ 0
    · have h0 : m = 0 := Nat.eq_zero_of_le_zero hm0
      subst h0; simpa [extendSuffixRank] using hr₂0
    · simp [extendSuffixRank, hm0]
  have hrd : extendSuffixRank m hm r₂ (Fin.last d) = 1 := by
    simp only [extendSuffixRank, Fin.val_last, hm, ↓reduceIte]; exact hr₂d
  have huniv : AdmitsFTTRep Set.univ (extendSuffixRank m hm r₂)
      (fun x ↦ F₂.prefixMat (d - m) le_rfl (suffixCoords m hm x) z₂0 z₂d) := by
    refine admitsFTTRep_univ_of_state hr0 hrd rnk
      (fun k hk ↦ by
        by_cases hmk : m ≤ k
        · have hsub : k - m ≤ d - m := Nat.sub_le_sub_right hk m
          simp only [extendSuffixRank, rnk, hmk, ↓reduceIte, evalR, hsub, ↓reduceDIte]
        · simp only [extendSuffixRank, rnk, hmk, ↓reduceIte])
      cf st (fun x ↦ ?_) (fun x k hk β hβ ↦ ?_) (fun x ↦ ?_)
    · by_cases hm0 : m ≤ 0
      · have h0 : m = 0 := Nat.eq_zero_of_le_zero hm0; subst h0
        have h0le : 0 ≤ d - 0 := Nat.zero_le _
        have h0pos : 0 < r₂ ⟨0, Nat.lt_succ_of_le h0le⟩ := z₂0.2
        simp only [st, le_rfl, ↓reduceIte]
        simp only [evalP, h0le, h0pos, ↓reduceDIte]
        exact Matrix.one_apply_eq z₂0
      · simp only [st, hm0, ↓reduceIte]
    · by_cases hmk : m ≤ k
      · have hmk1 : m ≤ k + 1 := Nat.le_succ_of_le hmk
        have hsub : k + 1 - m = (k - m) + 1 := by omega
        have hqlt : k - m < d - m := by omega
        have hqle : k - m ≤ d - m := hqlt.le
        have hq1le : (k - m) + 1 ≤ d - m := hqlt
        have hrnk_k : rnk k = r₂ ⟨k - m, Nat.lt_succ_of_le hqle⟩ := by
          simp only [rnk, hmk, ↓reduceIte, evalR, hqle, ↓reduceDIte]
        have hrnk_k1 : rnk (k + 1) = r₂ ⟨(k - m) + 1, Nat.lt_succ_of_le hq1le⟩ := by
          simp only [rnk, hmk1, ↓reduceIte, hsub, evalR, hq1le, ↓reduceDIte]
        rw [hrnk_k1] at hβ
        have hst_k1 : st x (k + 1) β =
            F₂.prefixMat ((k - m) + 1) hq1le (suffixCoords m hm x) z₂0 ⟨β, hβ⟩ := by
          simp only [st, hmk1, ↓reduceIte, hsub]
          simp only [evalP, hq1le, hβ, ↓reduceDIte]
        rw [hrnk_k, ← Fin.sum_univ_eq_sum_range, hst_k1, FTTRep.prefixMat_succ, Matrix.mul_apply]
        refine sum_congr rfl fun j _ ↦ ?_
        have hx_eq : x ⟨k, hk⟩ = suffixCoords m hm x ⟨k - m, hqlt⟩ := by
          simp [suffixCoords, Nat.add_sub_of_le hmk]
        have hst_j : st x k j.1 = F₂.prefixMat (k - m) hqle (suffixCoords m hm x) z₂0 j := by
          simp only [st, hmk, ↓reduceIte, evalP, hqle, j.2, ↓reduceDIte]
        have hcf_j : cf k (x ⟨k, hk⟩) j.1 β =
            F₂.cores ⟨k - m, hqlt⟩ (suffixCoords m hm x ⟨k - m, hqlt⟩) j ⟨β, hβ⟩ := by
          simp only [cf, hmk, ↓reduceIte, evalC, hqlt, j.2, hβ, ↓reduceDIte, hx_eq]
        rw [hst_j, hcf_j]
      · have hrk : rnk k = 1 := by simp only [rnk, hmk, ↓reduceIte]
        rw [hrk, sum_range_one]
        by_cases hmk1 : m ≤ k + 1
        · have hkeq : m = k + 1 := by omega
          subst hkeq
          have h0le : 0 ≤ d - (k + 1) := Nat.zero_le _
          have hrnk_k1 : rnk (k + 1) = 1 := by
            simp only [rnk, le_rfl, ↓reduceIte, Nat.sub_self, evalR, h0le, ↓reduceDIte]
            exact hr₂0
          have hβ0 : β = 0 := by rw [hrnk_k1] at hβ; omega
          subst hβ0
          have hst0 : st x k 0 = 1 := by simp only [st, hmk, ↓reduceIte]
          have hcf0 : cf k (x ⟨k, hk⟩) 0 0 = 1 := by simp only [cf, hmk, ↓reduceIte]
          have h0pos : 0 < r₂ ⟨0, Nat.lt_succ_of_le h0le⟩ := z₂0.2
          have hst1 : st x (k + 1) 0 = 1 := by
            simp only [st, le_rfl, ↓reduceIte, Nat.sub_self]
            simp only [evalP, h0le, h0pos, ↓reduceDIte, FTTRep.prefixMat_zero]
            exact Matrix.one_apply_eq z₂0
          rw [hst0, hcf0, hst1, one_mul]
        · simp only [st, cf, hmk, hmk1, ↓reduceIte, one_mul]
    · have hdle : d - m ≤ d - m := le_rfl
      have hdpos : 0 < r₂ ⟨d - m, Nat.lt_succ_of_le hdle⟩ := z₂d.2
      simp only [st, hm, ↓reduceIte, evalP, hdle, hdpos, ↓reduceDIte]; rfl
  obtain ⟨h0, hd', F, hF⟩ := huniv
  exact ⟨h0, hd', F, fun x hx ↦ (hF x trivial).trans (hF₂ _ hx)⟩

private lemma sumRank_extendPrefix_extendSuffix_cut {d m : ℕ} (hm0 : 0 < m) (hm : m < d)
    {r₁ : Fin (m + 1) → ℕ} {r₂ : Fin (d - m + 1) → ℕ}
    (hr₁m : r₁ (Fin.last m) = 1) (hr₂0 : r₂ 0 = 1) :
    TensorTrain.sumRank (extendPrefixRank d m r₁) (extendSuffixRank m hm.le r₂)
      ⟨m, Nat.lt_succ_of_lt hm⟩ = 2 := by
  rw [TensorTrain.sumRank_interior (extendPrefixRank d m r₁) (extendSuffixRank m hm.le r₂)
    hm0.ne' hm.ne]
  have hp : extendPrefixRank d m r₁ ⟨m, Nat.lt_succ_of_lt hm⟩ = 1 := by
    simp only [extendPrefixRank, le_rfl, ↓reduceDIte]; exact hr₁m
  have hs : extendSuffixRank m hm.le r₂ ⟨m, Nat.lt_succ_of_lt hm⟩ = 1 := by
    simpa [extendSuffixRank] using hr₂0
  omega

/-- Global FTT bond-rank-$2$ cut bound across $0 < m < d$ for group-separable $C^2$ potentials
$f(x) = f_1(x_1, \ldots, x_m) + f_2(x_{m+1}, \ldots, x_d)$ and $(\mathrm{Lin} + \mathrm{NonLin})(f)$
on $\mathbb{R}^d$. -/
theorem admitsFTTRep_groupSeparable_univ {d m : ℕ} (hm0 : 0 < m) (hm : m < d)
    {r₁ : Fin (m + 1) → ℕ} {r₂ : Fin (d - m + 1) → ℕ}
    {f₁ : (Fin m → ℝ) → ℝ} {f₂ : (Fin (d - m) → ℝ) → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hadm₁ : AdmitsFTTRep Set.univ r₁ f₁) (hadm₂ : AdmitsFTTRep Set.univ r₂ f₂) :
    let f : (Fin d → ℝ) → ℝ := fun x ↦ f₁ (prefixCoords m hm.le x) + f₂ (suffixCoords m hm.le x)
    (∃ r : Fin (d + 1) → ℕ,
      r ⟨m, Nat.lt_succ_of_lt hm⟩ ≤ 2 ∧ AdmitsFTTRep Set.univ r f) ∧
    (∃ r' : Fin (d + 1) → ℕ,
      r' ⟨m, Nat.lt_succ_of_lt hm⟩ ≤ 2 ∧
        AdmitsFTTRep Set.univ r' (fun x ↦ hjbLin f x + hjbNonLin f x)) := by
  intro f
  have hd : 0 < d := lt_trans hm0 hm
  have hdm : 0 < d - m := Nat.sub_pos_of_lt hm
  have hr₁m : r₁ (Fin.last m) = 1 := hadm₁.2.1
  have hr₂0 : r₂ 0 = 1 := hadm₂.1
  have hf_adm : AdmitsFTTRep Set.univ
      (TensorTrain.sumRank (extendPrefixRank d m r₁) (extendSuffixRank m hm.le r₂)) f :=
    admitsFTTRep_add hd (admitsFTTRep_comp_prefixCoords hm.le hadm₁)
      (admitsFTTRep_comp_suffixCoords hm.le hadm₂)
  let r₁' := TensorTrain.sumRank (scaleBondRank 2 r₁) (scaleBondRank 2 (sqBondRank r₁))
  let r₂' := TensorTrain.sumRank (scaleBondRank 2 r₂) (scaleBondRank 2 (sqBondRank r₂))
  have hr₁'m : r₁' (Fin.last m) = 1 := TensorTrain.sumRank_last _ _
  have hr₂'0 : r₂' 0 = 1 := TensorTrain.sumRank_zero _ _
  have hg₁_adm : AdmitsFTTRep Set.univ r₁' (fun y ↦ hjbLin f₁ y + hjbNonLin f₁ y) :=
    admitsFTTRep_add hm0 (admitsFTTRep_hjbLin_univ hm0 hf₁ hadm₁)
      (admitsFTTRep_hjbNonLin_univ hm0 (hf₁.of_le (by norm_num)) hadm₁)
  have hg₂_adm : AdmitsFTTRep Set.univ r₂' (fun z ↦ hjbLin f₂ z + hjbNonLin f₂ z) :=
    admitsFTTRep_add hdm (admitsFTTRep_hjbLin_univ hdm hf₂ hadm₂)
      (admitsFTTRep_hjbNonLin_univ hdm (hf₂.of_le (by norm_num)) hadm₂)
  refine ⟨⟨_, (sumRank_extendPrefix_extendSuffix_cut hm0 hm hr₁m hr₂0).le, hf_adm⟩,
    ⟨_, (sumRank_extendPrefix_extendSuffix_cut hm0 hm hr₁'m hr₂'0).le, ?_⟩⟩
  rw [show (fun x ↦ hjbLin f x + hjbNonLin f x) =
      fun x ↦ (hjbLin f₁ (prefixCoords m hm.le x) + hjbNonLin f₁ (prefixCoords m hm.le x)) +
        (hjbLin f₂ (suffixCoords m hm.le x) + hjbNonLin f₂ (suffixCoords m hm.le x)) from
    funext (hjbShifted_add_groupSeparable m hm.le f₁ f₂)]
  exact admitsFTTRep_add hd (admitsFTTRep_comp_prefixCoords hm.le hg₁_adm)
    (admitsFTTRep_comp_suffixCoords hm.le hg₂_adm)

/-- Compact-hypercube FTT bond-rank-$2$ cut bound across $0 < m < d$ for group-separable $C^2$
potentials $f(x) = f_1(x_1, \ldots, x_m) + f_2(x_{m+1}, \ldots, x_d)$ and
$(\mathrm{Lin} + \mathrm{NonLin})(f)$ on `hypercube a b` (`∀ i, a i < b i`). -/
theorem admitsFTTRep_groupSeparable_hypercube {d m : ℕ} (hm0 : 0 < m) (hm : m < d)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {r₁ : Fin (m + 1) → ℕ} {r₂ : Fin (d - m + 1) → ℕ}
    {f₁ : (Fin m → ℝ) → ℝ} {f₂ : (Fin (d - m) → ℝ) → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hadm₁ : AdmitsFTTRep (hypercube (prefixCoords m hm.le a) (prefixCoords m hm.le b)) r₁ f₁)
    (hadm₂ : AdmitsFTTRep (hypercube (suffixCoords m hm.le a) (suffixCoords m hm.le b)) r₂ f₂) :
    let f : (Fin d → ℝ) → ℝ := fun x ↦ f₁ (prefixCoords m hm.le x) + f₂ (suffixCoords m hm.le x)
    (∃ r : Fin (d + 1) → ℕ,
      r ⟨m, Nat.lt_succ_of_lt hm⟩ ≤ 2 ∧ AdmitsFTTRep (hypercube a b) r f) ∧
    (∃ r' : Fin (d + 1) → ℕ,
      r' ⟨m, Nat.lt_succ_of_lt hm⟩ ≤ 2 ∧
        AdmitsFTTRep (hypercube a b) r' (fun x ↦ hjbLin f x + hjbNonLin f x)) := by
  intro f
  have hd : 0 < d := lt_trans hm0 hm
  have hdm : 0 < d - m := Nat.sub_pos_of_lt hm
  have hab₁ : ∀ i : Fin m, prefixCoords m hm.le a i < prefixCoords m hm.le b i :=
    fun i ↦ hab ⟨i.1, Nat.lt_of_lt_of_le i.2 hm.le⟩
  have hab₂ : ∀ j : Fin (d - m), suffixCoords m hm.le a j < suffixCoords m hm.le b j :=
    fun j ↦ hab ⟨m + j.1, by omega⟩
  have hsub₁ : hypercube a b ⊆
      {x : Fin d → ℝ | prefixCoords m hm.le x ∈
        hypercube (prefixCoords m hm.le a) (prefixCoords m hm.le b)} :=
    fun x hx ↦ mem_hypercube_iff.mpr fun i ↦ mem_hypercube_iff.mp hx ⟨i.1, _⟩
  have hsub₂ : hypercube a b ⊆
      {x : Fin d → ℝ | suffixCoords m hm.le x ∈
        hypercube (suffixCoords m hm.le a) (suffixCoords m hm.le b)} :=
    fun x hx ↦ mem_hypercube_iff.mpr fun j ↦ mem_hypercube_iff.mp hx ⟨m + j.1, _⟩
  have hr₁m : r₁ (Fin.last m) = 1 := hadm₁.2.1
  have hr₂0 : r₂ 0 = 1 := hadm₂.1
  have hf_adm : AdmitsFTTRep (hypercube a b)
      (TensorTrain.sumRank (extendPrefixRank d m r₁) (extendSuffixRank m hm.le r₂)) f :=
    admitsFTTRep_add hd ((admitsFTTRep_comp_prefixCoords hm.le hadm₁).anti_set hsub₁)
      ((admitsFTTRep_comp_suffixCoords hm.le hadm₂).anti_set hsub₂)
  let r₁' := TensorTrain.sumRank (scaleBondRank 2 r₁) (scaleBondRank 2 (sqBondRank r₁))
  let r₂' := TensorTrain.sumRank (scaleBondRank 2 r₂) (scaleBondRank 2 (sqBondRank r₂))
  have hr₁'m : r₁' (Fin.last m) = 1 := TensorTrain.sumRank_last _ _
  have hr₂'0 : r₂' 0 = 1 := TensorTrain.sumRank_zero _ _
  have hg₁_adm : AdmitsFTTRep (hypercube (prefixCoords m hm.le a) (prefixCoords m hm.le b))
      r₁' (fun y ↦ hjbLin f₁ y + hjbNonLin f₁ y) :=
    admitsFTTRep_add hm0 (admitsFTTRep_hjbLin_hypercube hm0 hab₁ hf₁ hadm₁)
      (admitsFTTRep_hjbNonLin_hypercube hm0 hab₁ (hf₁.of_le (by norm_num)) hadm₁)
  have hg₂_adm : AdmitsFTTRep (hypercube (suffixCoords m hm.le a) (suffixCoords m hm.le b))
      r₂' (fun z ↦ hjbLin f₂ z + hjbNonLin f₂ z) :=
    admitsFTTRep_add hdm (admitsFTTRep_hjbLin_hypercube hdm hab₂ hf₂ hadm₂)
      (admitsFTTRep_hjbNonLin_hypercube hdm hab₂ (hf₂.of_le (by norm_num)) hadm₂)
  refine ⟨⟨_, (sumRank_extendPrefix_extendSuffix_cut hm0 hm hr₁m hr₂0).le, hf_adm⟩,
    ⟨_, (sumRank_extendPrefix_extendSuffix_cut hm0 hm hr₁'m hr₂'0).le, ?_⟩⟩
  rw [show (fun x ↦ hjbLin f x + hjbNonLin f x) =
      fun x ↦ (hjbLin f₁ (prefixCoords m hm.le x) + hjbNonLin f₁ (prefixCoords m hm.le x)) +
        (hjbLin f₂ (suffixCoords m hm.le x) + hjbNonLin f₂ (suffixCoords m hm.le x)) from
    funext (hjbShifted_add_groupSeparable m hm.le f₁ f₂)]
  exact admitsFTTRep_add hd ((admitsFTTRep_comp_prefixCoords hm.le hg₁_adm).anti_set hsub₁)
    ((admitsFTTRep_comp_suffixCoords hm.le hg₂_adm).anti_set hsub₂)

/-! ### 3. Covariance Error, Polynomial Space Closure, and 20D Mixed Nonlinear Potential -/
/-- Relative Frobenius-norm error $\|\Sigma^{-1} - \frac{1}{2} I_d\|_F / \|\frac{1}{2} I_d\|_F$. -/
noncomputable def covarianceError (d : ℕ) (Prec : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Prec - (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ /
    ‖(1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)‖
theorem covarianceError_def (d : ℕ) (Prec : Matrix (Fin d) (Fin d) ℝ) :
    covarianceError d Prec = ‖Prec - (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ /
      ‖(1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := rfl
/-- Nonnegativity of `covarianceError d Prec`. -/
theorem covarianceError_nonneg (d : ℕ) (Prec : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ covarianceError d Prec := div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- For $d \ge 1$, `covarianceError d Prec = 0` iff `Prec = (1 / 2 : ℝ) • 1`. -/
theorem covarianceError_eq_zero_iff {d : ℕ} (hd : 0 < d) (Prec : Matrix (Fin d) (Fin d) ℝ) :
    covarianceError d Prec = 0 ↔ Prec = (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hne : ((1 / 2 : ℝ) • (1 : SqMat d)) ≠ 0 := fun h ↦ by
    have := congr_fun (congr_fun h ⟨0, hd⟩) ⟨0, hd⟩; norm_num at this
  rw [covarianceError_def, div_eq_zero_iff, or_iff_left (norm_pos_iff.mpr hne).ne', norm_eq_zero,
    sub_eq_zero]
/-- Separable products of degree-$\le n_i$ univariate polynomials belong to `polySpace a b n`. -/
theorem prod_sum_monomial_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (m : (i : Fin d) → Fin (n i + 1) → ℝ) :
    (fun x : Fin d → ℝ ↦ ∏ i, ∑ α : Fin (n i + 1), m i α * x i ^ α.1) ∈ polySpace a b n := by
  let u (i : Fin d) : Fin (n i + 1) → ℝ := (legendreToMonomialMat (a i) (b i) (n i))⁻¹ *ᵥ m i
  refine mem_polySpace_iff.mpr ⟨Matrix.outerProd u, funext fun x ↦ ?_⟩
  simp_rw [fun i ↦ sum_monomial_eq_sum_orthonormalLegendre (hab i) (n i) (m i) (x i),
    polyEval_def, Matrix.outerProd_apply, tensorLegendre_def, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i α ↦ u i α * orthonormalLegendre (a i) (b i) α.1 (x i)).symm
/-- Multivariate monomials $\prod_i x_i^{m_i}$ ($m_i \le n_i$) belong to `polySpace a b n`. -/
theorem monomial_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {n deg : Fin d → ℕ} (hdeg : ∀ i, deg i ≤ n i) :
    (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i ^ deg i) ∈ polySpace a b n := by
  have hp := prod_sum_monomial_mem_polySpace hab n (fun i α ↦ if α.1 = deg i then (1 : ℝ) else 0)
  rwa [show (fun x : Fin d → ℝ ↦
      ∏ i, ∑ α : Fin (n i + 1), (if α.1 = deg i then (1 : ℝ) else 0) * x i ^ α.1) =
      fun x ↦ ∏ i, x i ^ deg i from funext fun x ↦ prod_congr rfl fun i _ ↦ by
    rw [sum_eq_single ⟨deg i, Nat.lt_succ_of_le (hdeg i)⟩ (fun α _ hα ↦ by
      simp [show α.1 ≠ deg i from fun h ↦ hα (Fin.ext h)]) (absurd (mem_univ _))]; simp] at hp
/-- Constant functions belong to `polySpace a b n` whenever $a_i < b_i$ for all $i$. -/
theorem const_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin d → ℕ)
    (c : ℝ) : (fun _ : Fin d → ℝ ↦ c) ∈ polySpace a b n := by
  simpa [Pi.smul_def] using (polySpace a b n).smul_mem c
    (monomial_mem_polySpace hab (deg := fun _ ↦ 0) fun _ ↦ Nat.zero_le _)
/-- Products map `polySpace a b n₁` and `polySpace a b n₂` into `polySpace a b (n₁ + n₂)`. -/
theorem mul_mem_polySpace_add {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {n₁ n₂ : Fin d → ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : f ∈ polySpace a b n₁)
    (hg : g ∈ polySpace a b n₂) : f * g ∈ polySpace a b (n₁ + n₂) := by
  obtain ⟨A, rfl⟩ := mem_polySpace_iff.mp hf; obtain ⟨B, rfl⟩ := mem_polySpace_iff.mp hg
  let P := polySpace a b (n₁ + n₂); rw [show polyEval a b n₁ A * polyEval a b n₂ B =
      ∑ α : (i : Fin d) → Fin (n₁ i + 1), ∑ β : (i : Fin d) → Fin (n₂ i + 1), (A α * B β) •
        fun x ↦ tensorLegendre a b (fun i ↦ (α i).1) x * tensorLegendre a b (fun i ↦ (β i).1) x by
    ext x; simp only [Pi.mul_apply, polyEval_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_mul]; simp_rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
  refine P.sum_mem fun α _ ↦ P.sum_mem fun β _ ↦ P.smul_mem _ ?_
  let Q (i : Fin d) := orthonormalLegendrePoly (a i) (b i) (α i).1 *
    orthonormalLegendrePoly (a i) (b i) (β i).1
  rw [show (fun x : Fin d → ℝ ↦
      tensorLegendre a b (fun i ↦ (α i).1) x * tensorLegendre a b (fun i ↦ (β i).1) x) =
      fun x ↦ ∏ i, ∑ γ : Fin ((n₁ + n₂) i + 1), (Q i).coeff γ.1 * x i ^ γ.1 by
    ext x; simp only [tensorLegendre_def, orthonormalLegendre_def, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have hdeg : (Q i).natDegree < (n₁ + n₂) i + 1 := Polynomial.natDegree_mul_le.trans_lt (by
      rw [natDegree_orthonormalLegendrePoly (hab i), natDegree_orthonormalLegendrePoly (hab i)]
      simp only [Pi.add_apply]; have := (α i).2; have := (β i).2; omega)
    rw [← Polynomial.eval_mul, Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]]
  exact prod_sum_monomial_mem_polySpace hab (n₁ + n₂) fun i γ ↦ (Q i).coeff γ.1
/-- Degree-bound monotonicity of `polySpace a b` whenever $a_i < b_i$ for all $i$. -/
theorem polySpace_mono {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {n₁ n₂ : Fin d → ℕ}
    (hn : ∀ i, n₁ i ≤ n₂ i) : polySpace a b n₁ ≤ polySpace a b n₂ := fun f hf ↦ by
  rw [← show f * (fun _ ↦ 1) = f from funext fun x ↦ mul_one (f x),
    ← show n₁ + (fun i ↦ n₂ i - n₁ i) = n₂ from funext fun i ↦ Nat.add_sub_of_le (hn i)]
  exact mul_mem_polySpace_add hab hf (const_mem_polySpace hab (fun i ↦ n₂ i - n₁ i) 1)
/-- Univariate coordinate power $x \mapsto x_i^k$ ($k \le n_i$) belongs to `polySpace a b n`. -/
theorem coordPow_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin d → ℕ)
    (i : Fin d) {k : ℕ} (hk : k ≤ n i) : (fun x : Fin d → ℝ ↦ x i ^ k) ∈ polySpace a b n := by
  convert monomial_mem_polySpace hab (n := n) (deg := Function.update 0 i k) (fun j ↦ by
    by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]) using 1
  ext x; rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self,
    prod_eq_one fun j hj ↦ by simp [Function.update_of_ne (ne_of_mem_erase hj)], mul_one]
/-- Bivariate monomial $x \mapsto x_i^k x_j^l$ ($i \neq j$, $k \le n_i$, $l \le n_j$). -/
theorem coordPow_mul_coordPow_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) {i j : Fin d} (hij : i ≠ j) {k l : ℕ} (hk : k ≤ n i) (hl : l ≤ n j) :
    (fun x : Fin d → ℝ ↦ x i ^ k * x j ^ l) ∈ polySpace a b n := by
  refine polySpace_mono hab
    (n₁ := Function.update (0 : Fin d → ℕ) i k + Function.update (0 : Fin d → ℕ) j l)
    (fun q ↦ ?_) (mul_mem_polySpace_add hab (coordPow_mem_polySpace hab _ i (by simp))
      (coordPow_mem_polySpace hab _ j (by simp)))
  by_cases hqi : q = i; · subst hqi; simpa [hij] using hk
  by_cases hqj : q = j <;> [subst hqj; skip] <;> simp [*]
/-- Every quadratic form $y^\intercal M y$ belongs to `polySpace a b deg` ($2 \le \deg_i$). -/
theorem quadraticForm_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {deg : Fin d → ℕ} (hdeg : ∀ i, 2 ≤ deg i) (M : Matrix (Fin d) (Fin d) ℝ) :
    (fun y : Fin d → ℝ ↦ y ⬝ᵥ (M *ᵥ y)) ∈ polySpace a b deg := by
  let P := polySpace a b deg; rw [show (fun y : Fin d → ℝ ↦ y ⬝ᵥ (M *ᵥ y)) =
      ∑ i : Fin d, ∑ j : Fin d, M i j • fun y : Fin d → ℝ ↦ y i * y j by
    ext y; simp only [dotProduct, mulVec, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
  refine P.sum_mem fun i _ ↦ P.sum_mem fun j _ ↦ P.smul_mem _ ?_; by_cases hij : i = j
  · subst hij; rw [show (fun y : Fin d → ℝ ↦ y i * y i) = fun y ↦ y i ^ 2 by ext; ring]
    exact coordPow_mem_polySpace hab deg i (hdeg i)
  · rw [show (fun y : Fin d → ℝ ↦ y i * y j) = fun y ↦ y i ^ 1 * y j ^ 1 by ext; ring]
    exact coordPow_mul_coordPow_mem_polySpace hab deg hij (le_of_lt (hdeg i)) (le_of_lt (hdeg j))
/-- Lower endpoint vector `(-5, -5, -2, -2, -5, -5, -2, …, -2)` of the 20D benchmark box. -/
def mixedLo20D : Fin 20 → ℝ :=
  ![-5, -5, -2, -2, -5, -5, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2]
/-- Upper endpoint vector `(5, 5, 2, 2, 5, 5, 2, …, 2)` of the 20D benchmark box. -/
def mixedHi20D : Fin 20 → ℝ := ![5, 5, 2, 2, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
/-- Strict coordinatewise interval nondegeneracy `mixedLo20D i < mixedHi20D i`. -/
theorem mixedLo20D_lt_mixedHi20D (i : Fin 20) : mixedLo20D i < mixedHi20D i := by
  fin_cases i <;> norm_num [mixedLo20D, mixedHi20D]
/-- Polynomial degree bound `(4, 2, 4, 4, 6, 6, 2, …, 2)` of the 20D mixed nonlinear benchmark. -/
def mixedDeg20D : Fin 20 → ℕ := ![4, 2, 4, 4, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
/-- Bond-rank profile `![1, 3, 2, 2, 2, 3, 2, …, 2, 1]` of the 20D mixed nonlinear potential. -/
def mixedRank20D : Fin 21 → ℕ := ![1, 3, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
/-- Planar banana transport map $\mathcal{T}(u, v) = (u, v + u^2 + 1)$. -/
def bananaTransport (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![u 0, u 1 + u 0 ^ 2 + 1]
/-- Planar banana correlation matrix with unit diagonal and $0.9$ off-diagonal. -/
noncomputable def bananaSigma : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 9 / 10
/-- Banana marginal potential $\Phi_1(u, v) = v_\infty(\Sigma^{-1} \mathcal{T}(u, v))$. -/
noncomputable def bananaPotential (u : Fin 2 → ℝ) : ℝ :=
  stdNormalPotential 2 (bananaSigma⁻¹ *ᵥ bananaTransport u)
/-- Nonsymmetric multimodal marginal potential $\Phi_2(u, v)$. -/
noncomputable def multimodalPotential2D (u : Fin 2 → ℝ) : ℝ :=
  u 0 ^ 4 + u 1 ^ 4 - 4 * u 0 ^ 2 - 4 * u 1 ^ 2 - 2 / 5 * u 0 + 1 / 10 * u 1 + 8
/-- Coupled bimodal marginal potential $\Phi_3(u, v) = u^6 + v^6 + 3 u v$. -/
def bimodalPotential2D (u : Fin 2 → ℝ) : ℝ := u 0 ^ 6 + u 1 ^ 6 + 3 * u 0 * u 1
/-- Twenty-dimensional mixed nonlinear potential $\Phi(x)$ combining four benchmark marginals. -/
noncomputable def mixedNonlinearPotential20D (x : Fin 20 → ℝ) : ℝ :=
  bananaPotential ![x 0, x 1] + multimodalPotential2D ![x 2, x 3] +
    bimodalPotential2D ![x 4, x 5] + ∑ j ∈ Ico 6 20, if h : j < 20 then x ⟨j, h⟩ ^ 2 else 0
private lemma bananaSigma_inv :
    bananaSigma⁻¹ = of fun i j : Fin 2 ↦ if i = j then (100 / 19 : ℝ) else -(90 / 19) := by
  refine Matrix.inv_eq_right_inv ?_; ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bananaSigma, Matrix.mul_apply, Fin.sum_univ_two]
private lemma bananaPotential_eq (u v : ℝ) : bananaPotential ![u, v] =
    (9050 / 361 * u ^ 4 - 18000 / 361 * u ^ 3 + 27150 / 361 * u ^ 2 - 18000 / 361 * u +
      9050 / 361) + (18100 / 361 * u ^ 2 - 18000 / 361 * u + 18100 / 361) * v +
      9050 / 361 * v ^ 2 := by
  rw [bananaPotential, bananaSigma_inv, stdNormalPotential_def]
  simp only [bananaTransport, mulVec, dotProduct, Fin.sum_univ_two, of_apply, ↓reduceIte,
    Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.succ_ne_self, cons_val_zero, cons_val_one]; ring
/-- `mixedNonlinearPotential20D` belongs to `polySpace mixedLo20D mixedHi20D mixedDeg20D`. -/
theorem mixedNonlinearPotential20D_mem_polySpace :
    mixedNonlinearPotential20D ∈ polySpace mixedLo20D mixedHi20D mixedDeg20D := by
  let P := polySpace mixedLo20D mixedHi20D mixedDeg20D; have hab := mixedLo20D_lt_mixedHi20D
  have hsm (r : ℝ) {f} (hf : f ∈ P) : (fun x ↦ r * f x) ∈ P := P.smul_mem r hf
  have hp (i) (k) (hk : k ≤ mixedDeg20D i := by decide) : (fun x ↦ x i ^ k) ∈ P :=
    coordPow_mem_polySpace hab _ i hk
  have hb (i j k l) (hij : i ≠ j := by decide) (hk : k ≤ mixedDeg20D i := by decide)
      (hl : l ≤ mixedDeg20D j := by decide) : (fun x ↦ x i ^ k * x j ^ l) ∈ P :=
    coordPow_mul_coordPow_mem_polySpace hab _ hij hk hl
  rw [show mixedNonlinearPotential20D = (fun x : Fin 20 → ℝ ↦
      9050 / 361 * x 0 ^ 4 - 18000 / 361 * x 0 ^ 3 + 27150 / 361 * x 0 ^ 2 -
        18000 / 361 * x 0 ^ 1 + 18100 / 361 * (x 0 ^ 2 * x 1 ^ 1) -
        18000 / 361 * (x 0 ^ 1 * x 1 ^ 1) + 18100 / 361 * x 1 ^ 1 + 9050 / 361 * x 1 ^ 2 +
        x 2 ^ 4 + x 3 ^ 4 - 4 * x 2 ^ 2 - 4 * x 3 ^ 2 - 2 / 5 * x 2 ^ 1 + 1 / 10 * x 3 ^ 1 +
        x 4 ^ 6 + x 5 ^ 6 + 3 * (x 4 ^ 1 * x 5 ^ 1) + 11938 / 361) +
      ∑ j ∈ Ico 6 20, fun x ↦ if h : j < 20 then x ⟨j, h⟩ ^ 2 else 0 by
    ext x; simp only [mixedNonlinearPotential20D, bananaPotential_eq, multimodalPotential2D,
      bimodalPotential2D, Pi.add_apply, Finset.sum_apply, cons_val_zero, cons_val_one]; ring]
  refine P.add_mem ?_ (P.sum_mem fun j hj ↦ ?_)
  · exact P.add_mem (P.add_mem (P.add_mem (P.add_mem (P.add_mem (P.sub_mem (P.sub_mem (P.sub_mem
      (P.add_mem (P.add_mem (P.add_mem (P.add_mem (P.sub_mem (P.add_mem (P.sub_mem (P.add_mem
        (P.sub_mem (hsm _ (hp 0 4)) (hsm _ (hp 0 3))) (hsm _ (hp 0 2))) (hsm _ (hp 0 1)))
        (hsm _ (hb 0 1 2 1))) (hsm _ (hb 0 1 1 1))) (hsm _ (hp 1 1))) (hsm _ (hp 1 2)))
        (hp 2 4)) (hp 3 4)) (hsm _ (hp 2 2))) (hsm _ (hp 3 2))) (hsm _ (hp 2 1)))
        (hsm _ (hp 3 1))) (hp 4 6)) (hp 5 6)) (hsm _ (hb 4 5 1 1)))
      (const_mem_polySpace hab mixedDeg20D _)
  · have hjlt : j < 20 := (mem_Ico.mp hj).2; simp only [hjlt, ↓reduceDIte]
    exact hp ⟨j, hjlt⟩ 2 ((show ∀ idx : Fin 20, 2 ≤ mixedDeg20D idx by decide) ⟨j, hjlt⟩)
/-- `mixedNonlinearPotential20D` admits global FTT bond-rank profile `mixedRank20D`. -/
theorem admitsFTTRep_mixedNonlinearPotential20D :
    AdmitsFTTRep Set.univ mixedRank20D mixedNonlinearPotential20D := by
  let rk (k) :=
    if k = 0 then 1 else if k = 20 then 1 else if k = 1 then 3 else if k = 5 then 3 else 2
  have hrnk_fin (idx : Fin 21) : mixedRank20D idx = rk idx.1 := by fin_cases idx <;> rfl
  let a₁ (u : ℝ) :=
    9050 / 361 * u ^ 4 - 18000 / 361 * u ^ 3 + 27150 / 361 * u ^ 2 - 18000 / 361 * u + 9050 / 361
  let b₁ (u : ℝ) : ℝ := 18100 / 361 * u ^ 2 - 18000 / 361 * u + 18100 / 361
  let ac (v : ℝ) (α β : ℕ) : ℝ :=
    if α = 0 ∧ β = 0 then 1 else if α = 1 ∧ β = 0 then v else if α = 1 ∧ β = 1 then 1 else 0
  let cf (k : ℕ) (s : ℝ) (α β : ℕ) : ℝ :=
    if k = 0 then if β = 0 then a₁ s else if β = 1 then b₁ s else 1
    else if 6 ≤ k then if k = 19 then (if α = 0 then 1 else s ^ 2) else ac (s ^ 2) α β
    else if k = 1 then if α = 0 ∧ β = 0 then 1 else if α = 1 ∧ β = 0 then s
      else if α = 2 ∧ β = 0 then 9050 / 361 * s ^ 2 else if α = 2 ∧ β = 1 then 1 else 0
    else if k = 2 then ac (s ^ 4 - 4 * s ^ 2 - 2 / 5 * s + 8) α β
    else if k = 3 then ac (s ^ 4 - 4 * s ^ 2 + 1 / 10 * s) α β
    else if k = 4 then if α = 0 ∧ β = 0 then 1 else if α = 1 ∧ β = 0 then s ^ 6
      else if α = 1 ∧ β = 1 then 3 * s else if α = 1 ∧ β = 2 then 1 else 0
    else if α = 0 ∧ β = 0 then 1 else if α = 1 ∧ β = 0 then s
      else if α = 2 ∧ β = 0 then s ^ 6 else if α = 2 ∧ β = 1 then 1 else 0
  let st (x : Fin 20 → ℝ) (k β : ℕ) : ℝ :=
    let s₂ := bananaPotential ![x 0, x 1]; let s₄ := s₂ + multimodalPotential2D ![x 2, x 3]
    if k = 0 then 1 else if 6 ≤ k then if k = 20 then mixedNonlinearPotential20D x else
      if β = 0 then
        s₄ + bimodalPotential2D ![x 4, x 5] + ∑ j ∈ Ico 6 k, if h : j < 20 then x ⟨j, h⟩ ^ 2 else 0
      else 1
    else if k = 1 then if β = 0 then a₁ (x 0) else if β = 1 then b₁ (x 0) else 1
    else if k = 2 then if β = 0 then s₂ else 1 else if k = 3 then
      if β = 0 then s₂ + (x 2 ^ 4 - 4 * x 2 ^ 2 - 2 / 5 * x 2 + 8) else 1
    else if k = 4 then if β = 0 then s₄ else 1
    else if β = 0 then s₄ + x 4 ^ 6 else if β = 1 then 3 * x 4 else 1
  refine admitsFTTRep_univ_of_state rfl rfl rk (fun k hk ↦ hrnk_fin ⟨k, Nat.lt_succ_of_le hk⟩)
    cf st (fun _ ↦ rfl) (fun x k hk β hβ ↦ ?_) (fun _ ↦ rfl)
  by_cases hk6 : k < 6
  · (rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp [rk] at hβ; rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2) with rfl | rfl | rfl <;>
        [skip; skip; try omega] <;> simp [rk, st, cf, ac, sum_range_succ, bananaPotential_eq,
          multimodalPotential2D, bimodalPotential2D, a₁, b₁])) <;> ring
  · by_cases hk19 : k = 19
    · subst hk19; rcases (by dsimp [rk] at hβ; omega : β = 0) with rfl
      rw [show rk 19 = 2 from rfl]; simp [st, cf, sum_range_succ, mixedNonlinearPotential20D,
        sum_Ico_succ_top (by decide : 6 ≤ 19), add_assoc]
    · have hrk : rk k = 2 ∧ rk (k + 1) = 2 := by constructor <;> (dsimp [rk]; split_ifs <;> omega)
      rw [hrk.1]; rw [hrk.2] at hβ; rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl <;>
        simp [st, cf, ac, sum_range_succ, show 6 ≤ k by omega, show 6 ≤ k + 1 by omega,
          show k ≠ 0 by omega, hk19, show k ≠ 20 by omega, show k + 1 ≠ 20 by omega,
          sum_Ico_succ_top (by omega : 6 ≤ k), hk, add_assoc]

/-! ### 4. Bayesian PCE Posterior Potential Decomposition (`08_Appendix.tex`, App. C) -/
/-- Twice the integer square root satisfies $2 \lfloor\sqrt{m}\rfloor \le m$ for $m \ge 2$. -/
theorem two_mul_sqrt_le {m : ℕ} (hm : 2 ≤ m) : 2 * Nat.sqrt m ≤ m := by
  by_cases hs : 2 ≤ m.sqrt <;> [exact (Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le m); omega]
/-- Bayesian inverse-problem negative log-posterior potential $\Phi(y)$. -/
noncomputable def bayesianPCEPotential {d K : ℕ} (σ : ℝ) (obs : (Fin d → ℝ) → Fin K → ℝ)
    (δ : Fin K → ℝ) (SigmaInv : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) : ℝ :=
  (1 / (2 * σ)) * (∑ k : Fin K, (obs y k - δ k) ^ 2) + (1 / 2 : ℝ) * (y ⬝ᵥ (SigmaInv *ᵥ y))
theorem bayesianPCEPotential_def {d K : ℕ} (σ : ℝ) (obs : (Fin d → ℝ) → Fin K → ℝ)
    (δ : Fin K → ℝ) (SigmaInv : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) :
    bayesianPCEPotential σ obs δ SigmaInv y = (1 / (2 * σ)) * (∑ k, (obs y k - δ k) ^ 2) +
      (1 / 2 : ℝ) * (y ⬝ᵥ (SigmaInv *ᵥ y)) := rfl
/-- Square-root PCE observations and $2 \le \deg_i$ place `bayesianPCEPotential` in `polySpace`. -/
theorem bayesianPCEPotential_mem_polySpace {d K : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (M₁ : ℕ) {deg : Fin d → ℕ} (hdeg : ∀ i, 2 ≤ deg i) (σ : ℝ) {obs : (Fin d → ℝ) → Fin K → ℝ}
    (hobs : ∀ k, (fun y ↦ obs y k) ∈ polySpace a b fun i ↦ if i.1 < M₁ then (deg i).sqrt else 0)
    (δ : Fin K → ℝ) (SigmaInv : Matrix (Fin d) (Fin d) ℝ) :
    bayesianPCEPotential σ obs δ SigmaInv ∈ polySpace a b deg := by
  let P := polySpace a b deg; let sd : Fin d → ℕ := fun i ↦ if i.1 < M₁ then (deg i).sqrt else 0
  have hle (i : Fin d) : (sd + sd) i ≤ deg i := by
    dsimp [sd]; split_ifs <;> [exact Nat.two_mul _ ▸ two_mul_sqrt_le (hdeg i); omega]
  rw [show bayesianPCEPotential σ obs δ SigmaInv =
      (1 / (2 * σ)) • (∑ k : Fin K, fun y : Fin d → ℝ ↦ (obs y k - δ k) ^ 2) +
        (1 / 2 : ℝ) • fun y : Fin d → ℝ ↦ y ⬝ᵥ (SigmaInv *ᵥ y) by
    ext y; simp [bayesianPCEPotential_def, Finset.sum_apply, Pi.smul_apply]]
  refine P.add_mem (P.smul_mem _ (P.sum_mem fun k _ ↦ ?_))
    (P.smul_mem _ (quadraticForm_mem_polySpace hab hdeg SigmaInv))
  have hsub := (polySpace a b sd).sub_mem (hobs k) (const_mem_polySpace hab sd (δ k))
  have hsq : (fun y ↦ (obs y k - δ k) ^ 2) = (fun y ↦ obs y k - δ k) * fun y ↦ obs y k - δ k :=
    funext fun _ ↦ sq _
  exact hsq ▸ polySpace_mono hab hle (mul_mem_polySpace_add hab hsub hsub)
/-- Zero-padded prefix embedding $(z_0, \ldots, z_{m-1}) \mapsto (z_0, \ldots, z_{m-1}, 0)$. -/
def padPrefixCoords (d m : ℕ) (z : Fin m → ℝ) : Fin d → ℝ :=
  fun i ↦ if h : i.1 < m then z ⟨i.1, h⟩ else 0
/-- Zero-padded suffix embedding $(z_0, \ldots, z_{d-m-1}) \mapsto (0, \ldots, 0, z_0, \ldots)$. -/
def padSuffixCoords {d : ℕ} (m : ℕ) (z : Fin (d - m) → ℝ) : Fin d → ℝ :=
  fun i ↦ if h : m ≤ i.1 then z ⟨i.1 - m, by omega⟩ else 0
/-- Non-Gaussian posterior potential component on the first $M_1$ relevant modes. -/
noncomputable def nonGaussianPart {d K : ℕ} (M₁ : ℕ) (σ : ℝ) (obs : (Fin d → ℝ) → Fin K → ℝ)
    (δ : Fin K → ℝ) (SigmaInv : Matrix (Fin d) (Fin d) ℝ) (z₁ : Fin M₁ → ℝ) : ℝ :=
  (1 / (2 * σ)) * (∑ k : Fin K, (obs (padPrefixCoords d M₁ z₁) k - δ k) ^ 2) +
    (1 / 2 : ℝ) * (padPrefixCoords d M₁ z₁ ⬝ᵥ (SigmaInv *ᵥ padPrefixCoords d M₁ z₁))
theorem nonGaussianPart_def {d K : ℕ} (M₁ : ℕ) (σ : ℝ) (obs : (Fin d → ℝ) → Fin K → ℝ)
    (δ : Fin K → ℝ) (SigmaInv : Matrix (Fin d) (Fin d) ℝ) (z₁ : Fin M₁ → ℝ) :
    nonGaussianPart M₁ σ obs δ SigmaInv z₁ =
      (1 / (2 * σ)) * (∑ k : Fin K, (obs (padPrefixCoords d M₁ z₁) k - δ k) ^ 2) +
        (1 / 2 : ℝ) * (padPrefixCoords d M₁ z₁ ⬝ᵥ (SigmaInv *ᵥ padPrefixCoords d M₁ z₁)) := rfl
/-- Pure quadratic Gaussian prior potential on the remaining $d - M_1$ uninformed modes. -/
noncomputable def gaussianUninformedPart {d : ℕ} (M₁ : ℕ) (SigmaInv : Matrix (Fin d) (Fin d) ℝ)
    (z₂ : Fin (d - M₁) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (padSuffixCoords M₁ z₂ ⬝ᵥ (SigmaInv *ᵥ padSuffixCoords M₁ z₂))
theorem gaussianUninformedPart_def {d : ℕ} (M₁ : ℕ) (SigmaInv : Matrix (Fin d) (Fin d) ℝ)
    (z₂ : Fin (d - M₁) → ℝ) : gaussianUninformedPart M₁ SigmaInv z₂ =
      (1 / 2 : ℝ) * (padSuffixCoords M₁ z₂ ⬝ᵥ (SigmaInv *ᵥ padSuffixCoords M₁ z₂)) := rfl
private lemma apply_eq_padPrefixCoords_of_mem_polySpace {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {m : ℕ} (hm : m ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i : Fin d, m ≤ i.1 → n i = 0) {f : (Fin d → ℝ) → ℝ} (hf : f ∈ polySpace a b n)
    (y : Fin d → ℝ) : f y = f (padPrefixCoords d m (prefixCoords m hm y)) := by
  obtain ⟨A, rfl⟩ := mem_polySpace_iff.mp hf; simp only [polyEval_def, tensorLegendre_def]
  refine sum_congr rfl fun α _ ↦ congrArg (A α * ·) (prod_congr rfl fun i _ ↦ ?_)
  by_cases hi : i.1 < m; · simp [padPrefixCoords, prefixCoords, hi]
  have hα0 : (α i).1 = 0 := by have := (α i).2; have := hn i (by omega); omega
  rw [hα0, orthonormalLegendre_def, orthonormalLegendre_def,
    Polynomial.eq_C_of_natDegree_eq_zero (natDegree_orthonormalLegendrePoly (hab i) 0)]; simp
/-- Additive split into `nonGaussianPart` + `gaussianUninformedPart` for block-diagonal prior. -/
theorem bayesianPCEPotential_eq_add_parts {d K : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {M₁ : ℕ} (hm : M₁ ≤ d) {deg : Fin d → ℕ} (σ : ℝ) {obs : (Fin d → ℝ) → Fin K → ℝ}
    (hobs : ∀ k, (fun y ↦ obs y k) ∈ polySpace a b fun i ↦ if i.1 < M₁ then (deg i).sqrt else 0)
    (δ : Fin K → ℝ) {SigmaInv : Matrix (Fin d) (Fin d) ℝ} (hSymm : SigmaInv.IsSymm)
    (hCross : ∀ i j : Fin d, i.1 < M₁ → M₁ ≤ j.1 → SigmaInv i j = 0) (y : Fin d → ℝ) :
    bayesianPCEPotential σ obs δ SigmaInv y =
      nonGaussianPart M₁ σ obs δ SigmaInv (prefixCoords M₁ hm y) +
        gaussianUninformedPart M₁ SigmaInv (suffixCoords M₁ hm y) := by
  let y₁ := padPrefixCoords d M₁ (prefixCoords M₁ hm y)
  let y₂ := padSuffixCoords M₁ (suffixCoords M₁ hm y)
  have hobs_eq (k : Fin K) : obs y k = obs y₁ k := apply_eq_padPrefixCoords_of_mem_polySpace hab hm
    (fun i hi ↦ by simp [show ¬ i.1 < M₁ by omega]) (hobs k) y
  have hy : y = y₁ + y₂ := funext fun i ↦ by
    by_cases hi : i.1 < M₁
    · simp [y₁, y₂, padPrefixCoords, padSuffixCoords, prefixCoords, hi, not_le.mpr hi]
    have hge : M₁ ≤ i.1 := by omega
    simp only [Pi.add_apply, y₁, y₂, padPrefixCoords, padSuffixCoords, suffixCoords, hi, hge,
      ↓reduceDIte, zero_add]; exact congrArg y (Fin.ext (by dsimp; omega)).symm
  have hc1 : y₁ ⬝ᵥ (SigmaInv *ᵥ y₂) = 0 := by
    simp only [dotProduct, mulVec, mul_sum]; refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    by_cases hi : i.1 < M₁; swap; · simp [y₁, padPrefixCoords, hi]
    by_cases hj : M₁ ≤ j.1 <;> [simp [hCross i j hi hj]; simp [y₂, padSuffixCoords, hj]]
  have hc2 : y₂ ⬝ᵥ (SigmaInv *ᵥ y₁) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSymm.eq, dotProduct_comm, hc1]
  have hsplit : y ⬝ᵥ (SigmaInv *ᵥ y) = y₁ ⬝ᵥ (SigmaInv *ᵥ y₁) + y₂ ⬝ᵥ (SigmaInv *ᵥ y₂) := by
    (conv_lhs => rw [hy]); simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hc2, hc1]
  simp only [bayesianPCEPotential_def, nonGaussianPart_def, gaussianUninformedPart_def, hobs_eq,
    hsplit]; ring
private lemma comp_padPrefixCoords_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {m : ℕ} (hm : m ≤ d) {n : Fin d → ℕ} {f : (Fin d → ℝ) → ℝ} (hf : f ∈ polySpace a b n) :
    (fun z₁ : Fin m → ℝ ↦ f (padPrefixCoords d m z₁)) ∈
      polySpace (prefixCoords m hm a) (prefixCoords m hm b)
        (fun j : Fin m ↦ n ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) := by
  obtain ⟨A, rfl⟩ := mem_polySpace_iff.mp hf
  let a₁ := prefixCoords m hm a; let b₁ := prefixCoords m hm b
  let n₁ : Fin m → ℕ := fun j ↦ n ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
  let P₁ := polySpace a₁ b₁ n₁
  have hab₁ : ∀ j : Fin m, a₁ j < b₁ j := fun j ↦ hab ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
  have hexp : (fun z₁ : Fin m → ℝ ↦ polyEval a b n A (padPrefixCoords d m z₁)) =
      ∑ α : (i : Fin d) → Fin (n i + 1),
        (A α * ∏ i ∈ univ.filter (fun i : Fin d ↦ ¬ i.1 < m),
          orthonormalLegendre (a i) (b i) (α i).1 0) •
        fun z₁ : Fin m → ℝ ↦
          tensorLegendre a₁ b₁ (fun j : Fin m ↦ (α ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩).1) z₁ := by
    ext z₁; simp only [polyEval_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun α _ ↦ ?_; rw [mul_assoc]; congr 1
    simp only [tensorLegendre_def]
    rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin d ↦ i.1 < m), mul_comm]
    congr 1
    · refine prod_congr rfl fun i hi ↦ ?_
      have hni : ¬ i.1 < m := (mem_filter.mp hi).2; simp [padPrefixCoords, hni]
    · symm
      refine prod_bij (fun (j : Fin m) _ ↦ (⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ : Fin d))
        (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.2⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi ↦ ⟨⟨i.1, (mem_filter.mp hi).2⟩, mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ by simp [a₁, b₁, prefixCoords, padPrefixCoords, j.2])
  rw [hexp]; refine P₁.sum_mem fun α _ ↦ P₁.smul_mem _ ?_
  let α₁ : (j : Fin m) → Fin (n₁ j + 1) := fun j ↦ α ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
  refine mem_polySpace_iff.mpr ⟨fun β ↦ if β = α₁ then 1 else 0, funext fun z₁ ↦ ?_⟩
  rw [polyEval_def, sum_eq_single α₁
    (fun β _ hβ ↦ by simp [hβ]) (fun h ↦ absurd (mem_univ α₁) h)]; simp [α₁]

private lemma quad_padPrefixCoords_eq {d m : ℕ} (hm : m ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (z₁ : Fin m → ℝ) :
    padPrefixCoords d m z₁ ⬝ᵥ (M *ᵥ padPrefixCoords d m z₁) =
      z₁ ⬝ᵥ ((Matrix.of fun i j : Fin m ↦
        M ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) *ᵥ z₁) := by
  have hsum_d (g : Fin d → ℝ) (hg : ∀ i : Fin d, ¬ i.1 < m → g i = 0) :
      (∑ i : Fin d, g i) = ∑ j : Fin m, g ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by
    rw [← sum_subset (subset_univ (univ.filter fun i : Fin d ↦ i.1 < m))
      (fun i _ hi ↦ hg i (by simpa using hi))]
    symm
    exact sum_bij (fun (j : Fin m) _ ↦ (⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ : Fin d))
      (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.1, (mem_filter.mp hi).2⟩, mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  simp only [dotProduct, mulVec, of_apply]
  rw [hsum_d _ fun i hi ↦ by simp [padPrefixCoords, hi]]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [padPrefixCoords, i.2, ↓reduceDIte]
  congr 1
  rw [hsum_d _ fun j hj ↦ by simp [hj]]
  exact sum_congr rfl fun j _ ↦ by simp [j.2]

private lemma quad_padSuffixCoords_eq {d m : ℕ} (hm : m ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (z₂ : Fin (d - m) → ℝ) :
    padSuffixCoords m z₂ ⬝ᵥ (M *ᵥ padSuffixCoords m z₂) =
      z₂ ⬝ᵥ ((Matrix.of fun i j : Fin (d - m) ↦
        M ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩) *ᵥ z₂) := by
  have hsum_d (g : Fin d → ℝ) (hg : ∀ i : Fin d, ¬ m ≤ i.1 → g i = 0) :
      (∑ i : Fin d, g i) = ∑ j : Fin (d - m), g ⟨m + j.1, by omega⟩ := by
    rw [← sum_subset (subset_univ (univ.filter fun i : Fin d ↦ m ≤ i.1))
      (fun i _ hi ↦ hg i (by simpa using hi))]
    symm
    exact sum_bij (fun (j : Fin (d - m)) _ ↦ (⟨m + j.1, by omega⟩ : Fin d))
      (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, Nat.le_add_right m j.1⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i hi ↦
        have hmi : m ≤ i.1 := (mem_filter.mp hi).2
        ⟨⟨i.1 - m, by omega⟩, mem_univ _, Fin.ext (Nat.add_sub_of_le hmi)⟩)
      (fun _ _ ↦ rfl)
  simp only [dotProduct, mulVec, of_apply]
  rw [hsum_d _ fun i hi ↦ by simp [padSuffixCoords, hi]]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : m ≤ m + i.1 := Nat.le_add_right m i.1
  have hsub_i : (⟨m + i.1 - m, by omega⟩ : Fin (d - m)) = i := Fin.ext (by dsimp; omega)
  simp only [padSuffixCoords, hi, ↓reduceDIte, hsub_i]
  congr 1
  rw [hsum_d _ fun j hj ↦ by simp [hj]]
  refine sum_congr rfl fun j _ ↦ ?_
  have hj : m ≤ m + j.1 := Nat.le_add_right m j.1
  simp [hj]

private lemma nonGaussianPart_mem_polySpace_max {d K : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {M₁ : ℕ} (hm : M₁ ≤ d) {deg : Fin d → ℕ} (σ : ℝ)
    {obs : (Fin d → ℝ) → Fin K → ℝ}
    (hobs : ∀ k, (fun y ↦ obs y k) ∈ polySpace a b fun i ↦ if i.1 < M₁ then (deg i).sqrt else 0)
    (δ : Fin K → ℝ) (SigmaInv : Matrix (Fin d) (Fin d) ℝ) :
    nonGaussianPart M₁ σ obs δ SigmaInv ∈
      polySpace (prefixCoords M₁ hm a) (prefixCoords M₁ hm b)
        (fun i : Fin M₁ ↦ max (2 * (deg ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).sqrt) 2) := by
  let a₁ := prefixCoords M₁ hm a; let b₁ := prefixCoords M₁ hm b
  have hab₁ : ∀ i : Fin M₁, a₁ i < b₁ i := fun i ↦ hab ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
  let sd₁ : Fin M₁ → ℕ := fun i ↦ (deg ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).sqrt
  let deg₁ : Fin M₁ → ℕ := fun i ↦ max (2 * sd₁ i) 2
  let P₁ := polySpace a₁ b₁ deg₁
  let M₁₁ : Matrix (Fin M₁) (Fin M₁) ℝ :=
    Matrix.of fun i j ↦ SigmaInv ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
  rw [show nonGaussianPart M₁ σ obs δ SigmaInv =
      (1 / (2 * σ)) • (∑ k : Fin K, fun z₁ : Fin M₁ → ℝ ↦
        (obs (padPrefixCoords d M₁ z₁) k - δ k) ^ 2) +
        (1 / 2 : ℝ) • fun z₁ : Fin M₁ → ℝ ↦ z₁ ⬝ᵥ (M₁₁ *ᵥ z₁) by
    ext z₁
    simp [nonGaussianPart_def, quad_padPrefixCoords_eq hm SigmaInv z₁, Finset.sum_apply,
      Pi.smul_apply, M₁₁]]
  refine P₁.add_mem (P₁.smul_mem _ (P₁.sum_mem fun k _ ↦ ?_))
    (P₁.smul_mem _ (quadraticForm_mem_polySpace hab₁ (fun _ ↦ le_max_right _ _) M₁₁))
  have hk_mem : (fun z₁ : Fin M₁ → ℝ ↦ obs (padPrefixCoords d M₁ z₁) k) ∈ polySpace a₁ b₁ sd₁ := by
    simpa [a₁, b₁, sd₁] using comp_padPrefixCoords_mem_polySpace hab hm (hobs k)
  have hsub := (polySpace a₁ b₁ sd₁).sub_mem hk_mem (const_mem_polySpace hab₁ sd₁ (δ k))
  have hsq : (fun z₁ : Fin M₁ → ℝ ↦ (obs (padPrefixCoords d M₁ z₁) k - δ k) ^ 2) =
      (fun z₁ ↦ obs (padPrefixCoords d M₁ z₁) k - δ k) *
        fun z₁ ↦ obs (padPrefixCoords d M₁ z₁) k - δ k := funext fun _ ↦ sq _
  exact hsq ▸ polySpace_mono hab₁
    (fun i ↦ by dsimp [deg₁]; rw [← Nat.two_mul]; exact le_max_left _ _)
    (mul_mem_polySpace_add hab₁ hsub hsub)

/-- Membership of `nonGaussianPart` in `polySpace` on the first $M_1$ coordinates when
$2 \le \deg_i$ for $i < M_1$. -/
theorem nonGaussianPart_mem_polySpace {d K : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {M₁ : ℕ} (hm : M₁ ≤ d) {deg : Fin d → ℕ}
    (hdeg : ∀ i : Fin M₁, 2 ≤ deg ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) (σ : ℝ)
    {obs : (Fin d → ℝ) → Fin K → ℝ}
    (hobs : ∀ k, (fun y ↦ obs y k) ∈ polySpace a b fun i ↦ if i.1 < M₁ then (deg i).sqrt else 0)
    (δ : Fin K → ℝ) (SigmaInv : Matrix (Fin d) (Fin d) ℝ) :
    nonGaussianPart M₁ σ obs δ SigmaInv ∈
      polySpace (prefixCoords M₁ hm a) (prefixCoords M₁ hm b)
        (fun i : Fin M₁ ↦ deg ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) := by
  have hab₁ : ∀ i : Fin M₁, prefixCoords M₁ hm a i < prefixCoords M₁ hm b i :=
    fun i ↦ hab ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
  exact polySpace_mono hab₁
    (fun i ↦ max_le (two_mul_sqrt_le (hdeg i)) (hdeg i))
    (nonGaussianPart_mem_polySpace_max hab hm σ hobs δ SigmaInv)

/-- Membership of `gaussianUninformedPart` in quadratic `polySpace` on the remaining $d - M_1$
coordinates. -/
theorem gaussianUninformedPart_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {M₁ : ℕ} (hm : M₁ ≤ d) (SigmaInv : Matrix (Fin d) (Fin d) ℝ) :
    gaussianUninformedPart M₁ SigmaInv ∈
      polySpace (suffixCoords M₁ hm a) (suffixCoords M₁ hm b) (fun _ ↦ 2) := by
  have hab₂ : ∀ j : Fin (d - M₁), suffixCoords M₁ hm a j < suffixCoords M₁ hm b j :=
    fun j ↦ hab ⟨M₁ + j.1, by omega⟩
  let M₂₂ : Matrix (Fin (d - M₁)) (Fin (d - M₁)) ℝ :=
    Matrix.of fun i j ↦ SigmaInv ⟨M₁ + i.1, by omega⟩ ⟨M₁ + j.1, by omega⟩
  rw [show gaussianUninformedPart M₁ SigmaInv =
      (1 / 2 : ℝ) • fun z₂ : Fin (d - M₁) → ℝ ↦ z₂ ⬝ᵥ (M₂₂ *ᵥ z₂) by
    ext z₂; simp [gaussianUninformedPart_def, quad_padSuffixCoords_eq hm SigmaInv z₂, M₂₂]]
  exact (polySpace _ _ _).smul_mem _ (quadraticForm_mem_polySpace hab₂ (fun _ ↦ le_rfl) M₂₂)

private lemma exists_admitsTTWithRanks_of_pos {m : ℕ} (hm : 0 < m) {n : Fin m → ℕ}
    (C : ((i : Fin m) → Fin (n i)) → ℝ) :
    ∃ r : Fin (m + 1) → ℕ, TensorTrain.AdmitsTTWithRanks r C := by
  let r : Fin (m + 1) → ℕ := fun k ↦
    if k.1 = 0 ∨ k.1 = m then 1 else max 1 (TensorTrain.prefixUnfolding C k.1).rank
  have hr0 : r 0 = 1 := by simp [r]
  have hrm : r (Fin.last m) = 1 := by simp [r]
  have hrk : ∀ k : Fin (m + 1), (TensorTrain.prefixUnfolding C k.1).rank ≤ r k := fun k ↦ by
    by_cases hk : k.1 = 0 ∨ k.1 = m
    · simp only [r, hk, ↓reduceIte]
      by_cases hC : C = 0
      · subst hC; rw [TensorTrain.prefixUnfolding_zero, Matrix.rank_zero]; exact Nat.zero_le 1
      · rcases hk with hk0 | hkm
        · rw [hk0, TensorTrain.rank_prefixUnfolding_zero_of_ne_zero hC]
        · rw [hkm, TensorTrain.rank_prefixUnfolding_last_of_ne_zero hC]
    · simp only [r, hk, ↓reduceIte]; exact le_max_right _ _
  refine ⟨r, ?_⟩
  rw [← ttHosvdRound_eq_self_of_rank_prefixUnfolding_le hm r hr0 hrm hrk]
  exact admitsTTWithRanks_ttHosvdRound r hr0 hrm C

private lemma contDiff_finset_prod {m : ℕ} (s : Finset (Fin m))
    (g : Fin m → (Fin m → ℝ) → ℝ) (hg : ∀ i ∈ s, ContDiff ℝ 2 (g i)) :
    ContDiff ℝ 2 fun x : Fin m → ℝ ↦ ∏ i ∈ s, g i x := by
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ 2 fun _ : Fin m → ℝ ↦ (1 : ℝ))
  | @insert a s ha ih =>
    have hmul := (hg a (mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (mem_insert_of_mem hi))
    simpa [prod_insert ha] using hmul

private lemma contDiff_and_admitsFTTRep_of_mem_polySpace {m : ℕ} (hm : 0 < m)
    {a₀ b₀ : Fin m → ℝ} {n₀ : Fin m → ℕ} {p : (Fin m → ℝ) → ℝ}
    (hp : p ∈ polySpace a₀ b₀ n₀) :
    ContDiff ℝ 2 p ∧ ∃ r : Fin (m + 1) → ℕ, AdmitsFTTRep Set.univ r p := by
  obtain ⟨C, rfl⟩ := mem_polySpace_iff.mp hp
  refine ⟨?_, ?_⟩
  · have huniv (a' b' : ℝ) (q : ℕ) : ContDiff ℝ 2 (orthonormalLegendre a' b' q) := by
      let Q := orthonormalLegendrePoly a' b' q
      have heq : orthonormalLegendre a' b' q =
          fun s : ℝ ↦ ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * s ^ j := by
        ext s; rw [orthonormalLegendre_def, Polynomial.eval_eq_sum_range]
      rw [heq]
      exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow j)
    rw [show polyEval a₀ b₀ n₀ C = fun x : Fin m → ℝ ↦
        ∑ α : (i : Fin m) → Fin (n₀ i + 1),
          C α * ∏ i : Fin m, orthonormalLegendre (a₀ i) (b₀ i) (α i).1 (x i) by
      ext x; simp [polyEval_def, tensorLegendre_def]]
    exact ContDiff.sum fun α _ ↦ contDiff_const.mul
      (contDiff_finset_prod univ _ fun i _ ↦
        (huniv _ _ _).comp (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i))
  · obtain ⟨r, hr⟩ := exists_admitsTTWithRanks_of_pos hm C
    exact ⟨r, admitsFTTRep_polyEval_of_admitsTTWithRanks a₀ b₀ n₀ Set.univ hr⟩

/-- Mode-$M_1$ FTT bond-rank-$\le 2$ cut bound for `bayesianPCEPotential` and its shifted HJB
operator $(\mathrm{Lin} + \mathrm{NonLin})(\Phi)$ on `hypercube a b` (`0 < M₁ < d`). -/
theorem admitsFTTRep_cut_bayesianPCEPotential {d K : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {M₁ : ℕ} (hM₁0 : 0 < M₁) (hM₁ : M₁ < d) {deg : Fin d → ℕ} (σ : ℝ)
    {obs : (Fin d → ℝ) → Fin K → ℝ} (hobs : ∀ k, (fun y ↦ obs y k) ∈
      polySpace a b fun i ↦ if i.1 < M₁ then (deg i).sqrt else 0) (δ : Fin K → ℝ)
    {SigmaInv : Matrix (Fin d) (Fin d) ℝ} (hSymm : SigmaInv.IsSymm)
    (hCross : ∀ i j : Fin d, i.1 < M₁ → M₁ ≤ j.1 → SigmaInv i j = 0) :
    (∃ r : Fin (d + 1) → ℕ,
      r ⟨M₁, Nat.lt_succ_of_lt hM₁⟩ ≤ 2 ∧
        AdmitsFTTRep (hypercube a b) r (bayesianPCEPotential σ obs δ SigmaInv)) ∧
    (∃ r' : Fin (d + 1) → ℕ,
      r' ⟨M₁, Nat.lt_succ_of_lt hM₁⟩ ≤ 2 ∧
        AdmitsFTTRep (hypercube a b) r'
          (fun y ↦ hjbLin (bayesianPCEPotential σ obs δ SigmaInv) y +
            hjbNonLin (bayesianPCEPotential σ obs δ SigmaInv) y)) := by
  obtain ⟨hf₁_sm, r₁, hadm₁⟩ := contDiff_and_admitsFTTRep_of_mem_polySpace hM₁0
    (nonGaussianPart_mem_polySpace_max hab hM₁.le σ hobs δ SigmaInv)
  obtain ⟨hf₂_sm, r₂, hadm₂⟩ := contDiff_and_admitsFTTRep_of_mem_polySpace
    (Nat.sub_pos_of_lt hM₁) (gaussianUninformedPart_mem_polySpace hab hM₁.le SigmaInv)
  obtain ⟨⟨r, hr, hr_adm⟩, ⟨r', hr', hr'_adm⟩⟩ :=
    admitsFTTRep_groupSeparable_univ hM₁0 hM₁ hf₁_sm hf₂_sm hadm₁ hadm₂
  rw [← funext (bayesianPCEPotential_eq_add_parts hab hM₁.le σ hobs δ hSymm hCross)]
    at hr_adm hr'_adm
  exact ⟨⟨r, hr, hr_adm.anti_set (Set.subset_univ _)⟩,
    ⟨r', hr', hr'_adm.anti_set (Set.subset_univ _)⟩⟩

end Papers.arxiv_2402_15285
