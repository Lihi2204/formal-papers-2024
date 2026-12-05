module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Maurice Rojas, "On the BCSS Proof of the
   Fundamental Theorem of Algebra", arXiv:2406.12198, https://arxiv.org/abs/2406.12198. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_12198.AnalyticPreliminaries

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Homotopy Incidence Graph and the Non-Discriminant Case of FTA

This module formalizes the degree-one base case, the `d`-th roots of unity, and the
non-discriminant homotopy continuation argument (`(P_0)`, `(P_1)`, `(P_2)`, compactness of the
incidence graph, and connectedness of `[0, 1]`) from Section 2.1 of J. Maurice Rojas,
*On the BCSS Proof of the Fundamental Theorem of Algebra* (`arXiv:2406.12198`), under standard
Lean axioms and strictly without importing `Complex.isAlgClosed`.

## Main declarations

* **Roots of unity and the degree-one base case**:
  - `rootOfUnity`, `rootOfUnity_pow_eq_one`, `rootOfUnity_isRoot_X_pow_sub_one`,
    `rootOfUnity_injective`, `isRoot_X_pow_sub_one_iff_exists_rootOfUnity`,
    `card_roots_X_pow_sub_one`.
  - `fundamental_theorem_of_algebra_deg_one`: unique non-degenerate root `-γ_0 / γ_1` when `d = 1`.
* **Homotopy graph and connectedness argument**:
  - `homotopyEval`, `homotopyRootSet`, `homotopyGraph`, `fullRootParamSet`.
  - `continuousOn_homotopyEval`, `exists_uniform_root_bound_Icc`, `isClosed_homotopyGraph_Icc`,
    `isCompact_homotopyGraph_Icc`, `isBounded_homotopyGraph_Icc`.
  - `exists_local_root_branches`, `isOpen_fullRootParamSet` (openness `(P_1)`).
  - `exists_pos_root_separation_along_seq`, `isClosed_fullRootParamSet` (closedness `(P_2)`).
  - `fullRootParamSet_eq_Icc`, `sigmaSet_eq_complexZeroSet`,
    `fundamental_theorem_of_algebra_notMem_sigmaSet`.

## Source correspondence

* `main.tex`:
  - Section 2 (`d = 1`, lines 377--380): `fundamental_theorem_of_algebra_deg_one`.
  - Section 2.1 (`f ∉ Σ_d`, lines 392--526): `rootOfUnity`, `homotopyEval`, `homotopyRootSet`,
    `homotopyGraph`, `fullRootParamSet`, `isCompact_homotopyGraph_Icc`, `isOpen_fullRootParamSet`,
    `exists_pos_root_separation_along_seq`, `isClosed_fullRootParamSet`,
    `fullRootParamSet_eq_Icc`, `fundamental_theorem_of_algebra_notMem_sigmaSet`.
-/

public section

assert_not_exists Complex.isAlgClosed

open Filter Metric Polynomial Set Topology
open scoped Polynomial

namespace Papers.arxiv_2406_12198

/-! ### Roots of Unity and the Degree-One Base Case -/

section BaseCases

/-- The `k`-th `d`-th root of unity `exp (2 π i k / d)`. -/
noncomputable def rootOfUnity (d : ℕ) (k : Fin d) : ℂ :=
  Complex.exp (((2 * Real.pi * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `rootOfUnity`. -/
lemma rootOfUnity_def (d : ℕ) (k : Fin d) :
    rootOfUnity d k = Complex.exp (((2 * Real.pi * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [rootOfUnity]

/-- Each `rootOfUnity d k` satisfies `ζ ^ d = 1` whenever `0 < d`. -/
theorem rootOfUnity_pow_eq_one {d : ℕ} (hd : 0 < d) (k : Fin d) :
    rootOfUnity d k ^ d = 1 := by
  rw [rootOfUnity_def, ← Complex.exp_nat_mul]
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have harg :
      (d : ℂ) * (((2 * Real.pi * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmul : (d : ℝ) * (2 * Real.pi * (k : ℝ) / (d : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      field_simp [hdR]
    calc
      (d : ℂ) * (((2 * Real.pi * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((d : ℝ) * (2 * Real.pi * (k : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
      _ = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hmul]
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- Each `rootOfUnity d k` is a root of `X ^ d - 1` whenever `0 < d`. -/
theorem rootOfUnity_isRoot_X_pow_sub_one {d : ℕ} (hd : 0 < d) (k : Fin d) :
    (X ^ d - 1 : ℂ[X]).IsRoot (rootOfUnity d k) := by
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, rootOfUnity_pow_eq_one hd k, sub_self]

/-- The `d`-th roots of unity `k ↦ rootOfUnity d k` are pairwise distinct. -/
theorem rootOfUnity_injective (d : ℕ) : Function.Injective (rootOfUnity d) := by
  intro k₁ k₂ h
  rcases eq_or_ne d 0 with rfl | hd0
  · exact Fin.elim0 k₁
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  rw [rootOfUnity_def, rootOfUnity_def, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero,
    add_zero, zero_mul, Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : (k₁ : ℝ) / (d : ℝ) = (k₂ : ℝ) / (d : ℝ) + (n : ℝ) := by
    apply mul_left_cancel₀ hpi
    linear_combination him
  have hmul : (k₁ : ℝ) = (k₂ : ℝ) + (n : ℝ) * (d : ℝ) := by
    have := congrArg (fun x : ℝ ↦ x * (d : ℝ)) hdiv
    have hdR : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hdR] at this
    linarith
  have hk1 : (k₁ : ℝ) < (d : ℝ) := Nat.cast_lt.mpr k₁.isLt
  have hk2 : (k₂ : ℝ) < (d : ℝ) := Nat.cast_lt.mpr k₂.isLt
  have hk1_nonneg : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _
  have hk2_nonneg : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg _
  have hn_lt : (n : ℝ) < 1 := by
    have : (n : ℝ) * (d : ℝ) < 1 * (d : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right this hd_pos.le
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by
    have : (-1 : ℝ) * (d : ℝ) < (n : ℝ) * (d : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right this hd_pos.le
  have hn_int_lt : n < 1 := by exact_mod_cast hn_lt
  have hn_int_gt : -1 < n := by exact_mod_cast hn_gt
  have hn0 : n = 0 := by omega
  subst hn0
  have hnat : (k₁ : ℕ) = (k₂ : ℕ) := by
    have : (k₁ : ℝ) = (k₂ : ℝ) := by simpa using hmul
    exact_mod_cast this
  exact Fin.ext hnat

/-- For `d ≥ 1`, `X ^ d - 1` has degree `d`. -/
private lemma natDegree_X_pow_sub_one_eq {d : ℕ} (hd : 1 ≤ d) :
    (X ^ d - 1 : ℂ[X]).natDegree = d := by
  have hlt : (1 : ℂ[X]).natDegree < (X ^ d : ℂ[X]).natDegree := by
    simp
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- The complex roots of `X ^ d - 1` (`d ≥ 1`) are precisely the `d`-th roots of unity. -/
theorem isRoot_X_pow_sub_one_iff_exists_rootOfUnity {d : ℕ} (hd : 1 ≤ d) (ζ : ℂ) :
    (X ^ d - 1 : ℂ[X]).IsRoot ζ ↔ ∃ k : Fin d, ζ = rootOfUnity d k := by
  classical
  have hdeg : (X ^ d - 1 : ℂ[X]).natDegree = d := natDegree_X_pow_sub_one_eq hd
  have hne : (X ^ d - 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, natDegree_zero] at hdeg
    omega
  let R : Finset ℂ := (X ^ d - 1 : ℂ[X]).roots.toFinset
  let U : Finset ℂ := Finset.univ.image (rootOfUnity d)
  have hsub : U ⊆ R := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, -, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hne]
    exact rootOfUnity_isRoot_X_pow_sub_one (by omega) k
  have hU_card : U.card = d := by
    rw [Finset.card_image_of_injective _ (rootOfUnity_injective d), Finset.card_fin]
  have hR_le : R.card ≤ d := roots_toFinset_card_le_natDegree hdeg
  have hUR : U = R := Finset.eq_of_subset_of_card_le hsub (by omega)
  constructor
  · intro hζ
    have hmem : ζ ∈ U := by
      rw [hUR, Multiset.mem_toFinset, mem_roots hne]
      exact hζ
    rcases Finset.mem_image.mp hmem with ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact rootOfUnity_isRoot_X_pow_sub_one (by omega) k

/-- For `d ≥ 1`, the set of complex roots of `X ^ d - 1` has cardinality exactly `d`. -/
theorem card_roots_X_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    Nat.card {ζ : ℂ | (X ^ d - 1 : ℂ[X]).IsRoot ζ} = d := by
  have hset : {ζ : ℂ | (X ^ d - 1 : ℂ[X]).IsRoot ζ} = Set.range (rootOfUnity d) := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_range,
      isRoot_X_pow_sub_one_iff_exists_rootOfUnity hd, eq_comm]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_range_of_injective (rootOfUnity_injective d),
    Nat.card_fin]

/-- Degree-one Fundamental Theorem of Algebra: every linear complex polynomial `f` of degree `1`
has the unique root `-f.coeff 0 / f.coeff 1`, which is non-degenerate, and `f.roots.card = 1`. -/
theorem fundamental_theorem_of_algebra_deg_one {f : ℂ[X]} (hdeg : f.natDegree = 1) :
    let ρ : ℂ := -(f.coeff 0) / f.coeff 1
    IsNonDegenerateRoot f ρ ∧
      (∀ ζ : ℂ, f.IsRoot ζ ↔ ζ = ρ) ∧
      f.roots = {ρ} ∧
      f.roots.card = 1 := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hc1 : f.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hf_ne
    rwa [leadingCoeff, hdeg] at this
  have hf_eq : f = C (f.coeff 1) * (X - C (-(f.coeff 0) / f.coeff 1)) := by
    have hlin : f = C (f.coeff 0) + C (f.coeff 1) * X := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · have hgt : f.natDegree < k + 2 := by omega
        simp [coeff_eq_zero_of_natDegree_lt hgt]
    calc
      f = C (f.coeff 0) + C (f.coeff 1) * X := hlin
      _ = C (f.coeff 1) * (X - C (-(f.coeff 0) / f.coeff 1)) := by
            rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hc1, map_neg]
            ring
  let ρ : ℂ := -(f.coeff 0) / f.coeff 1
  have hroot_iff : ∀ ζ : ℂ, f.IsRoot ζ ↔ ζ = ρ := by
    intro ζ
    rw [IsRoot.def, hf_eq, eval_mul, eval_C, eval_sub, eval_X, eval_C, mul_eq_zero,
      or_iff_right hc1, sub_eq_zero]
  have hderiv : f.derivative = C (f.coeff 1) := by
    conv_lhs => rw [hf_eq]
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one]
  have hnd : IsNonDegenerateRoot f ρ := by
    rw [isNonDegenerateRoot_iff]
    exact ⟨(hroot_iff ρ).mpr rfl, by rw [hderiv, eval_C]; exact hc1⟩
  have hroots : f.roots = {ρ} := by
    rw [hf_eq, roots_C_mul _ hc1, roots_X_sub_C]
  exact ⟨hnd, hroot_iff, hroots, by simp [hroots]⟩

end BaseCases

/-! ### Homotopy Incidence Graph and Connectedness Argument -/

section HomotopyGraph

/-- Evaluation map `G(t, z) = ∑_{i=0}^d ϕ_i(t) z^i` for a path `ϕ : ℝ → (Fin (d + 1) → ℂ)`. -/
noncomputable def homotopyEval (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (p : ℝ × ℂ) : ℂ :=
  (polyOfCoeffs d (ϕ p.1)).eval p.2

/-- Definitional unfolding of `homotopyEval`. -/
lemma homotopyEval_def (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (p : ℝ × ℂ) :
    homotopyEval d ϕ p = (polyOfCoeffs d (ϕ p.1)).eval p.2 := by
  rw [homotopyEval]

/-- Fiber root set `Z_t = {ζ ∈ ℂ | G(t, ζ) = 0}` along a homotopy `ϕ`. -/
def homotopyRootSet (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (t : ℝ) : Set ℂ :=
  {ζ : ℂ | homotopyEval d ϕ (t, ζ) = 0}

/-- Definitional unfolding of `homotopyRootSet`. -/
lemma homotopyRootSet_def (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (t : ℝ) :
    homotopyRootSet d ϕ t = {ζ : ℂ | homotopyEval d ϕ (t, ζ) = 0} := by
  rw [homotopyRootSet]

/-- Membership in `homotopyRootSet d ϕ t` means being a root of `polyOfCoeffs d (ϕ t)`. -/
@[simp, grind =]
lemma mem_homotopyRootSet_iff (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (t : ℝ) (ζ : ℂ) :
    ζ ∈ homotopyRootSet d ϕ t ↔ (polyOfCoeffs d (ϕ t)).IsRoot ζ := by
  rw [homotopyRootSet_def, Set.mem_ofPred_eq, homotopyEval_def, IsRoot.def]

/-- Incidence graph `{(t, ζ) ∈ S × ℂ | G(t, ζ) = 0}` over a parameter set `S ⊆ ℝ`. -/
def homotopyGraph (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (S : Set ℝ) : Set (ℝ × ℂ) :=
  {p : ℝ × ℂ | p.1 ∈ S ∧ homotopyEval d ϕ p = 0}

/-- Definitional unfolding of `homotopyGraph`. -/
lemma homotopyGraph_def (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (S : Set ℝ) :
    homotopyGraph d ϕ S = {p : ℝ × ℂ | p.1 ∈ S ∧ homotopyEval d ϕ p = 0} := by
  rw [homotopyGraph]

/-- Membership in `homotopyGraph d ϕ S`. -/
@[simp, grind =]
lemma mem_homotopyGraph_iff (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (S : Set ℝ) (p : ℝ × ℂ) :
    p ∈ homotopyGraph d ϕ S ↔ p.1 ∈ S ∧ (polyOfCoeffs d (ϕ p.1)).IsRoot p.2 := by
  rw [homotopyGraph_def, Set.mem_ofPred_eq, homotopyEval_def, IsRoot.def]

/-- Full-root parameter set `D = {t ∈ S | |Z_t| = d}` over a parameter set `S ⊆ ℝ`. -/
def fullRootParamSet (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (S : Set ℝ) : Set ℝ :=
  {t ∈ S | Nat.card (homotopyRootSet d ϕ t) = d}

/-- Definitional unfolding of `fullRootParamSet`. -/
lemma fullRootParamSet_def (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (S : Set ℝ) :
    fullRootParamSet d ϕ S = {t ∈ S | Nat.card (homotopyRootSet d ϕ t) = d} := by
  rw [fullRootParamSet]

/-- Membership in `fullRootParamSet d ϕ S`. -/
@[simp, grind =]
lemma mem_fullRootParamSet_iff (d : ℕ) (ϕ : ℝ → (Fin (d + 1) → ℂ)) (S : Set ℝ) (t : ℝ) :
    t ∈ fullRootParamSet d ϕ S ↔ t ∈ S ∧ Nat.card (homotopyRootSet d ϕ t) = d := by
  rw [fullRootParamSet_def, Set.mem_ofPred_eq]

/-- Continuity of `homotopyEval d ϕ` on `S ×ˢ univ` when `ϕ` is continuous on `S`. -/
theorem continuousOn_homotopyEval {d : ℕ} {ϕ : ℝ → (Fin (d + 1) → ℂ)} {S : Set ℝ}
    (hϕ : ContinuousOn ϕ S) :
    ContinuousOn (homotopyEval d ϕ) (S ×ˢ (univ : Set ℂ)) := by
  have hsum : ContinuousOn (fun p : ℝ × ℂ ↦ ∑ i : Fin (d + 1), ϕ p.1 i * p.2 ^ (i : ℕ))
      (S ×ˢ (univ : Set ℂ)) := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hc : ContinuousOn (fun p : ℝ × ℂ ↦ ϕ p.1 i) (S ×ˢ (univ : Set ℂ)) :=
      ((continuous_apply i).comp_continuousOn hϕ).comp continuousOn_fst (fun p hp ↦ hp.1)
    have hpow : ContinuousOn (fun p : ℝ × ℂ ↦ p.2 ^ (i : ℕ)) (S ×ˢ (univ : Set ℂ)) :=
      (continuousOn_snd.pow (i : ℕ))
    exact hc.mul hpow
  exact hsum.congr fun p _ ↦ by rw [homotopyEval_def, eval_polyOfCoeffs]

/-- Uniform norm bound on all roots in `homotopyGraph d ϕ (Icc a b)` whenever `ϕ` is continuous
on `[a, b]` and its leading coefficient `ϕ t (Fin.last d)` never vanishes on `[a, b]`. -/
theorem exists_uniform_root_bound_Icc {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b)
    {ϕ : ℝ → (Fin (d + 1) → ℂ)} (hϕ : ContinuousOn ϕ (Icc a b))
    (hlead : ∀ t ∈ Icc a b, ϕ t (Fin.last d) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc a b, ∀ ζ : ℂ, (polyOfCoeffs d (ϕ t)).IsRoot ζ → ‖ζ‖ < R := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  have hlead_cont : ContinuousOn (fun t ↦ ‖ϕ t (Fin.last d)‖) (Icc a b) :=
    continuous_norm.comp_continuousOn ((continuous_apply (Fin.last d)).comp_continuousOn hϕ)
  obtain ⟨t_min, ht_min, _, _, _, _, hlead_bounds, _⟩ :=
    extreme_value_theorem_on_proper hne isClosed_Icc (Metric.isBounded_Icc a b) hlead_cont
  let m : ℝ := ‖ϕ t_min (Fin.last d)‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hlead t_min ht_min)
  have hlow_max : ∀ i : Fin d, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ t ∈ Icc a b, ‖ϕ t i.castSucc‖ ≤ M_i := by
    intro i
    have hi_cont : ContinuousOn (fun t ↦ ‖ϕ t i.castSucc‖) (Icc a b) :=
      continuous_norm.comp_continuousOn ((continuous_apply i.castSucc).comp_continuousOn hϕ)
    obtain ⟨_, _, t_max, ht_max, _, _, hi_bounds, _⟩ :=
      extreme_value_theorem_on_proper hne isClosed_Icc (Metric.isBounded_Icc a b) hi_cont
    exact ⟨‖ϕ t_max i.castSucc‖, norm_nonneg _, fun t ht ↦ (hi_bounds t ht).2⟩
  choose M_fn hM_nonneg hM_le using hlow_max
  let M : ℝ := ∑ i : Fin d, M_fn i
  have hM_ge : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hM_nonneg i
  let R : ℝ := 2 * max 1 (M / m)
  have hR_pos : 0 < R := mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_left 1 _))
  refine ⟨R, hR_pos, fun t ht ζ hζ ↦ ?_⟩
  refine norm_lt_two_mul_max_of_isRoot (by omega) (natDegree_polyOfCoeffs_le d (ϕ t)) hM_ge hm_pos
    ?_ ?_ hζ
  · rw [coeff_polyOfCoeffs, dite_eq_left le_rfl]
    exact (hlead_bounds t ht).1
  · intro i hi
    rw [coeff_polyOfCoeffs, dite_eq_left hi.le]
    let i' : Fin d := ⟨i, hi⟩
    have hfin : (⟨i, Nat.lt_succ_of_le hi.le⟩ : Fin (d + 1)) = i'.castSucc := rfl
    rw [hfin]
    exact (hM_le i' t ht).trans
      (Finset.single_le_sum (fun j _ ↦ hM_nonneg j) (Finset.mem_univ i'))

/-- The incidence graph `homotopyGraph d ϕ (Icc a b)` is closed in `ℝ × ℂ`. -/
theorem isClosed_homotopyGraph_Icc {d : ℕ} {a b : ℝ} {ϕ : ℝ → (Fin (d + 1) → ℂ)}
    (hϕ : ContinuousOn ϕ (Icc a b)) :
    IsClosed (homotopyGraph d ϕ (Icc a b)) := by
  have heq : homotopyGraph d ϕ (Icc a b) =
      (Icc a b ×ˢ (univ : Set ℂ)) ∩ homotopyEval d ϕ ⁻¹' {(0 : ℂ)} := by
    ext p
    simp [homotopyGraph_def]
  rw [heq]
  exact (continuousOn_homotopyEval hϕ).preimage_isClosed_of_isClosed
    (isClosed_Icc.prod isClosed_univ) isClosed_singleton

/-- The incidence graph `homotopyGraph d ϕ (Icc a b)` is compact whenever `ϕ` is continuous on
`[a, b]` and its leading coefficient never vanishes on `[a, b]`. -/
theorem isCompact_homotopyGraph_Icc {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b)
    {ϕ : ℝ → (Fin (d + 1) → ℂ)} (hϕ : ContinuousOn ϕ (Icc a b))
    (hlead : ∀ t ∈ Icc a b, ϕ t (Fin.last d) ≠ 0) :
    IsCompact (homotopyGraph d ϕ (Icc a b)) := by
  obtain ⟨R, -, hR⟩ := exists_uniform_root_bound_Icc hd hab hϕ hlead
  refine ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset
    (isClosed_homotopyGraph_Icc hϕ) ?_
  intro p hp
  rw [mem_homotopyGraph_iff] at hp
  exact ⟨hp.1, by simpa [Metric.mem_closedBall, dist_zero_right] using (hR p.1 hp.1 p.2 hp.2).le⟩

/-- The incidence graph `homotopyGraph d ϕ (Icc a b)` is bounded whenever `ϕ` is continuous on
`[a, b]` and its leading coefficient never vanishes on `[a, b]`. -/
theorem isBounded_homotopyGraph_Icc {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b)
    {ϕ : ℝ → (Fin (d + 1) → ℂ)} (hϕ : ContinuousOn ϕ (Icc a b))
    (hlead : ∀ t ∈ Icc a b, ϕ t (Fin.last d) ≠ 0) :
    Bornology.IsBounded (homotopyGraph d ϕ (Icc a b)) :=
  (isCompact_homotopyGraph_Icc hd hab hϕ hlead).isBounded

/-- Given an injective `ζ : Fin d → ℂ` mapping into the root set of a polynomial `f` of degree `d`,
the root set equals `Set.range ζ` and has cardinality `d`. -/
theorem roots_eq_range_of_injective {d : ℕ} {f : ℂ[X]} (hd : 1 ≤ d) (hdeg : f.natDegree = d)
    {ζ : Fin d → ℂ} (hinj : Function.Injective ζ) (hroot : ∀ j : Fin d, f.IsRoot (ζ j)) :
    {z : ℂ | f.IsRoot z} = Set.range ζ ∧ Nat.card {z : ℂ | f.IsRoot z} = d := by
  classical
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  let R : Finset ℂ := f.roots.toFinset
  let U : Finset ℂ := Finset.univ.image ζ
  have hsub : U ⊆ R := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, -, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hf_ne]
    exact hroot j
  have hU_card : U.card = d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hR_le : R.card ≤ d := roots_toFinset_card_le_natDegree hdeg
  have hUR : U = R := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hset : {z : ℂ | f.IsRoot z} = Set.range ζ := by
    ext z
    constructor
    · intro hz
      have hmem : z ∈ U := by rw [hUR, Multiset.mem_toFinset, mem_roots hf_ne]; exact hz
      rcases Finset.mem_image.mp hmem with ⟨j, -, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact hroot j
  refine ⟨hset, ?_⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- If `Nat.card {z : ℂ | f.IsRoot z} = d` for `f ≠ 0`, there is an injective enumeration
`ζ : Fin d → ℂ` of the roots of `f`. -/
theorem exists_injective_roots_of_card_eq {d : ℕ} {f : ℂ[X]} (hf : f ≠ 0)
    (hcard : Nat.card {z : ℂ | f.IsRoot z} = d) :
    ∃ ζ : Fin d → ℂ, Function.Injective ζ ∧ ∀ j : Fin d, f.IsRoot (ζ j) := by
  have hfin : Finite {z : ℂ | f.IsRoot z} := (finite_roots_card_le_natDegree_field hf).1.to_subtype
  let e : Fin d ≃ {z : ℂ | f.IsRoot z} := (Finite.equivFinOfCardEq hcard).symm
  exact ⟨fun j ↦ (e j).1, Subtype.val_injective.comp e.injective, fun j ↦ (e j).2⟩

/-- Local analytic root branches: if `ϕ` is real-analytic at `t₀`, `ϕ t₀ ∉ Σ_d`, and
`ζ₀ : Fin d → ℂ` enumerates `d` distinct roots of `polyOfCoeffs d (ϕ t₀)`, then on some open ball
`Metric.ball t₀ ε` there exist `d` pairwise-distinct real-analytic root branches
`χ : Fin d → ℝ → ℂ` with `χ j t₀ = ζ₀ j`. -/
theorem exists_local_root_branches {d : ℕ} (hd : 1 ≤ d) {ϕ : ℝ → (Fin (d + 1) → ℂ)} {t₀ : ℝ}
    (hϕ : AnalyticAt ℝ ϕ t₀) (hns : ϕ t₀ ∉ sigmaSet d) {ζ₀ : Fin d → ℂ}
    (hinj : Function.Injective ζ₀) (hroot : ∀ j : Fin d, (polyOfCoeffs d (ϕ t₀)).IsRoot (ζ₀ j)) :
    ∃ ε > (0 : ℝ), ∃ χ : Fin d → ℝ → ℂ,
      (∀ j : Fin d, AnalyticOnNhd ℝ (χ j) (Metric.ball t₀ ε)) ∧
      (∀ j : Fin d, χ j t₀ = ζ₀ j) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ j : Fin d, (polyOfCoeffs d (ϕ t)).IsRoot (χ j t)) ∧
      (∀ t ∈ Metric.ball t₀ ε, Function.Injective (fun j ↦ χ j t)) := by
  have hnd := (notMem_sigmaSet_all_roots_nonDegenerate hd hns).2
  have hbranch : ∀ j : Fin d,
      ∃ ε_j > (0 : ℝ), ∃ χ_j : ℝ → ℂ,
        AnalyticOnNhd ℝ χ_j (Metric.ball t₀ ε_j) ∧ χ_j t₀ = ζ₀ j ∧
        (∀ t ∈ Metric.ball t₀ ε_j, (polyOfCoeffs d (ϕ t)).IsRoot (χ_j t)) := by
    intro j
    have hderiv : (polyOfCoeffs d (ϕ t₀)).derivative.eval (ζ₀ j) ≠ 0 :=
      (isNonDegenerateRoot_iff.mp (hnd (ζ₀ j) (hroot j))).2
    obtain ⟨ε_j, hε_j, -, -, χ_j, han, hval, hsol, -⟩ :=
      exists_analyticOnNhd_polyOfCoeffs_root_branch hϕ (hroot j) hderiv
    exact ⟨ε_j, hε_j, χ_j, han, hval, hsol⟩
  choose ε_fn hε_pos χ hχ_an hχ_val hχ_sol using hbranch
  have hfin_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  let ε₁ : ℝ := Finset.univ.inf' hfin_ne ε_fn
  have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦ hε_pos j
  have hsep : ∀ p : Fin d × Fin d,
      ∃ r > (0 : ℝ), p.1 ≠ p.2 → ∀ t ∈ Metric.ball t₀ r, χ p.1 t ≠ χ p.2 t := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun hne ↦ absurd hp hne⟩
    · have hne0 : χ p.1 t₀ - χ p.2 t₀ ≠ 0 := by
        rw [hχ_val p.1, hχ_val p.2]
        exact sub_ne_zero.mpr (fun h ↦ hp (hinj h))
      have hcont1 : ContinuousAt (χ p.1) t₀ :=
        (hχ_an p.1 t₀ (Metric.mem_ball_self (hε_pos p.1))).continuousAt
      have hcont2 : ContinuousAt (χ p.2) t₀ :=
        (hχ_an p.2 t₀ (Metric.mem_ball_self (hε_pos p.2))).continuousAt
      have hopen : ∀ᶠ t in 𝓝 t₀, χ p.1 t - χ p.2 t ≠ 0 :=
        (hcont1.sub hcont2).eventually_ne hne0
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hopen
      exact ⟨r, hr_pos, fun _ t ht ↦ sub_ne_zero.mp (hr ht)⟩
  choose r_fn hr_pos hr_sep using hsep
  have hpair_ne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨(⟨0, hd⟩, ⟨0, hd⟩)⟩
  let ε₂ : ℝ := Finset.univ.inf' hpair_ne r_fn
  have hε₂_pos : 0 < ε₂ := (Finset.lt_inf'_iff hpair_ne).mpr fun p _ ↦ hr_pos p
  let ε : ℝ := min ε₁ ε₂
  have hε_pos' : 0 < ε := lt_min hε₁_pos hε₂_pos
  refine ⟨ε, hε_pos', χ, ?_, hχ_val, ?_, ?_⟩
  · intro j t ht
    have hle : ε ≤ ε_fn j := (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    exact hχ_an j t (Metric.ball_subset_ball hle ht)
  · intro t ht j
    have hle : ε ≤ ε_fn j := (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    exact hχ_sol j t (Metric.ball_subset_ball hle ht)
  · intro t ht j₁ j₂ hEq
    by_contra hne
    have hle : ε ≤ r_fn (j₁, j₂) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (j₁, j₂)))
    exact hr_sep (j₁, j₂) hne t (Metric.ball_subset_ball hle ht) hEq

/-- Openness (`P_1`): the full-root parameter set `D = fullRootParamSet d ϕ (Icc a b)` is open in
the subspace topology on `[a, b]` whenever `ϕ` is real-analytic on `[a, b]` and avoids `Σ_d`. -/
theorem isOpen_fullRootParamSet {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} {ϕ : ℝ → (Fin (d + 1) → ℂ)}
    (hϕ : AnalyticOnNhd ℝ ϕ (Icc a b)) (hns : ∀ t ∈ Icc a b, ϕ t ∉ sigmaSet d) :
    IsOpen ((Subtype.val : Icc a b → ℝ) ⁻¹' fullRootParamSet d ϕ (Icc a b)) := by
  rw [isOpen_induced_iff]
  have hopen_pt : ∀ t₀ ∈ fullRootParamSet d ϕ (Icc a b),
      ∃ ε > (0 : ℝ), Metric.ball t₀ ε ∩ Icc a b ⊆ fullRootParamSet d ϕ (Icc a b) := by
    intro t₀ ht₀
    rw [mem_fullRootParamSet_iff] at ht₀
    have hdeg₀ : (polyOfCoeffs d (ϕ t₀)).natDegree = d :=
      (notMem_sigmaSet_all_roots_nonDegenerate hd (hns t₀ ht₀.1)).1
    have hf₀_ne : polyOfCoeffs d (ϕ t₀) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg₀; omega
    have hcard₀ : Nat.card {z : ℂ | (polyOfCoeffs d (ϕ t₀)).IsRoot z} = d := by
      simpa [homotopyRootSet_def, homotopyEval_def, IsRoot.def] using ht₀.2
    obtain ⟨ζ₀, hinj₀, hroot₀⟩ := exists_injective_roots_of_card_eq hf₀_ne hcard₀
    obtain ⟨ε, hε, χ, -, -, hsol, hinj⟩ :=
      exists_local_root_branches hd (hϕ t₀ ht₀.1) (hns t₀ ht₀.1) hinj₀ hroot₀
    refine ⟨ε, hε, fun t ⟨ht_ball, ht_Icc⟩ ↦ ?_⟩
    rw [mem_fullRootParamSet_iff]
    refine ⟨ht_Icc, ?_⟩
    have hdeg_t : (polyOfCoeffs d (ϕ t)).natDegree = d :=
      (notMem_sigmaSet_all_roots_nonDegenerate hd (hns t ht_Icc)).1
    have hcard_t := (roots_eq_range_of_injective hd hdeg_t (hinj t ht_ball) (hsol t ht_ball)).2
    simpa [homotopyRootSet_def, homotopyEval_def, IsRoot.def] using hcard_t
  let U : Set ℝ := ⋃ (t₀ : ℝ) (ht₀ : t₀ ∈ fullRootParamSet d ϕ (Icc a b)),
    Metric.ball t₀ (Classical.choose (hopen_pt t₀ ht₀))
  refine ⟨U, isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball, ?_⟩
  ext ⟨t, ht⟩
  simp only [Set.mem_preimage, U, Set.mem_iUnion]
  constructor
  · rintro ⟨t₀, ht₀, ht_ball⟩
    exact (Classical.choose_spec (hopen_pt t₀ ht₀)).2 ⟨ht_ball, ht⟩
  · intro htD
    exact ⟨t, htD, Metric.mem_ball_self (Classical.choose_spec (hopen_pt t htD)).1⟩

/-- Algebraic polynomial difference quotient
`∑_{k=0}^d γ_k (∑_{i=0}^{k-1} z^i w^{k-1-i})`, satisfying
`polyDiffQuot d γ z w * (z - w) = f(z) - f(w)` and `polyDiffQuot d γ z z = f'(z)`. -/
private noncomputable def polyDiffQuot (d : ℕ) (γ : Fin (d + 1) → ℂ) (z w : ℂ) : ℂ :=
  ∑ k : Fin (d + 1), γ k * ∑ i ∈ Finset.range (k : ℕ), z ^ i * w ^ ((k : ℕ) - 1 - i)

private lemma polyDiffQuot_mul_sub (d : ℕ) (γ : Fin (d + 1) → ℂ) (z w : ℂ) :
    polyDiffQuot d γ z w * (z - w) =
      (polyOfCoeffs d γ).eval z - (polyOfCoeffs d γ).eval w := by
  rw [polyDiffQuot, eval_polyOfCoeffs, eval_polyOfCoeffs, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, geom_sum₂_mul, mul_sub]

private lemma polyDiffQuot_diag (d : ℕ) (γ : Fin (d + 1) → ℂ) (z : ℂ) :
    polyDiffQuot d γ z z = (polyOfCoeffs d γ).derivative.eval z := by
  rw [polyDiffQuot, eval_derivative_polyOfCoeffs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∑ i ∈ Finset.range (k : ℕ), z ^ i * z ^ ((k : ℕ) - 1 - i) =
      ((k : ℕ) : ℂ) * z ^ ((k : ℕ) - 1) := by
    have hterm : ∀ i ∈ Finset.range (k : ℕ), z ^ i * z ^ ((k : ℕ) - 1 - i) = z ^ ((k : ℕ) - 1) := by
      intro i hi
      have hik : i < (k : ℕ) := Finset.mem_range.mp hi
      rw [← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hinner, mul_assoc]

private lemma continuous_polyDiffQuot (d : ℕ) :
    Continuous (fun q : (Fin (d + 1) → ℂ) × ℂ × ℂ ↦ polyDiffQuot d q.1 q.2.1 q.2.2) := by
  unfold polyDiffQuot
  refine continuous_finsetSum _ fun k _ ↦ ?_
  refine ((continuous_apply k).comp continuous_fst).mul (continuous_finsetSum _ fun i _ ↦ ?_)
  exact ((continuous_fst.comp continuous_snd).pow i).mul
    ((continuous_snd.comp continuous_snd).pow ((k : ℕ) - 1 - i))

/-- Uniform root separation along a convergent sequence in `[a, b]`: if `ϕ` is continuous on
`[a, b]`, avoids `Σ_d`, `t n → t'` in `[a, b]`, and `ζ n : Fin d → ℂ` enumerates `d` distinct
roots of `polyOfCoeffs d (ϕ (t n))` for every `n`, then there exists `δ > 0` separating all pairs
`ζ n j`, `ζ n j'` (`j ≠ j'`) uniformly in `n`. -/
theorem exists_pos_root_separation_along_seq {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b)
    {ϕ : ℝ → (Fin (d + 1) → ℂ)} (hϕ : ContinuousOn ϕ (Icc a b))
    (hns : ∀ t ∈ Icc a b, ϕ t ∉ sigmaSet d) {t : ℕ → ℝ} {t' : ℝ}
    (ht_mem : ∀ n, t n ∈ Icc a b) (ht_lim : Tendsto t atTop (𝓝 t'))
    {ζ : ℕ → Fin d → ℂ} (hζ_inj : ∀ n, Function.Injective (ζ n))
    (hζ_root : ∀ n j, (polyOfCoeffs d (ϕ (t n))).IsRoot (ζ n j)) :
    ∃ δ > (0 : ℝ), ∀ n : ℕ, ∀ j j' : Fin d, j ≠ j' → δ ≤ ‖ζ n j - ζ n j'‖ := by
  by_contra hno
  push Not at hno
  have hlead : ∀ s ∈ Icc a b, ϕ s (Fin.last d) ≠ 0 := fun s hs h0 ↦
    hns s hs (by rw [mem_sigmaSet_iff, h0, zero_mul])
  obtain ⟨R, -, hR⟩ := exists_uniform_root_bound_Icc hd hab hϕ hlead
  have ht'_mem : t' ∈ Icc a b := isClosed_Icc.mem_of_tendsto ht_lim (Eventually.of_forall ht_mem)
  have hstep : ∀ (N : ℕ) (δ : ℝ), 0 < δ →
      ∃ n > N, ∃ j j' : Fin d, j ≠ j' ∧ ‖ζ n j - ζ n j'‖ < δ := by
    intro N δ hδ
    let P : Finset (Fin (N + 1) × Fin d × Fin d) :=
      Finset.univ.filter fun p ↦ p.2.1 ≠ p.2.2
    by_cases hP : P.Nonempty
    · let δ₀ : ℝ := P.inf' hP fun p ↦ ‖ζ p.1.1 p.2.1 - ζ p.1.1 p.2.2‖
      have hδ₀_pos : 0 < δ₀ := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hne : p.2.1 ≠ p.2.2 := (Finset.mem_filter.mp hp).2
        exact norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hne (hζ_inj p.1.1 heq))
      let δ' : ℝ := min δ δ₀
      have hδ'_pos : 0 < δ' := lt_min hδ hδ₀_pos
      obtain ⟨n, j, j', hne, hlt⟩ := hno δ' hδ'_pos
      have hn_gt : N < n := by
        by_contra hle
        rw [not_lt] at hle
        let p : Fin (N + 1) × Fin d × Fin d := (⟨n, Nat.lt_succ_of_le hle⟩, j, j')
        have hp : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hge : δ₀ ≤ ‖ζ n j - ζ n j'‖ := Finset.inf'_le (f := fun q : Fin (N + 1) × Fin d ×
          Fin d ↦ ‖ζ q.1.1 q.2.1 - ζ q.1.1 q.2.2‖) hp
        linarith [min_le_right δ δ₀]
      exact ⟨n, hn_gt, j, j', hne, hlt.trans_le (min_le_left δ δ₀)⟩
    · obtain ⟨n, j, j', hne, -⟩ := hno δ hδ
      exact absurd ⟨(⟨0, Nat.succ_pos N⟩, j, j'),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩ hP
  let recSeq : ℕ → ℕ × Fin d × Fin d := Nat.rec
    (let h0 := hstep 0 1 one_pos
     (Classical.choose h0, Classical.choose (Classical.choose_spec h0).2,
      Classical.choose (Classical.choose_spec (Classical.choose_spec h0).2)))
    (fun m prev ↦
      let hm := hstep prev.1 (1 / ((m + 1 : ℕ) + 1 : ℝ)) (by positivity)
      (Classical.choose hm, Classical.choose (Classical.choose_spec hm).2,
       Classical.choose (Classical.choose_spec (Classical.choose_spec hm).2)))
  have hrec_gt : ∀ m : ℕ, (recSeq m).1 < (recSeq (m + 1)).1 := fun m ↦ by
    dsimp [recSeq]
    exact (Classical.choose_spec (hstep (recSeq m).1 (1 / ((m + 1 : ℕ) + 1 : ℝ))
      (by positivity))).1
  have hrec_prop : ∀ m : ℕ, (recSeq m).2.1 ≠ (recSeq m).2.2 ∧
      ‖ζ (recSeq m).1 (recSeq m).2.1 - ζ (recSeq m).1 (recSeq m).2.2‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    cases m with
    | zero =>
        have hspec := Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (hstep 0 1 one_pos)).2)
        simpa [recSeq] using hspec
    | succ m =>
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (hstep (recSeq m).1 (1 / ((m + 1 : ℕ) + 1 : ℝ)) (by positivity))).2)
        simpa [recSeq, Nat.cast_add, Nat.cast_one] using hspec
  have hstrict : StrictMono (fun m ↦ (recSeq m).1) := strictMono_nat_of_lt_succ hrec_gt
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) R
  have hK : IsCompact K := (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
  have hmemK : ∀ m, (ζ (recSeq m).1 (recSeq m).2.1, ζ (recSeq m).1 (recSeq m).2.2) ∈ K := by
    intro m
    refine ⟨?_, ?_⟩ <;>
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (hR (t (recSeq m).1) (ht_mem _) _ (hζ_root _ _)).le
  obtain ⟨⟨z₁, z₂⟩, -, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq hmemK
  have hz1_lim : Tendsto (fun k ↦ ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1) atTop (𝓝 z₁) :=
    (continuous_fst.tendsto _).comp hψ_lim
  have hz2_lim : Tendsto (fun k ↦ ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.2) atTop (𝓝 z₂) :=
    (continuous_snd.tendsto _).comp hψ_lim
  have hdiff_lim :
      Tendsto (fun k ↦ ‖ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1 -
        ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.2‖) atTop (𝓝 ‖z₁ - z₂‖) :=
    (hz1_lim.sub hz2_lim).norm
  have hzero_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
  have hdiff_zero :
      Tendsto (fun k ↦ ‖ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1 -
        ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.2‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hrec_prop (ψ k)).2.le) hzero_lim
  have hz_eq : z₁ = z₂ :=
    sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero))
  subst hz_eq
  have ht_sub : Tendsto (fun k ↦ t (recSeq (ψ k)).1) atTop (𝓝 t') :=
    ht_lim.comp (hstrict.comp hψ_mono).tendsto_atTop
  have hϕ_sub : Tendsto (fun k ↦ ϕ (t (recSeq (ψ k)).1)) atTop (𝓝 (ϕ t')) :=
    (hϕ t' ht'_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_sub
      (Eventually.of_forall fun k ↦ ht_mem _))
  have hroot_lim : (polyOfCoeffs d (ϕ t')).eval z₁ = 0 := by
    have hev : Tendsto (fun k ↦ homotopyEval d ϕ (t (recSeq (ψ k)).1,
        ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1)) atTop (𝓝 (homotopyEval d ϕ (t', z₁))) :=
      ((continuousOn_homotopyEval hϕ) (t', z₁) ⟨ht'_mem, mem_univ _⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht_sub.prodMk_nhds hz1_lim)
          (Eventually.of_forall fun k ↦ ⟨ht_mem _, mem_univ _⟩))
    have hconst0 : (fun k ↦ homotopyEval d ϕ (t (recSeq (ψ k)).1,
        ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1)) = fun _ ↦ 0 := by
      funext k
      rw [homotopyEval_def]
      exact hζ_root _ _
    rw [hconst0] at hev
    simpa [homotopyEval_def] using tendsto_nhds_unique hev tendsto_const_nhds
  have hderiv_lim : (polyOfCoeffs d (ϕ t')).derivative.eval z₁ = 0 := by
    have hq_lim : Tendsto (fun k ↦ polyDiffQuot d (ϕ (t (recSeq (ψ k)).1))
        (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1) (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.2))
        atTop (𝓝 (polyDiffQuot d (ϕ t') z₁ z₁)) :=
      ((continuous_polyDiffQuot d).tendsto _).comp
        (hϕ_sub.prodMk_nhds (hz1_lim.prodMk_nhds hz2_lim))
    have hq_zero : ∀ k, polyDiffQuot d (ϕ (t (recSeq (ψ k)).1))
        (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1) (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.2) = 0 := by
      intro k
      have hmul := polyDiffQuot_mul_sub d (ϕ (t (recSeq (ψ k)).1))
        (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1) (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.2)
      have hr1 : (polyOfCoeffs d (ϕ (t (recSeq (ψ k)).1))).eval
          (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1) = 0 := hζ_root _ _
      have hr2 : (polyOfCoeffs d (ϕ (t (recSeq (ψ k)).1))).eval
          (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.2) = 0 := hζ_root _ _
      rw [hr1, hr2, sub_self] at hmul
      have hne_sub : ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1 -
          ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.2 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ (hrec_prop (ψ k)).1 (hζ_inj _ h)
      exact (mul_eq_zero.mp hmul).resolve_right hne_sub
    have hconst0 : (fun k ↦ polyDiffQuot d (ϕ (t (recSeq (ψ k)).1))
        (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.1) (ζ (recSeq (ψ k)).1 (recSeq (ψ k)).2.2)) =
        fun _ ↦ 0 := funext hq_zero
    rw [hconst0] at hq_lim
    rw [← polyDiffQuot_diag]
    exact tendsto_nhds_unique hq_lim tendsto_const_nhds
  have hnd := (notMem_sigmaSet_all_roots_nonDegenerate hd (hns t' ht'_mem)).2 z₁ hroot_lim
  exact (isNonDegenerateRoot_iff.mp hnd).2 hderiv_lim

/-- Closedness (`P_2`): the full-root parameter set `D = fullRootParamSet d ϕ (Icc a b)` is closed
in `ℝ` (and hence in `[a, b]`) whenever `ϕ` is continuous on `[a, b]` and avoids `Σ_d`. -/
theorem isClosed_fullRootParamSet {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b)
    {ϕ : ℝ → (Fin (d + 1) → ℂ)} (hϕ : ContinuousOn ϕ (Icc a b))
    (hns : ∀ t ∈ Icc a b, ϕ t ∉ sigmaSet d) :
    IsClosed (fullRootParamSet d ϕ (Icc a b)) := by
  rw [← closure_subset_iff_isClosed]
  intro t' ht'
  obtain ⟨t, htD, ht_lim⟩ := mem_closure_iff_seq_limit.mp ht'
  have ht_Icc : ∀ n, t n ∈ Icc a b := fun n ↦ (mem_fullRootParamSet_iff _ _ _ _).mp (htD n) |>.1
  have ht'_Icc : t' ∈ Icc a b := isClosed_Icc.mem_of_tendsto ht_lim (Eventually.of_forall ht_Icc)
  have hlead : ∀ s ∈ Icc a b, ϕ s (Fin.last d) ≠ 0 := fun s hs h0 ↦
    hns s hs (by rw [mem_sigmaSet_iff, h0, zero_mul])
  have hroots_seq : ∀ n, ∃ ζn : Fin d → ℂ,
      Function.Injective ζn ∧ ∀ j, (polyOfCoeffs d (ϕ (t n))).IsRoot (ζn j) := by
    intro n
    have hdeg_n : (polyOfCoeffs d (ϕ (t n))).natDegree = d :=
      (notMem_sigmaSet_all_roots_nonDegenerate hd (hns (t n) (ht_Icc n))).1
    have hf_ne : polyOfCoeffs d (ϕ (t n)) ≠ 0 := fun h0 ↦ by
      rw [h0, natDegree_zero] at hdeg_n; omega
    have hcard_n : Nat.card {z : ℂ | (polyOfCoeffs d (ϕ (t n))).IsRoot z} = d := by
      have := (mem_fullRootParamSet_iff _ _ _ _).mp (htD n) |>.2
      simpa [homotopyRootSet_def, homotopyEval_def, IsRoot.def] using this
    exact exists_injective_roots_of_card_eq hf_ne hcard_n
  choose ζ hζ_inj hζ_root using hroots_seq
  obtain ⟨δ, hδ_pos, hsep⟩ :=
    exists_pos_root_separation_along_seq hd hab hϕ hns ht_Icc ht_lim hζ_inj hζ_root
  obtain ⟨R, -, hR⟩ := exists_uniform_root_bound_Icc hd hab hϕ hlead
  let K : Set (Fin d → ℂ) := Set.pi Set.univ fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) R
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R
  have hmemK : ∀ n, ζ n ∈ K := fun n j _ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (hR (t n) (ht_Icc n) (ζ n j) (hζ_root n j)).le
  obtain ⟨ζ_lim, -, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq hmemK
  have hcoord_lim : ∀ j : Fin d, Tendsto (fun k ↦ ζ (ψ k) j) atTop (𝓝 (ζ_lim j)) := fun j ↦
    (continuous_apply j).tendsto _ |>.comp hψ_lim
  have ht_sub : Tendsto (fun k ↦ t (ψ k)) atTop (𝓝 t') := ht_lim.comp hψ_mono.tendsto_atTop
  have hlim_root : ∀ j : Fin d, (polyOfCoeffs d (ϕ t')).IsRoot (ζ_lim j) := by
    intro j
    have hev : Tendsto (fun k ↦ homotopyEval d ϕ (t (ψ k), ζ (ψ k) j)) atTop
        (𝓝 (homotopyEval d ϕ (t', ζ_lim j))) :=
      ((continuousOn_homotopyEval hϕ) (t', ζ_lim j) ⟨ht'_Icc, mem_univ _⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (ht_sub.prodMk_nhds (hcoord_lim j))
          (Eventually.of_forall fun k ↦ ⟨ht_Icc (ψ k), mem_univ _⟩))
    have hconst0 : (fun k ↦ homotopyEval d ϕ (t (ψ k), ζ (ψ k) j)) = fun _ ↦ 0 := funext fun k ↦ by
      rw [homotopyEval_def]
      exact hζ_root (ψ k) j
    rw [hconst0] at hev
    simpa [IsRoot.def, homotopyEval_def] using tendsto_nhds_unique hev tendsto_const_nhds
  have hlim_inj : Function.Injective ζ_lim := by
    intro j₁ j₂ heq
    by_contra hne
    have hnorm_lim : Tendsto (fun k ↦ ‖ζ (ψ k) j₁ - ζ (ψ k) j₂‖) atTop
        (𝓝 ‖ζ_lim j₁ - ζ_lim j₂‖) := ((hcoord_lim j₁).sub (hcoord_lim j₂)).norm
    have hge : δ ≤ ‖ζ_lim j₁ - ζ_lim j₂‖ :=
      ge_of_tendsto' hnorm_lim fun k ↦ hsep (ψ k) j₁ j₂ hne
    rw [heq, sub_self, norm_zero] at hge
    linarith
  have hdeg' : (polyOfCoeffs d (ϕ t')).natDegree = d :=
    (notMem_sigmaSet_all_roots_nonDegenerate hd (hns t' ht'_Icc)).1
  have hcard' := (roots_eq_range_of_injective hd hdeg' hlim_inj hlim_root).2
  rw [mem_fullRootParamSet_iff]
  exact ⟨ht'_Icc, by simpa [homotopyRootSet_def, homotopyEval_def, IsRoot.def] using hcard'⟩

/-- Connectedness step: if `ϕ` is real-analytic on `[a, b]`, avoids `Σ_d`, and has `d` distinct
roots at `t = a`, then `fullRootParamSet d ϕ (Icc a b) = Icc a b`. -/
theorem fullRootParamSet_eq_Icc {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b)
    {ϕ : ℝ → (Fin (d + 1) → ℂ)} (hϕ : AnalyticOnNhd ℝ ϕ (Icc a b))
    (hns : ∀ t ∈ Icc a b, ϕ t ∉ sigmaSet d) (ha : a ∈ fullRootParamSet d ϕ (Icc a b)) :
    fullRootParamSet d ϕ (Icc a b) = Icc a b := by
  have : ConnectedSpace (Icc a b) := isConnected_iff_connectedSpace.mp (isConnected_Icc hab)
  have hopen : IsOpen ((Subtype.val : Icc a b → ℝ) ⁻¹' fullRootParamSet d ϕ (Icc a b)) :=
    isOpen_fullRootParamSet hd hϕ hns
  have hclosed : IsClosed ((Subtype.val : Icc a b → ℝ) ⁻¹' fullRootParamSet d ϕ (Icc a b)) :=
    (isClosed_fullRootParamSet hd hab hϕ.continuousOn hns).preimage continuous_subtype_val
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with hempty | huniv
  · exfalso
    have hmem : (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) ∈
        (Subtype.val : Icc a b → ℝ) ⁻¹' fullRootParamSet d ϕ (Icc a b) := ha
    rw [hempty] at hmem
    exact hmem
  · refine Subset.antisymm (fun t ht ↦ (mem_fullRootParamSet_iff _ _ _ _).mp ht |>.1) ?_
    intro t ht
    have hmem : (⟨t, ht⟩ : Icc a b) ∈
        (Subtype.val : Icc a b → ℝ) ⁻¹' fullRootParamSet d ϕ (Icc a b) := by
      rw [huniv]
      exact mem_univ _
    exact hmem

/-- Bridge lemma: `sigmaSet d` equals `complexZeroSet` of the complexified multivariate polynomial
`sigmaMvPoly d`. -/
theorem sigmaSet_eq_complexZeroSet (d : ℕ) :
    sigmaSet d = complexZeroSet (MvPolynomial.map (Int.castRingHom ℂ) (sigmaMvPoly d)) := by
  ext γ
  rw [mem_sigmaSet_iff_aeval, mem_complexZeroSet, MvPolynomial.eval_map]
  rfl

/-- Non-discriminant case of the Fundamental Theorem of Algebra: if `f : ℂ[X]` has degree `d ≥ 1`
and `coeffsOfPoly d f ∉ Σ_d`, then `f` has exactly `d` distinct complex roots, each of multiplicity
`1`, and `f.roots.card = d`. -/
theorem fundamental_theorem_of_algebra_notMem_sigmaSet {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) (hns : coeffsOfPoly d f ∉ sigmaSet d) :
    Nat.card {ζ : ℂ | f.IsRoot ζ} = d ∧ f.roots.card = d := by
  classical
  have hstart : coeffsOfPoly d (X ^ d - 1 : ℂ[X]) ∉ sigmaSet d :=
    coeffsOfPoly_X_pow_sub_one_notMem_sigmaSet hd
  rw [sigmaSet_eq_complexZeroSet] at hstart hns
  obtain ⟨ϕ, -, hϕ_an, hϕ0, hϕ1, hϕ_maps⟩ := exists_analyticPath_compl_complexZeroSet hstart hns
  have hϕ_ns : ∀ t ∈ Icc (0 : ℝ) 1, ϕ t ∉ sigmaSet d := fun t ht ↦ by
    rw [sigmaSet_eq_complexZeroSet]
    exact hϕ_maps ht
  have h0_mem : (0 : ℝ) ∈ fullRootParamSet d ϕ (Icc 0 1) := by
    rw [mem_fullRootParamSet_iff]
    refine ⟨left_mem_Icc.mpr zero_le_one, ?_⟩
    have hp0 : polyOfCoeffs d (ϕ 0) = (X ^ d - 1 : ℂ[X]) := by
      rw [hϕ0]
      exact polyOfCoeffs_coeffsOfPoly (natDegree_X_pow_sub_one_eq hd).le
    simpa [homotopyRootSet_def, homotopyEval_def, IsRoot.def, hp0] using card_roots_X_pow_sub_one hd
  have hD_eq : fullRootParamSet d ϕ (Icc 0 1) = Icc 0 1 :=
    fullRootParamSet_eq_Icc hd zero_le_one hϕ_an hϕ_ns h0_mem
  have h1_mem : (1 : ℝ) ∈ fullRootParamSet d ϕ (Icc 0 1) := by
    rw [hD_eq]
    exact right_mem_Icc.mpr zero_le_one
  have hp1 : polyOfCoeffs d (ϕ 1) = f := by
    rw [hϕ1]
    exact polyOfCoeffs_coeffsOfPoly hdeg.le
  have hcard : Nat.card {ζ : ℂ | f.IsRoot ζ} = d := by
    have := (mem_fullRootParamSet_iff _ _ _ _).mp h1_mem |>.2
    simpa [homotopyRootSet_def, homotopyEval_def, IsRoot.def, hp1] using this
  refine ⟨hcard, ?_⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hns' : coeffsOfPoly d f ∉ sigmaSet d := by
    rw [sigmaSet_eq_complexZeroSet]; exact hns
  have hnd := (notMem_sigmaSet_all_roots_nonDegenerate hd hns').2
  have hcoe : {ζ : ℂ | f.IsRoot ζ} = (f.roots.toFinset : Set ℂ) := by
    ext ζ
    simp [Multiset.mem_toFinset, mem_roots hf_ne]
  have hfin_card : f.roots.toFinset.card = d := by
    rw [hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcard
    exact hcard
  calc
    f.roots.card = ∑ ζ ∈ f.roots.toFinset, f.roots.count ζ :=
      (Multiset.toFinset_sum_count_eq f.roots).symm
    _ = ∑ ζ ∈ f.roots.toFinset, 1 := by
      refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
      rw [count_roots]
      have hroot : f.IsRoot ζ := (mem_roots hf_ne).mp (Multiset.mem_toFinset.mp hζ)
      have hndζ : IsNonDegenerateRoot f ζ := by
        simpa [polyOfCoeffs_coeffsOfPoly hdeg.le] using
          hnd ζ (by simpa [polyOfCoeffs_coeffsOfPoly hdeg.le] using hroot)
      exact (isNonDegenerateRoot_def f ζ).mp hndζ |>.2
    _ = f.roots.toFinset.card := by simp
    _ = d := hfin_card

end HomotopyGraph

end Papers.arxiv_2406_12198
